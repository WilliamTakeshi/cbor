import Std.Tactic.BVDecide
namespace Cbor

inductive Value where
  | uint (v: UInt64)
  | negint (v: UInt64)
  | bytes (v: List UInt8)
  | text (v: String)
  | array (v: List Value)
  | map (v: List (Value × Value))
  | tag (n : UInt64) (v : Value)
  | simple (v: UInt8)
deriving Repr, BEq

-- Major types (top 3 bits of the initial byte).
namespace MajorType
@[match_pattern] abbrev uint   : Fin 8 := 0
@[match_pattern] abbrev negint : Fin 8 := 1
@[match_pattern] abbrev bytes  : Fin 8 := 2
@[match_pattern] abbrev text   : Fin 8 := 3
@[match_pattern] abbrev array  : Fin 8 := 4
@[match_pattern] abbrev map    : Fin 8 := 5
@[match_pattern] abbrev tag    : Fin 8 := 6
@[match_pattern] abbrev simple : Fin 8 := 7
end MajorType

-- Additional-info values (low 5 bits of the initial byte).
namespace AdditionalInfo
/-- Arguments below this are stored directly in the initial byte. -/
abbrev inlineLimit : UInt8 := 24
@[match_pattern] abbrev oneByte     : UInt8 := 24
@[match_pattern] abbrev twoBytes    : UInt8 := 25
@[match_pattern] abbrev fourBytes   : UInt8 := 26
@[match_pattern] abbrev eightBytes  : UInt8 := 27
/-- Mask selecting the additional-info bits. -/
abbrev mask        : UInt8 := 0x1f
end AdditionalInfo

/-- Position of the major type inside the initial byte. -/
abbrev majorTypeShift : UInt8 := 5

def initialByte (majorType : Fin 8) (additionalInfo : UInt8) : UInt8 :=
  (majorType.val.toUInt8 <<< majorTypeShift) ||| additionalInfo

#guard initialByte 4  3 == 0b10000011
#guard initialByte 0 24 == 0b00011000
#guard initialByte 7 21 == 0b11110101

def encodeHead (majorType: Fin 8) (n: UInt64) : List UInt8 :=
  if n < AdditionalInfo.inlineLimit.toUInt64 then
    [initialByte majorType n.toUInt8]
  else if n < 0x100 then          -- fits in 1 byte
    [initialByte majorType AdditionalInfo.oneByte, n.toUInt8 ]
  else if n < 0x10000 then        -- fits in 2 bytes
    [initialByte majorType AdditionalInfo.twoBytes, (n >>> 8).toUInt8, n.toUInt8 ]
  else if n < 0x100000000 then    -- fits in 4 bytes
    [initialByte majorType AdditionalInfo.fourBytes, (n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8 ]
  else
    [initialByte majorType AdditionalInfo.eightBytes, (n >>> 56).toUInt8, (n >>> 48).toUInt8, (n >>> 40).toUInt8, (n >>> 32).toUInt8, (n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8 ]

-- -- Major type 0 (uint): additional-info boundaries
#guard encodeHead 0 0  == [0x00]
#guard encodeHead 0 1  == [0x01]
#guard encodeHead 0 10 == [0x0a]
#guard encodeHead 0 23 == [0x17]                 -- last value stored in the initial byte
#guard encodeHead 0 24 == [0x18, 0x18]           -- first 1-byte argument
#guard encodeHead 0 25 == [0x18, 0x19]
#guard encodeHead 0 100 == [0x18, 0x64]
#guard encodeHead 0 255 == [0x18, 0xff]          -- last 1-byte
#guard encodeHead 0 256 == [0x19, 0x01, 0x00]    -- first 2-byte
#guard encodeHead 0 1000 == [0x19, 0x03, 0xe8]
#guard encodeHead 0 65535 == [0x19, 0xff, 0xff]  -- last 2-byte
#guard encodeHead 0 65536 == [0x1a, 0x00, 0x01, 0x00, 0x00]  -- first 4-byte
#guard encodeHead 0 1000000 == [0x1a, 0x00, 0x0f, 0x42, 0x40]
#guard encodeHead 0 4294967295 == [0x1a, 0xff, 0xff, 0xff, 0xff]  -- last 4-byte
#guard encodeHead 0 4294967296 ==
  [0x1b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00]     -- first 8-byte
#guard encodeHead 0 1000000000000 ==
  [0x1b, 0x00, 0x00, 0x00, 0xe8, 0xd4, 0xa5, 0x10, 0x00]
#guard encodeHead 0 18446744073709551615 ==
  [0x1b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]     -- UInt64 max

-- Major type 1 (negint): value is -1 - n
#guard encodeHead 1 0   == [0x20]                -- -1
#guard encodeHead 1 9   == [0x29]                -- -10
#guard encodeHead 1 99  == [0x38, 0x63]          -- -100
#guard encodeHead 1 999 == [0x39, 0x03, 0xe7]    -- -1000

-- Major types 2–7: the top 3 bits change
#guard encodeHead 2 4  == [0x44]                 -- bytes, length 4
#guard encodeHead 3 4  == [0x64]                 -- text, length 4
#guard encodeHead 4 3  == [0x83]                 -- array, 3 items
#guard encodeHead 4 25 == [0x98, 0x19]           -- array, 25 items
#guard encodeHead 5 2  == [0xa2]                 -- map, 2 pairs
#guard encodeHead 6 1  == [0xc1]                 -- tag 1 (epoch time)
#guard encodeHead 6 32 == [0xd8, 0x20]           -- tag 32 (URI)
#guard encodeHead 7 20 == [0xf4]                 -- false
#guard encodeHead 7 21 == [0xf5]                 -- true
#guard encodeHead 7 22 == [0xf6]                 -- null
#guard encodeHead 7 255 == [0xf8, 0xff]          -- simple(255)

private def beToUInt64 (bs : List UInt8) : UInt64 :=
  bs.foldl (fun acc b => acc <<< 8 ||| b.toUInt64) 0

def decodeHead (bytes : List UInt8) : Option (Fin 8 × UInt64 × List UInt8) :=
  match bytes with
  | [] => none
  | b :: rest =>
    let majorType : Fin 8 := Fin.ofNat 8 (b >>> majorTypeShift).toNat
    let additionalInfo := b &&& AdditionalInfo.mask

    match additionalInfo, rest with
    | AdditionalInfo.oneByte, b0 :: rest' =>
      some (majorType, b0.toUInt64, rest')
    | AdditionalInfo.twoBytes, b0 :: b1 :: rest' =>
      some (majorType, beToUInt64 [b0, b1], rest')
    | AdditionalInfo.fourBytes, b0 :: b1 :: b2 :: b3 :: rest' =>
      some (majorType, beToUInt64 [b0, b1, b2, b3], rest')
    | AdditionalInfo.eightBytes, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest' =>
      some (majorType, beToUInt64 [b0, b1, b2, b3, b4, b5, b6, b7], rest')
    | ai, rest' =>
      if ai < AdditionalInfo.inlineLimit then some (majorType, ai.toUInt64, rest') else none

#guard decodeHead [0x19, 0x03, 0xe8, 0xff] == some (0, 1000, [0xff])
#guard decodeHead [0x1a, 0x00, 0x0f, 0x42, 0x40] == some (0, 1000000, [])
#guard decodeHead [0x1b, 0x00, 0x00, 0x00, 0xe8, 0xd4, 0xa5, 0x10, 0x00] == some (0, 1000000000000, [])
#guard decodeHead [0x19, 0x03] == none          -- truncated
#guard decodeHead [0x1c] == none                -- additional info 28
#guard decodeHead [0x83] == some (4, 3, [])     -- array, 3 items
#guard decodeHead [] == none
#guard [0, 1, 23, 24, 255, 256, 1000, 65535, 65536, 4294967295, 4294967296,
        18446744073709551615].all fun n =>
  decodeHead (encodeHead 3 n ++ [0xff]) == some (3, n, [0xff])

-- the low 5 bits give back the additional info
theorem initialByte_and (majorType : Fin 8) (additionalInfo : UInt8) (h : additionalInfo < 32) :
  initialByte majorType additionalInfo &&& 0x1f = additionalInfo := by
    unfold initialByte
    bv_decide

-- the top 3 bits give back the major type
theorem initialByte_major (majorType : Fin 8) (additionalInfo : UInt8) (h : additionalInfo < 32) :
  Fin.ofNat 8 (initialByte majorType additionalInfo >>> 5).toNat = majorType := by
  have hm : majorType.val.toUInt8 < 8 := by
    rw [UInt8.lt_iff_toNat_lt]
    simp
    omega
  have shift : initialByte majorType additionalInfo >>> 5 = majorType.val.toUInt8 := by
    unfold initialByte
    generalize majorType.val.toUInt8 = x at *
    bv_decide
  rw [shift]
  ext
  simp

theorem decodeHead_encodeHead (m : Fin 8) (n : UInt64) (rest : List UInt8) :
  decodeHead (encodeHead m n ++ rest) = some (m, n, rest) := by
  unfold encodeHead
  split
  -- n < 24
  · rename_i h
    have h32 : n.toUInt8 < 32 := by bv_decide
    simp only [List.cons_append, List.nil_append, decodeHead]
    simp only [initialByte_and m _ h32, initialByte_major m _ h32]
    split
    · exfalso; bv_decide     -- branch 24: impossible
    · exfalso; bv_decide     -- branch 25: impossible
    · exfalso; bv_decide     -- branch 26: impossible
    · exfalso; bv_decide     -- branch 27: impossible
    · simp_all               -- branch `ai, rest'`: the real one
      constructor
      · bv_decide
      · bv_decide
  · split
    -- n <= 0xFF
    · simp only [List.cons_append, List.nil_append, decodeHead,
        initialByte_and m 24 (by decide), initialByte_major m 24 (by decide)]
      rw [show (24 : UInt8) = ⟨24#8⟩ from rfl]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      bv_decide
    · split
      -- n <= 0xFFFF
      · simp only [List.cons_append, List.nil_append, decodeHead,
          initialByte_and m 25 (by decide), initialByte_major m 25 (by decide)]
        rw [show (25 : UInt8) = ⟨25#8⟩ from rfl]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true, beToUInt64,
          List.foldl_cons, List.foldl_nil]
        bv_decide
      · split
        -- n <= 0xFFFFFFFF
        · simp only [List.cons_append, List.nil_append, decodeHead,
            initialByte_and m 26 (by decide), initialByte_major m 26 (by decide)]
          rw [show (26 : UInt8) = ⟨26#8⟩ from rfl]
          simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true, beToUInt64,
            List.foldl_cons, List.foldl_nil]
          bv_decide
        -- n > 0xFFFFFFFF
        · simp only [List.cons_append, List.nil_append, decodeHead,
            initialByte_and m 27 (by decide), initialByte_major m 27 (by decide)]
          rw [show (27 : UInt8) = ⟨27#8⟩ from rfl]
          simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true, beToUInt64,
            List.foldl_cons, List.foldl_nil]
          bv_decide

namespace Value

def encode(v: Value): List UInt8 :=
  match v with
  | uint n => encodeHead MajorType.uint n
  | negint n => encodeHead MajorType.negint n
  | bytes bs => encodeHead MajorType.bytes bs.length.toUInt64 ++ bs
  | simple s => encodeHead MajorType.simple s.toUInt64
  | _ => [] -- TODO: text, array, map, tag

#guard (Value.uint 1000).encode == [0x19, 0x03, 0xe8]
#guard (Value.negint 99).encode == [0x38, 0x63]          -- -100
#guard (Value.bytes [1, 2, 3, 4]).encode == [0x44, 0x01, 0x02, 0x03, 0x04]
#guard (Value.simple 21).encode == [0xf5]                -- true

def decode(bytes: List UInt8): Option (Value × List UInt8) := do
  let (majorType, n, rest) <- decodeHead bytes
  match majorType with
  | MajorType.uint => some (Value.uint n, rest)
  | MajorType.negint => some (Value.negint n, rest)
  | MajorType.bytes =>
    if n.toNat > rest.length then
      none
    else
      some (Value.bytes (rest.take n.toNat), rest.drop n.toNat)
  | MajorType.simple =>
    if n > 255 then
      none
    else
      some (Value.simple n.toUInt8, rest)
  | _ => none -- TODO: text, array, map, tag

#guard Value.decode (Value.uint 1000).encode == some (Value.uint 1000, [])
#guard Value.decode (Value.negint 99).encode == some (Value.negint 99, [])         -- -100
#guard Value.decode (Value.bytes [1, 2, 3, 4]).encode == some (Value.bytes [1, 2, 3, 4], [])
#guard Value.decode (Value.simple 21).encode == some (Value.simple 21, [])                -- true
#guard Value.decode [0x44, 1, 2] == none         -- truncated bytes
#guard Value.decode [0xf9, 0x01, 0x00] == none   -- simple value ≥ 256
#guard Value.decode [] == none

end Value
end Cbor
