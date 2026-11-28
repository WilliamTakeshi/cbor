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

mutual
def encode(v: Value): List UInt8 :=
  match v with
  | uint n => encodeHead MajorType.uint n
  | negint n => encodeHead MajorType.negint n
  | bytes bs => encodeHead MajorType.bytes bs.length.toUInt64 ++ bs
  | simple s => encodeHead MajorType.simple s.toUInt64
  | array vs => encodeHead MajorType.array vs.length.toUInt64 ++ encodeList vs
  | map vs => encodeHead MajorType.map vs.length.toUInt64 ++ encodeMap vs
  | tag n v => encodeHead MajorType.tag n ++ encode v
  | _ => [] -- TODO: text

def encodeList : List Value -> List UInt8
  | [] => []
  | v :: vs => encode v ++ encodeList vs

def encodeMap : List (Value × Value) -> List UInt8
  | [] => []
  | (k, v) :: vs => encode k ++ encode v ++ encodeMap vs

end

mutual
def decodeAux : Nat → List UInt8 → Option (Value × List UInt8)
  | 0, _ => none                         -- out of fuel
  | fuel + 1, input => do
    let (majorType, n, rest) ← decodeHead input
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
    | MajorType.array =>
      let (vs, rest') ← decodeListAux fuel n.toNat rest
      some (Value.array vs, rest')
    | MajorType.map =>
      let (vs, rest') ← decodeMapAux fuel n.toNat rest
      some (Value.map vs, rest')
    | MajorType.tag =>
      let (v, rest') <- (decodeAux fuel rest)
      some (Value.tag n v, rest')
    | _ => none -- TODO: text

-- decode exactly `k` items, one after another
def decodeListAux : Nat → Nat → List UInt8 → Option (List Value × List UInt8)
  | _, 0, bs => some ([], bs)
  | fuel, k + 1, bs => do
    let (v, rest) ← decodeAux fuel bs -- decode one item
    let (vs, rest') ← decodeListAux fuel k rest -- then k more from the leftover
    some (v :: vs, rest')

def decodeMapAux : Nat -> Nat -> List UInt8 -> Option (List (Value × Value) × List UInt8)
  | _, 0, bs => some ([], bs)
  | fuel, k + 1, bs => do
    let (key, rest1) <- decodeAux fuel bs -- decode the key
    let (val, rest2) <- decodeAux fuel rest1 -- decode the value, starting after the key
    let (pairs, rest') <- decodeMapAux fuel k rest2 -- then k more pairs from the leftover
    some ((key, val) :: pairs, rest')
end

def decode (bytes : List UInt8) : Option (Value × List UInt8) :=
  decodeAux (bytes.length + 1) bytes

end Value
end Cbor
