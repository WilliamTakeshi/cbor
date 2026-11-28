import Cbor

open Cbor

/-!
RFC 8949 Appendix A test vectors for every implemented type
(uint, negint, simple, bytes, array, map, tag), plus hand-computed edge cases
and malformed inputs that must be rejected.

Each `check v bs` asserts three things:
- `v` encodes to exactly `bs`,
- `bs` decodes to `v` with nothing left over,
- `bs` followed by extra bytes decodes to `v` and leaves those bytes untouched.

One `#guard` per vector, so a failure points at the exact line.
-/

def check (v : Value) (bs : List UInt8) : Bool :=
  v.encode == bs &&
  Value.decode bs == some (v, []) &&
  Value.decode (bs ++ [0xff, 0x00]) == some (v, [0xff, 0x00])

-- Unsigned integers (major type 0)
#guard check (.uint 0) [0x00]
#guard check (.uint 1) [0x01]
#guard check (.uint 10) [0x0a]
#guard check (.uint 23) [0x17]
#guard check (.uint 24) [0x18, 0x18]
#guard check (.uint 25) [0x18, 0x19]
#guard check (.uint 100) [0x18, 0x64]
#guard check (.uint 1000) [0x19, 0x03, 0xe8]
#guard check (.uint 1000000) [0x1a, 0x00, 0x0f, 0x42, 0x40]
#guard check (.uint 1000000000000) [0x1b, 0x00, 0x00, 0x00, 0xe8, 0xd4, 0xa5, 0x10, 0x00]
#guard check (.uint 18446744073709551615) [0x1b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

-- Negative integers (major type 1): the value is -1 - n
#guard check (.negint 18446744073709551615)          -- -18446744073709551616
  [0x3b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
#guard check (.negint 0) [0x20]                      -- -1
#guard check (.negint 9) [0x29]                      -- -10
#guard check (.negint 99) [0x38, 0x63]               -- -100
#guard check (.negint 999) [0x39, 0x03, 0xe7]        -- -1000

-- Simple values (major type 7)
#guard check (.simple 20) [0xf4]                     -- false
#guard check (.simple 21) [0xf5]                     -- true
#guard check (.simple 22) [0xf6]                     -- null
#guard check (.simple 23) [0xf7]                     -- undefined
#guard check (.simple 16) [0xf0]
#guard check (.simple 255) [0xf8, 0xff]

-- Byte strings (major type 2)
#guard check (.bytes []) [0x40]                      -- h''
#guard check (.bytes [0x01, 0x02, 0x03, 0x04]) [0x44, 0x01, 0x02, 0x03, 0x04]  -- h'01020304'


-- Arrays (major type 4)
#guard check (.array []) [0x80]                                          -- []
#guard check (.array [.uint 1, .uint 2, .uint 3]) [0x83, 0x01, 0x02, 0x03]  -- [1, 2, 3]
#guard check                                                             -- [1, [2, 3], [4, 5]]
  (.array [.uint 1, .array [.uint 2, .uint 3], .array [.uint 4, .uint 5]])
  [0x83, 0x01, 0x82, 0x02, 0x03, 0x82, 0x04, 0x05]
#guard check                                                             -- [1, 2, ..., 25]
  (.array ((List.range 25).map fun i => .uint (i + 1).toUInt64))
  ([0x98, 0x19] ++ (List.range 23).map (fun i => (i + 1).toUInt8)              -- 0x01..0x17
    ++ [0x18, 0x18, 0x18, 0x19])                                               -- 24, 25

-- Maps (major type 5)
#guard check (.map []) [0xa0]                                            -- {}
#guard check (.map [(.uint 1, .uint 2), (.uint 3, .uint 4)])             -- {1: 2, 3: 4}
  [0xa2, 0x01, 0x02, 0x03, 0x04]

-- Tags (major type 6)
#guard check (.tag 1 (.uint 1363896240))                                 -- 1(1363896240)
  [0xc1, 0x1a, 0x51, 0x4b, 0x67, 0xb0]
#guard check (.tag 23 (.bytes [0x01, 0x02, 0x03, 0x04]))                 -- 23(h'01020304')
  [0xd7, 0x44, 0x01, 0x02, 0x03, 0x04]
#guard check (.tag 24 (.bytes [0x64, 0x49, 0x45, 0x54, 0x46]))           -- 24(h'6449455446')
  [0xd8, 0x18, 0x45, 0x64, 0x49, 0x45, 0x54, 0x46]
#guard check (.tag 2 (.bytes [0x01, 0, 0, 0, 0, 0, 0, 0, 0]))            -- 18446744073709551616
  [0xc2, 0x49, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
#guard check (.tag 3 (.bytes [0x01, 0, 0, 0, 0, 0, 0, 0, 0]))            -- -18446744073709551617
  [0xc3, 0x49, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

-- Extra cases (not in the RFC; computed by hand)
#guard check (.tag 55799 (.uint 1)) [0xd9, 0xd9, 0xf7, 0x01]             -- 2-byte tag number
#guard check (.tag 1 (.tag 2 (.uint 3))) [0xc1, 0xc2, 0x03]              -- nested tags
#guard check (.array [.tag 1 (.uint 0), .uint 2]) [0x82, 0xc1, 0x00, 0x02]  -- tag in array
#guard check                                                             -- [1, {2: [3]}]
  (.array [.uint 1, .map [(.uint 2, .array [.uint 3])]])
  [0x82, 0x01, 0xa1, 0x02, 0x81, 0x03]
#guard check                                                             -- {[1]: 2(h'')}: non-scalar key
  (.map [(.array [.uint 1], .tag 2 (.bytes []))])
  [0xa1, 0x81, 0x01, 0xc2, 0x40]

-- Deep nesting: the fuel (`bytes.length + 1`) must be enough for any depth
def nestedArrays : Nat → Value
  | 0 => .uint 7
  | n + 1 => .array [nestedArrays n]

def nestedTags : Nat → Value
  | 0 => .uint 7
  | n + 1 => .tag 1 (nestedTags n)

#guard check (nestedArrays 1000) ((List.replicate 1000 0x81) ++ [0x07])     -- [[[…[7]…]]]
#guard check (nestedTags 1000) ((List.replicate 1000 0xc1) ++ [0x07])       -- 1(1(…1(7)…))

/-!
## Malformed input: must decode to `none`
-/

#guard Value.decode [] == none                                     -- empty input
#guard Value.decode [0x1c] == none                                 -- additional info 28 (reserved)
#guard Value.decode [0x19, 0x03] == none                           -- 2-byte argument, 1 byte present
#guard Value.decode [0x44, 0x01, 0x02] == none                     -- bytes: says 4, has 2
#guard Value.decode [0xf9, 0x01, 0x00] == none                     -- simple value >= 256
#guard Value.decode [0x83, 0x01, 0x02] == none                     -- array: says 3 items, has 2
#guard Value.decode [0x81] == none                                 -- array: says 1 item, has none
#guard Value.decode [0x82, 0x01, 0x44, 0x01] == none               -- array: 2nd item truncated
#guard Value.decode [0xa1, 0x01] == none                           -- map: key with no value
#guard Value.decode [0xa2, 0x01, 0x02, 0x03] == none               -- map: 2nd pair missing its value
#guard Value.decode [0xc1] == none                                 -- tag with no item
#guard Value.decode [0xc1, 0xc2] == none                           -- nested tag with no item
