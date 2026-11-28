import Cbor

open Cbor

/-!
RFC 8949 Appendix A test vectors, restricted to the types implemented so far
(uint, negint, simple, bytes).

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
