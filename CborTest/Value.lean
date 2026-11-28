import Cbor

open Cbor

-- encode
#guard (Value.uint 1000).encode == [0x19, 0x03, 0xe8]
#guard (Value.negint 99).encode == [0x38, 0x63]          -- -100
#guard (Value.bytes [1, 2, 3, 4]).encode == [0x44, 0x01, 0x02, 0x03, 0x04]
#guard (Value.simple 21).encode == [0xf5]                -- true

-- decode
#guard Value.decode (Value.uint 1000).encode == some (Value.uint 1000, [])
#guard Value.decode (Value.negint 99).encode == some (Value.negint 99, [])         -- -100
#guard Value.decode (Value.bytes [1, 2, 3, 4]).encode == some (Value.bytes [1, 2, 3, 4], [])
#guard Value.decode (Value.simple 21).encode == some (Value.simple 21, [])                -- true
#guard Value.decode [0x44, 1, 2] == none         -- truncated bytes
#guard Value.decode [0xf9, 0x01, 0x00] == none   -- simple value ≥ 256
#guard Value.decode [] == none
