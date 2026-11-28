import Cbor

open Cbor

-- initialByte
#guard initialByte 4  3 == 0b10000011
#guard initialByte 0 24 == 0b00011000
#guard initialByte 7 21 == 0b11110101

-- encodeHead
-- Major type 0 (uint): additional-info boundaries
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

-- decodeHead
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
