
inductive Value where
  | uint (v: UInt64)
  | negint (v: UInt64)
  | bytes (v: List UInt8)
  | text (v: String)
  | array (v: List Value)
  | map (v: List (Value × Value))
  | tag (n : UInt64) (v : Value)
  | simple (v: UInt8)
deriving Repr

#check Value.tag 1 (Value.uint 1700000000)
