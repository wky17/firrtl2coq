FIRRTL version 1.2.0
circuit FormalInvalid :
  module FormalInvalid :
    input clock : Clock
    output result : UInt<1>
    result is invalid
    assert(clock, eq(result, UInt<1>("h0")), UInt<1>("h1"), "") : must_not_assume_zero
