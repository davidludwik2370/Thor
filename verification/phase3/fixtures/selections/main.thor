package main

import b "thor:basic" / print, range
import f "thor:format" / group_integer

main :: proc() {
    a ~:= group_integer(-123456)
    b.print(a)
    b0 ~:= f.format_plain("label", width=8, fill='界')
    print(b0)
    b1 ~:= f.format_options(90210, true)
    print(b1)
}
