package main

import lib "models"

Result :: lib.Reading

choose :: fn(pair: lib.Pair) -> Result {
    local : Result > lib.pick(pair.first.ready, pair.first, pair.second)
    lib.repeat_value(local, 2)
}
