def hash_bytes(value):
    h = 0xcbf29ce484222325
    for byte in value:
        h = ((h ^ byte) * 0x100000001b3) & ((1 << 64)-1)
    return h
