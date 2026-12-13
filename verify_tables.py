P = ["00211222", "22122111", "10201222", "02020000", "21212222", "12120000"]
Q = ["11000000", "01010000", "21112111", "10101111", "00001111", "21002111"]
r = [0, 1, 3, 2, 6, 4]
W = {
    "000000": "121212", "000011": "212120",
    "011000": "120212", "100111": "021202",
    "110000": "202121", "110011": "202120",
    "111100": "202021", "111111": "020202",
    "210012": "102120", "211112": "102020",
}
good = {"021", "102", "120", "201", "210"}

def check(p, q, exception=None):
    assert len(p) == len(q) and len(p) % 2 == 0
    for i, c in enumerate(q):
        a, b = p[i], p[(i + 1) % len(p)]
        w = (b + a if i % 2 else a + b) + c
        assert w in ({"012"} if i == exception else good)

for s in range(8):
    check("".join(x[s] for x in P), "".join(x[s] for x in Q),
          5 if s == 0 else None)
assert r[0] == 0 and all(r[1:])
assert {"".join(x[b | u] for u in r) for x in Q for b in range(8)} == set(W)
for q, p in W.items():
    check(p, q)

print("BCK color tables verified.")
