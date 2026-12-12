"""Exact upper bounds for the contradiction sequence in v1.0.0.

The entries are exponents of Q. Only the standard library is needed.
"""

from fractions import Fraction as F


def costs(u, w, sigma, d, e=F(0), pi=F(0), xi=F(0)):
    slack = F(1, 20) - u - w
    twice_v = F(1, 5) + w
    nu, g = 1 + twice_v, 1 - twice_v
    a = F(2, 5) + d
    b, A = 2 - a, 2 + a
    rmin = 1 - u
    N, V = nu - u, (3 - twice_v) / 2
    F1 = V - a + sigma
    I = N + V - F1
    n = 2 * (b - F1) - e
    prime_count = a - pi
    max_prime, max_cell = I - prime_count, I - n
    all_vertices = I + max_cell
    per_prime = max_prime + max_cell
    m = all_vertices - 2 * prime_count + xi
    max_neighbors = prime_count - xi
    assert per_prime - m == max_neighbors

    # The two Cauchy bounds and the two parts of the Fejer majorant.
    walks = 2 * I - N
    paired = 2 * walks - prime_count - n
    fejer_length = b - a
    off_zero = max_neighbors - fejer_length + b + n
    # Relax pi and e in the zero-frequency surcharge only.
    surcharge = max(F(0), nu - 2 * sigma + a - b)
    at_zero = prime_count + max_neighbors + 2 * n - fejer_length
    support = off_zero + surcharge
    assert at_zero <= support
    rectangles = 2 * paired - support
    degree = rectangles - all_vertices
    H = 2 * a - degree
    path_multiplicity = 2 * degree - m
    z = 4 * a - path_multiplicity
    assert H == 2 * (u - e) + 2 * sigma - 3 * pi - xi + surcharge
    assert z == nu + 2*u + 4*sigma - 3*e - 4*pi - xi + 2*surcharge

    # Upper bound minus lower bound after cancellation of the edge count.
    def ratio(W):
        return (W - g)/2 + (4*a - W) - path_multiplicity/2 - degree

    R1 = ratio(F(6, 5))
    R2 = ratio(z) + 2*z - a - A
    assert R2 == (-F(4, 5) + 6*u + 10*sigma - 8*e - 11*pi - 3*xi
                  + 5*surcharge + F(5, 2)*w - 2*d)
    # r = rmin for nonunits, r = 1 for repeated unit images (the r cancels).
    nonunit = N + a + twice_v + 1-rmin + 2*b - 2*(N+V)
    repeated = 3 + 2*twice_v + b - 2*(N+V)
    assert nonunit == repeated == -a + twice_v + 2*u
    return {
        "M^2 / P": 2*a - rmin,
        "(P/M)^2 / B": 2*(1-a) - b,
        "B / P^2": b - 2*rmin,
        "discarded squared masses / (NV)^2": nonunit,
        "cost of p2 | q after dividing q": sigma - a,
        "same second label in walk pairs": sigma + walks - paired,
        "same first prime in rectangles": sigma + paired - rectangles,
        "forbidden outgoing labels / degree": a + sigma - degree,
        "Q^(3/2) / B": F(3, 2) - b,
        "Z / B": z - b,
        "1 / D1": -path_multiplicity,
        "q options per x, rank one": z - rmin,
        "q options per x, rank two": 2*z - A,
        "bad gcd paths / degree^2": F(3, 5) + z-a-g + path_multiplicity - 2*degree,
        "low W paths / degree^2": -d + z-g + path_multiplicity - 2*degree,
        "Z / (W M)": z - F(6, 5) - a,
        "first final term": R1,
        "second final term": R2,
        "second term with 16 times slack": R2 + 16*slack,
    }


def main():
    # u-sigma, sigma, -3d/4, w+3d/4 and slack sum to 1/20.
    k = F(1, 20)
    O = F(0)
    corners = [(O,O,O,O), (k,O,O,O), (k,O,k,O), (O,k,O,-4*k/3), (O,k,O,O)]
    tables = [costs(*args) for args in corners]
    for key in tables[0]:
        mx = max(t[key] for t in tables)
        print(f"{key:<39} {str(mx):>8}")
        if key.startswith("q options"):
            assert mx <= F(3,5)
        elif key.startswith("second"):
            assert mx == 0
        else:
            assert mx < 0

    # Check both surcharge regimes with nonzero e, pi and xi as well.
    for iu in range(1, 10):
        for iw in range(11-iu):
            for j in range(iu+1):
                for k0 in range(iw+1):
                    args = F(iu,200), F(iw,200), F(j,200), -F(k0,150)
                    actual = costs(*args, F(iu-j,400), F(j,400), F(1,100))
                    upper = costs(*args)
                    assert all(actual[key] <= upper[key] for key in upper)

    u = F(49, 1000)
    r2 = costs(u,O,u,O)["second final term"]
    assert r2 == -F(2,125)
    print("u=sigma=49/1000, w=d=e=pi=xi=0")
    print("R2", r2, "without the edge index", r2+F(2,5),
          "with Q^sigma extra row vertices", r2+u/2)
    assert r2 + F(2,5) > 0 and r2 + u/2 > 0


if __name__ == "__main__":
    main()
