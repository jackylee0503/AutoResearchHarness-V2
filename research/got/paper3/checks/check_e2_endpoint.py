"""Finite exact-arithmetic sanity check of the E2 construction (NOT a proof).
Depth-only kernels; events n_j = K*j(j+1)/2; q_j = a*2^-j; at event: pi(1)=1/2+q/2, nu(1)=0, mu(1)=q.
Checks: (i) dominance ratio prod(1-q_i) >= w, first-event ratio 1-a < 1;
(ii) exact stage shortfall l_j = 1/2 - q/2 - q^2; (iii) truncated discounted loss
sum_j delta^j l(n+j) <= 1/2 from every start n (backward induction, zero terminal);
(iv) potential U(n)=delta^(next(n)-n)/2: l(n)+delta U(n+1) <= U(n);
(v) countercheck: w -> 1 forces a -> 0 (no valid a at w = 1)."""
from fractions import Fraction as F

def run(delta, w, horizon=400):
    a = min(F(1, 8), (1 - w) / 2)
    K = 1
    while delta ** K > a:
        K += 1
    events, n, j = [], 0, 0
    while n < horizon:
        events.append(n); j += 1; n += K * j
    q = {e: a / 2 ** i for i, e in enumerate(events)}
    # (i) dominance
    ratio, worst = F(1), F(1)
    for e in events:
        ratio *= 1 - q[e]; worst = min(worst, ratio)
    assert worst >= w, (delta, w, worst)
    assert 1 - q[0] < 1
    # (ii)+(iii)
    def stage_loss(n):
        if n not in q: return F(0)
        qq = q[n]
        best = 1 - qq                       # row 0 vs mu(0)=1-q
        p1 = F(1, 2) + qq / 2
        pi_pay = (1 - p1) * (1 - qq) + p1 * qq
        l = best - pi_pay
        assert l == F(1, 2) - qq / 2 - qq * qq
        return l
    G = F(0)
    for n in range(horizon - 1, -1, -1):
        G = stage_loss(n) + delta * G
        assert G <= F(1, 2), (delta, w, n, G)
    # (iv) potential
    def nxt(n):
        return min(e for e in events if e >= n)
    for n in range(0, events[-1]):
        U = lambda m: delta ** (nxt(m) - m) / 2
        assert stage_loss(n) + delta * U(n + 1) <= U(n) <= F(1, 2), (delta, w, n)
    return K, len(events), float(worst)

for delta in [F(0), F(1, 10), F(1, 2), F(9, 10), F(99, 100)]:
    for w in [F(1, 100), F(1, 2), F(9, 10), F(999, 1000)]:
        hz = 400 if delta < F(9, 10) else 3000
        print(f"delta={float(delta):.2f} w={float(w):.3f} ->", run(delta, w, hz))
# (v) countercheck w -> 1
print("a at w=1:", min(F(1, 8), (1 - F(1)) / 2), "(construction degenerates, consistent with E1)")
print("ALL CHECKS PASSED")
