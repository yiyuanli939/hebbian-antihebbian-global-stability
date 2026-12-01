"""Exact full-state Jacobian and transverse modes at a mixed-rank solution."""

import sympy as sp


def check_witness():
    t = sp.symbols("t", real=True)
    s, tau = sp.symbols("s tau", positive=True)
    input_cov = sp.diag(5, 4, 1)
    weight = sp.Matrix([[5, 0, 0], [0, 0, 0]])
    feedback = sp.diag(5, sp.exp(-t / tau))
    filt = feedback.inv() * weight
    assert weight.diff(t) == 2 * (filt * input_cov - weight)
    assert feedback.diff(t) == (filt * input_cov * filt.T - feedback) / tau

    entries = sp.symbols("r00 r01 r02 r10 r11 r12")
    n00, n01, n11 = sp.symbols("n00 n01 n11")
    scaled_weight = sp.Matrix(2, 3, entries)
    scaled_feedback = sp.Matrix([[n00, n01], [n01, n11]])
    coordinates = entries + (n00, n01, n11)
    scaled_filter = scaled_feedback.inv() * scaled_weight
    weight_rate = (1 - 2 * tau) / s * scaled_weight + 2 * tau * scaled_filter * input_cov
    feedback_rate = scaled_filter * input_cov * scaled_filter.T
    vector_field = sp.Matrix([*weight_rate, feedback_rate[0, 0], feedback_rate[0, 1], feedback_rate[1, 1]])
    orbit = dict(zip(coordinates, (5 * s, 0, 0, 0, 0, 0, 5 * s, 0, 1)))
    position = sp.Matrix([orbit[c] for c in coordinates])
    assert sp.simplify(vector_field.subs(orbit) - position.diff(s)) == sp.zeros(9, 1)

    # Differentiate with all independent state entries free before inserting the orbit.
    derivative = vector_field.jacobian(coordinates).subs(orbit)
    density = scaled_feedback.det()
    density_rate = (sp.Matrix([density]).jacobian(coordinates) * vector_field)[0] / density
    weighted_div = sp.factor(derivative.trace() + density_rate.subs(orbit))
    expected_div = 6 * (1 - 2 * tau) / s + (20 * tau - 5) * (1 + 1 / (5 * s))
    assert sp.simplify(weighted_div - expected_div) == 0
    for ratio, jac in [(sp.Rational(1, 4), s**3),
                       (sp.Rational(1, 8), s**4 * sp.exp(-sp.Rational(5, 2) * (s - 1)))]:
        assert jac.subs(s, 1) == 1
        assert sp.simplify(jac.diff(s) / jac - weighted_div.subs(tau, ratio)) == 0
        print(f"tau={ratio}, normalized weighted Jacobian = {jac}")

    for index, eigenvalue in [(4, 4), (5, 1)]:
        direction = sp.eye(9)[:, index]
        rate = (1 - 2 * tau) / s + 2 * tau * eigenvalue
        assert sp.simplify(derivative * direction - rate * direction) == sp.zeros(9, 1)
        amplitude = s**(1 - 2 * tau) * sp.exp(2 * tau * eigenvalue * (s - 1))
        assert amplitude.subs(s, 1) == 1
        assert sp.simplify(amplitude.diff(s) / amplitude - rate) == 0
        print(f"lambda={eigenvalue}, transverse amplification = {amplitude}")


if __name__ == "__main__":
    check_witness()
