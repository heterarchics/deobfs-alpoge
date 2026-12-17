# project-07 — FueterPolyaConjecture (refined)


## Statement (plain)

The public goal `FueterPolyaConjecture.Statement` is the conjunction of `IntegerStatement` and `RationalCase`. `IntegerStatement` asserts three facts about bivariate rational polynomials (type `bivariate_rational_polynomial` = MvPolynomial (Fin 2) ℚ, evaluated at integer pairs via `val_at_integer_pair`): (1) `mv_poly_pairing_uniqueness_w237231` — any bivariate real polynomial whose values at ℕ×ℕ factor through a bijection ℕ×ℕ ≃ ℕ must equal one of two specific quadratics; (2) `range_not_natural_numbers` — no bivariate rational polynomial has its integer-point values equal to ℕ (inside ℚ); (3) `no_bivariate_polynomial_bijects_to_rationals` — no bivariate rational polynomial's evaluation map is a bijection onto ℚ (the theorem `no_bijection_to_rationals` proves the non-bijection onto the range of ℤ→ℚ). The supplied spine proves only the `IntegerStatement` half (theorem `integer_statement_proved`); the `RationalCase` half (`NoRatPairing` and `RatInjective (24+2*termsConst)`) is not covered by the given declarations.

## Definitions

- `FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.BinaryPolynomial` — **BinaryPolynomial**: Bivariate rational polynomials; internal twin is the abbrev `bivariate_rational_polynomial` (w439130.v648205.w626428.w260135) = MvPolynomial (Fin 2) ℚ.
- `FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation` — **integerEvaluation**: Evaluates a bivariate rational polynomial at an integer pair, returning a rational; internal twin `val_at_integer_pair` (w439130.v648205.w626428.val).
- `FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique` — **PairingUnique**: Uniqueness of the pairing polynomial among bivariate real polynomials inducing a bijection ℕ×ℕ → ℕ; internal twin `mv_poly_pairing_uniqueness_w237231` (w237231), with theorem `mv_poly_pairing_uniqueness_w154633` (w154633) proving it.
- `FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat` — **NotOntoNat**: No bivariate rational polynomial has its integer-point values exactly equal to ℕ (inside ℚ); internal twin `range_not_natural_numbers` (w374878), with theorem `bivariate_poly_range_not_naturals` (w138156) proving it.
- `FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing` — **NoIntPairing**: No bivariate rational polynomial's evaluation map is a bijection onto ℚ; internal twin `no_bivariate_polynomial_bijects_to_rationals` (w508086), with theorem `no_bijection_to_rationals` (w399849) proving the non-bijection onto the range of ℤ→ℚ.
- `FueterPolyaConjecture.IntegerStatement` — **IntegerStatement**: Conjunction PairingUnique ∧ NotOntoNat ∧ NoIntPairing; unfolds by rfl to w237231 ∧ w374878 ∧ w508086 via `integer_statement_decomposition`.
- `w439130.v648205.w626428.w141201` — **wronskian_subgrowth_bound (J)**: For all g₁,g₂ ∈ bivariate_rational_polynomial and ε>0 there is nonzero H and C with |Wronskian-like determinant| ≤ C·height^ε·|g₁g₂| — a sub-polynomial growth bound (hypothesis J of the master lemma).
- `w439130.v648205.w626428.w227225` — **zero_set_cardinality_bound_w227225 (K)**: For nonzero H and ε>0 there is C such that integer points of height ≤ Y on H=0 not lying on a polynomial-parametrized curve number ≤ C·Y^ε — a sub-polynomial counting bound (hypothesis K).
- `w439130.v648205.w626428.w678157` — **bounded_below_implies_density_bound_w678157 (unused)**: ∀ f, BddBelow (val f) → value_set_density_bound f; produced by the master lemma but not used by IntegerStatement.
- `w439130.v648205.w626428.w856689` — **value_set_density_bound**: For polynomial f, there exists C such that any finite set of values of val(f) with absolute value ≤ N has cardinality at most C·N/√(log N).
- `w439130.v648205.w626428.w969234` — **auxiliary_height_bound_multivariable_prop**: Proposition linking auxiliary height bounds (for sequences e, C) to a Wronskian subgrowth bound; the main result of file M34555, proved by `main_theorem_w063968`.
- `w439130.v648205.w626428.w357914` — **counting_bound_implies_zero_set_cardinality_prop**: Proposition linking a counting-bound condition on K to the zero-set cardinality bound; the main result of module P/M43596, proved by `main_theorem_m43596`.
- `w387988.w530595.w798334` — **counting_bound_statement_w798334**: Counting bound: the number of integer points of bounded height on a variety of dimension ≤ 1 is at most K(n)·X^(1/(n+1)).
- `w439130.w538275.w527032` — **iterated_ackermann_composite_w527032**: The 22nd iterate of the map b ↦ Ack(4b+21, b+5); the rapidly growing function for which the counting bound is established.

## Lemma ladder

- `w966573.w685450` — `binary_values_identification`: each public name (BinaryPolynomial, evaluation, integerEvaluation, NotOntoNat, PairingUnique, NoIntPairing) is definitionally equal to its internal twin. _(Anchor bridge (rfl).)_
- `w966573.w118672` — `integer_statement_decomposition`: IntegerStatement = (w237231 ∧ w374878 ∧ w508086). _(Unfolding bridge (rfl).)_
- `w439130.v648205.w626428.v511422` — `wronskian_subgrowth_bound_proved`: w141201 (J), via `main_theorem_w063968` applied to auxiliary data `ackermann_shifted_multivariable_height_bound` (w585511). _(Establishes hypothesis J of the master lemma.)_
- `w439130.v648205.w626428.w305037` — `counting_bound_via_iterated_growth`: w227225 (K), via `main_theorem_m43596` applied to `target_satisfies_w798334` (w439130.w538275.w305037). _(Establishes hypothesis K of the master lemma.)_
- `w439130.v648205.w626428.w067306` — `bivariate_rational_polynomial_no_bijection_conjunction`: J → K → (w374878 ∧ w678157 ∧ w237231 ∧ w508086). _(Master lemma producing all three target properties plus an unused fourth component.)_
- `w439130.v648205.w626428.w138156` — `bivariate_poly_range_not_naturals`: w374878 (NotOntoNat) = first projection of (w067306 v511422 w305037). _(Extracts NotOntoNat.)_
- `w439130.v648205.w626428.w154633` — `mv_poly_pairing_uniqueness_w154633`: w237231 (PairingUnique) = third projection. _(Extracts PairingUnique.)_
- `w439130.v648205.w626428.w399849` — `no_bijection_to_rationals`: w508086 (NoIntPairing) = fourth projection. _(Extracts NoIntPairing.)_
- `w966573.w765667` — `integer_statement_proved`: IntegerStatement := ⟨w154633, w138156, w399849⟩. _(Top-level theorem of this spine (integer half).)_

## Proof outline

## Integer half of `FueterPolyaConjecture.Statement`

The public goal splits into `IntegerStatement` and `RationalCase`. The supplied spine proves only `IntegerStatement`, through the depth-0 theorem `integer_statement_proved` (w966573.w765667).

1. **Unfolding the public names.** `binary_values_identification` (w966573.w685450) records (by `rfl`) that every public definition equals its internal twin. Hence `integer_statement_decomposition` (w966573.w118672) shows by `rfl` that `IntegerStatement` is literally `w237231 ∧ w374878 ∧ w508086`.

2. **Hypothesis J (Wronskian subgrowth bound).** `wronskian_subgrowth_bound` (w141201) states: for all g₁,g₂ ∈ bivariate_rational_polynomial and ε>0 there exist nonzero H and C with |Wronskian-like determinant| ≤ C·height^ε·|g₁g₂|. It is established by `wronskian_subgrowth_bound_proved` (v511422), whose body is `main_theorem_w063968 _ _ ackermann_shifted_multivariable_height_bound`. The theorem `main_theorem_w063968` (w063968) proves the namespace proposition `auxiliary_height_bound_multivariable_prop` (w969234) from auxiliary arithmetic-geometry inputs — the `construction_parameters` structure (w016332), an opaque prop w102697, and the Ackermann-shifted height bound (w585511) — using a height-decomposition argument: it builds H = g₁·g₂·Jac·E from a resultant factorization, bounds logarithmic heights, and converts a log-bound into the rpow bound C·height^ε.

3. **Hypothesis K (zero-set cardinality bound).** `zero_set_cardinality_bound_w227225` (w227225) states: for nonzero H and ε>0 there is C such that integer points of height ≤ Y on H=0 not lying on a polynomial-parametrized curve number ≤ C·Y^ε. It is established by `counting_bound_via_iterated_growth` (w305037), whose body is `main_theorem_m43596 _ target_satisfies_w798334`. The theorem `main_theorem_m43596` (w455070) derives the proposition `counting_bound_implies_zero_set_cardinality_prop` (w357914) from the counting bound `counting_bound_statement_w798334` (w798334: points of bounded height on dimension-≤1 varieties number ≤ K(n)·X^(1/(n+1))), instantiated at the iterated Ackermann composite `iterated_ackermann_composite_w527032` (the 22nd iterate of b ↦ Ack(4b+21, b+5)), with monotonicity Y^(1/(n+1)) ≤ Y^ε.

4. **Master lemma.** `bivariate_rational_polynomial_no_bijection_conjunction` (w067306) takes (J : w141201) (K : w227225) and returns `w374878 ∧ w678157 ∧ w237231 ∧ w508086` — Wronskian subgrowth, zero-set cardinality bound, range not naturals, and no bijection to rationals. Applied to v511422 and w305037 it yields all three target properties plus the unused fourth component `bounded_below_implies_density_bound_w678157` (w678157), which connects boundedness below to `value_set_density_bound` (w856689).

5. **Projection and assembly.** `bivariate_poly_range_not_naturals` (w138156), `mv_poly_pairing_uniqueness_w154633` (w154633), and `no_bijection_to_rationals` (w399849) project the conjunction to w374878 (NotOntoNat), w237231 (PairingUnique), and w508086 (NoIntPairing) respectively. `integer_statement_proved : IntegerStatement` is `⟨w154633, w138156, w399849⟩`, matching the order in the definition of `IntegerStatement`.

The `RationalCase` half (`NoRatPairing`, `RatInjective (24+2*termsConst)`, built from the large kappa-family constants) is not addressed anywhere in the supplied spine; a separate proof file would be needed for the full `Statement`.

**Confidence:** high

## Remaining gaps

- The body of the master lemma `bivariate_rational_polynomial_no_bijection_conjunction` (w067306, delegating to w652370.w067306, whose full name is ambiguous among three candidates) was not supplied; its statement is sufficient for the top-level structure but the actual derivation of NotOntoNat/PairingUnique/NoIntPairing from J and K is not visible.
- The exact forms of the opaque props w102697 and w353116 (inside `construction_parameters`) are not given, so the precise hypothesis shapes consumed by `main_theorem_w063968` are inferred from proof bodies rather than read off.
- The glossary describes `no_bijection_to_rationals` (w399849) as non-bijection onto the range of ℤ→ℚ while `no_bivariate_polynomial_bijects_to_rationals` (w508086) says non-bijection onto ℚ; the identification of w399849 as the fourth projection of w067306 (and hence of w508086) is asserted by the outline but the exact statement match is open.
- The `RationalCase` half of the public `Statement` (NoRatPairing and RatInjective at 24+2*termsConst) has no proof in the supplied material.