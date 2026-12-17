import Mathlib
import Proofs.normalized_log_height_2
import Proofs.j_invariant_hecke_relation
import Proofs.ideal_transcendence_geometry

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace weierstrass_height_lattice

open NumberField MvPolynomial

noncomputable section

def implicit_derivative_ratio_weierstrass_height_lattice {K σ : Type} [Field K] (F : MvPolynomial (Option σ) ℤ) (x y : Option σ → K) (i : Option σ) : K :=
  y i * aeval x (pderiv i F) / (y none * aeval x (pderiv none F))

def auxiliary_derivative_bound_property : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (l : k), l ≠ 0 → l ≠ 1 →
    ∀ (σ : Type) [Fintype σ] (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    ∃ (G : MvPolynomial σ ℤ) (A : ℝ) (B : ℕ), G ≠ 0 ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] (x y : Option σ → K),
        (∀ i, y i ^ 2 = x i * (x i - 1) * (x i - algebraMap k K l)) → aeval x F = 0 →
        y none * aeval x (pderiv none F) ≠ 0 → aeval (fun s => x (some s)) G ≠ 0 → ∀ i,
          elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (implicit_derivative_ratio_weierstrass_height_lattice F x y i) ≤ ε * ∑ j, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (x j) +
            A * (elliptic_torsion_conjecture.normalized_log_discriminant_elliptic_torsion_conjecture K + (Module.finrank ℚ K : ℝ) ^ B)

structure period_pair_data where
  l : ℂ
  L : PeriodPair
  alg : IsAlgebraic ℚ l
  nonvanishing_of_condition : l ≠ 0
  nat_cast_ne_zero_char_zero : l ≠ 1
  g2 : L.g₂ = 4 / 3 * (l ^ 2 - l + 1)
  eta2_over_eta3_cubed : L.g₃ = 4 / 27 * ((l + 1) * (l - 2) * (2 * l - 1))

variable (E : period_pair_data)

def shifted_weierstrass_p_weierstrass_height_lattice (z : ℂ) : ℂ := E.L.weierstrassP z + (1 + E.l) / 3

def half_derivative_weierstrass_p (z : ℂ) : ℂ := E.L.derivWeierstrassP z / 2

def primrec_list_int_get {n : ℕ} (z : Fin n → ℂ) : Fin (n + n) → ℂ := Fin.append (fun i => shifted_weierstrass_p_weierstrass_height_lattice E (z i)) fun i => half_derivative_weierstrass_p E (z i)

def lattice_membership_condition {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) (α : Fin n → ℂ) : Prop :=
  (∀ i, ∀ w ∈ E.L.lattice, α i * w ∈ E.L.lattice) ∧
    ∀ z : Fin n → ℂ, (∀ i, z i ∉ E.L.lattice) → primrec_list_int_get E z ∈ Y → ∑ i, α i * z i ∈ E.L.lattice

def span_dimension {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {α : Fin n → ℂ | lattice_membership_condition E Y α})

def Sub (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, X (Fin.natAdd n i) ^ 2 -
    X (Fin.castAdd n i) * (X (Fin.castAdd n i) - 1) * (X (Fin.castAdd n i) - C E.l) ∈ q

def codimension_irreducible_component_dimension_3 (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : ℤ :=
  (n : ℤ) - (span_dimension E (abc_analytic_foundation.complex_affine_variety q) : ℤ) - (ideal_geometry_conjectures.ideal_transcendence_degree q : ℤ)

def s_cofinal_finite_cover : Prop :=
  auxiliary_derivative_bound_property → ∀ (E : period_pair_data) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (n + n)) ℂ)),
      (∀ q ∈ Qs, Sub E n q ∧ p ≤ q ∧ codimension_irreducible_component_dimension_3 E n q < e) ∧
        ∀ q, Sub E n q → p ≤ q → codimension_irreducible_component_dimension_3 E n q < e → ∃ q' ∈ Qs, q' ≤ q

def minimal_prime_finite : Prop :=
  auxiliary_derivative_bound_property → ∀ (E : period_pair_data) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    {q | Sub E n q ∧ p ≤ q ∧ ∀ q', Sub E n q' → p ≤ q' → q' < q → codimension_irreducible_component_dimension_3 E n q < codimension_irreducible_component_dimension_3 E n q'}.Finite

def algebraic_number_realization : Prop := ∀ l : ℂ, IsAlgebraic ℚ l → l ≠ 0 → l ≠ 1 → ∃ E : period_pair_data, E.l = l

end

end weierstrass_height_lattice
