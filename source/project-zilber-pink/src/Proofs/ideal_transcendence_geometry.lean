import Mathlib
import Proofs.normalized_log_height
import Proofs.j_invariant_hecke_relation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures

noncomputable section

def ideal_transcendence_degree {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ :=
  (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q)).toNat

def bounded_coordinate_growth {n : ℕ} (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, abc_analytic_foundation.j_invariant_of_algebraic_tau c ∧ ∀ x ∈ Y, x i = c) ∨
      ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, abc_analytic_foundation.j_related_by_hecke N (x a) (x i)

def codimension_irreducible_component_dimension_3 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | bounded_coordinate_growth (abc_analytic_foundation.complex_affine_variety q) r} : ℕ) : ℤ) - (ideal_transcendence_degree q : ℤ)

def upper_half_part (z : ℂ) : ℂ := if h : 0 < z.im then abc_analytic_foundation.j_invariant_abc_analytic_foundation ⟨z, h⟩ else 0

def componentwise_lift {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => upper_half_part (z i)

def variety_of_polynomial_system {n : ℕ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ F ∈ quadratic_form_bound_span, MvPolynomial.eval y F = 0}

def morse_condition {n : ℕ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (main_structure_valuation_subgroup_factorization : Finset (Fin n))
    (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin n → ℂ) : Prop :=
  componentwise_lift z ∈ variety_of_polynomial_system quadratic_form_bound_span ∧ ∀ i : Fin n,
    |(z i).re| ≤ 1 / 2 ∧ 1 ≤ ‖z i‖ ∧ 0 < (z i).im ∧ 0 < (g i).det ∧
      ((g i 0 0 : ℝ) : ℂ) * z (a i) + ((g i 0 1 : ℝ) : ℂ) =
        z i * (((g i 1 0 : ℝ) : ℂ) * z (a i) + ((g i 1 1 : ℝ) : ℂ)) ∧
      (i ∈ main_structure_valuation_subgroup_factorization → a i = i ∧ g i 1 0 ≠ 0)

def is_good_embedding_p_adic_galois_framework {n : ℕ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (main_structure_valuation_subgroup_factorization : Finset (Fin n))
    (p : Fin n → ℂ) : Prop :=
  ∃ (g : ℂ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ → Fin n → ℂ),
    (∀ (i : Fin n) (r s : Fin 2), AnalyticOnNhd ℂ (fun w => g w i r s) (Metric.ball 0 2)) ∧
    (∀ i : Fin n, AnalyticOnNhd ℂ (fun w => z w i) (Metric.ball 0 2)) ∧
    z 0 = p ∧ (∃ w ∈ Metric.ball (0 : ℂ) 2, z w ≠ z 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 2, componentwise_lift (z w) ∈ variety_of_polynomial_system quadratic_form_bound_span ∧ ∀ i : Fin n,
      0 < (z w i).im ∧ (g w i).det ≠ 0 ∧
        g w i 0 0 * z w (a i) + g w i 0 1 = z w i * (g w i 1 0 * z w (a i) + g w i 1 1) ∧
        (i ∈ main_structure_valuation_subgroup_factorization → g w i 1 0 ≠ 0)) ∧
    ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 2, MvPolynomial.eval ![g w i r s, g w i' r' s'] H = 0

def main_counting_conjecture : Prop :=
  ∀ (n : ℕ) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (main_structure_valuation_subgroup_factorization : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ main_structure_valuation_subgroup_factorization → i ∈ main_structure_valuation_subgroup_factorization) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ)),
      (∀ z ∈ pure_shimura_bounds_composite_structure, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ morse_condition quadratic_form_bound_span a main_structure_valuation_subgroup_factorization g z) →
      c * T ^ ε < (pure_shimura_bounds_composite_structure.card : ℝ) → ∃ p ∈ pure_shimura_bounds_composite_structure, is_good_embedding_p_adic_galois_framework quadratic_form_bound_span a main_structure_valuation_subgroup_factorization p

def s_cofinal_finite_cover : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ codimension_irreducible_component_dimension_3 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → codimension_irreducible_component_dimension_3 q < e →
            ∃ q' ∈ Qs, q' ≤ q

def minimal_prime_finite : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
        ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
          codimension_irreducible_component_dimension_3 q < codimension_irreducible_component_dimension_3 q'}.Finite

def prime_ideal_covering_property : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ codimension_irreducible_component_dimension_3 q ≤ 0) ∧
          ∀ x ∈ abc_analytic_foundation.complex_affine_variety p, (∀ i : Fin n, abc_analytic_foundation.j_invariant_of_algebraic_tau (x i)) → ∃ q ∈ Qs, x ∈ abc_analytic_foundation.complex_affine_variety q

def rank_in_subset (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def append_five {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

def derivation_algebraic_independence_bound : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      (Fintype.card ι : ℕ∞) + 1 ≤ rank_in_subset C (Set.range t) + rank_in_subset C (Set.range (append_five Q R)) ∨
        ∃ i k : ι, i ≠ k ∧ rank_in_subset C {t i, t k} ≤ 1 ∧ rank_in_subset C {append_five Q R i, append_five Q R k} ≤ 1

end

end ideal_geometry_conjectures
