import Mathlib
import Proofs.j_invariant_hecke_relation
import Proofs.analytic_foundation_beta
import Proofs.hecke_zero_set_factorization

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness

open UpperHalfPlane abc_analytic_foundation

noncomputable section

def iterated_power_tower_bounded_height_finiteness : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iterated_power_tower_bounded_height_finiteness k x

def sum_lo_sq_times (B : ℕ) : ℕ := 10 ^ 58 * (B + 4)

def bounded_by_m (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ :=
  (iterated_power_tower_bounded_height_finiteness 40 (n + δ + B + e + 2 ^ 16) : ℝ) * (2 * A * D) ^ ((1 : ℝ) / e)

def low_rank_decomposition_circuit_complexity_encoding_3 (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ := (2 * A * D * bounded_by_m n δ B e A D) ^ sum_lo_sq_times B

def bounded_degree_ultraproduct_valuation_measure {n : ℕ} (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ i k : Fin n, i ≠ k → ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ δ ∧
    MvPolynomial.rename ![i, k] G ∈ p

def homogeneous_span_condition {n : ℕ} (K : Set ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = Ideal.span {F | F ∈ p ∧ ∀ m, F.coeff m ∈ K}

def bounded_quadratic_algebraic_number (X : ℝ) (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
    x = j_invariant_abc_analytic_foundation τ ∧ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ X

def choice_admissibility {n r : ℕ} {t : Fin r → ℂ} (K₀ : IntermediateField (abc_analytic_foundation.C.nonzero_divisor_bounded_evaluation t) ℂ) (Y X : ℝ)
    (x : Fin n → ℂ) : Prop :=
  FiniteDimensional K₀ (IntermediateField.adjoin K₀ (Set.range x)) ∧
    (Module.finrank K₀ (IntermediateField.adjoin K₀ (Set.range x)) : ℝ) ≤ Y ∧
      (∀ i, is_algebraic_conjugate (x i) → bounded_quadratic_algebraic_number X (x i)) ∧
        ∀ (i k : Fin n) (N : ℕ), ¬ is_algebraic_conjugate (x i) → j_related_by_hecke N (x i) (x k) → (N : ℝ) ≤ X

def counting_bound_for_prime_ideal : Prop :=
  ∀ (n δ h : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ h → p.IsPrime →
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) ≤ 1 → bounded_degree_ultraproduct_valuation_measure δ p →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → generic_coordinates {i, k, i', k'} p →
        ∀ X : ℝ, 1 ≤ X → (bounded_separated_set p i k i' k' X).Finite ∧
          ((bounded_separated_set p i k i' k' X).ncard : ℝ) ≤
            (iterated_power_tower_bounded_height_finiteness 36 (n + δ + h + 2 ^ 16) : ℝ) * X ^ ((1 : ℝ) / h)

def special_points_set {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ complex_affine_variety p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ weight_partition x i k ∧ weight_partition x i' k'}

def instantiated_finiteness_property : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (abc_analytic_foundation.C.nonzero_divisor_bounded_evaluation t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (abc_analytic_foundation.C.nonzero_divisor_bounded_evaluation t) K₀ → Module.finrank (abc_analytic_foundation.C.nonzero_divisor_bounded_evaluation t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → bounded_degree_ultraproduct_valuation_measure δ p →
      homogeneous_span_condition (K₀ : Set ℂ) p → generic_j_and_hecke_condition p →
        (special_points_set p).Finite ∧ ((special_points_set p).ncard : ℝ) ≤ bounded_by_m n δ B e A D ∧
          ∀ x ∈ special_points_set p, choice_admissibility K₀ (bounded_by_m n δ B e A D) (low_rank_decomposition_circuit_complexity_encoding_3 n δ B e A D) x

def coordinate_pair_finiteness_statement : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (abc_analytic_foundation.C.nonzero_divisor_bounded_evaluation t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (abc_analytic_foundation.C.nonzero_divisor_bounded_evaluation t) K₀ → Module.finrank (abc_analytic_foundation.C.nonzero_divisor_bounded_evaluation t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → bounded_degree_ultraproduct_valuation_measure δ p →
      homogeneous_span_condition (K₀ : Set ℂ) p → ∀ i k : Fin n, i ≠ k →
      (∃ x ∈ complex_affine_variety p, ∃ y ∈ complex_affine_variety p, x i ≠ y i) → (∃ x ∈ complex_affine_variety p, ∃ y ∈ complex_affine_variety p, x k ≠ y k) →
      (∀ N : ℕ, ∃ x ∈ complex_affine_variety p, ¬ j_related_by_hecke N (x i) (x k)) →
        {x | x ∈ complex_affine_variety p ∧ is_algebraic_conjugate (x i) ∧ is_algebraic_conjugate (x k)}.Finite ∧
          (({x | x ∈ complex_affine_variety p ∧ is_algebraic_conjugate (x i) ∧ is_algebraic_conjugate (x k)}.ncard : ℕ) : ℝ) ≤ bounded_by_m n δ B e A D ∧
            ∀ x ∈ complex_affine_variety p, is_algebraic_conjugate (x i) → is_algebraic_conjugate (x k) →
              choice_admissibility K₀ (bounded_by_m n δ B e A D) (low_rank_decomposition_circuit_complexity_encoding_3 n δ B e A D) x

theorem weight_zero_is_zero (x : ℕ) : iterated_power_tower_bounded_height_finiteness 0 x = x := rfl
theorem tower_succ_recurrence (k x : ℕ) : iterated_power_tower_bounded_height_finiteness (k + 1) x = 2 ^ iterated_power_tower_bounded_height_finiteness k x := rfl
theorem tower_two_three_eq_256 : iterated_power_tower_bounded_height_finiteness 2 3 = 256 := by decide
theorem bounded_quadratic_algebraic_number.bounded_quadratic_implies_algebraic {X : ℝ} {x : ℂ} (h : bounded_quadratic_algebraic_number X x) : is_algebraic_conjugate x := by
  obtain ⟨τ, a, b, c, h1, h2, h3, -⟩ := h
  exact ⟨τ, a, b, c, h1, h2, h3⟩
theorem coefficients_in_univ_trivial {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : homogeneous_span_condition Set.univ p := by
  unfold homogeneous_span_condition
  have : {F | F ∈ p ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} = (p : Set _) := by
    ext F; simp
  rw [this, Ideal.span_eq]

end

end bounded_height_finiteness
