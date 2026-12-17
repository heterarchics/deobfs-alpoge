import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators

namespace ball_containment_grade_bounds

variable {σ : Type}

theorem poly_degree_monotone_algebraic_independence_bounding (hL : polynomial_l1_norm_height) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem coeff_bound_variable_coefficient_bound_shift (hL : polynomial_l1_norm_height) (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem coeff_bound_mul_coefficient_bound_shift (hL : polynomial_l1_norm_height) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P)
    (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem pow_ball_containment_algebraic_dependence (hL : polynomial_l1_norm_height) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (k : ℕ) :
    bounded_height_number_field_conditions (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, house_pow_le_pow_house, -⟩ := hL σ σ g 0 P 0
  exact house_pow_le_pow_house hP k

theorem gheight_finset_prod {τ : Type} (hL : polynomial_l1_norm_height) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, bounded_height_number_field_conditions 1 (F i)) : bounded_height_number_field_conditions n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, homogeneous_submodule_as_span, -⟩ := hL σ τ 1 1 0 0
  have h := (homogeneous_submodule_as_span t F hF).2
  rw [mul_one] at h
  exact poly_degree_monotone_algebraic_independence_bounding hL ht h

theorem g_prime_lower_bound {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end ball_containment_grade_bounds

open ball_containment_grade_bounds in
theorem parameter_valuation_bound_witt_vector_valuation_filtration_3_2 : ball_containment_grade_bounds := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : bounded_height_number_field_conditions (s + r) (∏ l, coeff_in_W_of_sum_mem (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    gheight_finset_prod hL Finset.univ _ (by simp) fun l _ => coeff_bound_variable_coefficient_bound_shift hL _
  have hd : bounded_height_number_field_conditions (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, pair_generator (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    gheight_finset_prod hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [pair_generator, le_refl, ↓reduceIte]
      exact coeff_bound_variable_coefficient_bound_shift hL _
  unfold product_power_expression
  exact poly_degree_monotone_algebraic_independence_bounding hL (g_prime_lower_bound (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (coeff_bound_mul_coefficient_bound_shift hL (pow_ball_containment_algebraic_dependence hL hc D) (pow_ball_containment_algebraic_dependence hL hd _))

end bounded_height_framework_2.witt_vector_valuation_filtration
