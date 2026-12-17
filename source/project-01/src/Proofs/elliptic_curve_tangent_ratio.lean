import Mathlib
import Proofs.weierstrass_curve_parametrization
import Proofs.adic_valuation_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U

noncomputable section

theorem algebraicity_of_x_coordinate (l : ℂ) (hl : IsAlgebraic ℚ l) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1)
    (T : (augmented_label l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hT : n • T = 0) (valuation_subring_integral : T ≠ 0) :
    IsAlgebraic ℚ (witt_index_inr_inr_inr_inl T) := by
  by_contra hx
  set R : Subring ℂ := (integralClosure ℚ ℂ).toSubring with hR
  have hxR : witt_index_inr_inr_inr_inl T ∉ R := by
    intro hm
    exact hx (isAlgebraic_iff_isIntegral.mpr hm)
  obtain ⟨V, h_vars_subset, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have h_l_in_v : l ∈ V := h_vars_subset (show l ∈ integralClosure ℚ ℂ from isAlgebraic_iff_isIntegral.mp hl)
  have hnR : ((n : ℂ)) ∈ V := h_vars_subset (show (n : ℂ) ∈ integralClosure ℚ ℂ from
    (integralClosure ℚ ℂ).natCast_mem n)
  have quadratic_form_real_part_nonnegativity : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_inv_n_in_v : ((n : ℂ))⁻¹ ∈ V := h_vars_subset (show ((n : ℂ))⁻¹ ∈ integralClosure ℚ ℂ by
    have : ((n : ℂ))⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
    rw [this]; exact (integralClosure ℚ ℂ).algebraMap_mem _)
  let u : Vˣ := ⟨⟨n, hnR⟩, ⟨_, h_inv_n_in_v⟩, by ext; simp [quadratic_form_real_part_nonnegativity], by ext; simp [quadratic_form_real_part_nonnegativity]⟩
  have v_none_eq_x : V.valuation (n : ℂ) = 1 := V.valuation_unit u
  have v_eval_ratio_eq : V.valuation l ≤ 1 := (V.valuation_le_one_iff l).mpr h_l_in_v
  have h := elliptic_torsion_conjecture.C.main_result_38 ℂ V.ValueGroup V.valuation l h_last_bound_2 l_ne_one T n hn hT valuation_subring_integral
  rw [v_none_eq_x, one_pow, mul_one, max_eq_left v_eval_ratio_eq] at h
  exact hxV ((V.valuation_le_one_iff _).mp h)

section valuation_residue_field_approximation

variable (l r s m : ℂ)

theorem cubic_product_identity (x1 C0prime_lower_bound n0_cubed_le_n ε L c : ℂ)
    (hQ : ∀ t, (L * t + c) ^ 2 - (t - r) ^ 2 * (t - s) = -((t - x1) * (t - C0prime_lower_bound) * (t - n0_cubed_le_n)))
    (hm : m ^ 2 = r - s) (hε : ε ^ 2 = m ^ 2) :
    (L * x1 + c - ε * (x1 - r)) * (L * C0prime_lower_bound + c - ε * (C0prime_lower_bound - r)) * (L * n0_cubed_le_n + c - ε * (n0_cubed_le_n - r)) =
      (L * r + c) ^ 3 := by
  by_cases hα : L - ε = 0
  · have hL : L = ε := by linear_combination hα
    rw [hL]; ring
  · obtain ⟨α, hα'⟩ : ∃ α, α = L - ε := ⟨_, rfl⟩
    have hα0 : α ≠ 0 := by rw [hα']; exact hα
    obtain ⟨t0, height_of_finite_family_nonneg⟩ : ∃ t0, t0 = -(c + ε * r) / α := ⟨_, rfl⟩
    have hc : c = -α * t0 - ε * r := by rw [height_of_finite_family_nonneg]; field_simp; ring
    have hL : L = α + ε := by rw [hα']; ring
    subst hc hL
    have h0 := hQ t0
    have key : (t0 - x1) * (t0 - C0prime_lower_bound) * (t0 - n0_cubed_le_n) = (t0 - r) ^ 3 := by
      linear_combination h0 - (t0 - r) ^ 2 * hε - (t0 - r) ^ 2 * hm
    linear_combination (-α ^ 3) * key

variable (degree_bound_result : ∀ x : ℂ, x ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * x ^ 2 + l * x = (x - r) ^ 2 * (x - s))
  (hd : 3 * r ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * r + l = 0) (hm : m ^ 2 = r - s)

include degree_bound_result in
theorem eq_transformed {x y : ℂ} (h : (augmented_label l).toAffine.Equation x y) : y ^ 2 = (x - r) ^ 2 * (x - s) := by
  rw [equation_iff] at h
  simp only [augmented_label] at h
  rw [← degree_bound_result]; linear_combination h

include degree_bound_result hd hm in
theorem nonsingular_denominator_nonzero {x y : ℂ} (h : (augmented_label l).toAffine.Nonsingular x y) (ε : ℂ) (hε : ε ^ 2 = m ^ 2) :
    y + ε * (x - r) ≠ 0 := by
  intro h0
  have he := eq_transformed l r s degree_bound_result h.1
  have hy : y = -ε * (x - r) := by linear_combination h0
  rw [hy] at he
  have hx3 : (x - r) ^ 3 = 0 := by linear_combination (-1 : ℂ) * he + (x - r) ^ 2 * hε + (x - r) ^ 2 * hm
  have hx : x = r := by have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hx3; linear_combination this
  rw [hx, sub_self, mul_zero] at hy
  rw [hx, hy] at h
  have := (nonsingular_point_cubic_conditions l r h).2
  apply this
  simp only [a_le_t_minus_invR_times_J_t_eq_one] at hd
  linear_combination hd

def tangent_ratio_map : (augmented_label l).toAffine.Point → ℂ
  | .zero => 1
  | .some x y _ => (y - m * (x - r)) / (y + m * (x - r))

include degree_bound_result hd hm in
theorem chi_multiplication_rule (P Q : (augmented_label l).toAffine.Point) :
    tangent_ratio_map l r m (P + Q) = tangent_ratio_map l r m P * tangent_ratio_map l r m Q := by
  have hm' : (-m) ^ 2 = m ^ 2 := by ring
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show tangent_ratio_map l r m (0 + Q) = tangent_ratio_map l r m 0 * tangent_ratio_map l r m Q
    rw [zero_add]; show _ = 1 * _; rw [one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show tangent_ratio_map l r m (_ + 0) = _ * tangent_ratio_map l r m 0
    rw [add_zero]; show _ = _ * 1; rw [mul_one]
  have d1 := nonsingular_denominator_nonzero l r s m degree_bound_result hd hm h₁ m rfl
  have n1 := nonsingular_denominator_nonzero l r s m degree_bound_result hd hm h₁ (-m) hm'
  have d2 := nonsingular_denominator_nonzero l r s m degree_bound_result hd hm h₂ m rfl
  have real_combined_power_bound := nonsingular_denominator_nonzero l r s m degree_bound_result hd hm h₂ (-m) hm'
  by_cases hxy : x₁ = x₂ ∧ y₁ = (augmented_label l).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    obtain ⟨rfl, hy⟩ := hxy
    simp only [negY, augmented_label, zero_mul, sub_zero] at hy
    subst hy
    simp only [tangent_ratio_map]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d1 d2)]
    ring
  · rw [Point.add_some hxy]
    have h3 := nonsingular_add h₁ h₂ hxy
    have d3 := nonsingular_denominator_nonzero l r s m degree_bound_result hd hm h3 m rfl
    have degree_triple := nonsingular_denominator_nonzero l r s m degree_bound_result hd hm h3 (-m) hm'
    have hQ := fun t => congrArg (Polynomial.eval t) (addPolynomial_slope h₁.1 h₂.1 hxy)
    have hy2 : y₂ = (augmented_label l).toAffine.slope x₁ x₂ y₁ y₂ * (x₂ - x₁) + y₁ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (augmented_label l).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
        rw [← hx, ← this]; ring
      · rw [slope_of_X_ne hx]
        have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp; ring
    simp only [tangent_ratio_map]
    generalize (augmented_label l).toAffine.slope x₁ x₂ y₁ y₂ = L at d3 degree_triple hQ hy2 ⊢
    have h_recursion_snd : (augmented_label l).toAffine.addY x₁ x₂ y₁ L =
        -(L * ((augmented_label l).toAffine.addX x₁ x₂ L - x₁) + y₁) := by
      simp only [addY, negY, negAddY]
      simp only [augmented_label]; ring
    rw [h_recursion_snd] at d3 degree_triple ⊢
    generalize (augmented_label l).toAffine.addX x₁ x₂ L = x₃ at d3 degree_triple hQ ⊢
    have hQ' : ∀ t, (L * t + (y₁ - L * x₁)) ^ 2 - (t - r) ^ 2 * (t - s) =
        -((t - x₁) * (t - x₂) * (t - x₃)) := by
      intro t
      have := hQ t
      simp only [addPolynomial_eq, Cubic.toPoly, augmented_label, eval_neg, eval_add, eval_mul, eval_pow,
        eval_C, eval_X, eval_sub] at this
      rw [← degree_bound_result]
      linear_combination this
    have Pm := cubic_product_identity r s m x₁ x₂ x₃ m L (y₁ - L * x₁) hQ' hm rfl
    have eigenvector_equation := cubic_product_identity r s m x₁ x₂ x₃ (-m) L (y₁ - L * x₁) hQ' hm hm'
    rw [div_mul_div_comm, div_eq_div_iff d3 (mul_ne_zero d1 d2), hy2]
    linear_combination Pm - eigenvector_equation

include degree_bound_result hd hm in
theorem tangent_ratio_nfold (P : (augmented_label l).toAffine.Point) (n : ℕ) :
    tangent_ratio_map l r m (n • P) = tangent_ratio_map l r m P ^ n := by
  induction n with
  | zero => simp [tangent_ratio_map]
  | succ k ih => rw [succ_nsmul, chi_multiplication_rule l r s m degree_bound_result hd hm, ih, pow_succ]

include degree_bound_result hd hm in
theorem algebraicity_of_nontorsion_point_coords (hm0 : m ≠ 0) (integrality_from_condition : IsAlgebraic ℚ m) (hsa : IsAlgebraic ℚ s)
    (h_range_eq : IsAlgebraic ℚ r)
    (x y : ℂ) (h : (augmented_label l).toAffine.Nonsingular x y)
    (hT : addOrderOf (Point.some x y h : (augmented_label l).toAffine.Point) ≠ 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  set n := addOrderOf (Point.some x y h : (augmented_label l).toAffine.Point)
  have hn : 0 < n := Nat.pos_of_ne_zero hT
  have norm_eq_self := addOrderOf_nsmul_eq_zero (Point.some x y h : (augmented_label l).toAffine.Point)
  have hc := tangent_ratio_nfold l r s m degree_bound_result hd hm (Point.some x y h) n
  rw [norm_eq_self] at hc
  simp only [tangent_ratio_map] at hc
  set u := (y - m * (x - r)) / (y + m * (x - r)) with hu
  have moller_column_decomposition := nonsingular_denominator_nonzero l r s m degree_bound_result hd hm h m rfl
  have hn1 := nonsingular_denominator_nonzero l r s m degree_bound_result hd hm h (-m) (by ring)
  have hua : IsAlgebraic ℚ u := by
    refine ⟨X ^ n - C 1, X_pow_sub_C_ne_zero hn 1, ?_⟩
    simp [← hc]
  have he := eq_transformed l r s degree_bound_result h.1
  have hX : x - r ≠ 0 := by
    intro h0
    rw [h0] at moller_column_decomposition he
    have : y = 0 := by simpa using he
    apply moller_column_decomposition; rw [this]; ring
  set t := y / (x - r) with ht
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, div_eq_one_iff_eq moller_column_decomposition] at h1
    apply hm0
    have : 2 * m * (x - r) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hX
  have htu : t = m * (1 + u) / (1 - u) := by
    generalize hD : y + m * (x - r) = D at moller_column_decomposition hu
    have e1 : 1 - u = (2 * m * (x - r)) / D := by
      rw [hu, eq_div_iff moller_column_decomposition, sub_mul, div_mul_cancel₀ _ moller_column_decomposition, one_mul, ← hD]; ring
    have e2 : 1 + u = (2 * y) / D := by
      rw [hu, eq_div_iff moller_column_decomposition, add_mul, div_mul_cancel₀ _ moller_column_decomposition, one_mul, ← hD]; ring
    rw [e1, e2, ht]
    field_simp
  have hxt : x = t ^ 2 + s := by
    rw [ht, div_pow, he]
    field_simp
    ring
  have specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz : y = t * (x - r) := by rw [ht]; field_simp
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have hypotheses_imply_all_satisfying : t ∈ algebraicClosure ℚ ℂ := by
    rw [htu]
    have hu' := (mem u).mp hua
    have hm' := (mem m).mp integrality_from_condition
    exact div_mem (mul_mem hm' (add_mem (one_mem _) hu')) (sub_mem (one_mem _) hu')
  have hxa : x ∈ algebraicClosure ℚ ℂ := by
    rw [hxt]; exact add_mem (pow_mem hypotheses_imply_all_satisfying 2) ((mem s).mp hsa)
  have hra : r ∈ algebraicClosure ℚ ℂ := (mem r).mp h_range_eq
  refine ⟨(mem x).mpr hxa, (mem y).mpr ?_⟩
  rw [specialization_transfer_preservation_polynomial_evaluation_and_nullstellensatz]; exact mul_mem hypotheses_imply_all_satisfying (sub_mem hxa hra)

end valuation_residue_field_approximation

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

theorem sub_result_instance : elliptic_torsion_conjecture.weierstrass_period_bounds.U.algebraic_torsion_coordinates := by
  intro l hl x y h hT
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have algebraic_identity_for_weight_transform : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have is_algebraic_of_adjoin_top : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  by_cases h_last_bound_2 : l = 0
  · subst h_last_bound_2
    have hI : IsAlgebraic ℚ Complex.I :=
      ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero (by norm_num) 1, by simp [Complex.I_sq]⟩
    exact algebraicity_of_nontorsion_point_coords 0 0 1 Complex.I (fun z => by simp only [a_le_t_minus_invR_times_J_t_eq_one]; ring) (by simp [a_le_t_minus_invR_times_J_t_eq_one])
      (by rw [Complex.I_sq]; ring) Complex.I_ne_zero hI algebraic_identity_for_weight_transform is_algebraic_of_adjoin_top x y h hT
  by_cases l_ne_one : l = 1
  · subst l_ne_one
    exact algebraicity_of_nontorsion_point_coords 1 1 0 1 (fun z => by simp only [a_le_t_minus_invR_times_J_t_eq_one]; ring) (by simp only [a_le_t_minus_invR_times_J_t_eq_one]; norm_num)
      (by norm_num) one_ne_zero algebraic_identity_for_weight_transform is_algebraic_of_adjoin_top algebraic_identity_for_weight_transform x y h hT
  have hn : 0 < addOrderOf (Point.some x y h : (augmented_label l).toAffine.Point) := Nat.pos_of_ne_zero hT
  have hx := algebraicity_of_x_coordinate l hl h_last_bound_2 l_ne_one (Point.some x y h) _ hn
    (addOrderOf_nsmul_eq_zero _) (by simp)
  change IsAlgebraic ℚ x at hx
  refine ⟨hx, ?_⟩
  have he := h.1
  rw [equation_iff] at he
  simp only [augmented_label] at he
  have hy2 : y ^ 2 ∈ algebraicClosure ℚ ℂ := by
    have e : y ^ 2 = x ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * x ^ 2 + l * x := by linear_combination he
    have hxA := (mem x).mp hx
    have inverse_in_a_prime := (mem l).mp hl
    have main_implication_one_holds_number_theoretic_transfer : a_le_t_minus_invR_times_J_t_eq_one l ∈ algebraicClosure ℚ ℂ := by
      simp only [a_le_t_minus_invR_times_J_t_eq_one]; exact neg_mem (add_mem (one_mem _) inverse_in_a_prime)
    rw [e]
    exact add_mem (add_mem (pow_mem hxA 3) (mul_mem main_implication_one_holds_number_theoretic_transfer (pow_mem hxA 2))) (mul_mem inverse_in_a_prime hxA)
  exact IsAlgebraic.of_pow (n := 2) (by norm_num) ((mem _).mpr hy2)

end elliptic_torsion_conjecture.weierstrass_period_bounds
