module
public import Proofs.prime_height_bound_curve
import Proofs.valuation_log_index

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module valuation_height_bounds_4.valuation_log_index_height

section step_function_structure_matrix_step_filtration_foundations

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem j_invariant_minus_1728_formula_galois_torsion_height (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    j_invariant_variant W - 1728 = W.c₆ ^ 2 / W.Δ := by
  rw [j_invariant_variant, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
  linear_combination -W.c_relation

private theorem log_bounds_for_prime_ge_5 {p : ℕ} (h5 : 5 ≤ p) :
    log 6 ≤ 2 * log p ∧ log 1728 ≤ 5 * log p ∧ log 2 ≤ log p ∧ 0 ≤ log p := by
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨?_, ?_, ?_, Real.log_nonneg (by linarith)⟩
  · have h := Real.log_le_log (by norm_num) (show (6 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · have h_rank_bound : (5 : ℝ) ^ 5 ≤ (p : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hp 5
    have h := Real.log_le_log (by norm_num) (show (1728 : ℝ) ≤ (p : ℝ) ^ 5 by linarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · exact Real.log_le_log (by norm_num) (by linarith)

private theorem height_bound_case_k2_k3 (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (h_c_sq_bound : W.c₄ ≠ 0)
    (h_c6_eq : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p) :
    normalized_varying_places_height (j_invariant_variant W / 1728) ≤ 5 / 6 * ht (j_invariant_variant W) + j_point_height (j_invariant_variant W) + restricted_prime_sum_height W p 2 +
      restricted_prime_sum_height W p 3 + 20 * log p := by
  classical
  have hj : j_invariant_variant W ≠ 0 := div_ne_zero (pow_ne_zero 3 h_c_sq_bound) hΔ
  have hj1 : j_invariant_variant W - 1728 ≠ 0 := by
    rw [j_invariant_minus_1728_formula_galois_torsion_height W hΔ]; exact div_ne_zero (pow_ne_zero 2 h_c6_eq) hΔ
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_not_in_ideal_2 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : j_invariant_variant W / 1728 ≠ 0 := div_ne_zero hj h_1728_ne_zero
  have h_diff : j_invariant_variant W / 1728 - 1 = (j_invariant_variant W - 1728) / 1728 := by field_simp
  have hx1 : j_invariant_variant W / 1728 - 1 ≠ 0 := by rw [h_diff]; exact div_ne_zero hj1 h_1728_ne_zero
  set T := support_finset (j_invariant_variant W) ∪ support_finset (j_invariant_variant W - 1728) ∪ support_finset (6 * p : F) ∪
    support_finset W.Δ ∪ support_finset (1728 : F) with hT
  have all_transform_zero_implies_in_T : ∀ v, (local_deficiency v (j_invariant_variant W) ≠ 0 ∨ local_deficiency v (j_invariant_variant W - 1728) ≠ 0 ∨
      local_deficiency v (6 * p : F) ≠ 0 ∨ local_deficiency v W.Δ ≠ 0 ∨ local_deficiency v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, mem_support_iff_valuation_ne_one hj, mem_support_iff_valuation_ne_one hj1,
      mem_support_iff_valuation_ne_one h_not_in_ideal_2, mem_support_iff_valuation_ne_one hΔ, mem_support_iff_valuation_ne_one h_1728_ne_zero, ne_eq,
      valuation_one_iff_order_zero v hj, valuation_one_iff_order_zero v hj1, valuation_one_iff_order_zero v h_not_in_ideal_2,
      valuation_one_iff_order_zero v hΔ, valuation_one_iff_order_zero v h_1728_ne_zero]
    tauto
  have embed_index_succ : ∀ v, local_deficiency v (j_invariant_variant W) = 3 * local_deficiency v W.c₄ - local_deficiency v W.Δ := fun v => by
    rw [j_invariant_variant, quotient_subtraction v (pow_ne_zero 3 h_c_sq_bound) hΔ, order_pow_homogeneous_valuation_height_bounds_5 v h_c_sq_bound]; push_cast; ring
  have deficiency_j_inv : ∀ v, local_deficiency v (j_invariant_variant W - 1728) = 2 * local_deficiency v W.c₆ - local_deficiency v W.Δ := fun v => by
    rw [j_invariant_minus_1728_formula_galois_torsion_height W hΔ, quotient_subtraction v (pow_ne_zero 2 h_c6_eq) hΔ, order_pow_homogeneous_valuation_height_bounds_5 v h_c6_eq]; push_cast; ring
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have h_last_bound : ∀ v, 0 ≤ l v := fun v => (log_absnorm_pos v).le
  have key : ∀ v ∈ T,
      (if v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨ v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (j_invariant_variant W) then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ local_deficiency v (j_invariant_variant W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ local_deficiency v W.Δ
        then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ local_deficiency v (j_invariant_variant W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ local_deficiency v W.Δ
        then l v else 0) +
      (1 / 3 * (max 0 (local_deficiency v (j_invariant_variant W) : ℝ) * l v) +
        1 / 2 * (max 0 (local_deficiency v (j_invariant_variant W - 1728) : ℝ) * l v)) := by
    intro v _
    have hl := h_last_bound v
    have choice_n0_cubic_bound : 0 ≤ 1 / 3 * (max 0 (local_deficiency v (j_invariant_variant W) : ℝ) * l v) +
        1 / 2 * (max 0 (local_deficiency v (j_invariant_variant W - 1728) : ℝ) * l v) := by positivity
    have fin : v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨ v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (j_invariant_variant W) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ local_deficiency v (j_invariant_variant W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ local_deficiency v W.Δ) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ local_deficiency v (j_invariant_variant W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ local_deficiency v W.Δ) →
        l v ≤ 1 / 3 * (max 0 (local_deficiency v (j_invariant_variant W) : ℝ) * l v) +
          1 / 2 * (max 0 (local_deficiency v (j_invariant_variant W - 1728) : ℝ) * l v) := by
      intro hN hA hB implication_chain valuation_bound_4
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have h_deficiency_nonneg : 0 ≤ local_deficiency v (j_invariant_variant W) := by
        rw [← valuation_le_one_iff_val_nonneg v hj]; exact not_lt.mp hB
      have r_mul_height_bound : ((2 : ℕ) : ℤ) ∣ local_deficiency v W.Δ := by by_contra h; exact implication_chain ⟨hA', h_deficiency_nonneg, h⟩
      have h_torsion_bound_2 : ((3 : ℕ) : ℤ) ∣ local_deficiency v W.Δ := by by_contra h; exact valuation_bound_4 ⟨hA', h_deficiency_nonneg, h⟩
      have no_divides_two_pow := (valuation_one_iff_order_zero v h_not_in_ideal_2).mp hA'
      obtain ⟨h_j_invariant, -⟩ := valuation_vanishing_at_six_p_implies_j_and_p v hp.ne_zero no_divides_two_pow
      have hs := val_sub_ge_min_val v hj h_1728_ne_zero hj1
      rw [h_j_invariant] at hs
      have hN' : local_deficiency v (j_invariant_variant W) ≠ 0 ∨ local_deficiency v (j_invariant_variant W - 1728) ≠ 0 := by
        rw [ne_eq, valuation_one_iff_order_zero v hx, quotient_subtraction v hj h_1728_ne_zero, h_j_invariant, ne_eq,
          valuation_one_iff_order_zero v hx1, h_diff, quotient_subtraction v hj1 h_1728_ne_zero, h_j_invariant] at hN
        omega
      have reduction_coordinate_height_dichotomy : (6 : ℤ) ≤ 2 * local_deficiency v (j_invariant_variant W) + 3 * local_deficiency v (j_invariant_variant W - 1728) := by
        have := embed_index_succ v; have := deficiency_j_inv v
        push_cast at r_mul_height_bound h_torsion_bound_2
        omega
      have h_six_le_bound : (6 : ℝ) ≤ 2 * max 0 (local_deficiency v (j_invariant_variant W) : ℝ) +
          3 * max 0 (local_deficiency v (j_invariant_variant W - 1728) : ℝ) := by
        have m1 : (local_deficiency v (j_invariant_variant W) : ℝ) ≤ max 0 (local_deficiency v (j_invariant_variant W) : ℝ) := le_max_right _ _
        have double_poly_map : (local_deficiency v (j_invariant_variant W - 1728) : ℝ) ≤ max 0 (local_deficiency v (j_invariant_variant W - 1728) : ℝ) :=
          le_max_right _ _
        have : (6 : ℝ) ≤ 2 * (local_deficiency v (j_invariant_variant W) : ℝ) + 3 * (local_deficiency v (j_invariant_variant W - 1728) : ℝ) := by
          exact_mod_cast reduction_coordinate_height_dichotomy
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h_six_le_bound hl]
    split_ifs <;> first
      | linarith
      | linarith [fin (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption)]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have scaled_partial_sum_probabilistic_independence_bounds_2 : normalized_varying_places_height (j_invariant_variant W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨ v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [normalized_varying_places_height, div_mul_cancel₀ _ hd.ne']
    refine finsum_eq_finset_sum_of_predicate _ T fun v h => all_transform_zero_implies_in_T v ?_
    rw [ne_eq, valuation_one_iff_order_zero v hx, quotient_subtraction v hj h_1728_ne_zero, ne_eq,
      valuation_one_iff_order_zero v hx1, h_diff, quotient_subtraction v hj1 h_1728_ne_zero] at h
    omega
  have subtype_s_mem_T : j_point_height (j_invariant_variant W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (j_invariant_variant W) then l v else 0) := by
    rw [j_point_height, div_mul_cancel₀ _ hd.ne']
    refine finsum_eq_finset_sum_of_predicate _ T fun v h => all_transform_zero_implies_in_T v (Or.inl ?_)
    rw [valuation_gt_one_iff_val_neg v hj] at h; omega
  have weight_function_algebraic_independence_transformed_family : ∀ e : ℕ, 0 < e → restricted_prime_sum_height W p e * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ local_deficiency v (j_invariant_variant W) ∧ ¬ (e : ℤ) ∣ local_deficiency v W.Δ
        then l v else 0) := by
    intro e _
    rw [restricted_prime_sum_height, div_mul_cancel₀ _ hd.ne']
    refine finsum_eq_finset_sum_of_predicate _ T fun v h => all_transform_zero_implies_in_T v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
  have sc_from_ack_two : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := finite_place_sum_le_finrank_mul_height h_not_in_ideal_2 T fun v h => all_transform_zero_implies_in_T v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, valuation_one_iff_order_zero v h_not_in_ideal_2] at h))))
    have h_ht_six_p : ht (6 * p : F) = log (6 * p) := by
      have := height_nat_le_mul_log2 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [h_ht_six_p] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, valuation_one_iff_order_zero v h_not_in_ideal_2] at h
      have := order_nat_cast_nonneg v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (local_deficiency v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ local_deficiency v (6 * p : F)))
      have := h_last_bound v; nlinarith
    · have := h_last_bound v; positivity
  have h_sum_identity := finite_place_sum_le_finrank_mul_height hj T fun v h => all_transform_zero_implies_in_T v (Or.inl
    (by rwa [ne_eq, valuation_one_iff_order_zero v hj] at h))
  have h_place_sum_bound := finite_place_sum_le_finrank_mul_height hj1 T fun v h => all_transform_zero_implies_in_T v (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_one_iff_order_zero v hj1] at h)))
  have hsub := ht_sub_le (j_invariant_variant W) (1728 : F)
  have ht_1728_eq_log : ht (1728 : F) = log 1728 := by
    have := height_nat_le_mul_log2 (K := F) 1728 (by norm_num); push_cast at this; exact this
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← scaled_partial_sum_probabilistic_independence_bounds_2, ← subtype_s_mem_T, ← weight_function_algebraic_independence_transformed_family 2 (by norm_num), ← weight_function_algebraic_independence_transformed_family 3 (by norm_num)] at hsum
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := log_bounds_for_prime_ge_5 h5
  have h_log_mul : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := height_nonneg_height_reduction_main_theorem (j_invariant_variant W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, sc_from_ack_two, h_sum_identity, h_place_sum_bound, hsub, ht_1728_eq_log]


end step_function_structure_matrix_step_filtration_foundations

section Theta

variable {F : Type} [Field F] [NumberField F]

private theorem height_bound_case_k2_or_k10 (W : WeierstrassCurve F) (p k : ℕ) (hk : k = 2 ∨ k = 10)
    (hΔ : W.Δ ≠ 0) (h_c_sq_bound : W.c₄ ≠ 0) (h_c6_eq : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hθ : cyclotomic_height_condition W p k) :
    normalized_varying_places_height (j_invariant_variant W / 1728) ≤ 23 / 24 * ht (j_invariant_variant W) + j_point_height (j_invariant_variant W) +
      (if k = 10 then restricted_prime_sum_height W p 3 else 0) + 40 * log p := by
  classical
  obtain ⟨L, iL, h_lattice_inclusion, iA, y, hcyc, hy, hfin, gauss_theta_result⟩ := hθ
  have : Fact p.Prime := ⟨hp⟩
  have hj : j_invariant_variant W ≠ 0 := div_ne_zero (pow_ne_zero 3 h_c_sq_bound) hΔ
  have hj1 : j_invariant_variant W - 1728 ≠ 0 := by
    rw [j_invariant_minus_1728_formula_galois_torsion_height W hΔ]; exact div_ne_zero (pow_ne_zero 2 h_c6_eq) hΔ
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_not_in_ideal_2 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : j_invariant_variant W / 1728 ≠ 0 := div_ne_zero hj h_1728_ne_zero
  have h_diff : j_invariant_variant W / 1728 - 1 = (j_invariant_variant W - 1728) / 1728 := by field_simp
  have hx1 : j_invariant_variant W / 1728 - 1 ≠ 0 := by rw [h_diff]; exact div_ne_zero hj1 h_1728_ne_zero
  set T := support_finset (j_invariant_variant W) ∪ support_finset (j_invariant_variant W - 1728) ∪ support_finset (6 * p : F) ∪
    support_finset W.Δ ∪ support_finset (1728 : F) with hT
  have all_transform_zero_implies_in_T : ∀ v, (local_deficiency v (j_invariant_variant W) ≠ 0 ∨ local_deficiency v (j_invariant_variant W - 1728) ≠ 0 ∨
      local_deficiency v (6 * p : F) ≠ 0 ∨ local_deficiency v W.Δ ≠ 0 ∨ local_deficiency v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, mem_support_iff_valuation_ne_one hj, mem_support_iff_valuation_ne_one hj1,
      mem_support_iff_valuation_ne_one h_not_in_ideal_2, mem_support_iff_valuation_ne_one hΔ, mem_support_iff_valuation_ne_one h_1728_ne_zero, ne_eq,
      valuation_one_iff_order_zero v hj, valuation_one_iff_order_zero v hj1, valuation_one_iff_order_zero v h_not_in_ideal_2,
      valuation_one_iff_order_zero v hΔ, valuation_one_iff_order_zero v h_1728_ne_zero]
    tauto
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have h_last_bound : ∀ v, 0 ≤ l v := fun v => (log_absnorm_pos v).le
  set E : HeightOneSpectrum (𝓞 F) → Prop := fun v => v.valuation F (6 * p : F) = 1 ∧
    0 ≤ local_deficiency v (j_invariant_variant W) ∧ (local_deficiency v (j_invariant_variant W) ≠ 0 ∨ local_deficiency v (j_invariant_variant W - 1728) ≠ 0) ∧
    (k = 10 → (3 : ℤ) ∣ local_deficiency v W.Δ) with hE
  have key : ∀ v ∈ T,
      (if v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨ v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (j_invariant_variant W) then l v else 0) +
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ local_deficiency v (j_invariant_variant W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ local_deficiency v W.Δ) then l v else 0) +
      (if E v then l v else 0) := by
    intro v _
    have hl' := h_last_bound v
    have fin : v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨ v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (j_invariant_variant W) →
        ¬ (k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ local_deficiency v (j_invariant_variant W) ∧
          ¬ ((3 : ℕ) : ℤ) ∣ local_deficiency v W.Δ)) → E v := by
      intro hN hA hB valuation_bound_4
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have h_deficiency_nonneg : 0 ≤ local_deficiency v (j_invariant_variant W) := by
        rw [← valuation_le_one_iff_val_nonneg v hj]; exact not_lt.mp hB
      have no_divides_two_pow := (valuation_one_iff_order_zero v h_not_in_ideal_2).mp hA'
      obtain ⟨h_j_invariant, -⟩ := valuation_vanishing_at_six_p_implies_j_and_p v hp.ne_zero no_divides_two_pow
      refine ⟨hA', h_deficiency_nonneg, ?_, fun eval_sum_result => ?_⟩
      · rw [ne_eq, valuation_one_iff_order_zero v hx, quotient_subtraction v hj h_1728_ne_zero, h_j_invariant, ne_eq,
          valuation_one_iff_order_zero v hx1, h_diff, quotient_subtraction v hj1 h_1728_ne_zero, h_j_invariant] at hN
        omega
      · by_contra h3
        exact valuation_bound_4 ⟨eval_sum_result, hA', h_deficiency_nonneg, by exact_mod_cast h3⟩
    split_ifs <;> first
      | linarith
      | (exfalso; (expose_names; exact (by assumption : ¬ E v) (fin (by assumption)
          (by assumption) (by assumption) (by assumption))))
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have scaled_partial_sum_probabilistic_independence_bounds_2 : normalized_varying_places_height (j_invariant_variant W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨ v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [normalized_varying_places_height, div_mul_cancel₀ _ hd.ne']
    refine finsum_eq_finset_sum_of_predicate _ T fun v h => all_transform_zero_implies_in_T v ?_
    rw [ne_eq, valuation_one_iff_order_zero v hx, quotient_subtraction v hj h_1728_ne_zero, ne_eq,
      valuation_one_iff_order_zero v hx1, h_diff, quotient_subtraction v hj1 h_1728_ne_zero] at h
    omega
  have subtype_s_mem_T : j_point_height (j_invariant_variant W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (j_invariant_variant W) then l v else 0) := by
    rw [j_point_height, div_mul_cancel₀ _ hd.ne']
    refine finsum_eq_finset_sum_of_predicate _ T fun v h => all_transform_zero_implies_in_T v (Or.inl ?_)
    rw [valuation_gt_one_iff_val_neg v hj] at h; omega
  have h_prime_sum_eq : (if k = 10 then restricted_prime_sum_height W p 3 else 0) * finrank ℚ F = ∑ v ∈ T,
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ local_deficiency v (j_invariant_variant W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ local_deficiency v W.Δ) then l v else 0) := by
    by_cases eval_sum_result : k = 10
    · simp only [eval_sum_result, true_and, ↓reduceIte]
      rw [restricted_prime_sum_height, div_mul_cancel₀ _ hd.ne']
      refine finsum_eq_finset_sum_of_predicate _ T fun v h => all_transform_zero_implies_in_T v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
    · simp [eval_sum_result]
  have sc_from_ack_two : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := finite_place_sum_le_finrank_mul_height h_not_in_ideal_2 T fun v h => all_transform_zero_implies_in_T v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, valuation_one_iff_order_zero v h_not_in_ideal_2] at h))))
    have h_ht_six_p : ht (6 * p : F) = log (6 * p) := by
      have := height_nat_le_mul_log2 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [h_ht_six_p] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, valuation_one_iff_order_zero v h_not_in_ideal_2] at h
      have := order_nat_cast_nonneg v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (local_deficiency v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ local_deficiency v (6 * p : F)))
      have := h_last_bound v; nlinarith
    · have := h_last_bound v; positivity
  set S := T.filter E with hS
  have hSp : ∀ v ∈ S, v.valuation F (p : F) = 1 := by
    intro v boolean_component_weight
    have reduction_coordinate_height_dichotomy := (valuation_one_iff_order_zero v h_not_in_ideal_2).mp (Finset.mem_filter.mp boolean_component_weight).2.1
    exact (valuation_one_iff_order_zero v hp0).mpr (valuation_vanishing_at_six_p_implies_j_and_p v hp.ne_zero reduction_coordinate_height_dichotomy).2
  have last_component : ∑ w ∈ primes_over_finite_set_valuation_height_bounds_5 L S, log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * ∑ v ∈ S, l v := by
    rw [sum_over_primes_above_decomposition, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v boolean_component_weight => sum_over_primes_above_single_prime (p := p) v (hSp v boolean_component_weight)
  have left_kernel_of_one_minus_eps : algebraMap F L (j_invariant_variant W) = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    rw [j_invariant_variant, map_div₀, map_pow]
  have hJ1 : algebraMap F L (j_invariant_variant W) - 1728 = algebraMap F L W.c₆ ^ 2 / algebraMap F L W.Δ := by
    rw [← map_ofNat (algebraMap F L) 1728, ← map_sub, j_invariant_minus_1728_formula_galois_torsion_height W hΔ, map_div₀, map_pow]
  have cl_plus_aj_bound := sum_bound (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y
    (algebraMap F L (j_invariant_variant W)) k p hp hk ((map_ne_zero _).mpr hΔ) ((map_ne_zero _).mpr h_c_sq_bound)
    ((map_ne_zero _).mpr h_c6_eq) hy left_kernel_of_one_minus_eps hJ1 (fun w => hfin w) (fun σ => gauss_theta_result σ)
    (primes_over_finite_set_valuation_height_bounds_5 L S) (by
      intro w hw
      obtain ⟨v, boolean_component_weight, hwv⟩ := mem_primes_over_iff.mp hw
      obtain ⟨-, h_eval_eq_7⟩ := Finset.mem_filter.mp boolean_component_weight
      obtain ⟨h_destruct_1, index_bound, h_p_not_even, h_witness_39⟩ := h_eval_eq_7
      have he := ramification_index_nonzero v w hwv
      have coroot_commutes_with_other_e : (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by exact_mod_cast he
      have nonzero_weight_existence_main_implication_chains_2 : (6 * p : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
      have e1 : algebraMap F L (j_invariant_variant W) - 1728 = algebraMap F L (j_invariant_variant W - 1728) := by
        rw [map_sub, map_ofNat]
      rw [nonzero_weight_existence_main_implication_chains_2, valuation_eq_count_of_prime_factorization v w hwv h_not_in_ideal_2, (valuation_one_iff_order_zero v h_not_in_ideal_2).mp h_destruct_1, mul_zero,
        valuation_eq_count_of_prime_factorization v w hwv hj, e1, valuation_eq_count_of_prime_factorization v w hwv hj1,
        valuation_eq_count_of_prime_factorization v w hwv hΔ]
      refine ⟨rfl, mul_nonneg (by positivity) index_bound, ?_, fun eval_sum_result => dvd_mul_of_dvd_right (h_witness_39 eval_sum_result) _⟩
      rcases h_p_not_even with h | h
      · exact Or.inl (mul_ne_zero coroot_commutes_with_other_e h)
      · exact Or.inr (mul_ne_zero coroot_commutes_with_other_e h))
  rw [last_component, height_invariant_under_extension, ← Module.finrank_mul_finrank ℚ F L] at cl_plus_aj_bound
  have hn : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have h_finite_support : ∑ v ∈ S, l v = ∑ v ∈ T, (if E v then l v else 0) := by
    rw [hS, Finset.sum_filter]
  have h_weighted_sum_bound_2 : 24 * ∑ v ∈ T, (if E v then l v else 0) ≤
      finrank ℚ F * (23 * ht (j_invariant_variant W) + 12 * (log 1728 + log 2) + 444 * log p) := by
    rw [← h_finite_support]
    push_cast at cl_plus_aj_bound
    have := cl_plus_aj_bound
    nlinarith [hn]
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  rw [← scaled_partial_sum_probabilistic_independence_bounds_2, ← subtype_s_mem_T, ← h_prime_sum_eq] at hsum
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := log_bounds_for_prime_ge_5 h5
  have h_log_mul : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := height_nonneg_height_reduction_main_theorem (j_invariant_variant W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, sc_from_ack_two, h_weighted_sum_bound_2]

end Theta

theorem j_invariant_height_bound_result : number_field_height_valuation_bounds := by
  intro F _ _ W p hΔ h_c_sq_bound h_c6_eq hp h5
  refine ⟨height_bound_case_k2_k3 W p hΔ h_c_sq_bound h_c6_eq hp h5, fun hθ => ?_, fun hθ => ?_⟩
  · have := height_bound_case_k2_or_k10 W p 2 (Or.inl rfl) hΔ h_c_sq_bound h_c6_eq hp h5 hθ
    simpa using this
  · have := height_bound_case_k2_or_k10 W p 10 (Or.inr rfl) hΔ h_c_sq_bound h_c6_eq hp h5 hθ
    simpa using this

end valuation_height_bounds_4
