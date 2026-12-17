module
public import Proofs.schmidt_subspace_height
public import Proofs.orthogonal_transform_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

private theorem mul_le_of_le_of_nonneg_height_and_lattice_definitions {b a : ℕ} {X k : ℝ} (hb : b ≤ a) (hX : 0 ≤ X)
    (hk : (a : ℝ) * X ≤ k) : (b : ℝ) * X ≤ k :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hX) hk

theorem main_result_infinite_place_uniform_bound {A R : ℕ → ℕ → ℕ → ℕ} {supported_by_K_only : ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A)
    (hR : vanishing_bound_uniform R) (hL : multiplicative_order_height_bound supported_by_K_only) (hP : infinite_place_height_inequality) (hSub : schmidt_subspace_main_property)
    (hH : auxiliary_height_estimate) (hC : key_inequality_lemma) : infinite_place_bound_uniform (main_threshold A R supported_by_K_only) := by
  intro n e d t hn K _ _ hd α P hnd total_coeff_degree k hk w i hi
  obtain ⟨h_poly_coeff_nonneg, hAD⟩ := height_basic_inequalities_hold.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [height_bound_alpha] at hAD; linarith
  have height_nonneg : 0 ≤ combined_height e α P := by
    simp only [combined_height]; exact add_nonneg h_poly_coeff_nonneg (Finset.sum_nonneg fun l _ => (height_basic_inequalities_hold.1 K _ _).1)
  set X : ℝ := 1 + combined_height e α P + Real.log |(discr K : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have moller_column_decomposition : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_intro_var_54 : ((sup_range_function R n e d : ℝ) + 1) * X ≤ k := by
    have h := mul_le_of_le_of_nonneg_height_and_lattice_definitions (b := sup_range_function R n e d + 1) (by simp only [main_threshold]; omega) (by linarith) hk
    push_cast at h; exact h
  obtain ⟨m, ι, hinj, h_inj_2, hsupp, hsum, hy0, hu0, norm_sq_le_bound⟩ := hSub R hR K n e d hd α P hnd total_coeff_degree k h_intro_var_54 ⟨i, hi⟩
  obtain ⟨relative_measure_of_cell_submodule, rfl⟩ := hsupp i hi
  obtain ⟨h_factor_nonzero, hhy, aeval_eqns_zero, ⟨T, hT, h_meet_step⟩, h_l_zero_2, -, h_e_eq_zero, h_eval_ne_prob⟩ :=
    hH supported_by_K_only hL K n e d hd hn α P hnd total_coeff_degree k m ι hinj h_inj_2
  set y := weighted_polynomial_evaluation α P ι k with hy
  set E := height_bound_expression_height_and_lattice_definitions e α P k with hE
  have hm1 : 1 ≤ m := relative_measure_of_cell_submodule.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ degree_weight_finsupp α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ supported_by_K_only d from Nat.cast_nonneg _]
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have construction_bound : threshold_bound_formula_height_and_lattice_definitions (sup_rank_bound A n d t) (supported_by_K_only d) n e d t ≤ main_threshold A R supported_by_K_only n e d t := by
    simp only [main_threshold]; omega
  have d_le_e : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * degree_weight_finsupp α := by
    have h := (hC _ _ (supported_by_K_only d) n e d t 1 k X E 0 (degree_weight_finsupp α) 0 0 construction_bound hk moller_column_decomposition le_rfl (by omega) hX1 h_e_eq_zero le_rfl
      (by linarith) h_factor_nonzero (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < w (∑ l, y l) := InfinitePlace.pos_iff.mpr hu0
  have opaque_theorem_in_namespace_Y : 0 < w (y relative_measure_of_cell_submodule) := InfinitePlace.pos_iff.mpr (hy0 relative_measure_of_cell_submodule)
  have log_abs_ideal_bound : w (y relative_measure_of_cell_submodule) ≤ infinite_place_sup_norm_height_and_lattice_definitions w y := le_ciSup (f := fun j => w (y j)) (Set.finite_range _).bddAbove relative_measure_of_cell_submodule
  have h_pos_n : 0 < infinite_place_sup_norm_height_and_lattice_definitions w y := lt_of_lt_of_le opaque_theorem_in_namespace_Y log_abs_ideal_bound
  set Λ := Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * degree_weight_finsupp α := by
    rcases le_or_gt Λ 0 with h_norm_nonzero | h_norm_nonzero
    · linarith
    have exponential_inverse_for_level_two : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : infinite_place_sup_norm_height_and_lattice_definitions w y = w (∑ l, y l) := by
        simp only [infinite_place_sup_norm_height_and_lattice_definitions, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at h_norm_nonzero
      exact lt_irrefl _ h_norm_nonzero
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    have derivation_comb_zero := hC _ _ (supported_by_K_only d) n e d t m k X E 0 (degree_weight_finsupp α) (degree_weight_finsupp y) (Real.log (product_abs_norms_finite_places T)) construction_bound hk moller_column_decomposition hm1 hmn
      hX1 h_e_eq_zero le_rfl (by linarith) h_factor_nonzero hhy aeval_eqns_zero (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions (unit_vector_matrix (K := K) m) <
        degree_weight_finsupp (fun j : Fin m => x j.succ) := by
      rw [hxs, discriminant_log_identity_main_result K m]
      have hle : A m d (4 * d * (t + 1)) ≤ sup_rank_bound A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ sup_rank_bound A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (sup_rank_bound A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < degree_weight_finsupp y := derivation_comb_zero.1 exponential_inverse_for_level_two
    obtain ⟨h_infinite_place, main_upper_bound_expression, h_extra_hypothesis_4, h_sum_split⟩ := hP K m exponential_inverse_for_level_two y hy0 hu0 T hT w
    have hs1 := hS m d (4 * d * (t + 1)) exponential_inverse_for_level_two K hd x hx0 norm_sq_le_bound hAs T h_infinite_place main_upper_bound_expression h_extra_hypothesis_4
    rw [hxs] at hs1
    have h_log_le_linear : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [h_log_le_linear] at h_sum_split hs1
    have moller_character_formula : (0 : ℝ) < d := by exact_mod_cast moller_column_decomposition
    have h_one_le_d0 : (d : ℝ) ≠ 0 := moller_character_formula.ne'
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have zero_character_bounded_denominator : q ≠ 0 := by rw [hq]; positivity
    have h1 : (w.mult : ℝ) / d * Λ ≤ degree_weight_finsupp y / q + (m.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places T) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * degree_weight_finsupp y = m * degree_weight_finsupp y + degree_weight_finsupp y / q := by ring
      linarith
    have h2 : (w.mult : ℝ) * Λ ≤ d * degree_weight_finsupp y / q + (m.choose 2 : ℝ) * Real.log (product_abs_norms_finite_places T) := by
      have h3 := mul_le_mul_of_nonneg_left h1 moller_character_formula.le
      have e2 : (d : ℝ) * ((w.mult : ℝ) / d * Λ) = w.mult * Λ := by field_simp
      have eval_rename_sum_inr_eq_aeval_map : (d : ℝ) * (degree_weight_finsupp y / q + (m.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places T) / d)) =
          d * degree_weight_finsupp y / q + (m.choose 2 : ℝ) * Real.log (product_abs_norms_finite_places T) := by field_simp
      linarith
    have h4 : Λ ≤ (w.mult : ℝ) * Λ := le_mul_of_one_le_left h_norm_nonzero.le InfinitePlace.one_le_mult
    linarith [derivation_comb_zero.2]
  have key : w (α (ι relative_measure_of_cell_submodule)) ^ k * Real.exp (-(d * E)) ≤ infinite_place_sup_norm_height_and_lattice_definitions w y := by
    have h1 : w (y relative_measure_of_cell_submodule) = w ((P (ι relative_measure_of_cell_submodule)).eval (k : K)) * w (α (ι relative_measure_of_cell_submodule)) ^ k := by
      simp only [hy, weighted_polynomial_evaluation, map_mul, map_pow]
    calc w (α (ι relative_measure_of_cell_submodule)) ^ k * Real.exp (-(d * E)) ≤ w (α (ι relative_measure_of_cell_submodule)) ^ k * w ((P (ι relative_measure_of_cell_submodule)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (h_l_zero_2 w relative_measure_of_cell_submodule) (pow_nonneg (apply_nonneg _ _) _)
      _ = w (y relative_measure_of_cell_submodule) := by rw [h1]; ring
      _ ≤ infinite_place_sup_norm_height_and_lattice_definitions w y := log_abs_ideal_bound
  have hwu : w (∑ l, y l) = infinite_place_sup_norm_height_and_lattice_definitions w y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos h_pos_n hu)]; field_simp
  rw [hwu]
  calc w (α (ι relative_measure_of_cell_submodule)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * degree_weight_finsupp α)
      ≤ w (α (ι relative_measure_of_cell_submodule)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (w (α (ι relative_measure_of_cell_submodule)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ infinite_place_sup_norm_height_and_lattice_definitions w y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


open Classical in
theorem main_result_variant_uniform_bound {A R : ℕ → ℕ → ℕ → ℕ} {supported_by_K_only : ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A)
    (hR : vanishing_bound_uniform R) (hL : multiplicative_order_height_bound supported_by_K_only) (hP : finite_place_height_inequality) (hSub : schmidt_subspace_main_property)
    (hH : auxiliary_height_estimate) (hC : key_inequality_lemma) : uniform_bound_for_finite_place_lower_bound (main_threshold A R supported_by_K_only) := by
  intro n e d t hn K _ _ hd α P hnd total_coeff_degree v k hk i hi
  obtain ⟨h_poly_coeff_nonneg, hAD⟩ := height_basic_inequalities_hold.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [height_bound_alpha] at hAD; linarith
  have height_nonneg : 0 ≤ combined_height e α P := by
    simp only [combined_height]; exact add_nonneg h_poly_coeff_nonneg (Finset.sum_nonneg fun l _ => (height_basic_inequalities_hold.1 K _ _).1)
  set Y : ℝ := Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) with h_diff_at_5
  have log_height_nonneg_2 : 0 ≤ Y := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  set X : ℝ := 1 + combined_height e α P + Real.log |(discr K : ℝ)| + Y with hX
  have hX1 : 1 ≤ X := by linarith
  have moller_column_decomposition : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_intro_var_54 : ((sup_range_function R n e d : ℝ) + 1) * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) ≤ k := by
    have h := mul_le_of_le_of_nonneg_height_and_lattice_definitions (b := sup_range_function R n e d + 1) (by simp only [main_threshold]; omega) (by linarith) hk
    push_cast at h
    have h' : ((sup_range_function R n e d : ℝ) + 1) * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) ≤
        ((sup_range_function R n e d : ℝ) + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨m, ι, hinj, h_inj_2, hsupp, hsum, hy0, hu0, norm_sq_le_bound⟩ := hSub R hR K n e d hd α P hnd total_coeff_degree k h_intro_var_54 ⟨i, hi⟩
  obtain ⟨relative_measure_of_cell_submodule, rfl⟩ := hsupp i hi
  obtain ⟨h_factor_nonzero, hhy, aeval_eqns_zero, ⟨T, hT, h_meet_step⟩, -, h_fderiv_dot, h_e_eq_zero, h_eval_ne_prob⟩ :=
    hH supported_by_K_only hL K n e d hd hn α P hnd total_coeff_degree k m ι hinj h_inj_2
  set y := weighted_polynomial_evaluation α P ι k with hy
  set E := height_bound_expression_height_and_lattice_definitions e α P k with hE
  have hm1 : 1 ≤ m := relative_measure_of_cell_submodule.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ degree_weight_finsupp α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ supported_by_K_only d from Nat.cast_nonneg _]
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h_log_bound_33 : E ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) + (1 + e) * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 log_height_nonneg_2]
  have h_winding_integral : E + Y ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) + Y + e * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 log_height_nonneg_2]
  have construction_bound : threshold_bound_formula_height_and_lattice_definitions (sup_rank_bound A n d t) (supported_by_K_only d) n e d t ≤ main_threshold A R supported_by_K_only n e d t := by
    simp only [main_threshold]; omega
  have d_le_e : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * degree_weight_finsupp α := by
    have h := (hC _ _ (supported_by_K_only d) n e d t 1 k X E 0 (degree_weight_finsupp α) 0 0 construction_bound hk moller_column_decomposition le_rfl (by omega) hX1 h_e_eq_zero le_rfl
      (by linarith) h_factor_nonzero (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < v (∑ l, y l) := FinitePlace.pos_iff.mpr hu0
  have opaque_theorem_in_namespace_Y : 0 < v (y relative_measure_of_cell_submodule) := FinitePlace.pos_iff.mpr (hy0 relative_measure_of_cell_submodule)
  have log_abs_ideal_bound : v (y relative_measure_of_cell_submodule) ≤ finite_place_sup_norm v y := le_ciSup (f := fun j => v (y j)) (Set.finite_range _).bddAbove relative_measure_of_cell_submodule
  have h_pos_n : 0 < finite_place_sup_norm v y := lt_of_lt_of_le opaque_theorem_in_namespace_Y log_abs_ideal_bound
  set Λ := Real.log (finite_place_sup_norm v y / v (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * degree_weight_finsupp α := by
    rcases le_or_gt Λ 0 with h_norm_nonzero | h_norm_nonzero
    · linarith
    have exponential_inverse_for_level_two : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : finite_place_sup_norm v y = v (∑ l, y l) := by
        simp only [finite_place_sup_norm, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at h_norm_nonzero
      exact lt_irrefl _ h_norm_nonzero
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    obtain ⟨h_infinite_place, main_upper_bound_expression, h_extra_hypothesis_4, h_sum_split, hnorm⟩ := hP K m exponential_inverse_for_level_two y hy0 hu0 T hT v
    have moller_character_formula : (0 : ℝ) < d := by exact_mod_cast moller_column_decomposition
    have h_one_le_d0 : (d : ℝ) ≠ 0 := moller_character_formula.ne'
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h_card_sum_bound : Y ≤ 4 * d * m * Y := by
      have h_mul_le_mul_16 : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
      have q_lam_sq_nonneg : (1 : ℝ) ≤ 4 * d * m := by
        calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
          _ ≤ 4 * d * m := by gcongr
      exact le_mul_of_one_le_left log_height_nonneg_2 q_lam_sq_nonneg
    have derivation_comb_zero := hC _ _ (supported_by_K_only d) n e d t m k X E Y (degree_weight_finsupp α) (degree_weight_finsupp y) (Real.log (product_abs_norms_finite_places (insert v T))) construction_bound hk
      moller_column_decomposition hm1 hmn hX1 h_e_eq_zero log_height_nonneg_2 h_winding_integral h_factor_nonzero hhy aeval_eqns_zero (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions (unit_vector_matrix (K := K) m) <
        degree_weight_finsupp (fun j : Fin m => x j.succ) := by
      rw [hxs, discriminant_log_identity_main_result K m]
      have hle : A m d (4 * d * (t + 1)) ≤ sup_rank_bound A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ sup_rank_bound A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (sup_rank_bound A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < degree_weight_finsupp y := derivation_comb_zero.1 exponential_inverse_for_level_two
    have hs1 := hS m d (4 * d * (t + 1)) exponential_inverse_for_level_two K hd x hx0 norm_sq_le_bound hAs _ h_infinite_place main_upper_bound_expression h_extra_hypothesis_4
    rw [hxs] at hs1
    have h_log_le_linear : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [h_log_le_linear] at h_sum_split hs1
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have zero_character_bounded_denominator : q ≠ 0 := by rw [hq]; positivity
    have h1 : Λ / d ≤ degree_weight_finsupp y / q + (m.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places (insert v T)) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * degree_weight_finsupp y = m * degree_weight_finsupp y + degree_weight_finsupp y / q := by ring
      linarith
    have h2 : Λ ≤ d * degree_weight_finsupp y / q + (m.choose 2 : ℝ) * Real.log (product_abs_norms_finite_places (insert v T)) := by
      have h3 := mul_le_mul_of_nonneg_left h1 moller_character_formula.le
      have e2 : (d : ℝ) * (Λ / d) = Λ := by field_simp
      have eval_rename_sum_inr_eq_aeval_map : (d : ℝ) * (degree_weight_finsupp y / q + (m.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places (insert v T)) / d)) =
          d * degree_weight_finsupp y / q + (m.choose 2 : ℝ) * Real.log (product_abs_norms_finite_places (insert v T)) := by field_simp
      linarith
    linarith [derivation_comb_zero.2]
  have key : v (α (ι relative_measure_of_cell_submodule)) ^ k * Real.exp (-(d * E)) ≤ finite_place_sup_norm v y := by
    have h1 : v (y relative_measure_of_cell_submodule) = v ((P (ι relative_measure_of_cell_submodule)).eval (k : K)) * v (α (ι relative_measure_of_cell_submodule)) ^ k := by
      simp only [hy, weighted_polynomial_evaluation, map_mul, map_pow]
    calc v (α (ι relative_measure_of_cell_submodule)) ^ k * Real.exp (-(d * E)) ≤ v (α (ι relative_measure_of_cell_submodule)) ^ k * v ((P (ι relative_measure_of_cell_submodule)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (h_fderiv_dot v relative_measure_of_cell_submodule) (pow_nonneg (apply_nonneg _ _) _)
      _ = v (y relative_measure_of_cell_submodule) := by rw [h1]; ring
      _ ≤ finite_place_sup_norm v y := log_abs_ideal_bound
  have hvu : v (∑ l, y l) = finite_place_sup_norm v y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos h_pos_n hu)]; field_simp
  rw [hvu]
  calc v (α (ι relative_measure_of_cell_submodule)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * degree_weight_finsupp α)
      ≤ v (α (ι relative_measure_of_cell_submodule)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (v (α (ι relative_measure_of_cell_submodule)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ finite_place_sup_norm v y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


theorem existence_infinite_place_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A) (hP : infinite_place_height_inequality)
    (hSub : schmidt_subspace_main_property) (hH : auxiliary_height_estimate) (hC : key_inequality_lemma) : infinite_place_bound_exists_height_and_lattice_definitions :=
  fun n e d t hn => ⟨_, main_result_infinite_place_uniform_bound hS (computable_property_of_doubled_count_shifted hS)
    main_result_4 hP hSub hH hC n e d t hn⟩

theorem existence_finite_place_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A) (hP : finite_place_height_inequality)
    (hSub : schmidt_subspace_main_property) (hH : auxiliary_height_estimate) (hC : key_inequality_lemma) : exists_bound_for_finite_place_lower_bound :=
  fun n e d t hn => ⟨_, main_result_variant_uniform_bound hS (computable_property_of_doubled_count_shifted hS)
    main_result_4 hP hSub hH hC n e d t hn⟩

private theorem computable_sup_range {σ : Type} [Primcodable σ] {F : σ × ℕ → ℕ} (hF : Computable F)
    {g : σ → ℕ} (hg : Computable g) :
    Computable fun a : σ => (Finset.range (g a + 1)).sup fun m => F (a, m) := by
  have reduce_polynomial_identity_to_S : Computable fun x : σ × ℕ × ℕ => max (F (x.1, x.2.1)) x.2.2 :=
    Primrec.nat_max.to_comp.comp (hF.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) (Primrec.succ.to_comp.comp hg) (computable_const_bound_expression_positivity 0) reduce_polynomial_identity_to_S.to₂).of_eq fun a =>
    (finset_sup_as_nat_rec (fun m => F (a, m)) (g a + 1)).symm

theorem computable_main_construction {A R : ℕ × ℕ × ℕ → ℕ} {supported_by_K_only : ℕ → ℕ} (hA : Computable A) (hR : Computable R)
    (hc : Computable supported_by_K_only) : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      main_threshold (fun n d t => A (n, d, t)) (fun n e d => R (n, e, d)) supported_by_K_only p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hn : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have formally_smooth_3 : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      A (x.2, x.1.2.2.1, 4 * x.1.2.2.1 * (x.1.2.2.2 + 1)) :=
    hA.comp (Computable.snd.pair ((hd.comp Computable.fst).pair
      (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 4) (hd.comp Computable.fst)) (computable_add_bounded_height_framework (ht.comp Computable.fst) (computable_const_bound_expression_positivity 1)))))
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => sup_rank_bound (fun n d t => A (n, d, t)) p.1 p.2.2.1 p.2.2.2 :=
    (computable_sup_range formally_smooth_3 hn).of_eq fun p => rfl
  have h_ring : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ => R (x.2, x.1.2.1, x.1.2.2.1) :=
    hR.comp (Computable.snd.pair ((he.comp Computable.fst).pair (hd.comp Computable.fst)))
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ => sup_range_function (fun n e d => R (n, e, d)) p.1 p.2.1 p.2.2.1 :=
    (computable_sup_range h_ring hn).of_eq fun p => rfl
  have hc' : Computable fun p : ℕ × ℕ × ℕ × ℕ => supported_by_K_only p.2.2.1 := hc.comp hd
  have reduction_coordinate_height_dichotomy : Computable fun p : ℕ × ℕ × ℕ × ℕ => 6 * supported_by_K_only p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 :=
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 6) hc') (computable_add_bounded_height_framework ht (computable_const_bound_expression_positivity 1))) hd) (computable_pow_bounded_height_framework hn (computable_const_bound_expression_positivity 3))
  have hB1 := computable_mul_bounded_height_framework reduction_coordinate_height_dichotomy (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 1) he)
  have etale_lifting_3 := computable_mul_bounded_height_framework reduction_coordinate_height_dichotomy he
  have hp1 := computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hB1) (computable_pow_bounded_height_framework etale_lifting_3 (computable_const_bound_expression_positivity 2))) (computable_const_bound_expression_positivity 1)
  have h_lift_seq_eq_limit := computable_add_bounded_height_framework (computable_mul_bounded_height_framework hc' hS) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hc') (computable_add_bounded_height_framework (computable_const_bound_expression_positivity 1) he))
  have h_analytic_7 := computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) hc') he
  have hp2 := computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) h_lift_seq_eq_limit) (computable_pow_bounded_height_framework h_analytic_7 (computable_const_bound_expression_positivity 2))) (computable_const_bound_expression_positivity 1)
  exact (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework hp1 hp2) hM) (computable_const_bound_expression_positivity 1)).of_eq fun p => rfl

theorem existence_computable_infinite_place_bound (hS : computable_uniform_height_bound_exists) (hP : infinite_place_height_inequality) (hSub : schmidt_subspace_main_property)
    (hH : auxiliary_height_estimate) (hC : key_inequality_lemma) : infinite_place_bound_computable := by
  obtain ⟨A, hA, hW⟩ := hS
  have h_transform_set_2 := witt_vector_computability_instance _ doubled_count_formula (computable_3ary_curried_variant_2 A hA) doubled_count_formula_is_computable
  exact ⟨_, computable_main_construction hA h_transform_set_2 doubled_count_formula_is_computable,
    main_result_infinite_place_uniform_bound hW (computable_property_of_doubled_count_shifted hW) main_result_4 hP hSub hH hC⟩

theorem existence_computable_finite_place_bound (hS : computable_uniform_height_bound_exists) (hP : finite_place_height_inequality) (hSub : schmidt_subspace_main_property)
    (hH : auxiliary_height_estimate) (hC : key_inequality_lemma) : computable_uniform_bound_height_and_lattice_definitions := by
  obtain ⟨A, hA, hW⟩ := hS
  have h_transform_set_2 := witt_vector_computability_instance _ doubled_count_formula (computable_3ary_curried_variant_2 A hA) doubled_count_formula_is_computable
  exact ⟨_, computable_main_construction hA h_transform_set_2 doubled_count_formula_is_computable,
    main_result_variant_uniform_bound hW (computable_property_of_doubled_count_shifted hW) main_result_4 hP hSub
      hH hC⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
