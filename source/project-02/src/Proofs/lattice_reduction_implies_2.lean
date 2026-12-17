import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem implies_to_holds : implies_to_main_conjecture_and_valuation_frame_4 := by
  intro cl va total_variation_distance la re k K _ _ _ _ X s b hb β L w hw hf h1 φ hφ t ht hy
  have := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  obtain ⟨-, -, -, fin, -⟩ := va.index_indicator k K X s b hb
  obtain ⟨-, -, r1, r2⟩ := re k K X s b hb w φ hφ
  refine Real.iSup_le (fun ⟨i, j⟩ => ?_) ht
  by_cases he : b j - b i = 0
  · simpa [g_image_finset, weight_function_sieve_bilinear_intersection_axioms, sub_eq_zero.mp he, hw.ne'] using ht
  simp only [g_image_finset, weight_function_sieve_bilinear_intersection_axioms]
  rw [β.map_sub_swap (b i) (b j)]
  generalize hE : b j - b i = e at he
  have hρ : (0 : ℝ) < β e := by exact_mod_cast (Valuation.pos_iff β).mpr he
  set P : ℝ := ∏ l, max (β e : ℝ) (β (b i - b l)) with hP
  have P0 : 0 < P := Finset.prod_pos fun _ _ => lt_max_of_lt_left hρ
  have valuation_subring_integral : 0 ≤ t * (P / β e) ^ w := by positivity
  rw [← inv_div, inv_pow, mul_inv_le_iff₀ (by positivity)]
  refine Real.iSup_le (fun n => ?_) valuation_subring_integral
  rw [one_div, Real.rpow_inv_le_iff_of_pos (le_trans (by positivity) ((va.poly k β _ _ hρ).coeff _ 0)) valuation_subring_integral
    (by positivity), ← Nat.cast_succ, Real.rpow_natCast]
  refine la k β L ((Finset.range (L + 1)).filter fun l => ¬b i + l * e ∈ Set.range b) _ _ e _ h1
    (fun l hl => by have := Finset.mem_range.mp (Finset.mem_filter.mp hl).1; omega) ?_ he fun l hl => ?_
  · have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (L + 1)) fun l : ℕ => b i + l * e ∈ Set.range b
    have h3 : ((Finset.range (L + 1)).filter fun l : ℕ => b i + l * e ∈ Set.range b).card ≤ (Finset.univ.image b).card :=
      Finset.card_le_card_of_injOn (fun l => b i + l * e) (fun l hl => by simpa using (Finset.mem_filter.mp hl).2)
        fun l _ l' _ h => by simpa [he] using h
    have h4 : (Finset.univ.image b).card ≤ s := Finset.card_image_le.trans (by simp)
    have h5 := (va.polynomial_X_pow_times_renamed k K X s b hb w φ hφ (n + 1)).2
    have reduction_coordinate_height_dichotomy : (s - 2) * w * (n + 1) ≤ s * w * degree_2 X := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) n.2
    rw [Finset.card_range] at h2
    unfold approximation_conditions_one_point_action_gl_transform at hf
    omega
  obtain ⟨l1, q_times_H1_times_exp_le_H1_pi⟩ := Finset.mem_filter.mp hl
  rw [total_variation_distance k K X s b hb _ (fun y hy => by simpa using val_power_mul cl (r1 y hy) (n + 1)) _ q_times_H1_times_exp_le_H1_pi]
  refine (congrArg (weight_function_sieve_bilinear_intersection_axioms β) (finsum_mem_eq_finite_toFinset_sum _ (fin _))).trans_le ?_
  refine Finset.sum_induction _ (fun a => weight_function_sieve_bilinear_intersection_axioms β a ≤ _) (fun a a' h h' => (valuation_to_absolute_value_nonarchimedean β a a').trans (max_le h h'))
    (by simpa [weight_function_sieve_bilinear_intersection_axioms] using pow_nonneg valuation_subring_integral _) fun y hy' => ?_
  have hx := compatibility_condition_extension_data_boundedness.is_reduction_of_one cl ((fin _).mem_toFinset.mp hy')
  have h2 := hy y ⟨hx.1, hx.2 ▸ q_times_H1_times_exp_le_H1_pi, i, j, l, by have := Finset.mem_range.mp l1; omega, hE ▸ hx.2⟩
  obtain ⟨l₀, h3⟩ := exists_eq_ciInf_of_finite (f := fun l => weight_function_sieve_bilinear_intersection_axioms β (y.val X.x - b l))
  rw [← h3, hx.2] at h2
  rw [((compatibility_condition_extension_data_boundedness.mul cl ⟨(r2 y hx.1 (hx.2 ▸ q_times_H1_times_exp_le_H1_pi)).1, rfl⟩ ((hx.minimal_poly_product cl b).pow cl w)).pow cl _).2]
  simp only [weight_function_sieve_bilinear_intersection_axioms, map_pow, map_mul, map_prod, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_prod] at h2 ⊢
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))) _
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀' hρ, hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
  refine mul_le_mul (le_max_left _ _) (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun m _ => ?_) (by positivity)
    (by positivity)
  rw [show b i + l * e - b m = l * e + (b i - b m) by ring]
  refine (valuation_to_absolute_value_nonarchimedean β _ _).trans (max_le_max ?_ le_rfl)
  rw [map_mul]
  exact mul_le_of_le_one_left hρ.le ((valuation_to_absolute_value_nonarchimedean β).apply_natCast_le_one (by simp) (by simp))

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
