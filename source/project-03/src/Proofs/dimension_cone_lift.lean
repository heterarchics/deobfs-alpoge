module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.degree_bound_reduction
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open bounded_height_framework.V.algebraic_independence_bounding

theorem dimension_formula_g_bounded_by_square (g : ℕ) : dimension_formula_g g ≤ (g + 2) ^ 2 := by
  unfold dimension_formula_g
  have h := Nat.div_le_self (g * (g + 1)) 2
  nlinarith

theorem opaque_monotone_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g M : ℕ) : dimension_formula_g g ≤ G (g + M) := by
  refine (dimension_formula_g_bounded_by_square g).trans ((Nat.pow_le_pow_left (by omega : g + 2 ≤ g + M + 2) 2).trans ?_)
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

theorem bounded_by_monotone {𝒞 : Cone} {s s' : ℕ} (hs : s ≤ s') (h : 𝒞.bounded_size_condition s) : 𝒞.bounded_size_condition s' := by
  obtain ⟨coeff_invert_map, q, hI, hc, h_subspace_bound, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_separation_5⟩ := h
  have hz : ((s : ℤ)) ≤ s' := by exact_mod_cast hs
  refine ⟨coeff_invert_map, q, hI, hc.trans hs, fun G hG => ⟨(h_subspace_bound G hG).1.trans hs, fun a => ((h_subspace_bound G hG).2 a).trans hz⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hs, fun k => ⟨((hq y).2.2.2 k).1.trans hs,
      fun a => (((hq y).2.2.2 k).2 a).trans hz⟩⟩, hθ.trans hs, hη.trans hs, hΦ.trans hs, hA.trans hs,
    fun y => (hwt y).trans hs, hk.trans hs, fun f => ⟨(hW f).1.trans hs, fun a => ((hW f).2 a).trans hz⟩,
    fun α => ⟨(hΔ α).1.trans hs, fun a => ((hΔ α).2 a).trans hz⟩,
    fun α i => ⟨(h_separation_5 α i).1.trans hs, fun a => ((h_separation_5 α i).2 a).trans hz⟩⟩

theorem opaque_main_result_simultaneous_vanishing_lift : combined_lift_conclusion := by
  intro h_cone_extension M₁ M₂ G G' hGG' hL hR h_sum_elim_eq hpres hcone cone_witt_cond g hg
  have h_bounded_3 : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  refine ⟨Nat.mul_pos (hL g hg).1 (hR g).1, fun M hM hdvd => ?_⟩
  have h_pos_zero_two : valid_params_simultaneous_vanishing_lift g M := (hL g hg).2 M hM ((Dvd.intro _ rfl).trans hdvd)
  have hrel : multi_level_vanishing g M (G (g + M)) := (hR g).2 M hM ((Dvd.intro_left _ rfl).trans hdvd)
  have h0 : g + M ≤ G (g + M) := (good_function_structure_probabilistic_independence_bounds.lower_tail_sup h_bounded_3 _).le
  have h_intro_var_41 := h_sum_elim_eq g M (G (g + M)) h_pos_zero_two h0 hrel
  obtain ⟨P, hP⟩ := hpres g M (G (G (g + M))) h_pos_zero_two (h0.trans (good_function_structure_probabilistic_independence_bounds.lower_tail_sup h_bounded_3 _).le) h_intro_var_41
  obtain ⟨T, hT⟩ := hcone g M _ P h_pos_zero_two hP
  obtain ⟨b, hb, hS⟩ := cone_witt_cond g M _ T h_pos_zero_two hT
  obtain ⟨𝒞, hθ, hsize, hS'⟩ := h_cone_extension g M _ T _ b (G^[5] (g + M)) hT (good_function_structure_probabilistic_independence_bounds.lower_tail_sup h_bounded_3 _).le hS
  have h_cone_bounded : 𝒞.bounded_size_condition (2 ^ (G^[4] (g + M) + dimension_formula_g g)) := hsize
  have hB : ∀ {i x : ℕ}, x ≤ G^[i] (g + M) → i ≤ 99 → x ≤ G' (g + M) := fun hx hi => hGG'.le hx hi
  have hf : dimension_formula_g g ≤ G^[4] (g + M) := h_bounded_3.up (i := 1) (opaque_monotone_bound h_bounded_3 g M) (by norm_num)
  have hsum : G^[4] (g + M) + dimension_formula_g g ≤ G^[5] (g + M) := h_bounded_3.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl hf
  have house_pow_le_pow_house : 2 ^ (G^[4] (g + M) + dimension_formula_g g) ≤ G^[6] (g + M) := h_bounded_3.two_pow_le_next_iterate hsum
  have hsq : 2 ^ (G^[4] (g + M) + dimension_formula_g g) * 2 ^ (G^[4] (g + M) + dimension_formula_g g) ≤ G^[7] (g + M) :=
    h_bounded_3.dual_scalar_mul_le house_pow_le_pow_house house_pow_le_pow_house
  have hb' : b ≤ G' (g + M) := hB (i := 5) hb (by norm_num)
  have hp : G^[5] (g + M) ≤ G' (g + M) := hB le_rfl (by norm_num)
  have hc := hB hsq (by norm_num)
  refine ⟨𝒞, hθ, bounded_by_monotone (hB house_pow_le_pow_house (by norm_num)) h_cone_bounded, ?_⟩
  refine bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main.cone_approx_seq_monotone (fun _ => ?_) (bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main.bound_prop_composition_relation 𝒞 g _ b (G' (g + M)) _ _
    hS' (bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main.cone_property_from_square h_cone_bounded) hb' (.inr (.inr (bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main.g_strictly_less_than_g_times_f_minus_two (by omega)))))
  unfold bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main.max_p1_b_plus_c
  omega

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
