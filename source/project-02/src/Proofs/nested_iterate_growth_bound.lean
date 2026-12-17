module
public import Proofs.algebraic_embedding_growth
public import Proofs.diophantine_approx_bound_2
public import Proofs.valuation_growth_independence
public import Proofs.height_growth_bounds
public import Proofs.height_place_decomposition
public import Proofs.fast_growing_iterate_bounds
public import Proofs.root_coefficient_bound
import Proofs.homogeneous_aeval_scaling_3
import Proofs.mv_polynomial_l1_norm_2
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

private theorem nested_func_plus_B_le_iter99 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (y b : ℕ) :
    bound_via_function (iterate_sixteen G) y + b ≤ G^[99] (y + b) := by
  have h1 : 1 ≤ G^[16] (y + b) := le_trans (by omega) (hG.iterate_growth_bound_growing_function_iteration_bounds 16 (y + b))
  have ha : iterate_sixteen G y + 1 ≤ G^[17] (y + b) :=
    hG.c_plus_8_le_C (hG.lift_iterate_monotone le_rfl (Nat.le_add_right y b)) h1
  have hp : (iterate_sixteen G y + 1) ^ (iterate_sixteen G y + 1) ≤ G^[18] (y + b) := hG.two_pow_q_le_C ha ha
  have hy : y ≤ G^[18] (y + b) := (Nat.le_add_right y b).trans (hG.le_iterate_self 18 _)
  have hb : b ≤ G^[18] (y + b) := (Nat.le_add_left b y).trans (hG.le_iterate_self 18 _)
  exact hG.up (hG.c_plus_8_le_C (max_le hy hp) hb) (by norm_num)

private theorem iterate_comparison_between_two_functions {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 4 G G') {g b c m x : ℕ} (hgb : g ≤ b)
    (hc : c ≤ G g) (hm : m ≤ (bound_via_function (iterate_sixteen G))^[c] (G g)) (hx : x ≤ G^[99] (m + b)) :
    x ≤ G' b := by
  have hG := left_kernel_of_one_minus_eps.1
  refine hx.trans ((hG.1.iterate 99 (Nat.add_le_add_right hm b)).trans ?_)
  refine (hG.iterate_bound_to_lift (b := b) (n := c)
    (x := fun j => (bound_via_function (iterate_sixteen G))^[j] (G g) + b) ?_ ?_ ?_).trans ?_
  · exact hc.trans (hG.lift_iterate_monotone (i := 1) (by norm_num) hgb)
  · have h1 : G g ≤ G^[1] b := hG.1 hgb
    exact hG.up (hG.c_plus_8_le_C h1 (hG.le_iterate_self 1 b)) (by norm_num)
  · intro j _
    simp only [Function.iterate_succ_apply']
    exact nested_func_plus_B_le_iter99 hG _ _
  · have h := hG.iterate_f_omega_monotone 1 3 b
    simp only [Function.iterate_one] at h
    exact h.trans (left_kernel_of_one_minus_eps.2 b)

private lemma log_product_upper_bound_extension_existence_and_growth_bounds {a a' M U : ℝ} (ha : 0 ≤ a) (h_idempotent_6 : a ≤ a') (ha' : 1 ≤ a') (hM : 1 ≤ M)
    (hMU : M ≤ U) :
    Real.log (a * M) ≤ Real.log a' + Real.log U := by
  rw [← Real.log_mul (by positivity) (by linarith)]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, Real.log_zero]
    exact Real.log_nonneg (by nlinarith)
  · exact Real.log_le_log (by positivity) (mul_le_mul h_idempotent_6 hMU (by linarith) (by linarith))

end algebraic_independence_bounding

open algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding in
theorem main_theorem_54 : height_bound_with_degree_split_transfer := by
  classical
  intro G G' left_kernel_of_one_minus_eps h_closed_bound hlift hgen htan h_point_eq bounded_integral_power_and_root h_intro_var_23 g k _ _ θ r ι _ ρ deg hρ ω h_condition_5 qs e hq
    he coroot_commutes_with_other_e hs F _ _ _ z hz log_height_upper_bound_height_bounds_and_monotonicity
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hL : has_nat_size.entropy_admissibility G := h_closed_bound G fun _ => le_rfl
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    apply log_height_upper_bound_height_bounds_and_monotonicity
    have h := hs.aeval_homogeneous_scaling_aeval_scaling (0 : F) (0 : Fin (r + 1) → F)
    simp only [zero_mul, zero_pow he.ne'] at h
    exact h
  obtain ⟨o, ho⟩ := Function.ne_iff.mp norm_nonneg_z
  set B : Finset (Fin (r + 1)) := Finset.univ.filter fun b => z b ≠ 0 with b_def
  have hB : ∀ b, b ∈ B ↔ z b ≠ 0 := fun b => by simp [b_def]
  obtain ⟨_, -, -, ⟨group_action_orbit_separation⟩⟩ := main_growth_lemma hG hL hlift hgen htan (h_point_eq G fun _ => le_rfl)
    h_condition_5.adjoin_theta_is_top h_condition_5.exists_nonzero_poly_vanishing_at_theta h_condition_5.r_plus_one_le_g ρ deg hρ h_condition_5.every_rho_i_is_represented qs hq coroot_commutes_with_other_e
    z hz o ho B hB
  obtain ⟨N, map_step_bound, S, R, valuation_bound_submodule_2, hN, hR, h_encard_le_card, h_extra_bound, spectrum_map_composition_2, cl_plus_aj_bound⟩ :=
    diophantine_approximation_bound_extension_existence_and_growth_bounds hG hL hρ ω h_condition_5 hs log_height_upper_bound_height_bounds_and_monotonicity hB le_rfl group_action_orbit_separation (bounded_integral_power_and_root G fun _ => le_rfl)
  obtain ⟨pair_bound_result, zmod_two_2, local_cont_diff_congruence_2, hframes⟩ :=
    main_valuation_bound_theorem_extension_existence_and_growth_bounds hG hL hρ ω h_condition_5 hq hs log_height_upper_bound_height_bounds_and_monotonicity hB le_rfl group_action_orbit_separation
  have h_card_avoidance : Field.uniform_measure_bound (G^[12] group_action_orbit_separation.m) (fun t : group_action_orbit_separation.T => group_action_orbit_separation.w t) (map_step_bound ∪ pair_bound_result) := by
    have h_iterate_le_12 : G^[11] group_action_orbit_separation.m ≤ G^[12] group_action_orbit_separation.m := hG.lift_iterate_monotone (by norm_num) le_rfl
    refine ⟨(Finset.card_union_le _ _).trans (hG.c_plus_8_le_C spectrum_map_composition_2.1 zmod_two_2.1), fun x hx => ?_⟩
    obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩ := (Finset.mem_union.mp hx).elim (spectrum_map_composition_2.2 x) (zmod_two_2.2 x)
    exact ⟨H, h_alg_indep_apply, h_second_component_24.mono h_iterate_le_12, h_remaining_21⟩
  obtain ⟨φ, h_extra_46, hφ⟩ := group_action_orbit_separation.points _ h_card_avoidance
  have h_embedding_cond : group_action_orbit_separation.Z.valuation_compatibility_condition_derivation_basis_and_jacobian map_step_bound z φ := number_field_data_structure_derivations_and_power_series_independence.valuation_compatibility_condition_derivation_basis_and_jacobian.mono group_action_orbit_separation.Z Finset.subset_union_left h_extra_46
  have h_embedding_condition : group_action_orbit_separation.Z.valuation_compatibility_condition_derivation_basis_and_jacobian pair_bound_result z φ := number_field_data_structure_derivations_and_power_series_independence.valuation_compatibility_condition_derivation_basis_and_jacobian.mono group_action_orbit_separation.Z Finset.subset_union_right h_extra_46
  obtain ⟨hγ, hloc⟩ := cl_plus_aj_bound φ h_embedding_cond hφ
  have hD : ∀ j i, group_action_orbit_separation.Z.D j (group_action_orbit_separation.w i) ∈ φ.A := fun j i =>
    h_extra_46.2.1 _ (Finset.mem_union_right _ (local_cont_diff_congruence_2 j i))
  choose bv hbv using fun v : AbsoluteValue F ℝ =>
    Finset.exists_max_image Finset.univ (fun b => v (z b)) Finset.univ_nonempty
  have mem_span_range : ∀ (v : AbsoluteValue F ℝ) b', v (z b') ≤ v (z (bv v)) := fun v b' =>
    (hbv v).2 b' (Finset.mem_univ _)
  choose h_variable_index_type hI using fun v => hframes φ h_embedding_condition hφ v (bv v) (mem_span_range v)
  have hpos : ∀ v : AbsoluteValue F ℝ,
      0 < sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ v (bv v) := by
    intro v
    obtain ⟨I, hI0⟩ := Function.ne_iff.mp hγ
    have hmem : group_action_orbit_separation.Z.reindexed_matrix_det (number_field_embedding_matrix group_action_orbit_separation.Z ω) I ∈
        group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω) (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e (bv v) :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
    exact (v.pos hI0).trans_le (le_ciSup (f := fun f : group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω)
      (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e (bv v) => v (φ.val f))
        (Set.finite_range _).bddAbove ⟨_, hmem⟩)
  have hsum := height_bound_main_extension_existence_and_growth_bounds hG ω h_condition_5 hq hs log_height_upper_bound_height_bounds_and_monotonicity hB le_rfl group_action_orbit_separation h_intro_var_23 φ hφ hD bv hpos h_variable_index_type hI
  have hxz : (fun l => z l / z o) = (z o)⁻¹ • z := funext fun l => by simp [div_eq_inv_mul]
  have hx0 : (fun l => z l / z o) ≠ 0 := by rw [hxz]; exact smul_ne_zero (inv_ne_zero ho) norm_nonneg_z
  have ht : aeval (fun l => z l / z o) (eval_poly_ring_hom θ qs) ≠ 0 := by
    have h := hs.aeval_homogeneous_scaling_aeval_scaling (z o)⁻¹ z
    rw [show (fun l => z l / z o) = fun i => (z o)⁻¹ * z i from hxz, h]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ho)) log_height_upper_bound_height_bounds_and_monotonicity
  let y : Option S → F := fun c => c.elim 1 fun c => algebraMap k F c.1
  have hy1 : ∀ v : AbsoluteValue F ℝ, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove none (by simp [y])
  have hnA : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w => FinitePlace.add_le w
  have hfl_result : ∀ v : AbsoluteValue F ℝ, (e : ℝ) * Real.log (⨆ i, v ((fun l => z l / z o) i)) +
      (N : ℝ) * Real.log (⨆ I, v ((fun I => φ.val (group_action_orbit_separation.Z.reindexed_matrix_det (number_field_embedding_matrix group_action_orbit_separation.Z ω) I)) I)) +
        (-1) * Real.log (v (aeval (fun l => z l / z o) (eval_poly_ring_hom θ qs))) ≤
      (N : ℝ) * Real.log (sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ v (bv v)) +
        (Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) + Real.log (⨆ i, v (y i))) := by
    intro v
    have h := hloc v (bv v) (mem_span_range v)
    have hM : max 1 (⨆ c : S, v (algebraMap k F c)) ≤ ⨆ i, v (y i) := by
      refine max_le (hy1 v) ?_
      rcases isEmpty_or_nonempty S with hS | hS
      · rw [Real.iSup_of_isEmpty]
        linarith [hy1 v]
      · exact ciSup_le fun c => le_ciSup_of_le (Set.finite_range _).bddAbove (some c) le_rfl
    have hc := log_product_upper_bound_extension_existence_and_growth_bounds (a := if IsNonarchimedean v then 1 else (R : ℝ))
      (a' := if IsNonarchimedean v then 1 else max 1 (R : ℝ)) (by split_ifs <;> positivity)
      (by split_ifs <;> simp) (by split_ifs <;> simp) (le_max_left _ _) hM
    simp only at h ⊢
    linarith
  have sum_log_bound_2 : (Function.support fun w : FinitePlace F =>
      (N : ℝ) *
        Real.log (sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ w.1 (bv w.1))).Finite :=
    (Set.finite_iUnion fun b => log_sup_has_finite_support (fun f : group_action_orbit_separation.Z.candidate_roots_set (number_field_embedding_matrix group_action_orbit_separation.Z ω)
      (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e b => φ.val f.1)).subset fun w hw =>
        Set.mem_iUnion.mpr ⟨bv w.1, right_ne_zero_of_mul hw⟩
  have h_card_bound_58 : (Function.support fun w : FinitePlace F =>
      Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
        Real.log (⨆ i, w.1 (y i))).Finite := by
    refine (log_sup_has_finite_support y).subset fun w hw => ?_
    simpa [hnA w] using hw
  have key := height_linear_inequality_bound (fun l => z l / z o)
    (fun I => φ.val (group_action_orbit_separation.Z.reindexed_matrix_det (number_field_embedding_matrix group_action_orbit_separation.Z ω) I))
    (aeval (fun l => z l / z o) (eval_poly_ring_hom θ qs)) hx0 hγ ht (e : ℝ) (N : ℝ) (-1) _ _ hfl_result sum_log_bound_2
    h_card_bound_58
  have h_log_bound_39 : ∀ v : AbsoluteValue F ℝ, Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) ≤
      Real.log (max 1 (R : ℝ)) := fun v => by
    split_ifs
    · rw [Real.log_one]
      exact Real.log_nonneg (le_max_left _ _)
    · exact le_rfl
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((N : ℝ) * Real.log (sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) ≤
      N * ∑ w : InfinitePlace F, (w.mult : ℝ) *
          Real.log (sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ w.1 (bv w.1)) +
        finrank ℚ F * Real.log (max 1 (R : ℝ)) +
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (y i)) := by
    have hd : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [← hd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h0 : (0 : ℝ) ≤ w.mult := by positivity
    have := mul_le_mul_of_nonneg_left (h_log_bound_39 w.1) h0
    linarith
  have hfin : ∑ᶠ w : FinitePlace F,
      ((N : ℝ) * Real.log (sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) =
      N * ∑ᶠ w : FinitePlace F,
          Real.log (sup_absolute_value_extension_existence_and_growth_bounds group_action_orbit_separation.Z ω (aeval group_action_orbit_separation.Z.ξ (eval_poly_ring_hom θ qs)) e φ w.1 (bv w.1)) +
        ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (y i)) := by
    simp only [hnA, ite_true, Real.log_one, zero_add]
    rw [finsum_add_distrib sum_log_bound_2 (log_sup_has_finite_support y), mul_finsum]
  have hy := log_height_decomposition_extension_existence_and_growth_bounds (x := y) fun h => one_ne_zero (congrFun h none)
  have iterate_grow_bound_4 : 1 ≤ G^[11] group_action_orbit_separation.m := le_trans (by omega) (hG.iterate_growth_bound_growing_function_iteration_bounds 11 group_action_orbit_separation.m)
  have hyh : logHeight y ≤ ((S.card + 1) * G^[11] group_action_orbit_separation.m : ℕ) * finrank ℚ F := by
    have h := logHeight_bound_from_coefficient_sum (x := y) (g := G^[11] group_action_orbit_separation.m) fun c => by
      rcases c with _ | c
      · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.X_sub_C_ne_zero 1, by simp [y], ?_⟩
        have h2 : 2 ≤ 2 ^ G^[11] group_action_orbit_separation.m := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos iterate_grow_bound_4)
        have h2' : ∑ k ∈ Finset.range (1 + 1),
            ((Polynomial.X - Polynomial.C 1 : Polynomial ℤ).coeff k).natAbs = 2 := by
          simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
        rw [Polynomial.natDegree_X_sub_C, h2']
        exact h2
      · obtain ⟨p, hp0, hpb, hpc⟩ := h_extra_bound c c.2
        refine mvpoly_to_univariate_bounded_coefficient hp0 hpb ?_
        have h := congrArg (algebraMap k F) hpc
        rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply] at h
        exact h
    simpa [Fintype.card_option] using h
  have hgm : G g ≤ group_action_orbit_separation.m := group_action_orbit_separation.main_hypothesis_basic_bounds
  have exponential_inverse_for_level_two : g + 2 ≤ group_action_orbit_separation.m := (hG.grows_at_least_b_plus_two g).trans hgm
  have hcard : Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) ≤ G g := card_variable_index_type_bounded hG h_condition_5.r_plus_one_le_g
  have preservation : Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) ≤ group_action_orbit_separation.m := hcard.trans hgm
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h_structural_bound :
      (N : ℝ) * (((Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 2) : ℕ) : ℝ) / (iterate_G_ten G group_action_orbit_separation.m + 1)) ≤
        e / 2 := by
    have logHeight_nat_bound : 2 * N * (Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 2)) ≤ iterate_G_ten G group_action_orbit_separation.m := by
      have hmm : group_action_orbit_separation.m * group_action_orbit_separation.m ≤ G^[1] group_action_orbit_separation.m := hG.entropy_subadditive (i := 0) le_rfl le_rfl
      have h_m_cubed_bound : group_action_orbit_separation.m * (group_action_orbit_separation.m * group_action_orbit_separation.m) ≤ G^[2] group_action_orbit_separation.m := hG.entropy_subadditive (hG.le_iterate_self 1 _) hmm
      have hQ : 2 * (Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 2)) ≤ G^[8] group_action_orbit_separation.m :=
        hG.up ((Nat.mul_le_mul (by omega) (Nat.mul_le_mul preservation (by omega))).trans h_m_cubed_bound) (by norm_num)
      calc 2 * N * (Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 2))
          = N * (2 * (Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 2))) := by ring
        _ ≤ G^[9] group_action_orbit_separation.m := hG.entropy_subadditive hN hQ
        _ ≤ iterate_G_ten G group_action_orbit_separation.m := hG.lift_iterate_monotone (by norm_num) le_rfl
    have hden : (0 : ℝ) < iterate_G_ten G group_action_orbit_separation.m + 1 := by positivity
    have h_card_bound_49 : ((2 * N * (Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) * (e + 2)) : ℕ) : ℝ) ≤
        iterate_G_ten G group_action_orbit_separation.m := by
      exact_mod_cast logHeight_nat_bound
    rw [← mul_div_assoc, div_le_iff₀ hden]
    push_cast at h_card_bound_49 ⊢
    nlinarith
  have hA : 2 * N ≤ G' g := by
    refine iterate_comparison_between_two_functions left_kernel_of_one_minus_eps le_rfl hcard group_action_orbit_separation.kappa_m_bounded (hG.up (hG.entropy_subadditive (i := 8) ?_ ?_) (by norm_num))
    · exact (by omega : 2 ≤ group_action_orbit_separation.m + g).trans (hG.le_iterate_self 8 _)
    · exact hN.trans (hG.lift_iterate_monotone le_rfl (Nat.le_add_right _ _))
  set d := finrank ℚ F with hd
  have hK : 2 * N * scaled_G_iterate_plus_d G group_action_orbit_separation.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] group_action_orbit_separation.m * d) ≤
      shifted_bound_function_algebraic_independence_bounding G' g d := by
    refine iterate_comparison_between_two_functions left_kernel_of_one_minus_eps (Nat.le_add_right g d) hcard group_action_orbit_separation.kappa_m_bounded ?_
    set T := group_action_orbit_separation.m + (g + d) with hT
    have iterate_grow_bound : ∀ i x, x ≤ T → x ≤ G^[i] T := fun i x hx => hx.trans (hG.le_iterate_self i T)
    have h_applied_14 : ∀ i, G^[i] group_action_orbit_separation.m ≤ G^[i] T := fun i => hG.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)
    have h_ramsey_bound : 2 ≤ T := by omega
    have hfc : scaled_G_iterate_plus_d G group_action_orbit_separation.m d ≤ G^[15] T :=
      hG.entropy_subadditive (iterate_grow_bound 14 2 h_ramsey_bound) (hG.iterate_bound_apply_g (hG.c_plus_8_le_C (h_applied_14 12) (iterate_grow_bound 12 d (by omega))))
    have h₁ : 2 * N * scaled_G_iterate_plus_d G group_action_orbit_separation.m d ≤ G^[17] T :=
      hG.entropy_subadditive (hG.entropy_subadditive (iterate_grow_bound 15 2 h_ramsey_bound) (hG.up (hN.trans (h_applied_14 8)) (by norm_num)))
        (hG.up hfc (by norm_num))
    have h₂ : 2 * (d * R) ≤ G^[17] T :=
      hG.up (hG.entropy_subadditive (iterate_grow_bound 12 2 h_ramsey_bound) (hG.entropy_subadditive (iterate_grow_bound 11 d (by omega)) (hR.trans (h_applied_14 11))))
        (by norm_num)
    have h₃ : 2 * ((S.card + 1) * G^[11] group_action_orbit_separation.m * d) ≤ G^[17] T := by
      have hS1 : S.card + 1 ≤ G^[12] T := hG.c_plus_8_le_C (h_encard_le_card.trans (h_applied_14 11)) (iterate_grow_bound 11 1 (by omega))
      have local_smoothness_2 : (S.card + 1) * G^[11] group_action_orbit_separation.m ≤ G^[13] T :=
        hG.entropy_subadditive hS1 (hG.up (h_applied_14 11) (by norm_num))
      exact hG.up (hG.entropy_subadditive (iterate_grow_bound 14 2 h_ramsey_bound) (hG.entropy_subadditive local_smoothness_2 (iterate_grow_bound 13 d (by omega)))) (by norm_num)
    exact hG.up (hG.c_plus_8_le_C (hG.c_plus_8_le_C h₁ (hG.up h₂ (by norm_num))) (hG.up h₃ (by norm_num)))
      (by norm_num)
  have h_remaining_21 : logHeight (fun l => z l / z o) = logHeight z := by
    rw [hxz, logHeight_smul_eq_logHeight z (inv_ne_zero ho)]
  have h_diag_bound := logHeight_nonneg (fun I => φ.val (group_action_orbit_separation.Z.reindexed_matrix_det (number_field_embedding_matrix group_action_orbit_separation.Z ω) I))
  have h_alg_indep_apply := logHeight_nonneg z
  have hZC := discriminant_form_nonneg z (aeval z (eval_poly_ring_hom θ qs)) e
  have l_pos := nonneg_log_discriminant F
  have r_nonneg : (0 : ℝ) ≤ R := by positivity
  have hmax : max 1 (R : ℝ) ≤ 1 + R := max_le (by linarith) (by linarith)
  have h_log_pow_eq : Real.log (max 1 (R : ℝ)) ≤ R :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < max 1 (R : ℝ))).trans (by linarith)
  have graded_eigenvector_fixed := key.trans (add_le_add hinf hfin.le)
  rw [h_remaining_21] at graded_eigenvector_fixed
  have H_product_rule := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have mul_le_right_3 := mul_le_mul_of_nonneg_right h_structural_bound h_alg_indep_apply
  have h_log_deriv_mem := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) h_diag_bound
  have hdR := mul_le_mul_of_nonneg_left h_log_pow_eq (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hA' : ((2 * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hA
  have hK' : ((2 * N * scaled_G_iterate_plus_d G group_action_orbit_separation.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] group_action_orbit_separation.m * d) :
      ℕ) : ℝ) ≤ shifted_bound_function_algebraic_independence_bounding G' g d := by
    exact_mod_cast hK
  have hH : logHeight z ≤ e * logHeight z := le_mul_of_one_le_left h_alg_indep_apply he1
  push_cast at hyh hA' hK' ⊢
  have h₁ := mul_le_mul_of_nonneg_right hA' hZC
  have h₂ := mul_le_mul_of_nonneg_right hK' (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h₃ := mul_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * (d * R) + 2 * ((S.card + 1) * G^[11] group_action_orbit_separation.m * d)) l_pos
  linarith

end valuation_height_bounds_3.derivations_and_power_series_independence
