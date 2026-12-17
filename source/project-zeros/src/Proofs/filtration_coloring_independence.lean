module
public import Proofs.weighted_sum_construction
public import Proofs.lattice_pairing_reduction
public import Proofs.bracket_convexity_bound
public import Proofs.frame_coefficient_transfer
public import Proofs.independence_factorization
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.equidistribution_factorization
public import Proofs.convex_cone_partial_sums
public import Proofs.isometry_predicate_property
public import Proofs.quotient_seminorm_projection

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.filtration_vanishing_and_bilinear_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_zero_coordinate_is_zero {E : main_structure_spectral_character_approximation L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F)
    (hu : ∀ i, (u i).step_mean = 0) : (span_of_finset_pairwise s u).step_mean = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simp [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih, hu, add_zero]

theorem F_X_components_are_local {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ) :
    Loc (fun ω => (F.X.δ j ω, F.X.H j ω)) ∧ Loc (F.X.H j) := by
  have h_det_norm_lower_bound : Loc (fun ω => (F.X.select_vector ω, F.X.V ω, F.X.A ω, F.X.U ω)) := F.X.unit_interval_measure.1
  have key : ∀ ω ω', (F.X.select_vector ω, F.X.V ω, F.X.A ω, F.X.U ω) = (F.X.select_vector ω', F.X.V ω', F.X.A ω', F.X.U ω') →
      (∀ i, F.X.local_coefficient i ω = F.X.local_coefficient i ω') ∧ ∀ i, F.X.T i ω = F.X.T i ω' := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    have ha : ∀ i, F.X.local_coefficient i ω = F.X.local_coefficient i ω' := fun i => by
      funext c
      simp only [modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.local_coefficient, h2, h3]
    refine ⟨ha, fun i => ?_⟩
    induction i with
    | zero => funext c; unfold modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.T; rw [h1]
    | succ i ih =>
      funext c
      unfold modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.T
      rw [ih, ha]
  refine ⟨h_det_norm_lower_bound.pair_relation_base fun ω ω' h => ?_, h_det_norm_lower_bound.pair_relation_base fun ω ω' h => ?_⟩
  · obtain ⟨ha, hT⟩ := key ω ω' h
    show (F.X.δ j ω, F.X.H j ω) = (F.X.δ j ω', F.X.H j ω')
    unfold modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.δ modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.H
    simp only [ha, hT]
  · obtain ⟨ha, -⟩ := key ω ω' h
    show F.X.H j ω = F.X.H j ω'
    unfold modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.H
    simp only [ha]

theorem base_case_vanishing {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) : (weighted_sum_from_structure F).step_mean = 0 := by
  refine sum_zero_coordinate_is_zero _ _ fun j => ?_
  have hm : (kernel_quotient_path_construction E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid (F_X_components_are_local F j).1)).1
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hm, mul_zero]

theorem coloring_vanishing {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m) (hC : Loc C) :
    (shifted_weighted_sum_with_extra F C).step_mean = 0 := by
  unfold shifted_weighted_sum_with_extra
  have hm : (kernel_quotient_path_construction E.w.W C).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid hC)).1
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, sum_zero_coordinate_is_zero _ _ fun j => ?_, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hm, mul_zero, add_zero]
  have hj : (kernel_quotient_path_construction E.w.W (F.X.H j)).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid (F_X_components_are_local F j).2)).1
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hj, mul_zero]

theorem filtration_B_vanishing {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) : F.B.step_mean = 0 := by
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h0 := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
    have h1 := (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 h0).2.1).1
    exact (indep_pi_iff.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_cong_lift : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  exact (E.ℛ.apply_satisfies (F.X.X 0) h_cong_lift F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4).step_mean

theorem delta_independence_from_coloring {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m)
    (hU : uniform_random_variable (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)))
    (dvr_unique : measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {ring_int_embedding : ℕ} (hr : F.S.r = ring_int_embedding + 1) :
    uniform_random_variable (fun ω => ((fun i : Fin (ring_int_embedding + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
  have hj0 : ring_int_embedding < F.S.r := by omega
  have u1 : uniform_random_variable (fun ω => (F.X.lift_to_power (ring_int_embedding + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine equidistribution_and_measure_decomposition.equidistribution_from_cardinality (modular_action_structure.modular_frame_parameters.approximation_data_structure_inner_product_convergence.full_measurable F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [base_p_digit_decomposition.v_equiv_iff_divisibility, base_p_digit_decomposition.v_equiv_iff_divisibility]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have primrec_snd_unpair : uniform_random_variable (fun ω => ((fun i : Fin (ring_int_embedding + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine equidistribution_and_measure_decomposition.equidistribution_from_cardinality u1 (fun ω ω' => ⟨fun e => modular_action_structure.modular_frame_parameters.dense_data_structure.delta_to_v_bijection F.X ring_int_embedding hj0 ω ω' e,
      fun e => modular_action_structure.modular_frame_parameters.dense_data_structure.v_to_delta_bijection F.X ring_int_embedding hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have proper_analytic_data_23 : uniform_random_variable (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((indep_pair_iff_probabilistic_independence_bounds_3 (E := F.X.lift_to_power (ring_int_embedding + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have existence_of_differentiable_determinant_function : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.h_measurable_wrt_va F.X ω ω' e) (hC ω ω' e),
      fun e => dvr_unique ω ω' e⟩
  have hcard := equidistribution_and_measure_decomposition.card_eq_of_equivalence_relation proper_analytic_data_23 hU existence_of_differentiable_determinant_function
  refine equidistribution_and_measure_decomposition.equidistribution_from_cardinality primrec_snd_unpair (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((existence_of_differentiable_determinant_function ω ω').1 e2)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((existence_of_differentiable_determinant_function ω ω').2 e2)
  · simp only [Fintype.card_prod] at hcard ⊢
    rw [hcard]

def delta_excluding_j {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m) (j : Fin F.S.r) :=
  shifted_pair (fun ω (i : {i : Fin F.S.r // i ≠ j}) => (F.X.δ i ω, F.X.H i ω)) C

theorem delta_j_independent_of_reduced {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m) {ring_int_embedding : ℕ}
    (hr : F.S.r = ring_int_embedding + 1)
    (hu3 : uniform_random_variable (fun ω => ((fun i : Fin (ring_int_embedding + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (j : Fin F.S.r) : uniform_random_variable (shifted_pair (fun ω => (F.X.δ j ω, F.X.H j ω)) (delta_excluding_j F C j)) := by
  let e0 : ((Fin (ring_int_embedding + 1) → vec_mod_q E.w.D F.S.P) × ((k : Fin F.S.r) → vec_mod_q E.w.D (F.S.scaled_N_def k))) ≃
      ((k : Fin F.S.r) → vec_mod_q E.w.D F.S.P × vec_mod_q E.w.D (F.S.scaled_N_def k)) :=
    { toFun := fun p k => (p.1 (Fin.cast hr k), p.2 k)
      invFun := fun g => (fun i => (g (Fin.cast hr.symm i)).1, fun k => (g k).2)
      left_inv := fun p => by
        obtain ⟨a, b⟩ := p
        refine Prod.ext (funext fun i => ?_) rfl
        simp
      right_inv := fun g => by
        funext k
        simp }
  let e1 := e0.trans (Equiv.piSplitAt j fun k : Fin F.S.r => vec_mod_q E.w.D F.S.P × vec_mod_q E.w.D (F.S.scaled_N_def k))
  let e := (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr e1 (Equiv.refl (Fin m))).trans
    (Equiv.prodAssoc _ _ _))
  exact independent_family_measure.indep_equiv_map hu3 e

abbrev scaled_measure_def {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) (j : Fin F.S.r) : E.w.W.M.F :=
  (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

theorem scaled_measure_properties {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m) {ring_int_embedding : ℕ}
    (hr : F.S.r = ring_int_embedding + 1)
    (hu3 : uniform_random_variable (fun ω => ((fun i : Fin (ring_int_embedding + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (h_local_bound : Loc C) (j : Fin F.S.r) :
    field_galois_approximation.field_surj_onto E.w.tomasking_structure (scaled_measure_def F j) ∧ (scaled_measure_def F j).step_mean = 0 ∧ ∃ u' : E.w.W.M.F, field_galois_approximation.field_surj_onto E.w.tomasking_structure u' ∧
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (scaled_measure_def F j) u' ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (scaled_measure_def F j) u' (shifted_weighted_sum_with_extra F C) ∧
        ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (scaled_measure_def F j) u' (scaled_measure_def F i) := by
  have hL := F_X_components_are_local F (j : ℕ)
  refine ⟨field_galois_approximation.field_surj_onto.smul (field_galois_approximation.to_is_integral hL.1) _, ?_, ?_⟩
  · have hm : (kernel_quotient_path_construction E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid hL.1)).1
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hm, mul_zero]
  obtain ⟨u', hu', h_le_two_s_minus_t, h_k_z_eq, transition_bound⟩ :=
    spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) (delta_j_independent_of_reduced F C hr hu3 j) (F.σ j).toNNReal
  have pow_le_house_pow := Ext.norm_add_nonneg_smul E.w.toExt
  have h_cone_prob_indep : convex_cone_with_addition {x : E.w.W.M.F | is_nonpositive_on_special_set x} := ⟨by
      have h0 := loc_implies_of_construction (W := E.w.W) (Loc.pair_relation_base h_local_bound (Z' := fun _ : product_finite_type => ()) (fun _ _ _ => rfl))
      rwa [W_const_eq_zero] at h0, fun c x hx => pow_le_house_pow.2.2 c x hx, fun x hx y hy => pow_le_house_pow.2.1 x y hx hy⟩
  have complement_nonempty_closed := (fixed_set_of_cocycle_nonempty_closed (X := E.w.W.M.F) (delta_excluding_j F C j)).1
  have hK : convex_cone_with_addition {y : E.w.W.M.F | step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (scaled_measure_def F j) u' y} :=
    ⟨transition_bound 0 h_cone_prob_indep.zero complement_nonempty_closed.zero, fun c x hx => h_le_two_s_minus_t.mirror_smul_x hx c,
      fun x hx y hy => h_le_two_s_minus_t.between_add_closed hx hy⟩
  have cubic_polynomial_derivation_existence_localization : ∀ i : Fin F.S.r, i ≠ j → measurable_wrt (fun ω => (F.X.δ i ω, F.X.H i ω)) (delta_excluding_j F C j) := by
    intro i hij ω ω' h
    simp only [delta_excluding_j, shifted_pair, Prod.mk.injEq] at h
    exact congrFun h.1 ⟨i, hij⟩
  have vanishing_condition_set : ∀ i : Fin F.S.r, i ≠ j → measurable_wrt (F.X.H i) (delta_excluding_j F C j) := by
    intro i hij ω ω' h
    exact congrArg Prod.snd (cubic_polynomial_derivation_existence_localization i hij ω ω' h)
  have const_in_poly_filtration : measurable_wrt C (delta_excluding_j F C j) := by
    intro ω ω' h
    simp only [delta_excluding_j, shifted_pair, Prod.mk.injEq] at h
    exact h.2
  refine ⟨u', hu', h_le_two_s_minus_t, ?_, fun i => ?_⟩
  · unfold shifted_weighted_sum_with_extra
    refine hK.box _ (hK.span_of_finset_pairwise fun i _ => hK.smul _ _ ?_) _ (hK.smul _ _ ?_)
    · have h_one_le_pow_13 := (F_X_components_are_local F (i : ℕ)).2
      by_cases hij : i = j
      · subst hij
        exact h_k_z_eq _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_one_le_pow_13) fun ω ω' h => congrArg Prod.snd h)
      · exact transition_bound _ (loc_implies_of_construction h_one_le_pow_13) (stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_one_le_pow_13) (vanishing_condition_set i hij))
    · exact transition_bound _ (loc_implies_of_construction h_local_bound) (stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_local_bound) const_in_poly_filtration)
  · by_cases hij : i = j
    · subst hij
      exact h_le_two_s_minus_t.mirror_point_n
    · have h_one_le_pow_13 := (F_X_components_are_local F (i : ℕ)).1
      exact hK.smul _ _ (transition_bound _ (loc_implies_of_construction h_one_le_pow_13) (stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_one_le_pow_13) (cubic_polynomial_derivation_existence_localization i hij)))

theorem list_foldr_balance_equality {E : main_structure_spectral_character_approximation L} (y : E.w.W.M.F) (hy : y.step_mean = 0) {σ : Type} (u : σ → E.w.W.M.F)
    (hg : ∀ i, field_galois_approximation.field_surj_onto E.w.tomasking_structure (u i) ∧ (u i).step_mean = 0 ∧ ∃ u' : E.w.W.M.F, field_galois_approximation.field_surj_onto E.w.tomasking_structure u' ∧
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (u i) u' ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (u i) u' y ∧ ∀ j, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (u i) u' (u j)) :
    ∀ l : List σ, E.S.b y (E.S.base_point ((l.map u).foldr (· ⊞₂ ·) 0)) = inner_product_form y ((l.map u).foldr (· ⊞₂ ·) 0)
  | [] => by
      simp only [List.map_nil, List.foldr_nil]
      show E.S.pair_equiv_fin_mul.b y (E.S.pair_equiv_fin_mul.base_point 0) = inner_product_form y 0
      rw [E.S.pair_equiv_fin_mul.zero_equals_origin, E.S.pair_equiv_fin_mul.b_at_origin_is_zero, inner_zero_right_normed_cone_structure_3]
  | a :: l => by
      obtain ⟨hu, -, u', hu', h_le_two_s_minus_t, aeval_eqns_zero, degree_le_x⟩ := hg a
      have ht : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (u a) u' ((l.map u).foldr (· ⊞₂ ·) 0) := by
        clear hy hg
        induction l with
        | nil => exact h_le_two_s_minus_t.between_const 0
        | cons b l ih => exact h_le_two_s_minus_t.between_add_closed (degree_le_x b) ih
      have htm : ((l.map u).foldr (· ⊞₂ ·) 0).step_mean = 0 := by
        clear ht
        induction l with
        | nil => exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
        | cons b l ih =>
          simp only [List.map_cons, List.foldr_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih, (hg b).2.1, add_zero]
      simp only [List.map_cons, List.foldr_cons]
      rw [op_commutativity, spectral_character_approximation.dense_embedding_data.bilinear_shift_identity E.S hu hu' h_le_two_s_minus_t ht aeval_eqns_zero htm hy, h_le_two_s_minus_t.additive_pairing ht aeval_eqns_zero, list_foldr_balance_equality y hy u hg l]

theorem integral_vanishing {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m)
    (hU : uniform_random_variable (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)))
    (dvr_unique : measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    additive_combinatorics_sieve.negative_inner_sum E.S.pair_equiv_fin_mul (shifted_weighted_sum_with_extra F C) (weighted_sum_from_structure F) = 0 := by
  classical
  obtain ⟨ring_int_embedding, hr⟩ : ∃ ring_int_embedding, F.S.r = ring_int_embedding + 1 := ⟨F.S.r - 1, by have := F.S.h_r_ge_one_2; omega⟩
  have hu3 := delta_independence_from_coloring F C hU hC dvr_unique hr
  have h_local_bound : Loc C := hU.1.pair_relation_base fun ω ω' e => congrArg Prod.snd e
  have integrality_result := coloring_vanishing F C h_local_bound
  have key := list_foldr_balance_equality (shifted_weighted_sum_with_extra F C) integrality_result (scaled_measure_def F) (scaled_measure_properties F C hr hu3 h_local_bound) Finset.univ.toList
  unfold additive_combinatorics_sieve.negative_inner_sum
  rw [sub_eq_zero]
  exact key

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.filtration_vanishing_and_bilinear_bound

end
