module

public import Proofs.unipotent_transvection_swap
public import Proofs.modular_pair_constructions
public import Proofs.lift_decomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ}

theorem teichmuller_lift_coeq (c : ZMod p) : tensor_decomposition_constrained p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have hc : c.val < p ^ (j + 1) :=
    (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [tensor_decomposition_constrained, ZMod.val_cast_of_lt hc, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem teichmuller_lift_one_modular_pair_constructions_3 : tensor_decomposition_constrained p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  have e : (((1 : ZMod p).val : ℕ) : ZMod (p ^ (j + 1))) = 1 := by rw [ZMod.val_one, Nat.cast_one]
  rw [← e, teichmuller_lift_coeq]
theorem coeff_map_additive (a b : finsupp_zmod_p_pow p j) : reduce_mod_p_probabilistic_independence_bounds_3 (a + b) = reduce_mod_p_probabilistic_independence_bounds_3 a + reduce_mod_p_probabilistic_independence_bounds_3 b := by
  exact Finsupp.ext fun l => digit_zero_additive_probabilistic_independence_bounds_3 (a l) (b l)
theorem coeff_map_smul_scaled_grid_lattice (c : ZMod (p ^ (j + 1))) (a : finsupp_zmod_p_pow p j) : reduce_mod_p_probabilistic_independence_bounds_3 (c • a) = tensor_decomposition_constrained p 0 c • reduce_mod_p_probabilistic_independence_bounds_3 a := by
  exact Finsupp.ext fun l => digit_zero_multiplicative_probabilistic_independence_bounds_3 c (a l)
theorem independence_of_family_from_finset (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g a), reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g b)] := by
  obtain ⟨sc_iterate_predicate, -, hb, -⟩ := exists_surjective_renaming_reduction (p := p) (n := j)
  have := (single_independent (p := p) h).map' (sc_iterate_predicate g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, coeff_of_single]
theorem endo_coeff_nonzero (g : transfer_structure_congruence p j) (a : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g a) ≠ 0 := by
  simpa using (independence_of_family_from_finset g (a := a) (b := a + 1) (by omega)).ne_zero 0
omit [Fact p.Prime] in
theorem teichmuller_span_membership {g : transfer_structure_congruence p j} {a b : ℕ} {x : finsupp_zmod_p_pow p j} (h : x ∈ multiplicative_submultiplicative g {a, b}) :
    measurable_wrt (lift_to_zmod_p_pow x) (shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g a)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g b))) := by
  simp only [multiplicative_submultiplicative, Finset.coe_pair, Set.image_pair] at h
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h
  intro ω ω' e
  have e₁ : lift_to_zmod_p_pow (no_bad_pair_up_to_r g a) ω = lift_to_zmod_p_pow (no_bad_pair_up_to_r g a) ω' := congrArg Prod.fst e
  have e₂ : lift_to_zmod_p_pow (no_bad_pair_up_to_r g b) ω = lift_to_zmod_p_pow (no_bad_pair_up_to_r g b) ω' := congrArg Prod.snd e
  simp only [lift_to_zmod_p_pow, binary_form_additive, eval_smul_probabilistic_independence_bounds_3] at e₁ e₂ ⊢
  rw [e₁, e₂]
abbrev color_branch_selection (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def transition_matrix_p_j (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, color_branch_selection j (6 : ZMod p); 1, color_branch_selection j (2 : ZMod p)]
theorem unit_difference_teichmuller (h : valid_params_probabilistic_independence_bounds p η l) : IsUnit (color_branch_selection j (6 : ZMod p) - color_branch_selection j (2 : ZMod p)) := by
  rw [isUnit_iff_coeff_zero_ne]
  intro z
  have e := digit_zero_additive_probabilistic_independence_bounds_3 (p := p) (color_branch_selection j (6 : ZMod p) - color_branch_selection j (2 : ZMod p)) (color_branch_selection j (2 : ZMod p))
  rw [sub_add_cancel, z, zero_add, teichmuller_lift_coeq, teichmuller_lift_coeq] at e
  exact four_ne_zero_mod_p h (by linear_combination e)
theorem unit_under_hypothesis (h : valid_params_probabilistic_independence_bounds p η l) : IsUnit (transition_matrix_p_j p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, transition_matrix_p_j, Matrix.det_fin_two_of]
  convert (unit_difference_teichmuller (j := j) h).neg using 1
  ring
structure Base (g : transfer_structure_congruence p j) : Prop where
  base_case_implies_step : no_bad_pair_up_to_r g 0 + color_branch_selection j (6 : ZMod p) • no_bad_pair_up_to_r g 1 = single_finsupp_probabilistic_independence_bounds 0
  two : no_bad_pair_up_to_r g 0 + color_branch_selection j (2 : ZMod p) • no_bad_pair_up_to_r g 1 = single_finsupp_probabilistic_independence_bounds 1
  sp : multiplicative_submultiplicative g {0, 1} = multiplicative_submultiplicative 1 {0, 1}

theorem exists_base_element_modular_pair_constructions_3 (h : valid_params_probabilistic_independence_bounds p η l) : ∃ g : transfer_structure_congruence p j, Base g := by
  obtain ⟨u, hu⟩ := unit_difference_teichmuller (j := j) h
  set main_result_9 := color_branch_selection j (6 : ZMod p)
  set c2 := color_branch_selection j (2 : ZMod p)
  obtain ⟨Y, h_diff_at_4⟩ : ∃ Y : finsupp_zmod_p_pow p j, Y = (↑u⁻¹ : ZMod (p ^ (j + 1))) • (single_finsupp_probabilistic_independence_bounds 0 - single_finsupp_probabilistic_independence_bounds 1) := ⟨_, rfl⟩
  have hY : (main_result_9 - c2) • Y = single_finsupp_probabilistic_independence_bounds 0 - single_finsupp_probabilistic_independence_bounds 1 := by rw [h_diff_at_4, smul_smul, ← hu, Units.mul_inv, one_smul]
  have nonzero_weight_existence_main_implication_chains_2 := sub_add_cancel (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j) (main_result_9 • Y)
  have e2 : single_finsupp_probabilistic_independence_bounds 0 - main_result_9 • Y + c2 • Y = single_finsupp_probabilistic_independence_bounds 1 := by linear_combination (norm := module) -hY
  have w : LinearIndependent (ZMod p)
      ![reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 - main_result_9 • Y + main_result_9 • Y), reduce_mod_p_probabilistic_independence_bounds_3 (single_finsupp_probabilistic_independence_bounds 0 - main_result_9 • Y + c2 • Y)] := by
    rw [nonzero_weight_existence_main_implication_chains_2, e2, coeff_of_single, coeff_of_single]; exact single_independent zero_ne_one
  rw [coeff_map_additive, coeff_map_additive, coeff_map_smul_scaled_grid_lattice, coeff_map_smul_scaled_grid_lattice, teichmuller_lift_coeq, teichmuller_lift_coeq] at w
  obtain ⟨g, g_at_base, g1⟩ := digit_extraction_teichmuller_units.linear_indep_extends_to_pair (a := single_finsupp_probabilistic_independence_bounds 0 - main_result_9 • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1)
      (d := 2)).1
      (by simpa using w)).1
  have e0 : single_finsupp_probabilistic_independence_bounds 0 ∈ multiplicative_submultiplicative (1 : transfer_structure_congruence p j) {0, 1} := mem_supported_iff_support_subset 1 (by simp)
  have e1 : single_finsupp_probabilistic_independence_bounds 1 ∈ multiplicative_submultiplicative (1 : transfer_structure_congruence p j) {0, 1} := mem_supported_iff_support_subset 1 (by simp)
  have eval_option_bound : Y ∈ multiplicative_submultiplicative (1 : transfer_structure_congruence p j) {0, 1} := h_diff_at_4 ▸ Submodule.smul_mem _ _ (sub_mem e0 e1)
  have e6_weight_finset : no_bad_pair_up_to_r g 0 + main_result_9 • no_bad_pair_up_to_r g 1 = single_finsupp_probabilistic_independence_bounds 0 := by rw [g_at_base, g1]; exact nonzero_weight_existence_main_implication_chains_2
  have s2 : no_bad_pair_up_to_r g 0 + c2 • no_bad_pair_up_to_r g 1 = single_finsupp_probabilistic_independence_bounds 1 := by rw [g_at_base, g1]; exact e2
  have m : ∀ c, no_bad_pair_up_to_r g 0 + c • no_bad_pair_up_to_r g 1 ∈ multiplicative_submultiplicative g {0, 1} := fun c =>
    add_mem (mem_supported_iff_support_subset g (by simp)) (Submodule.smul_mem _ c (mem_supported_iff_support_subset g (by simp)))
  refine ⟨g, e6_weight_finset, s2, span_mutual_containment_equality ?_ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  · exact ⟨g_at_base ▸ sub_mem e0 (Submodule.smul_mem _ _ eval_option_bound), g1 ▸ eval_option_bound⟩
  · exact ⟨by show single_finsupp_probabilistic_independence_bounds 0 ∈ multiplicative_submultiplicative g {0, 1}; rw [← e6_weight_finset]; exact m _,
      by show single_finsupp_probabilistic_independence_bounds 1 ∈ multiplicative_submultiplicative g {0, 1}; rw [← s2]; exact m _⟩
namespace Base
variable {g : transfer_structure_congruence p j} (hg : Base g)
include hg
theorem base_eval_zero_modular_base_evaluations_3 : modular_function_lifted_from_index p j 0 = fun ω => lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0) ω + color_branch_selection j (6 : ZMod p) * lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1) ω := by
  funext ω
  show lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0) ω = _
  rw [← hg.base_case_implies_step]
  simp only [lift_to_zmod_p_pow, binary_form_additive, eval_smul_probabilistic_independence_bounds_3]
theorem base_eval_one_modular_base_evaluations_3 : modular_function_lifted_from_index p j 1 = fun ω => lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0) ω + color_branch_selection j (2 : ZMod p) * lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1) ω := by
  funext ω
  show lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 1) ω = _
  rw [← hg.two]
  simp only [lift_to_zmod_p_pow, binary_form_additive, eval_smul_probabilistic_independence_bounds_3]
theorem base_zero_as : integral_step_def (transition_matrix_p_j p j 0) ![lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0), lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)] = modular_function_lifted_from_index p j 0 := by
  rw [hg.base_eval_zero_modular_base_evaluations_3]
  funext ω
  simp [integral_step_def, transition_matrix_p_j, Fin.sum_univ_two]
theorem base_one_as : integral_step_def (transition_matrix_p_j p j 1) ![lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0), lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)] = modular_function_lifted_from_index p j 1 := by
  rw [hg.base_eval_one_modular_base_evaluations_3]
  funext ω
  simp [integral_step_def, transition_matrix_p_j, Fin.sum_univ_two]
theorem pair_relation_base : measurable_wrt (shifted_pair (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1))) (case_q_with_r_or_x p j 0 1) := by
  have m : ∀ l ∈ ({0, 1} : Finset ℕ), no_bad_pair_up_to_r g l ∈ multiplicative_submultiplicative (1 : transfer_structure_congruence p j) {0, 1} := fun l hl =>
    hg.sp ▸ mem_supported_iff_support_subset g hl
  intro ω ω' e
  exact Prod.ext (teichmuller_span_membership (m 0 (by simp)) ω ω' e) (teichmuller_span_membership (m 1 (by simp)) ω ω' e)
theorem at_six : one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g 0)) (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  have e := congrArg reduce_mod_p_probabilistic_independence_bounds_3 hg.base_case_implies_step
  have d : tensor_decomposition_constrained p 0 (color_branch_selection j (6 : ZMod p)) = 6 := teichmuller_lift_coeq _
  rw [coeff_map_additive, coeff_map_smul_scaled_grid_lattice, d, coeff_of_single] at e
  exact e
theorem at_two_modular_base_evaluations : one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g 0)) (reduce_mod_p_probabilistic_independence_bounds_3 (no_bad_pair_up_to_r g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  have e := congrArg reduce_mod_p_probabilistic_independence_bounds_3 hg.two
  have d : tensor_decomposition_constrained p 0 (color_branch_selection j (2 : ZMod p)) = 2 := teichmuller_lift_coeq _
  rw [coeff_map_additive, coeff_map_smul_scaled_grid_lattice, d, coeff_of_single] at e
  exact e
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem assoc_triple_swap {a : product_finite_type → Γ} {b : product_finite_type → Δ} {c : product_finite_type → Θ} (h : uniform_random_variable (shifted_pair (shifted_pair a b) c)) :
    uniform_random_variable (shifted_pair b (shifted_pair a c)) := by
  exact bijective_map_preserves_independent h (((Equiv.prodComm Γ Δ).prodCongr (Equiv.refl Θ)).trans
    (Equiv.prodAssoc Δ Γ Θ)).bijective
theorem convolution_shift_lemma [W.IsDense] [AddCommGroup Γ] {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • kernel_quotient_path_construction W E) {L A : product_finite_type → Γ} {Y : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair (shifted_pair L Y) A))
    {y : W.M.F}
    (hN : is_nonpositive_on_special_set y) (hy : stabilizer_of_coloring Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • kernel_quotient_path_construction W A = (y ⊞₂ x L) ⊞₂ ϱ • kernel_quotient_path_construction W A := by
  obtain ⟨indep_pair_witness, pi_pow_mem_A, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  have hL := (indep_pair_iff_probabilistic_independence_bounds_3.1 indep_pair_witness).1
  have indep_mono : Indep L A := i.mono (indep_left L Y) fun _ _ e => e
  have iY := (indep_pair_iff_probabilistic_independence_bounds_3.1 (assoc_triple_swap h)).2.2
  have spec_inclusion_localization : stabilizer_of_coloring (shifted_pair L A) (ϱ • kernel_quotient_path_construction W A) :=
    ((fixed_set_of_cocycle_nonempty_closed A).1.smul ϱ _ (W_Z_satisfies_predicate pi_pow_mem_A.1)).mono (indep_right L A)
  rw [← (dist_add_indep_eq iY hN hy ((hx.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (pairwise_indep_sum (indep_pair_iff_probabilistic_independence_bounds_3.2
      ⟨hL, pi_pow_mem_A, indep_mono⟩))).1).mono fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e) spec_inclusion_localization).2,
    ← (dist_add_indep_eq iY hN hy ((hx.span_implies hL).mono (indep_left L A)) spec_inclusion_localization).2,
    (le_implies_shift_invariance hx hle hL indep_mono fun a => a : x (fun ω => L ω + A ω) ⊞₂ _ = _)]

private theorem shift_invariance_private [W.IsDense] {x y : (product_finite_type → ZMod (p ^ (j + 1))) → W.M.F} {ϱ : ℝ≥0}
    (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (lx : Le x fun E => ϱ • kernel_quotient_path_construction W E) (ly : Le y fun E => ϱ • kernel_quotient_path_construction W E)
    {E₁ E₂ A : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair (shifted_pair E₁ E₂) A)) {τ : equiv_relabeling_as_monodromy_matrix}
    (t₁ : loc_action τ E₁ = fun ω => E₁ ω + A ω) (t₂ : loc_action τ E₂ = E₂) (exponential_map_definition : loc_action τ A = A)
    (v : OnePoint (ZMod p)) :
    τ • (approximation_step_frobenius_approximation_convergence x y E₁ E₂ v ⊞₂ ϱ • kernel_quotient_path_construction W A) = approximation_step_frobenius_approximation_convergence x y E₁ E₂ v ⊞₂ ϱ • kernel_quotient_path_construction W A := by
  obtain ⟨u, pi_pow_mem_A, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  obtain ⟨l, c, -⟩ := single_update_comb_eq (p := p) u v
  obtain ⟨h_basis_ext_2, theta_function_evaluation_at_scaled_point, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 l
  rw [smul_add_distributive, smul_comm τ ϱ, W_equivariance τ pi_pow_mem_A.1, exponential_map_definition, approximation_step_frobenius_approximation_convergence, smul_add_distributive, hx.eqv τ _ h_basis_ext_2, hy.eqv τ _ theta_function_evaluation_at_scaled_point]
  cases v with
  | infty =>
    erw [t₁, t₂]
    exact convolution_shift_lemma hy.eqv ly hE (hx.apply_satisfies _ h_basis_ext_2) (hx.eqv.span_implies h_basis_ext_2)
  | coe s =>
    have t : loc_action τ (one_point_linear_combo (p := p) E₁ E₂ s) = fun ω => one_point_linear_combo (p := p) E₁ E₂ s ω + A ω :=
      funext fun ω => by
        have a : E₁ (τ.1.symm ω) = E₁ ω + A ω := congrFun t₁ ω
        have b : E₂ (τ.1.symm ω) = E₂ ω := congrFun t₂ ω
        show E₁ (τ.1.symm ω) + _ * E₂ (τ.1.symm ω) = E₁ ω + _ * E₂ ω + A ω
        rw [a, b]
        ring
    rw [t, show loc_action τ (one_point_swap_combo (p := p) E₁ E₂ s) = _ from t₂, op_commutativity (x _), op_commutativity (x _)]
    exact convolution_shift_lemma hx.eqv lx (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨l, pi_pow_mem_A, i.mono c fun _ _ e => e⟩)
      (hy.apply_satisfies _ theta_function_evaluation_at_scaled_point) (hy.eqv.span_implies theta_function_evaluation_at_scaled_point)
end Shift

variable {D : dense_data_structure W} {G : modular_function_space W j}
structure step_function_structure_matrix_step_filtration_foundations (O : valuation_lift_structure D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : stabilizer_of_coloring (case_q_with_r_or_x p j 0 1) u
  lift_eval_on_single : eventually_approximation_probabilistic_independence_bounds G 1 (sum_single_finsupp {0, 1} c) u
  to_onnf_abbrev : O.to_onnf_abbrev u = c • (O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂
    (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  Z_satisfies_relation : corner_distance_structure (binary_split_indicator W j) u (sup_value D η l j c a (modular_function_lifted_from_index p j 0) ⊞₂ sup_value D η l j c a' (modular_function_lifted_from_index p j 1))
  shift : ∃ τ : equiv_relabeling_as_monodromy_matrix, loc_action τ (modular_function_lifted_from_index p j 0) = (fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j 2 ω) ∧
    loc_action τ (modular_function_lifted_from_index p j 1) = (fun ω => modular_function_lifted_from_index p j 1 ω + modular_function_lifted_from_index p j 2 ω) ∧ loc_action τ (modular_function_lifted_from_index p j 2) = modular_function_lifted_from_index p j 2 ∧
    τ • (c • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2) ⊞₂ u) = c • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2) ⊞₂ u

theorem triple_independence : uniform_random_variable (shifted_pair (case_q_with_r_or_x p j 0 1) (modular_function_lifted_from_index p j 2)) := by
  exact ((distinct_cosets_dependence_pair (p := p) (j := j) zero_ne_one).shifted_pair (coset_membership_single_index 2)
    (by simp [pair_index_finset, encoding_injective_modular_pair_constructions])).unit_interval_measure
variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem growth_of_distinct_indices (g : transfer_structure_congruence p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (no_bad_pair_up_to_r g a) ⊞₂ O.G' (no_bad_pair_up_to_r g b) = O.to_onnf_abbrev (lift_to_module_element G g {a, b}) := by
  rw [lift_to_module_element, finset_sum_pair hab,
    O.O_map_add h hG (valuation_lift_structure.G_up_lift h hG g a).above_mem_C (valuation_lift_structure.G_up_lift h hG g b).above_mem_C]
variable {O}
theorem to_multilinear_map {modular_pair_construction h_pair_function : ℝ → ℝ≥0} (hb : main_structural_condition p η l modular_pair_construction h_pair_function) {S : Set ℝ} (hS : MeasurableSet S)
    {x : modular_function_space W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : transfer_structure_congruence p j} (hg : Base g) :
    step_function_structure_matrix_step_filtration_foundations O (scaled_cardinality p l) (S.indicator modular_pair_construction) (S.indicator h_pair_function) (fibonacci_map_zmod_p p (small_primes_finset p)
      (approximation_step_frobenius_approximation_convergence x (fun E => l.toNNReal • G.up (j + 1) E) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1))) (6 : ZMod p)) := by
  have hE := partition_preserves_property g zero_ne_one
  have hy := O.lift_zero_scalar h hG l.toNNReal
  obtain ⟨h_gaussian_step, block_determinant_construction, h_indep_pair_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (triple_independence (p := p) (j := j))
  have ind := h_indep_pair_bound.mono hg.pair_relation_base fun _ _ e => e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine stabilizer_of_coloring.mono (fun σ hσ => ?_) hg.pair_relation_base
    rw [sum_map_equivariance]
    exact congrArg (fibonacci_map_zmod_p p (small_primes_finset p) · _) (funext fun v =>
      (binary_op_additivity hx.output_satisfies.eqv hy.output_satisfies.eqv (single_update_comb_eq hE v).1).mono (single_update_comb_eq hE v).2.1 σ hσ)
  ·
    have fib := eventually_approximation_probabilistic_independence_bounds.support_pair h hG (g := g) (small_primes_finset p)
      (fun v _ => (hx.lift_pair_decomposition h hG g v).1) (6 : ZMod p)
    refine relation_transfer_across_spans h hG hg.sp ?_
    convert fib using 1
    rw [finset_pair_indicator_decomposition zero_ne_one, Finset.sum_const, scaled_cardinality, card_of_eq_three h]
    ext i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, NNReal.coe_mul,
      NNReal.coe_natCast, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  ·
    rw [hx.lift_finset_sum_decomposition h hG g (small_primes_finset p) (6 : ZMod p),
      hb.to_multilinear_map _ O.Z _ _ (independence_of_family_from_finset g zero_ne_one) S hS, hg.at_six, hg.at_two_modular_base_evaluations,
      growth_of_distinct_indices O h hG g zero_ne_one, span_equality_implies_invariant_equality h hG g 1 {0, 1} {0, 1} hg.sp,
      ← growth_of_distinct_indices O h hG 1 zero_ne_one]
    rfl
  ·
    have n₁ := (hx.lift_cardinality_bound h hG hE (small_primes_finset p) (card_of_eq_three h).ge (six_not_in_special_set_modular_pair_constructions_3 h)).1
    rw [hb.bit_decode D h hS _ hE, multilinear_form_from_evaluations, finset_sum_split_two] at n₁
    have n₂ := unit_matrix_convolution_bound D (le_trans (by norm_num) h.prime_bound_2) hE (unit_under_hypothesis (j := j) h)
      (γ := piecewise_weight_coefficient η l j (scaled_cardinality p l) (S.indicator modular_pair_construction))
      (γ' := piecewise_weight_coefficient η l j (scaled_cardinality p l) (S.indicator h_pair_function))
      (fun i => weighted_function_satisfies_condition (hb.hp.pred_dom_indicator hS) i)
      (fun i => weighted_function_satisfies_condition (hb.hm.pred_dom_indicator hS) i)
    rw [hg.base_zero_as, hg.base_one_as] at n₂
    simp only [transition_matrix_p_j, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      teichmuller_lift_one_modular_pair_constructions_3, teichmuller_lift_coeq] at n₂
    have h_not_in_ideal_3 : binary_split_indicator W j = weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0)) ⊞₂ weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)) := by
      have e := (invertible_matrix_invariance (W := W) (pairwise_distinct_preserved_under_swap hE) (transition_matrix_p_j p j) (unit_under_hypothesis (j := j) h)).1
      have row : (fun α => integral_step_def (transition_matrix_p_j p j α) ![lift_to_zmod_p_pow (no_bad_pair_up_to_r g 0), lift_to_zmod_p_pow (no_bad_pair_up_to_r g 1)]) =
          ![modular_function_lifted_from_index p j 0, modular_function_lifted_from_index p j 1] := by
        funext α
        fin_cases α
        exacts [hg.base_zero_as, hg.base_one_as]
      rw [row, multilinear_form_from_evaluations, multilinear_form_from_evaluations, finset_sum_split_two, finset_sum_split_two] at e
      exact e
    rw [h_not_in_ideal_3]
    exact distance_triangle n₁ (approximation_symmetry n₂)
  ·
    let τ : equiv_relabeling_as_monodromy_matrix := density_x _ even_embedding (rel_update p j (a := 0) (b := 2) (c := 1) (d := 2) (by omega))
    have act : ∀ a : finsupp_zmod_p_pow p j, loc_action τ (lift_to_zmod_p_pow a) = fun ω => lift_to_zmod_p_pow a ω + (a 0 + a 1) * modular_function_lifted_from_index p j 2 ω :=
      fun a => by
        rw [map_commutes_with_apply, unipotent_transvection_action]
        funext ω
        simp only [modular_function_lifted_from_index, lift_to_zmod_p_pow, binary_form_additive, eval_smul_probabilistic_independence_bounds_3]
        ring
    have h_diff_is_unit := unit_difference_teichmuller (j := j) h
    have h_coord_height := congrArg (fun v : finsupp_zmod_p_pow p j => v 0 + v 1) hg.base_case_implies_step
    have k₂ := congrArg (fun v : finsupp_zmod_p_pow p j => v 0 + v 1) hg.two
    generalize color_branch_selection j (6 : ZMod p) = main_result_9 at h_coord_height h_diff_is_unit
    generalize color_branch_selection j (2 : ZMod p) = c2 at k₂ h_diff_is_unit
    simp at h_coord_height k₂
    have S1 : no_bad_pair_up_to_r g 1 0 + no_bad_pair_up_to_r g 1 1 = 0 := h_diff_is_unit.mul_right_eq_zero.1 (by linear_combination h_coord_height - k₂)
    have S0 : no_bad_pair_up_to_r g 0 0 + no_bad_pair_up_to_r g 0 1 = 1 := by linear_combination k₂ - c2 * S1
    have t₂ : loc_action τ (modular_function_lifted_from_index p j 2) = modular_function_lifted_from_index p j 2 := by rw [act]; funext; simp
    refine ⟨τ, by rw [act]; funext; simp, by rw [act]; funext; simp, t₂, ?_⟩
    have K : fibonacci_map_zmod_p p (small_primes_finset p) (fun _ => l.toNNReal • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2)) (6 : ZMod p) =
        scaled_cardinality p l • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2) := by
      let B := mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) 2
      have top : B.top W = kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2) := (is_property_of_construction 1 2).top
      have := sum_add_smul_eq p ((small_primes_finset p).map (onepoint_embedding_zmodp_to_k p)) (fun _ => (0 : W.M.F))
        (onepoint_embedding_zmodp_to_k p ((6 : ZMod p) : OnePoint (ZMod p))) B.top_relation (fun _ _ => (relation_set_nonempty B.top_relation).zero)
        (fun _ => l.toNNReal)
      rw [sum_zero_probabilistic_independence_bounds, midpoint_zero_left, Finset.sum_const, Finset.card_map, nsmul_eq_mul, top] at this
      simp only [midpoint_zero_left] at this
      exact this
    have box := hx.lift_independent_sum_split h hG hE (small_primes_finset p) ind (fun _ => l.toNNReal • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2))
      (fun _ _ => (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate block_determinant_construction.1)) (6 : ZMod p)
    rw [K] at box
    rw [op_commutativity (scaled_cardinality p l • _), ← box, sum_map_equivariance]
    exact congrArg (fibonacci_map_zmod_p p (small_primes_finset p) · _) (funext (shift_invariance_private hx.output_satisfies hy.output_satisfies hx.le hy.le
      (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, block_determinant_construction, ind⟩) (by rw [act, S0]; funext; simp)
      (by rw [act, S1]; funext; simp) t₂))
end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
