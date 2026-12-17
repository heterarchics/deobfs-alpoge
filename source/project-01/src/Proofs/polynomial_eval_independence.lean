module

public import Proofs.conditional_expectation_transfer
public import Proofs.fiber_sum_lipschitz_transfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

section step_function_structure_matrix_step_filtration_foundations
variable (D : dense_data_structure W) {e e' : product_finite_type → ZMod p} {γ γ' : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem nonzero_divisor_has_property (ι : ℕ ↪ ℕ) {d : finsupp_zmod_p p} (hd : d ≠ 0) : proper_analytic_action_data (eval_2 p ι d) :=
  (indep_pi_family_iff.1 (linear_independent_over_ZMod_p_implies_evaluation ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()

private theorem from_quadratic_form_energy_orthogonality (ι : ℕ ↪ ℕ) {u : W.M.F} (hu : pointwise_stabilizer u) : (D.B ι).is_invariant u := by
  refine (D.B ι).nonneg_pairing_implies_invariant (fun d hd => ?_) fun φ hφ => ?_
  · have bool_generator := nonzero_divisor_has_property ι hd
    rw [D.link ι 1 d (measurable_bdd_above_condition.const 1) hd, D.one _ bool_generator, dist_symm_normed_cone_structure,
      (loc_implies_of_map bool_generator.1).inner_prod_null_atom ((satisfies_probabilistic_independence_bounds_2 bool_generator.1).fixes_implies_periodic bool_generator.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep : DependsOn (dual_element_construction ι i φ) (variable_set_upto_n p ι i : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e =>
      funext fun d => eval_depends_on_finite_vars ι d.2.1 e
    let B := partition_block.identity_basis (variable_set_upto_n p ι i)
    have on : B.is_pull_family (algebraic_zeros_property W (dual_element_construction ι i φ)) := (satisfies_probabilistic_independence_bounds_2 ⟨_, dep⟩).on (depends_on_iff_ker_containment.1 dep)
    have neg : B.int_neg_primrec W = indexed_module_construction W (variable_set_upto_n p ι i) := one_smul _ _
    have phi_satisfies_property := (orthogonal_complement_add_preserves_norm B.H_dominates_image ⟨B.phi_satisfies_property.1, B.top_and.1.fixes_implies_periodic⟩ ⟨B.phi_satisfies_property.2, B.top_and.2.fixes_implies_periodic⟩ (loc_implies_of_map ⟨_, dep⟩)
      (partition_block.implies_top_relation on) 1).2
    rw [one_smul] at phi_satisfies_property
    rw [D.support_truncation ι φ i hi hφ.1, ← neg, dist_symm_normed_cone_structure, phi_satisfies_property.inner_prod_null_atom ((ball_nonempty_closed B).1.box _ on _ B.top_and.2).fixes_implies_periodic hu]

omit [W.IsDense] in
private theorem single_zero_single_one_linear_independent :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finsupp_zmod_p p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)

private theorem basis_change_preserves_F (he : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 e e')) : ∃ (g : equiv_relabeling_as_monodromy_matrix) (B : admissible_data_probabilistic_independence_bounds p W.M), B.m = D.m ∧
    (∀ u, pointwise_stabilizer u → B.is_invariant u) ∧ ∀ γ, measurable_bdd_above_condition p γ → ∀ C s, map_fiber_function p C (fun v => D.convolution_identity_D γ (one_point_linear_combination e e' v)) s =
      g • map_fiber_function p C (fun v => B.F γ (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (coeff_in_W_of_sum_mem p 0) (coeff_in_W_of_sum_mem p 1)) := pair_independent.1 (by
    convert well_behaved_via_embedding (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : loc_rename g (coeff_in_W_of_sum_mem p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : loc_rename g (coeff_in_W_of_sum_mem p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.commutator_identity_algebraic_group_decomposition ι, fun u => from_quadratic_form_energy_orthogonality D ι, fun γ hγ C s => ?_⟩
  rw [one_point_group_action_compat]
  refine sum_congr_left (fun v _ => ?_) s
  have line : eval_2 p ι (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = one_point_linear_combination (coeff_in_W_of_sum_mem p 0) (coeff_in_W_of_sum_mem p 1) v := by
    cases v with
    | infty => exact eval_single_basis ι 1
    | coe s => simp only [one_point_linear_evaluation, one_point_linear_combination, form_translation_formula, vandermonde_smul_C, eval_single_basis, ZMod.natCast_zmod_val]; rfl
  have ne : one_point_linear_evaluation p (Finsupp.single 0 1 : finsupp_zmod_p p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [one_point_linear_evaluation]
    | coe s => exact fun h => by simpa [one_point_linear_evaluation] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (indep_pair_iff_probabilistic_independence_bounds_2.1 (single_row_update_preserves_independence hc v).1).1]
  cases v <;> rfl

variable (he : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 e e')) (hγ : measurable_bdd_above_condition p γ) (C : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
include he hγ
theorem squared_integral_representation : hermitian_norm (map_fiber_function p C (fun v => D.convolution_identity_D γ (one_point_linear_combination e e' v)) s) ^ 2 =
    ∫ μ, (variance_integral_representation C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := basis_change_preserves_F D he
  rw [h γ hγ, ← dist_self_eq_norm_sq, smul_invariant_pairing, dist_self_eq_norm_sq, (variance_integral_representation C).choose_spec.2.2 _ B _ _ single_zero_single_one_linear_independent γ hγ, hm]
theorem additive_splitting_for_orthogonal_gamma (hγ' : measurable_bdd_above_condition p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    map_fiber_function p C (fun v => D.convolution_identity_D (γ + γ') (one_point_linear_combination e e' v)) s =
      map_fiber_function p C (fun v => D.convolution_identity_D γ (one_point_linear_combination e e' v)) s ⊞₂ map_fiber_function p C (fun v => D.convolution_identity_D γ' (one_point_linear_combination e e' v)) s := by
  obtain ⟨g, B, -, -, h⟩ := basis_change_preserves_F D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.additive_gamma_splitting single_zero_single_one_linear_independent hγ hγ' h0, smul_add_2]
theorem polynomial_evaluation_has_property : is_nonpositive_on_special_set (map_fiber_function p C (fun v => D.convolution_identity_D γ (one_point_linear_combination e e' v)) s) := by
  classical
  obtain ⟨g, B, -, eval_with_bound, h⟩ := basis_change_preserves_F D he
  rw [h γ hγ]
  refine is_nonpositive_on_special_set.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [sum_empty_eq_zero, inner_zero_right_normed_cone_structure_2]
  have := (B.split_over_sum single_zero_single_one_linear_independent hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [eval_with_bound u hu, B.invariant_set_is_open.cone.zero]) s).2
  rw [sum_singleton_eq_value ha fun v _ ratio_le_sum_cross => ite_eq_right ratio_le_sum_cross, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
theorem evaluation_satisfies_probabilistic_independence_bounds_2 (v : OnePoint (ZMod p)) : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 e e') (D.convolution_identity_D γ (one_point_linear_combination e e' v)) :=
  ((D.eqv γ hγ).holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (single_row_update_preserves_independence he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((single_row_update_preserves_independence he v).2.1 ω ω' h)
omit [W.IsDense] in
theorem polynomial_evaluation_satisfies : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 e e') (map_fiber_function p C (fun v => D.convolution_identity_D γ (one_point_linear_combination e e' v)) s) :=
  (independent_set_nonempty_probabilistic_independence_bounds _).fib C _ s fun v _ => evaluation_satisfies_probabilistic_independence_bounds_2 D he hγ v
theorem binary_op_decomposition_of_evaluations : D.convolution_identity_D γ (one_point_linear_combination e e' s) ⊞₂ D.convolution_identity_D γ (one_point_swap_projection e e' s) = D.convolution_identity_D γ e ⊞₂ D.convolution_identity_D γ e' := by
  cases s with
  | infty => exact add2_comm _ _
  | coe s =>
    simpa only [one_point_linear_combination, one_point_swap_projection, nsmul_eq_mul] using
      Le.approx_nsmul (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end step_function_structure_matrix_step_filtration_foundations

section Frames
variable {n : ℕ}
omit [W.IsDense] in
theorem filtration_structure_probabilistic_independence_bounds.pair_membership_in_k {D : dense_data_structure W} {E₁ E₂ : product_finite_type → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : filtration_structure_probabilistic_independence_bounds D ![E₁, E₂] 𝒦)
    {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) : probabilistic_independence_bounds.digit_weighted_sum D n γ E₁ ∈ 𝒦 ∧ probabilistic_independence_bounds.digit_weighted_sum D n γ E₂ ∈ 𝒦 :=
  ⟨h.digit_weighted_sum hγ 0, h.digit_weighted_sum hγ 1⟩
def one_point_to_matrix_probabilistic_independence_bounds_2 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]
def matrix_weighted_pair_combination (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : product_finite_type → ZMod (p ^ n) :=
  decode_witt_vector_to_tuple (one_point_to_matrix_probabilistic_independence_bounds_2 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem one_point_to_matrix_is_unit (R : Type) [CommRing R] (s : OnePoint (ZMod p)) : IsUnit (one_point_to_matrix_probabilistic_independence_bounds_2 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [one_point_to_matrix_probabilistic_independence_bounds_2]
omit [Fact p.Prime] in
theorem eval_two_components_of_one_point_matrix {R : Type} [CommRing R] (E₁ E₂ : product_finite_type → R) (s : OnePoint (ZMod p)) :
    linear_map_preserves_reduction (one_point_to_matrix_probabilistic_independence_bounds_2 R s 0) ![E₁, E₂] = one_point_linear_combination E₁ E₂ s ∧ linear_map_preserves_reduction (one_point_to_matrix_probabilistic_independence_bounds_2 R s 1) ![E₁, E₂] = one_point_swap_projection E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [linear_map_preserves_reduction, one_point_to_matrix_probabilistic_independence_bounds_2, one_point_linear_combination, one_point_swap_projection]

variable (E₁ E₂ : product_finite_type → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))
private theorem eval_commutes_with_derivative (i : ℕ) (α : Fin 2) :
    mod_p_truncated_combination i (one_point_to_matrix_probabilistic_independence_bounds_2 _ s α) ![E₁, E₂] = linear_map_preserves_reduction (one_point_to_matrix_probabilistic_independence_bounds_2 _ s α) ![zmod_digit_extraction p i ∘ E₁, zmod_digit_extraction p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, mod_p_truncated_combination, linear_map_preserves_reduction, one_point_to_matrix_probabilistic_independence_bounds_2, zero_truncation_is_reduction_mod_p]
theorem commutes_with_derivative_probabilistic_independence_bounds_2 {i : ℕ} (hi : i < n + 1) :
    zmod_digit_extraction p i ∘ matrix_weighted_pair_combination E₁ E₂ s = one_point_linear_combination (zmod_digit_extraction p i ∘ E₁) (zmod_digit_extraction p i ∘ E₂) s := by
  rw [matrix_weighted_pair_combination, truncation_composes_with_decode _ _ hi, eval_commutes_with_derivative, (eval_two_components_of_one_point_matrix _ _ s).1]
omit [Fact p.Prime] in
theorem commutes_with_derivative_probabilistic_independence_bounds_3 (i : ℕ) : zmod_digit_extraction p i ∘ one_point_swap_projection E₁ E₂ s = one_point_swap_projection (zmod_digit_extraction p i ∘ E₁) (zmod_digit_extraction p i ∘ E₂) s := by
  cases s <;> rfl
private theorem pair_decomposition_probabilistic_independence_bounds :
    (fun α => decode_witt_vector_to_tuple (one_point_to_matrix_probabilistic_independence_bounds_2 _ s α) ![E₁, E₂]) = ![matrix_weighted_pair_combination E₁ E₂ s, one_point_swap_projection E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (digit_decomposition_bijective _).1 (funext fun i => ?_)⟩)
  have := truncation_composes_with_decode (one_point_to_matrix_probabilistic_independence_bounds_2 _ s 1) ![E₁, E₂] i.2
  rw [eval_commutes_with_derivative, (eval_two_components_of_one_point_matrix _ _ s).2, ← commutes_with_derivative_probabilistic_independence_bounds_3] at this
  exact congrFun this ω
theorem holds_for_pair_probabilistic_independence_bounds : equivalence_of_kernels ![E₁, E₂] ![matrix_weighted_pair_combination E₁ E₂ s, one_point_swap_projection E₁ E₂ s] :=
  pair_decomposition_probabilistic_independence_bounds E₁ E₂ s ▸ decode_transform_preserves_equivalence _ (one_point_to_matrix_is_unit _ s)

variable {E₁ E₂} {D : dense_data_structure W} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂))
include hE
theorem of_decomposed_pair : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (matrix_weighted_pair_combination E₁ E₂ s) (one_point_swap_projection E₁ E₂ s)) :=
  pair_independent.1 ((holds_for_pair_probabilistic_independence_bounds E₁ E₂ s).bool_generator (pair_independent.2 hE))
theorem of_derivative_pair {i : ℕ} (hi : i < n + 1) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p i ∘ E₁) (zmod_digit_extraction p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  exact indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h₁.comp (digit_map_injective hi), h₂.comp (digit_map_injective hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem convolution_bound_for_pair (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hγ' : ∀ i, measurable_bdd_above_condition p (γ' i))
    {x y : W.M.F} (hx : stabilizer_of_fixed_point (one_point_linear_combination E₁ E₂ s) x) (hy : stabilizer_of_fixed_point (one_point_swap_projection E₁ E₂ s) y)
    (iterate_99 : witt_congruence_pair (taylor_expand_map W _ (one_point_linear_combination E₁ E₂ s)) x (digit_weighted_sum D _ γ (one_point_linear_combination E₁ E₂ s)))
    (ny : witt_congruence_pair (taylor_expand_map W _ (one_point_swap_projection E₁ E₂ s)) y (digit_weighted_sum D _ γ' (one_point_swap_projection E₁ E₂ s))) :
    witt_congruence_pair (m_f_from_family W _ ![E₁, E₂]) (x ⊞₂ y) (digit_weighted_sum D _ γ (matrix_weighted_pair_combination E₁ E₂ s) ⊞₂ digit_weighted_sum D _ γ' (one_point_swap_projection E₁ E₂ s)) := by
  obtain ⟨l₀, l₁⟩ := eval_two_components_of_one_point_matrix E₁ E₂ s
  have := cond_exp_transfer_via_unit_matrix (D := D) (pair_independent.2 hE) (one_point_to_matrix_is_unit _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ iterate_99, l₁ ▸ ny⟩) hp
  rwa [sum_fin_two, sum_fin_two, congrFun (pair_decomposition_probabilistic_independence_bounds E₁ E₂ s) 1] at this
theorem convolution_decomposition_identity_probabilistic_independence_bounds {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bdd_above_condition p (δ i)) :
    digit_weighted_sum D _ δ (matrix_weighted_pair_combination E₁ E₂ s) ⊞₂ digit_weighted_sum D _ δ (one_point_swap_projection E₁ E₂ s) = digit_weighted_sum D _ δ E₁ ⊞₂ digit_weighted_sum D _ δ E₂ := by
  have split : ∀ {L₁ L₂ : product_finite_type → ZMod (p ^ (n + 1))}, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L₁ L₂) → digit_weighted_sum D _ δ L₁ ⊞₂ digit_weighted_sum D _ δ L₂ =
      box_finset_sum (Finset.range (n + 1)) fun i => D.convolution_identity_D (δ i) (zmod_digit_extraction p i ∘ L₁) ⊞₂ D.convolution_identity_D (δ i) (zmod_digit_extraction p i ∘ L₂) := fun hL => by
    obtain ⟨𝒦, h⟩ := filtration_exists D (pair_independent.2 hL)
    exact (h.flat.finsum_distrib (fun i hi => h.convolution_identity_D (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.convolution_identity_D (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (of_decomposed_pair s hE)]
  refine finsum_congr_probabilistic_independence_bounds fun i hi => ?_
  rw [commutes_with_derivative_probabilistic_independence_bounds_2 _ _ _ (Finset.mem_range.1 hi), commutes_with_derivative_probabilistic_independence_bounds_3,
    binary_op_decomposition_of_evaluations D (of_derivative_pair hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames

end entropy_decomposition_determinant.probabilistic_independence_bounds
