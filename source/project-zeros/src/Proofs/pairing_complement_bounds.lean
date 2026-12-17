module

public import Proofs.convex_set_binary_op

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution

open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem indep_pairing_swap_eq {Δ Θ : Type} {Z : product_finite_type → Δ} {Z' : product_finite_type → Θ} (h : Indep Z Z') {y : W.M.F}
    (hy : stabilizer_of_coloring Z y) :
    inner_product_form y (kernel_quotient_path_construction W (shifted_pair Z Z')) = inner_product_form y (kernel_quotient_path_construction W Z) := by
  rw [(indep_pair_map_add_and_orthogonal h).1, normed_smul_metric_space.op_commutativity, normed_smul_metric_space.inner_symm_normed_cone_structure,
    indep_boxplus_cancels h.symm (loc_implies_of_construction h.2.1) (W_Z_satisfies_predicate h.2.1) (W_Z_satisfies_predicate h.1) hy, normed_smul_metric_space.inner_symm_normed_cone_structure]

theorem cone_image_coverage {a c : (product_finite_type → Γ) → W.M.F} (ha : eqv_and_measurable_structure a) (hc : eqv_and_measurable_structure c) (flat : Le c c)
    (compl : ∀ E, uniform_random_variable E → a E ⊞₂ c E = kernel_quotient_path_construction W E) {E E' : product_finite_type → Γ} (hE : uniform_random_variable (shifted_pair E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, stabilizer_of_coloring E v → normed_smul_metric_space.valid_params_probabilistic_independence_bounds (a E') a' v) ∧
      (∀ x, stabilizer_of_coloring E' x → is_nonpositive_on_special_set x → inner_product_form x (kernel_quotient_path_construction W E') ≤ inner_product_form x (a E') + inner_product_form x (c E') → normed_smul_metric_space.valid_params_probabilistic_independence_bounds (a E') a' x) ∧
      ∀ b, stabilizer_of_coloring (fun ω => E ω + E' ω) b → is_nonpositive_on_special_set b →
        inner_product_form b (kernel_quotient_path_construction W fun ω => E ω + E' ω) ≤ inner_product_form b (c fun ω => E ω + E' ω) → normed_smul_metric_space.valid_params_probabilistic_independence_bounds (a E') a' b := by
  have u1 := indep_fst hE
  have primrec_snd_unpair := pair_independent_snd hE
  have ind := joint_valid_implies_independent hE
  have indicator_threshold_def := (joint_valid_implies_independent (pairwise_indep_sum_left hE)).symm
  have h_pair_indep := joint_valid_implies_independent (pairwise_indep_sum hE)
  obtain ⟨B, hB, -⟩ := uniform_random_variable.indep_implies_exists_basis hE (Z := fun _ : product_finite_type => ()) (by
    obtain ⟨I, hI⟩ := hE.1
    exact indep_of_disjoint_index_sets (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  obtain ⟨B₁, hB₁, h_twisted_steps_2⟩ := uniform_random_variable.indep_implies_exists_basis u1 ind
  obtain ⟨B₂, hB₂, h_scalar_commutes⟩ := uniform_random_variable.indep_implies_exists_basis primrec_snd_unpair (Indep.symm ind)
  obtain ⟨B₃, h_b3_exists, he_witness⟩ := uniform_random_variable.indep_implies_exists_basis primrec_snd_unpair (Indep.symm indicator_threshold_def)
  obtain ⟨B₄, h_b4_exists, h_indep_block_3⟩ := uniform_random_variable.indep_implies_exists_basis u1 h_pair_indep
  have main_upper_bound_expression := W_Z_satisfies_predicate (W := W) u1.1
  have h_finite_place_log := loc_implies_of_construction (W := W) u1.1
  have h_stabilizer_implies_pull : ∀ {y : W.M.F} {Δ : Type} {Z : product_finite_type → Δ}, stabilizer_of_coloring Z y → measurable_wrt Z (shifted_pair E E') → B.is_pull_family y :=
    fun hy one_point_weighted_sum_probabilistic_independence_bounds => stabilizer_of_coloring.on (stabilizer_of_coloring.mono hy one_point_weighted_sum_probabilistic_independence_bounds) hB.ge
  have fst : measurable_wrt E (shifted_pair E E') := fun _ _ => congrArg Prod.fst
  have snd : measurable_wrt E' (shifted_pair E E') := fun _ _ => congrArg Prod.snd
  have zero : ∀ {B' : partition_block} {Δ : Type} {Z : product_finite_type → Δ} {x y : W.M.F}, B'.Is Z → is_nonpositive_on_special_set x → stabilizer_of_coloring Z x →
      partition_block.twisted_all_steps_in_complement W B' y → normed_smul_metric_space.inner_product_form y x = 0 := fun one_point_weighted_sum_probabilistic_independence_bounds hx fx hy =>
    (normed_smul_metric_space.inner_symm_normed_cone_structure _ _).trans (inner_orthogonal_complement_zero hx (stabilizer_of_coloring.on fx one_point_weighted_sum_probabilistic_independence_bounds.ge) hy)
  set witt_index_inr_inr_inr_inl := normed_smul_metric_space.box (kernel_quotient_path_construction W E) (c E') with hxc
  have top : normed_smul_metric_space.box (a E') witt_index_inr_inr_inr_inl = partition_block.top W B := by
    have h₁ := (dist_add_complement_eq h_finite_place_log (stabilizer_of_coloring.on main_upper_bound_expression hB₁.ge)
      (stabilizer_of_coloring.sqrt_2 (hc.eqv.span_implies primrec_snd_unpair) h_twisted_steps_2) (stabilizer_of_coloring.sqrt_2 (ha.eqv.span_implies primrec_snd_unpair) h_twisted_steps_2)).2
    rw [partition_block.Is.top hB, (indep_pair_map_add_and_orthogonal ind).1, ← compl E' primrec_snd_unpair, hxc,
      normed_smul_metric_space.op_commutativity, ← h₁, normed_smul_metric_space.op_commutativity (c E')]
  have cm := swap_sum_components ⟨ha.apply_satisfies E' primrec_snd_unpair, h_stabilizer_implies_pull (ha.eqv.span_implies primrec_snd_unpair) snd⟩
    ⟨norm_add_span_complement h_finite_place_log (stabilizer_of_coloring.on main_upper_bound_expression hB₁.ge) (stabilizer_of_coloring.sqrt_2 (hc.eqv.span_implies primrec_snd_unpair) h_twisted_steps_2)
      (hc.apply_satisfies E' primrec_snd_unpair), (bounded_fixed_set_nonempty_closed B).1.box _ (h_stabilizer_implies_pull main_upper_bound_expression fst) _ (h_stabilizer_implies_pull (hc.eqv.span_implies primrec_snd_unpair) snd)⟩ top
  refine ⟨_, cm.1, fun v boolean_component_weight => ?_, fun x hx iterate_99 hle => ?_, fun b hb nb hle => ?_⟩
  · rw [← cm.1.witness_equivalence_under_condition, cm.2.2.2 v (h_stabilizer_implies_pull boolean_component_weight fst), partition_block.Is.top hB, indep_pairing_swap_eq ind boolean_component_weight]
    linarith [zero hB₂ (ha.apply_satisfies E' primrec_snd_unpair) (ha.eqv.span_implies primrec_snd_unpair) (stabilizer_of_coloring.sqrt_2 boolean_component_weight h_scalar_commutes),
      zero hB₂ (hc.apply_satisfies E' primrec_snd_unpair) (hc.eqv.span_implies primrec_snd_unpair) (stabilizer_of_coloring.sqrt_2 boolean_component_weight h_scalar_commutes), normed_smul_metric_space.additive_pairing v (kernel_quotient_path_construction W E) (c E')]
  · rw [← cm.1.witness_equivalence_under_condition, cm.2.2.2 x (h_stabilizer_implies_pull hx snd), partition_block.Is.top hB,
      W_eq_of_mutual_equiv (Z' := shifted_pair E' E) (fun _ _ e => by simp_all) (fun _ _ e => by simp_all),
      indep_pairing_swap_eq ind.symm hx]
    linarith [zero hB₁ h_finite_place_log main_upper_bound_expression (stabilizer_of_coloring.sqrt_2 hx h_twisted_steps_2), normed_smul_metric_space.additive_pairing x (kernel_quotient_path_construction W E) (c E')]
  · have hu := h_stabilizer_implies_pull hb fun _ _ => congrArg fun z : Γ × Γ => z.1 + z.2
    have assoc := (dist_add_complement_eq (hc.apply_satisfies E' primrec_snd_unpair) (stabilizer_of_coloring.on (hc.eqv.span_implies primrec_snd_unpair) hB₂.ge)
      (stabilizer_of_coloring.sqrt_2 (hc.eqv.span_implies u1) h_scalar_commutes) (stabilizer_of_coloring.sqrt_2 (ha.eqv.span_implies u1) h_scalar_commutes)).2
    have split : witt_index_inr_inr_inr_inl = normed_smul_metric_space.box (a E) (normed_smul_metric_space.box (c fun ω => E ω + E' ω) (c E')) := by
      rw [flat E E' hE, hxc, ← compl E u1, normed_smul_metric_space.op_commutativity (a E),
        normed_smul_metric_space.op_commutativity (normed_smul_metric_space.box (c E) (a E)), normed_smul_metric_space.op_commutativity (a E), normed_smul_metric_space.op_commutativity (c E) (c E'),
        assoc]
    rw [← cm.1.witness_equivalence_under_condition, cm.2.2.2 b hu, partition_block.Is.top hB,
      W_eq_of_mutual_equiv (Z' := shifted_pair (fun ω => E ω + E' ω) E')
        (fun _ _ e => by
          simp only [shifted_pair, Prod.mk.injEq] at e ⊢
          exact ⟨by rw [e.2] at e; exact add_right_cancel e.1, e.2⟩)
        (fun _ _ e => by simp_all [shifted_pair]),
      indep_pairing_swap_eq indicator_threshold_def hb, ← hxc, split]
    linarith [zero h_b3_exists (ha.apply_satisfies E' primrec_snd_unpair) (ha.eqv.span_implies primrec_snd_unpair) (stabilizer_of_coloring.sqrt_2 hb he_witness),
      zero h_b3_exists (hc.apply_satisfies E' primrec_snd_unpair) (hc.eqv.span_implies primrec_snd_unpair) (stabilizer_of_coloring.sqrt_2 hb he_witness),
      zero h_b4_exists (ha.apply_satisfies E u1) (ha.eqv.span_implies u1) (stabilizer_of_coloring.sqrt_2 hb h_indep_block_3),
      normed_smul_metric_space.additive_pairing b (a E) (normed_smul_metric_space.box (c fun ω => E ω + E' ω) (c E')),
      normed_smul_metric_space.additive_pairing b (c fun ω => E ω + E' ω) (c E')]

theorem nested_pairing_identity {a c x b : (product_finite_type → Γ) → W.M.F} (ha : eqv_and_measurable_structure a) (hc : eqv_and_measurable_structure c) (hx : eqv_and_measurable_structure x) (hb : eqv_and_measurable_structure b)
    (hxb : eqv_and_measurable_structure fun E => x E ⊞₂ b E) (flat : Le c c) (h_le_refl_2 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, uniform_random_variable E → x (fun ω => -E ω) = x E) (compl : ∀ E, uniform_random_variable E → a E ⊞₂ c E = kernel_quotient_path_construction W E)
    (add : ∀ E, uniform_random_variable E → inner_product_form (x E) (kernel_quotient_path_construction W E) ≤ inner_product_form (x E) (a E) + inner_product_form (x E) (c E))
    (disjoint_spans_preserved : ∀ E, uniform_random_variable E → inner_product_form (b E) (kernel_quotient_path_construction W E) ≤ inner_product_form (b E) (c E)) (ϱ : ℝ≥0) {E E' : product_finite_type → Γ}
    (hE : uniform_random_variable (shifted_pair E E')) :
    preserves_truncation E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', top_relation, p₁, p₂, p₃⟩ := cone_image_coverage ha hc flat compl hE
  have v₁ := indep_fst hE
  have v₂ := pair_independent_snd hE
  have v₃ := pair_independent_snd (pairwise_indep_sum hE)
  have i₁ := joint_valid_implies_independent (pairwise_indep_sum hE)
  have i₂ := joint_valid_implies_independent (pairwise_indep_sum_left hE)
  set T : product_finite_type → Γ := fun ω => E ω + E' ω with hT
  have fa := (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) E').1.smul ϱ _ (ha.eqv.span_implies v₂)
  have re : (x E' ⊞₂ ϱ • a E') ⊞₂ (x T ⊞₂ b T) = (x E' ⊞₂ (x T ⊞₂ b T)) ⊞₂ ϱ • a E' := by
    rw [op_commutativity, (dist_add_indep_eq i₂.symm (hxb.apply_satisfies _ v₃) (hxb.eqv.span_implies v₃) (hx.eqv.span_implies v₂) fa).2,
      op_commutativity _ (x E')]
  have conditional_select : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (a E') a' (x E' ⊞₂ (x T ⊞₂ b T)) := by
    rw [(dist_add_indep_eq i₂ (hx.apply_satisfies _ v₂) (hx.eqv.span_implies v₂) (hx.eqv.span_implies v₃) (hb.eqv.span_implies v₃)).2,
      op_commutativity (x E'), h_le_refl_2 E E' hE]
    exact normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box top_relation (normed_smul_metric_space.valid_params_probabilistic_independence_bounds.box top_relation (p₁ _ (hx.eqv.span_implies v₁))
      (p₂ _ (hx.eqv.span_implies v₂) (hx.apply_satisfies _ v₂) (add _ v₂)))
      (p₃ _ (hb.eqv.span_implies v₃) (hb.apply_satisfies _ v₃) (disjoint_spans_preserved _ v₃))
  have sh : x E' ⊞₂ (x T ⊞₂ b T) = x E ⊞₂ (x T ⊞₂ b T) := by
    simpa only [hT, neg_add_cancel_left, neg E v₁] using
      le (fun ω => -E ω) T (indep_equiv_map (pairwise_indep_sum hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
  have K := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) E
  rw [preserves_truncation, projection_depends_only_on_inner_products K.1 K.2 (z' := x E) fun v boolean_component_weight => ?_]
  · exact proj_of_mem_eq_self (K.1.closed_convex_cone_implies_closed_convex_nonempty K.2) (hx.eqv.span_implies v₁)
  rw [re, inner_symm_normed_cone_structure, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul top_relation ϱ) (conditional_select.relation_smul_left ϱ) ((p₁ v boolean_component_weight).relation_smul_left ϱ), sh,
    inner_symm_normed_cone_structure v, inner_symm_normed_cone_structure v, inner_indep_families_zero (joint_valid_implies_independent hE).symm ((ha.apply_satisfies _ v₂).smul ϱ) fa boolean_component_weight, add_zero,
    op_commutativity, indep_boxplus_cancels i₁.symm (hxb.apply_satisfies _ v₃) (hxb.eqv.span_implies v₃) (hx.eqv.span_implies v₁) boolean_component_weight]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
