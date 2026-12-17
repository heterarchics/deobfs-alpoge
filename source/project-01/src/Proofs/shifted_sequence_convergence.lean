module

public import Proofs.zmod_multilinear_form

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
open normed_smul_metric_space katet_metric_space

section Seq
variable {Γ : Type} [Fintype Γ]
def shifted_sequence_property_multilinear_form_constructions (E : ℕ → product_finite_type → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), proper_analytic_action_data fun ω α => E (i α) ω
variable {E : ℕ → product_finite_type → Γ} (hE : shifted_sequence_property_multilinear_form_constructions E)
include hE
theorem shifted_sequence_property_multilinear_form_constructions.computable_pair_computable_function_closure_5_2 {a b : ℕ} (h : a ≠ b) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (E a) (E b)) :=
  measurable_comp_equiv (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
theorem shifted_sequence_property_multilinear_form_constructions.shift_equivalence_existence : ∃ g, moving_independent_sequence (E 0) (fun i => E (i + 1)) g := by
  choose g hg using fun i : ℕ =>
    exists_equiv_of_measurable (hE.computable_pair_computable_function_closure_5_2 (a := 0) (b := 1) (by simp)) (hE.computable_pair_computable_function_closure_5_2 (a := 0) (b := i + 1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (indep_swap_pair (E := fun α : Fin (i + 2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq

section cone_truncation_and_extension
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
theorem shifted_sequence_property_multilinear_form_constructions.equivariant_limit_convergence {E : ℕ → product_finite_type → Γ} (hE : shifted_sequence_property_multilinear_form_constructions E) {z : (product_finite_type → Γ) → (product_finite_type → Γ) → W.M.F}
    (hz : ∀ (g : equiv_relabeling_as_monodromy_matrix) L L', proper_analytic_action_data (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 L L') → g • z L L' = z (loc_rename g L) (loc_rename g L')) :
    Tendsto (d_minus fun i => z (E 0) (E (i + 1))) atTop (𝓝 (proj_onto_config_range (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.shift_equivalence_existence
  have height_zero_one_bound := hE.computable_pair_computable_function_closure_5_2 (a := 0) (b := 1) (by simp)
  have fix : stabilizer_of_fixed_point (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (E 0) (E (0 + 1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ height_zero_one_bound, show loc_rename g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show loc_rename g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (moving_independent_avg_convergence hg fix).2
  simp only [hz _ _ _ height_zero_one_bound, hg.keep] at this
  exact this.congr fun N => well_defined_ae fun i _ => congrArg _ (hg.move i)
def convolution_smoothing (c : ℝ≥0) (y : (product_finite_type → Γ) → W.M.F) (L L' : product_finite_type → Γ) : W.M.F := y L' ⊞₂ c • algebraic_zeros_property W fun ω => L ω + L' ω
theorem convolution_equivariance_multilinear_form_constructions_2 {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : equiv_relabeling_as_monodromy_matrix) (L L' : product_finite_type → Γ) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    g • convolution_smoothing c y L L' = convolution_smoothing c y (loc_rename g L) (loc_rename g L') := by
  rw [convolution_smoothing, smul_add_2, smul_comm, hy g _ (indep_of_pair_snd h), group_action_on g (indep_of_pair_snd (pointwise_sum_is_sum_free h)).1]
  rfl
theorem shifted_sequence_property_multilinear_form_constructions.smoothed_sequence_convergence {E : ℕ → product_finite_type → Γ} (hE : shifted_sequence_property_multilinear_form_constructions E) {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) :
    Tendsto (d_minus fun i => convolution_smoothing c y (E 0) (E (i + 1))) atTop (𝓝 (closed_under W c y (E 0))) := by
  rw [equals_shift hy c (hE.computable_pair_computable_function_closure_5_2 (a := 0) (b := 1) (by simp))]
  exact hE.equivariant_limit_convergence (convolution_equivariance_multilinear_form_constructions_2 hy c)
end cone_truncation_and_extension

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
theorem digit_map_zero_at_zero : zmod_digit_extraction p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [zmod_digit_extraction]
theorem digit_map_one_at_one : zmod_digit_extraction p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  simp [zmod_digit_extraction, ZMod.val_one]
def two_linear_forms_mf (D : dense_data_structure W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : product_finite_type → ZMod (p ^ n)) : W.M.F :=
  multilinear_form_from_zmod_data D β (zmod_pow_equiv_fin_arrow_zmod p n ∘ L') ⊞₂ multilinear_form_from_zmod_data D (fun _ _ => c) fun ω => zmod_pow_equiv_fin_arrow_zmod p n (L ω) + zmod_pow_equiv_fin_arrow_zmod p n (L' ω)

variable [W.IsDense] (D : dense_data_structure W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, measurable_bdd_above_condition p (β i))
omit [W.IsDense] in
theorem multivariate_unit_transfer {L L' : product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (zmod_pow_equiv_fin_arrow_zmod p n ∘ L) (zmod_pow_equiv_fin_arrow_zmod p n ∘ L')) := measurable_comp_equiv h ((zmod_pow_equiv_fin_arrow_zmod p n).prodCongr (zmod_pow_equiv_fin_arrow_zmod p n))
omit [W.IsDense] in
theorem eq_multilinear_form_constructions (β : ℕ → ℝ → ℝ≥0) (L : product_finite_type → ZMod (p ^ n)) : multilinear_form_from_zmod_data D β (zmod_pow_equiv_fin_arrow_zmod p n ∘ L) = digit_weighted_sum D n β L := by
  rw [multilinear_form_from_zmod_data, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
theorem two_linear_forms_mf_decomposed (β : ℕ → ℝ → ℝ≥0) (L L' : product_finite_type → ZMod (p ^ n)) : two_linear_forms_mf D c β L L' =
    box_finset_sum (Finset.range n) (fun i => D.convolution_identity_D (β i) (zmod_digit_extraction p i ∘ L')) ⊞₂
      box_finset_sum (Finset.range n) fun i => D.convolution_identity_D (fun _ => c) fun ω => zmod_digit_extraction p i (L ω) + zmod_digit_extraction p i (L' ω) := by
  rw [two_linear_forms_mf, eq_multilinear_form_constructions]
  exact congrArg _ (multilinear_form_eq_sum_over_range D fun _ => rfl)
include hβ
theorem mf_equivariant_under_scaling (g : equiv_relabeling_as_monodromy_matrix) (L L' : product_finite_type → ZMod (p ^ n)) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    g • two_linear_forms_mf D c β L L' = two_linear_forms_mf D c β (loc_rename g L) (loc_rename g L') := by
  rw [two_linear_forms_mf, smul_add_2]
  exact congrArg₂ _ ((multilinear_form_satisfies_property D hβ).eqv g _ (indep_of_pair_snd (multivariate_unit_transfer h)))
    ((multilinear_form_satisfies_property D fun _ => measurable_bdd_above_condition.const c).eqv g _ (indep_of_pair_snd (pointwise_sum_is_sum_free (multivariate_unit_transfer h))))
theorem mf_projection_identity {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_kernel_cond : ∀ i μ, β i μ ≤ ϱ) {L L' : product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    proj_onto_config_range L (two_linear_forms_mf D c β L L') = digit_weighted_sum D n ((fun _ _ => c) ⊓ β) L := by
  rw [← eq_multilinear_form_constructions, ← boxsum_meet_identity D hβ (fun _ => measurable_bdd_above_condition.const c) h0 h_kernel_cond (multivariate_unit_transfer h)]
  exact barycenter_well_defined (fun _ _ e => (zmod_pow_equiv_fin_arrow_zmod p n).injective e) (fun _ _ e => congrArg (zmod_pow_equiv_fin_arrow_zmod p n) e) _

theorem pair_bound_step (hp : 3 ≤ p) {x : reduction_structure_residue_map_module_structure W (n + 1)} (hx : Eqv x)
    (of_target : ∀ L, proper_analytic_action_data L → witt_congruence_pair (taylor_expand_map W (n + 1) L) (x L) (digit_weighted_sum D (n + 1) β L)) {L L' : product_finite_type → ZMod (p ^ (n + 1))}
    (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) : witt_congruence_pair (m_f_from_family W (n + 1) ![L, L']) (convolution_smoothing c x L L') (two_linear_forms_mf D c β L L') := by
  have hE : proper_analytic_action_data fun ω α => ![L, L'] α ω := by
    convert measurable_comp_equiv h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := indep_of_pair_snd (pointwise_sum_is_sum_free h)
  have e₀ : linear_map_preserves_reduction (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [linear_map_preserves_reduction]
  have e₁ : linear_map_preserves_reduction (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [linear_map_preserves_reduction]
  have := fin2_decompose (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => measurable_bdd_above_condition.const c⟩) ![x L', c • algebraic_zeros_property W fun ω => L ω + L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.holds_operator_norm_indicator_properties (indep_of_pair_snd h), e₁.symm ▸ (config_range_nonempty_closed _).1.smul c _ (satisfies_probabilistic_independence_bounds_2 hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ of_target L' (indep_of_pair_snd h), e₁.symm ▸ shifted_equality_implies_parallel (t := 0) ?_⟩) hp
  · rw [finsum_fin_two, finsum_fin_two] at this
    have d₀ : ∀ i, mod_p_truncated_combination i (!![0, 1; 1, 1] 0) ![L, L'] = zmod_digit_extraction p i ∘ L' := fun i => by
      funext ω
      simp [mod_p_truncated_combination, linear_map_preserves_reduction, digit_map_zero_at_zero, digit_map_one_at_one]
    have d₁ : ∀ i, mod_p_truncated_combination i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => zmod_digit_extraction p i (L ω) + zmod_digit_extraction p i (L' ω) := fun i => by
      funext ω
      simp [mod_p_truncated_combination, linear_map_preserves_reduction, digit_map_one_at_one]
    simp only [d₀, d₁] at this
    rw [two_linear_forms_mf_decomposed]
    exact this
  · have const : (fun _ _ => c : ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (c • algebraic_zeros_property W _) ⊞₂ _ = digit_weighted_sum D _ (fun _ _ => c) _ ⊞₂ _
    rw [const, (weighted_measure_linearity (γ := fun _ => 1) (fun _ => measurable_bdd_above_condition.const 1) hβ c hS).2.1, weighted_measure_ones_equals_plain hS]

omit [W.IsDense] in
theorem mf_domination_transfer {Ξ h_dense_subspace : W.M.F} (H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {L L' : product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L'))
    (lift_preserves : ∀ i < n, ∀ y, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p i ∘ L) (zmod_digit_extraction p i ∘ L')) y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (two_linear_forms_mf D c β L L') := by
  have cone := (level_set_is_cone W.mass H_dominates_image).cone
  have bool_generator : ∀ i < n, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p i ∘ L) (zmod_digit_extraction p i ∘ L')) := fun i hi => indep_pair_iff_probabilistic_independence_bounds_2.2
    ⟨(indep_of_pair_fst h).comp (digit_map_injective hi), (indep_of_pair_snd h).comp (digit_map_injective hi),
      (pair_indep_of_joint_measurable h).mono (fun _ _ e => congrArg (zmod_digit_extraction p i) e) fun _ _ e => congrArg (zmod_digit_extraction p i) e⟩
  rw [two_linear_forms_mf_decomposed]
  refine cone.box _ (cone.box_finset_sum fun i hi => ?_) _ (cone.box_finset_sum fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact lift_preserves i hi _ (((D.eqv _ (hβ i)).holds_operator_norm_indicator_properties (indep_of_pair_snd (bool_generator i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact lift_preserves i hi _ (((D.eqv _ (measurable_bdd_above_condition.const c)).holds_operator_norm_indicator_properties (indep_of_pair_snd (pointwise_sum_is_sum_free (bool_generator i hi)))).mono
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem distance_reduction_single_slice {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : stabilizer_of_fixed_point (E a) x) (hy : stabilizer_of_fixed_point (E a) y) :
    transport_cost_probabilistic_independence_bounds (m_f_from_family W n E) x y = transport_cost_probabilistic_independence_bounds (taylor_expand_map W n (E a)) x y := by
  obtain ⟨bool_generator, ind⟩ := indep_pi_family_iff.1 hE
  have basic : ∀ α, is_nonpositive_on_special_set (taylor_expand_map W n (E α)) ∧ stabilizer_of_fixed_point (E α) (taylor_expand_map W n (E α)) := fun α => by
    obtain ⟨Z, -, morphism_evaluation_at_points⟩ := integer_module_rank_bound Unit (bool_generator α).1
    obtain ⟨B, hB, -⟩ := (bool_generator α).indep_exists_block morphism_evaluation_at_points.symm
    exact (base_and_box_sum_properties (D := D) (bool_generator α) hB).2.1
  obtain ⟨𝒦, flat, mem, phi_satisfies_property⟩ := exists_convex_set_containing_family ind basic
  rw [m_f_from_family, ← Finset.insert_erase (Finset.mem_univ a), finset_barycenter_insert flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine indep_meet_join_left_absorb (indep_swap_pair hE a).symm (phi_satisfies_property _ ((convex_set_implies_closed_under_op flat).box_finset_sum fun α _ => mem α))
    ((config_range_nonempty_closed _).1.box_finset_sum fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩

theorem digit_value (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_kernel_cond : ∀ i μ, β i μ ≤ ϱ) {x : reduction_structure_residue_map_module_structure W (n + 1)} (hx : Eqv x)
    (of_target : ∀ L, proper_analytic_action_data L → witt_congruence_pair (taylor_expand_map W (n + 1) L) (x L) (digit_weighted_sum D (n + 1) β L))
    {E : ℕ → product_finite_type → ZMod (p ^ (n + 1))} (hE : shifted_sequence_property_multilinear_form_constructions E) :
    hermitian_norm (closed_under W c x (E 0)) ^ 2 +
      transport_cost_probabilistic_independence_bounds (taylor_expand_map W (n + 1) (E 0)) (closed_under W c x (E 0)) (digit_weighted_sum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        hermitian_norm (digit_weighted_sum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have height_zero_one_bound := hE.computable_pair_computable_function_closure_5_2 (a := 0) (b := 1) (by simp)
  have lim := hE.equivariant_limit_convergence (mf_equivariant_under_scaling D c hβ)
  rw [mf_projection_identity D c hβ h0 h_kernel_cond height_zero_one_bound] at lim
  refine martingale_limit_inequality (hE.smoothed_sequence_convergence hx c) lim fun N => ?_
  have hN : proper_analytic_action_data fun ω (α : Fin (N + 2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, morphism_evaluation_at_points⟩ := integer_module_rank_bound Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.indep_exists_block morphism_evaluation_at_points.symm
  obtain ⟨h_dense_subspace, H_dominates_image, -, -, -, lift_preserves⟩ := existence_of_dual_with_bounded_properties (W := W) (E := fun α : Fin (N + 2) => E α) hN hB
  refine ⟨_, h_dense_subspace, H_dominates_image, fun i hi => ⟨?_, ?_⟩, (distance_reduction_single_slice D hN 0 ((is_equivariant hx c).holds_operator_norm_indicator_properties (indep_of_pair_fst height_zero_one_bound))
    ((weighted_measure_well_defined fun i => (measurable_bdd_above_condition.const c).min (hβ i).1).eqv.holds_operator_norm_indicator_properties (indep_of_pair_fst height_zero_one_bound))).ge⟩
  · exact mf_domination_transfer D c hβ H_dominates_image (hE.computable_pair_computable_function_closure_5_2 (by simp)) fun m hm y hy => lift_preserves m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i + 1, by omega⟩))
  · have h := hE.computable_pair_computable_function_closure_5_2 (a := 0) (b := i + 1) (by simp)
    let ι : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix : ∀ z : (product_finite_type → ZMod (p ^ (n + 1))) → (product_finite_type → ZMod (p ^ (n + 1))) → W.M.F,
        (∀ (g : equiv_relabeling_as_monodromy_matrix) L L', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L') → g • z L L' = z (loc_rename g L) (loc_rename g L')) →
        stabilizer_of_fixed_point (fun ω b => E (ι b) ω) (z (E 0) (E (i + 1))) := fun z hz g e => by
      rw [hz g _ _ h, show loc_rename g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show loc_rename g (E (i + 1)) = E (i + 1) from congrArg (fun f ω => f ω 1) e]
    refine (equivalence_invariant_under_embedding (E := fun α : Fin (N + 2) => E α) hN ι (fix _ (convolution_equivariance_multilinear_form_constructions_2 hx c)) (fix _ (mf_equivariant_under_scaling D c hβ))).2 ?_
    convert pair_bound_step D c hβ hp hx of_target h using 2
    funext b
    fin_cases b <;> rfl

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
