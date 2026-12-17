module

public import Proofs.dense_module_evaluation_2

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds (f_map_add B_F_congr_on_Ico f_map_smul f_scalar_invariance is_orthogonal_to_span f_add_indep_swap)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds (nonneg_inner_product_implies_orthogonal measure_complement_ico_zero)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span (is_orthogonal_to_span_generalized)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (Eqv measurable_wrt mutually_independent global_stabilizer convex_cone_with_addition Le)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (approx_shift_invariance eqv_and_measurable_structure full_fold_box_metric_identities vector_disagreement_negligible span_of_finset_pairwise bounded_fixed_set_nonempty_closed)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (conj' relation_invariant_under_group_action_probabilistic_independence_bounds ker_le_of_equiv delta_approx_from_dist_bound one_point_linear_combo character_set_range)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (constant_map_is_equimeasurable norm_sq_W_eq_H probability_x)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (exists_equiv_pair equiv_preserves_valid_config)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (mono)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.is_nonpositive_on_special_set
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.is_nonpositive_on_special_set (g)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.is_nonpositive_on_special_set
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.approx_shift_invariance
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.approx_shift_invariance (box)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.approx_shift_invariance
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Renaming
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Renaming (renaming_fixes_independent_probabilistic_independence_bounds)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Renaming
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.admissible_structure_entropy_decomposition_determinant
export _root_.entropy_decomposition_determinant.admissible_structure_entropy_decomposition_determinant (IsDense)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.admissible_structure_entropy_decomposition_determinant
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space dense_module_embedding

variable {p : ℕ} [Fact p.Prime]

structure dense_data_structure (W : alg_closure_zmod_p_probabilistic_independence_bounds p) where
  convolution_decomposition_under_partition : (ℝ → ℝ≥0) → (saturation_set → ZMod p) → W.M.F
  eqv : ∀ γ, measurable_bdd_above_on_Ico p γ → Eqv (convolution_decomposition_under_partition γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → admissible_data_probabilistic_independence_bounds p W.M
  commutator_identity_algebraic_group_decomposition : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, measurable_bdd_above_on_Ico p γ → d ≠ 0 → (B ι).F γ d = convolution_decomposition_under_partition γ (four_point_cayley_matrix p ι d)
  one : ∀ e, proper_analytic_action_data e → convolution_decomposition_under_partition 1 e = gamma_condition W e
  support_truncation : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = gamma_condition W (dual_element_construction ι i φ) ⊞₂ indexed_module_construction W (character_set_range p ι i)

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p}

private theorem e_power_nonzero (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

private theorem bracket_group_invariant (g : equiv_relabeling_as_monodromy_matrix) (x y : W.M.F) : normed_smul_metric_space.fin_sum_inclusion (g • x) (g • y) = normed_smul_metric_space.fin_sum_inclusion x y :=
  finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation _ (W.log_bound_invariant g Unit) x y

private theorem transitive_action_on_fibers {Γ : Type} [Fintype Γ] {E E' : saturation_set → Γ}
    (h : proper_analytic_action_data E) (h' : proper_analytic_action_data E') : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

private theorem orbit_covers_surjection {E : saturation_set → ZMod p} (hE : proper_analytic_action_data E) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (four_point_cayley_matrix p (.refl ℕ) (e p 0)) = E :=
  transitive_action_on_fibers (dense_module_embedding.nonzero_embedded_is_nonzero (ι := .refl ℕ) (e_power_nonzero 0)) hE

private theorem transformed_filter_eq_moved (D : dense_data_structure W) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (ι : ℕ ↪ ℕ) {d : finsupp_zmod_p p}
    (hd : d ≠ 0) (g : equiv_relabeling_as_monodromy_matrix) :
    D.convolution_decomposition_under_partition γ (loc_action g (four_point_cayley_matrix p ι d)) = ((D.B ι).move g).F γ d := by
  rw [admissible_data_probabilistic_independence_bounds.move_F_action, D.link ι γ d hγ hd, D.eqv γ hγ g _ (dense_module_embedding.nonzero_embedded_is_nonzero hd)]

private theorem transform_of_base_orbit (D : dense_data_structure W) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) {E : saturation_set → ZMod p} {g : equiv_relabeling_as_monodromy_matrix}
    (hg : loc_action g (four_point_cayley_matrix p (.refl ℕ) (e p 0)) = E) :
    D.convolution_decomposition_under_partition γ E = ((D.B (.refl ℕ)).move g).F γ (e p 0) := by
  rw [← hg, transformed_filter_eq_moved D hγ _ (e_power_nonzero 0)]

private theorem dense_orbit_avoidance [admissible_structure_entropy_decomposition_determinant.IsDense W] (D : dense_data_structure W) {ι : ℕ ↪ ℕ} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (hι : ∀ l, trace_JAJA p (ι l) ∉ I) {y : W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) : (D.B ι).is_orthogonal_to_span y := by
  refine admissible_data_probabilistic_independence_bounds.nonneg_inner_product_implies_orthogonal (D.B ι) (fun d hd => ?_) (fun φ hφ => ?_)
  · rw [D.link ι 1 d dense_module_embedding.one_is_unit_mod_p hd, D.one _ (dense_module_embedding.nonzero_embedded_is_nonzero hd), hermitian_trace_form_symmetric]
    exact (inner_disjoint_support_zero (dense_module_embedding.disjoint_image_from_avoidance fun l _ => hι l)
      (constant_map_is_equimeasurable.valid_implies_well_formed _ (dense_module_embedding.nonzero_embedded_is_nonzero hd)) (dense_module_embedding.support_subset_implies_membership subset_rfl) hy).ge
  · obtain ⟨i, hi⟩ := Filter.eventually_atTop.1 hφ.2
    rw [D.support_truncation ι φ i (fun l hl => hi l hl) hφ.1, hermitian_trace_form_symmetric]
    exact (inner_disjoint_support_zero (dense_module_embedding.disjoint_image_from_avoidance fun l _ => hι l)
      (dense_module_embedding.construction_is_closed (Finset.range i) φ) (dense_module_embedding.construction_in_target_set _ _) hy).ge

private theorem dense_basis_refl_eval [W.IsDense] (D : dense_data_structure W) {y : W.M.F} (hy : global_stabilizer y) :
    (D.B (.refl ℕ)).is_orthogonal_to_span y :=
  dense_orbit_avoidance D (I := ∅) (fun _ => by simp) fun g _ _ _ => hy g

private theorem dense_transform_well_defined [W.IsDense] (D : dense_data_structure W) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)
    {E : saturation_set → ZMod p} (hE : proper_analytic_action_data E) : is_nonpositive_on_special_set (D.convolution_decomposition_under_partition γ E) := by
  intro y hy
  obtain ⟨g, hg⟩ := orbit_covers_surjection hE
  have hK := dense_basis_refl_eval D hy
  rw [transform_of_base_orbit D hγ hg, admissible_data_probabilistic_independence_bounds.move_F_action, ← hy g, bracket_group_invariant, normed_smul_metric_space.hermitian_trace_form_symmetric,
    (admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span.is_orthogonal_to_span_generalized hK hγ).1 (e p 0) (e_power_nonzero 0)]

private theorem eval_smul_probabilistic_independence_bounds_4 (ι : ℕ ↪ ℕ) (c : ZMod p) (d : finsupp_zmod_p p) :
    four_point_cayley_matrix p ι (c • d) = fun ω => c * four_point_cayley_matrix p ι d ω := by
  funext ω
  simp only [four_point_cayley_matrix]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

private theorem weight_smul_preserved (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) : measurable_bdd_above_on_Ico p (c • γ) :=
  hγ.smul c

private theorem weight_add_preserved {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') :
    measurable_bdd_above_on_Ico p (γ + γ') :=
  hγ.add hγ'

private theorem weight_sub_preserved {γ γ' : ℝ → ℝ≥0} (hγ' : measurable_bdd_above_on_Ico p γ') (hγ : measurable_bdd_above_on_Ico p γ) :
    measurable_bdd_above_on_Ico p (γ' - γ) :=
  hγ'.sub_2 hγ.1

private theorem e_zero_plus_one_nonzero : e p 0 + e p 1 ≠ 0 :=
  Finsupp.ne_iff.2 ⟨0, by simp [e]⟩

private theorem eval_add_probabilistic_independence_bounds (ι : ℕ ↪ ℕ) (d d' : finsupp_zmod_p p) :
    four_point_cayley_matrix p ι (d + d') = fun ω => four_point_cayley_matrix p ι d ω + four_point_cayley_matrix p ι d' ω := by
  funext ω
  simp only [four_point_cayley_matrix]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

private theorem box_equivariant (g : equiv_relabeling_as_monodromy_matrix) (x y : W.M.F) :
    g • normed_smul_metric_space.box x y = normed_smul_metric_space.box (g • x) (g • y) :=
  finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ (W.log_bound_invariant g Unit) x y

private theorem e_zero_e_one_independent :
    Indep (four_point_cayley_matrix p (.refl ℕ) (e p 0)) (four_point_cayley_matrix p (.refl ℕ) (e p 1)) :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 (dense_module_embedding.lin_indep_pair_nonzero dense_module_embedding.basis_elements_lin_indep)).2.2

private theorem equivariant_box_implies_le {x y : (saturation_set → ZMod p) → W.M.F}
    (hx : ∀ (g : equiv_relabeling_as_monodromy_matrix) {d : finsupp_zmod_p p}, d ≠ 0 → x (loc_action g (four_point_cayley_matrix p (.refl ℕ) d)) = g • x (four_point_cayley_matrix p (.refl ℕ) d))
    (hy : ∀ (g : equiv_relabeling_as_monodromy_matrix) {d : finsupp_zmod_p p}, d ≠ 0 → y (loc_action g (four_point_cayley_matrix p (.refl ℕ) d)) = g • y (four_point_cayley_matrix p (.refl ℕ) d))
    (h : normed_smul_metric_space.box (x (four_point_cayley_matrix p (.refl ℕ) (e p 0 + e p 1))) (y (four_point_cayley_matrix p (.refl ℕ) (e p 1))) =
      normed_smul_metric_space.box (x (four_point_cayley_matrix p (.refl ℕ) (e p 0))) (y (four_point_cayley_matrix p (.refl ℕ) (e p 1)))) :
    Le x y := by
  intro E E' h_mem_span_2
  have h0 := dense_module_embedding.lin_indep_pair_nonzero (ι := .refl ℕ) (dense_module_embedding.basis_elements_lin_indep (p := p))
  obtain ⟨g, rfl, rfl⟩ := independent_family_measure.exists_equiv_pair h0.1 h_mem_span_2.1 fun c => (h0.2 c).trans (h_mem_span_2.2 c).symm
  have hsum : (fun ω => loc_action g (four_point_cayley_matrix p (.refl ℕ) (e p 0)) ω + loc_action g (four_point_cayley_matrix p (.refl ℕ) (e p 1)) ω) =
      loc_action g (four_point_cayley_matrix p (.refl ℕ) (e p 0 + e p 1)) := by
    rw [eval_add_probabilistic_independence_bounds]; rfl
  rw [hsum, hx g e_zero_plus_one_nonzero, hx g (e_power_nonzero 0), hy g (e_power_nonzero 1), ← box_equivariant,
    ← box_equivariant, h]

private theorem divisor_measure_support (D : dense_data_structure W) : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [ae_iff, ← D.commutator_identity_algebraic_group_decomposition (.refl ℕ)]; exact admissible_data_probabilistic_independence_bounds.measure_complement_ico_zero _

namespace dense_data_structure

variable [W.IsDense] (D : dense_data_structure W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')
  {e e' : saturation_set → ZMod p}

include hγ

theorem smul (he : proper_analytic_action_data e) (c : ℝ≥0) : D.convolution_decomposition_under_partition (c • γ) e = c • D.convolution_decomposition_under_partition γ e := by
  obtain ⟨g, hg⟩ := orbit_covers_surjection he
  rw [transform_of_base_orbit D (weight_smul_preserved c hγ) hg, transform_of_base_orbit D hγ hg, admissible_data_probabilistic_independence_bounds.f_map_smul _ hγ c (e_power_nonzero 0)]

section Two

include hγ'

theorem add (he : proper_analytic_action_data e) : D.convolution_decomposition_under_partition (γ + γ') e = D.convolution_decomposition_under_partition γ e ⊞₂ D.convolution_decomposition_under_partition γ' e := by
  obtain ⟨g, hg⟩ := orbit_covers_surjection he
  rw [transform_of_base_orbit D (weight_add_preserved hγ hγ') hg, transform_of_base_orbit D hγ hg, transform_of_base_orbit D hγ' hg,
    admissible_data_probabilistic_independence_bounds.f_map_add _ hγ hγ' (e_power_nonzero 0)]

theorem invariant_2 (he : proper_analytic_action_data e) : fin_sum_inclusion (D.convolution_decomposition_under_partition γ e) (D.convolution_decomposition_under_partition γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨g, hg⟩ := orbit_covers_surjection he
  rw [transform_of_base_orbit D hγ hg, transform_of_base_orbit D hγ' hg, admissible_data_probabilistic_independence_bounds.f_f_inner_product _ hγ hγ' (e_power_nonzero 0)]
  exact congrArg (fun m => ∫ μ, (γ μ * γ' μ : ℝ) ∂m) (D.commutator_identity_algebraic_group_decomposition _)

theorem congr (he : proper_analytic_action_data e) (h : γ =ᵐ[D.m] γ') : D.convolution_decomposition_under_partition γ e = D.convolution_decomposition_under_partition γ' e := by
  obtain ⟨g, hg⟩ := orbit_covers_surjection he
  rw [transform_of_base_orbit D hγ hg, transform_of_base_orbit D hγ' hg,
    admissible_data_probabilistic_independence_bounds.B_F_congr_on_Ico _ hγ hγ' ((D.commutator_identity_algebraic_group_decomposition (.refl ℕ)).symm ▸ h) (e_power_nonzero 0)]

end Two

omit hγ

theorem integrable_zero_2 (he : proper_analytic_action_data e) : D.convolution_decomposition_under_partition 0 e = 0 := by
  rw [show (0 : ℝ → ℝ≥0) = (0 : ℝ≥0) • (1 : ℝ → ℝ≥0) from (zero_smul _ _).symm,
    D.smul dense_module_embedding.one_is_unit_mod_p he]
  exact normed_smul_metric_space.zero_smul' _

end dense_data_structure

private theorem box_indep_of_upper_bound [W.IsDense] (D : dense_data_structure W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)
    (hγ' : measurable_bdd_above_on_Ico p γ') (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    normed_smul_metric_space.box (D.convolution_decomposition_under_partition γ (four_point_cayley_matrix p (.refl ℕ) (e p 0 + e p 1))) (D.convolution_decomposition_under_partition γ' (four_point_cayley_matrix p (.refl ℕ) (e p 1))) =
      normed_smul_metric_space.box (D.convolution_decomposition_under_partition γ (four_point_cayley_matrix p (.refl ℕ) (e p 0))) (D.convolution_decomposition_under_partition γ' (four_point_cayley_matrix p (.refl ℕ) (e p 1))) := by
  have h_bound_57 := dense_module_embedding.nonzero_embedded_is_nonzero (ι := .refl ℕ) (e_power_nonzero (p := p) 0)
  have extension_defect := dense_module_embedding.nonzero_embedded_is_nonzero (ι := .refl ℕ) (e_power_nonzero (p := p) 1)
  have hfix : ∀ {β : ℝ → ℝ≥0}, measurable_bdd_above_on_Ico p β →
      probabilistic_independence_bounds.stabilizer_of_coloring (four_point_cayley_matrix p (.refl ℕ) (e p 1)) (D.convolution_decomposition_under_partition β (four_point_cayley_matrix p (.refl ℕ) (e p 1))) :=
    fun hβ g hg => by rw [D.eqv _ hβ g _ extension_defect, hg]
  have hshift : approx_shift_invariance 0 (D.convolution_decomposition_under_partition γ) (four_point_cayley_matrix p (.refl ℕ) (e p 1)) id
      (D.convolution_decomposition_under_partition γ (four_point_cayley_matrix p (.refl ℕ) (e p 1))) :=
    delta_approx_from_dist_bound (D.eqv γ hγ) (hfix hγ) h_bound_57 e_zero_e_one_independent (by
      simp only [id]
      rw [← eval_add_probabilistic_independence_bounds, ← D.link _ γ _ hγ e_zero_plus_one_nonzero,
        ← D.link _ γ _ hγ (e_power_nonzero 0), ← D.link _ γ _ hγ (e_power_nonzero 1),
        admissible_data_probabilistic_independence_bounds.f_add_indep_swap _ hγ dense_module_embedding.basis_elements_lin_indep, dist_self])
  have hsub := weight_sub_preserved hγ' hγ
  have hsplit : D.convolution_decomposition_under_partition γ' (four_point_cayley_matrix p (.refl ℕ) (e p 1)) =
      normed_smul_metric_space.box (D.convolution_decomposition_under_partition γ (four_point_cayley_matrix p (.refl ℕ) (e p 1))) (D.convolution_decomposition_under_partition (γ' - γ) (four_point_cayley_matrix p (.refl ℕ) (e p 1))) := by
    rw [← D.add hγ hsub extension_defect,
      D.congr (weight_add_preserved hγ hsub) hγ' extension_defect
        ((divisor_measure_support D).mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))]
  rw [eval_add_probabilistic_independence_bounds, hsplit]
  exact dist_le_zero.1
    (approx_shift_invariance.box ⟨D.eqv γ hγ, fun _ hE => dense_transform_well_defined D hγ hE⟩ (hfix hγ) (hfix hsub) hshift _ h_bound_57
      e_zero_e_one_independent)

private theorem group_action_composition_probabilistic_independence_bounds {Γ : Type} (g h : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action (g * h) Z = loc_action g (loc_action h Z) := rfl

private theorem equivariant_map_action {X Γ : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] {E₀ : saturation_set → Γ} {y : X} (hy : stabilizer_of_coloring E₀ y) (g : equiv_relabeling_as_monodromy_matrix) :
    transport_y_along_coloring E₀ y (loc_action g E₀) = g • y := by
  have h : ∃ k : equiv_relabeling_as_monodromy_matrix, loc_action k E₀ = loc_action g E₀ := ⟨g, rfl⟩
  rw [transport_y_along_coloring, dite_eq_left h]
  have hfix : loc_action (g⁻¹ * h.choose) E₀ = E₀ := by
    rw [group_action_composition_probabilistic_independence_bounds, h.choose_spec, ← group_action_composition_probabilistic_independence_bounds, inv_mul_cancel]; rfl
  rw [← mul_inv_cancel_left g h.choose, mul_smul, hy _ hfix]

private theorem fiberwise_independent {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → saturation_set → Γ}
    (hE : proper_analytic_action_data fun ω α => E α ω) (a : σ) : proper_analytic_action_data (E a) :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 (independent_family_measure.equiv_preserves_valid_config hE (Equiv.piSplitAt a fun _ => Γ))).1

private theorem independent_family_probabilistic_independence_bounds {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → saturation_set → Γ}
    (hE : proper_analytic_action_data fun ω α => E α ω) : mutually_independent E := by
  refine ⟨fun α => (fiberwise_independent hE α).1, fun c => ?_⟩
  rw [show (fun ω => ∀ α, E α ω = c α) = fun ω => (fun α => E α ω) = c from
    funext fun ω => propext funext_iff.symm, hE.2 c,
    Finset.prod_congr rfl fun α _ => (fiberwise_independent hE α).2 (c α)]
  simp

private theorem loc_implies_indep_trivial {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : Indep Z fun _ : saturation_set => () :=
  ⟨one_point_weighted_sum_probabilistic_independence_bounds, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [probability_x]⟩

private theorem zero_is_valid_exponent {p : ℕ} : measurable_bdd_above_on_Ico p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

private theorem product_gamma_integrable {p : ℕ} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) m := by
  obtain ⟨B, hB⟩ := hγ.2
  obtain ⟨B', hB'⟩ := hγ'.2
  refine Integrable.of_bound ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable)
    (B * B' : ℝ≥0) ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from ae_iff.2 hm).mono fun μ hμ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hB ⟨μ, hμ, rfl⟩) (hB' ⟨μ, hμ, rfl⟩)

private theorem scalar_mul_diameter {X : Type} [MetricSpace X] [entropy_decomposition_determinant.normed_smul_metric_space X] [entropy_decomposition_determinant.katet_metric_space X] {σ : Type}
    (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => c • u i := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => exact entropy_decomposition_determinant.normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3 c
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, entropy_decomposition_determinant.normed_smul_metric_space.box_equivariant, ih]

private theorem span_depends_on {Γ Δ : Type} {X : saturation_set → Γ} {Y : saturation_set → Δ} {J I : Set pair_index_type_entropy_decomposition_determinant}
    (hX : DependsOn X J) (hY : DependsOn Y I) : DependsOn (pair_height_add X Y) (J ∪ I) :=
  fun _ _ h => Prod.ext (hX fun i hi => h i (Or.inl hi)) (hY fun i hi => h i (Or.inr hi))

private theorem loc_of_pair {Γ Δ : Type} {X : saturation_set → Γ} {Y : saturation_set → Δ} (hX : Loc X) (hY : Loc Y) : Loc (pair_height_add X Y) :=
  hX.elim fun J left_kernel_of_one_minus_eps => hY.elim fun I hI => ⟨J ∪ I, by simpa using span_depends_on left_kernel_of_one_minus_eps hI⟩

private theorem measurable_wrt_finite_dep {Γ : Type} {Z : saturation_set → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) {y : W.M.F} (hy : stabilizer_of_coloring Z y) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y :=
  fun g _ hg hI => hy g (Renaming.renaming_fixes_independent_probabilistic_independence_bounds hg hI.symm one_point_weighted_sum_probabilistic_independence_bounds)

private theorem eval_nonzero_on_onepoint (v : OnePoint (ZMod p)) : one_point_linear_evaluation p (e p 0) (e p 1) v ≠ 0 := by
  match v with
  | none => exact Finsupp.single_ne_zero.2 one_ne_zero
  | some s => exact fun h => by simpa [one_point_linear_evaluation, e] using congrArg (fun d : finsupp_zmod_p p => d 0) h

private theorem eval_commutes_with_embedding_probabilistic_independence_bounds (ι : ℕ ↪ ℕ) (v : OnePoint (ZMod p)) :
    four_point_cayley_matrix p ι (one_point_linear_evaluation p (e p 0) (e p 1) v) = one_point_linear_combo (four_point_cayley_matrix p ι (e p 0)) (four_point_cayley_matrix p ι (e p 1)) v := by
  funext ω
  match v with
  | none => rfl
  | some s =>
    simp only [one_point_linear_evaluation, one_point_linear_combo, ZMod.natCast_zmod_val]
    rw [dense_module_embedding.fourier_expansion_as_linear_combination, map_add, map_smul, ← dense_module_embedding.fourier_expansion_as_linear_combination, ← dense_module_embedding.fourier_expansion_as_linear_combination, smul_eq_mul]

private theorem diameter_singleton_support {X σ : Type} [MetricSpace X] [entropy_decomposition_determinant.normed_smul_metric_space X] [entropy_decomposition_determinant.katet_metric_space X]
    [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i, i ≠ a → u i = 0) :
    span_of_finset_pairwise s u = u a := by
  have key : ∀ l : List σ, l.Nodup →
      (l.map u).foldr (fun x y => entropy_decomposition_determinant.normed_smul_metric_space.box x y) 0 = if a ∈ l then u a else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      by_cases h : b = a
      · subst h; simp [hb, ih hl, entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right]
      · simp [Ne.symm h, hu b h, ih hl, entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left]
  simpa [span_of_finset_pairwise, ha] using key _ s.nodup_toList

private theorem eval_set_nonempty {p : ℕ} [Fact (Nat.Prime p)] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
    [entropy_decomposition_determinant.admissible_structure_entropy_decomposition_determinant.IsDense W] (D : dense_data_structure W) {e : saturation_set → ZMod p} (he : proper_analytic_action_data e) :
    convex_cone_with_addition {x | ∃ γ, measurable_bdd_above_on_Ico p γ ∧ x = D.convolution_decomposition_under_partition γ e} where
  zero := ⟨0, zero_is_valid_exponent, (D.integrable_zero_2 he).symm⟩
  smul c := by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨c • γ, weight_smul_preserved c hγ, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', weight_add_preserved hγ hγ', (D.add hγ hγ' he).symm⟩

private theorem eval_is_nonneg {p : ℕ} [Fact (Nat.Prime p)] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (D : dense_data_structure W)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) {e : saturation_set → ZMod p} (he : proper_analytic_action_data e) : stabilizer_of_coloring e (D.convolution_decomposition_under_partition γ e) :=
  fun g hg => by rw [D.eqv γ hγ g e he, hg]

theorem dirichlet_data_nonempty [W.IsDense] : Nonempty (dense_data_structure W) := by
  have hU := dense_module_embedding.nonzero_embedded_is_nonzero (ι := .refl ℕ) (e_power_nonzero (p := p) 0)
  have h_intro_var_49 : ∀ γ, measurable_bdd_above_on_Ico p γ → stabilizer_of_coloring (four_point_cayley_matrix p (.refl ℕ) (e p 0)) ((dense_module_embedding.dense_module_construction W (.refl ℕ)).F γ (e p 0)) :=
    fun γ hγ => dense_module_embedding.F_gamma_nonzero_direction hγ (e_power_nonzero 0)
  exact ⟨{
    convolution_decomposition_under_partition := fun γ => transport_y_along_coloring (four_point_cayley_matrix p (.refl ℕ) (e p 0)) ((dense_module_embedding.dense_module_construction W (.refl ℕ)).F γ (e p 0))
    eqv := fun γ hγ g E hE => by
      obtain ⟨k, rfl⟩ := transitive_action_on_fibers hU hE
      rw [equivariant_map_action (h_intro_var_49 γ hγ), ← group_action_composition_probabilistic_independence_bounds, equivariant_map_action (h_intro_var_49 γ hγ), mul_smul]
    m := (dense_module_embedding.dense_module_construction W (.refl ℕ)).m
    B := dense_module_embedding.dense_module_construction W
    commutator_identity_algebraic_group_decomposition := fun ι => dense_module_embedding.m_invariant_under_embedding_dense_module_evaluation_3 W ι (.refl ℕ)
    link := fun ι γ d hγ hd => dense_module_embedding.F_gamma_embedding_transfer hγ (.refl ℕ) ι hd
    one := fun E hE => by
      obtain ⟨g, rfl⟩ := transitive_action_on_fibers hU hE
      rw [equivariant_map_action (h_intro_var_49 1 dense_module_embedding.one_is_unit_mod_p) g,
        dense_module_embedding.F_one_direction_identity (e_power_nonzero 0), W_equivariance g hU.1]
    support_truncation := fun ι φ i hφ kernel_nonzero =>
      dense_module_embedding.H_one_phi_identity kernel_nonzero (dense_module_embedding.vanishes_outside_range_iff_dense_module_evaluation_3.2 hφ) }⟩

namespace dense_data_structure

variable [W.IsDense] (D : dense_data_structure W) {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')
  {e e' : saturation_set → ZMod p}

private def fin_enum_to_poly_ring {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] finsupp_zmod_p p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1

include hγ

theorem Z_is_equivalence : eqv_and_measurable_structure (D.convolution_decomposition_under_partition γ) := ⟨D.eqv γ hγ, fun _ hE => dense_transform_well_defined D hγ hE⟩

theorem lift_mul_invariance (he : proper_analytic_action_data e) {c : ZMod p} (hc : c ≠ 0) : D.convolution_decomposition_under_partition γ (fun ω => c * e ω) = D.convolution_decomposition_under_partition γ e := by
  obtain ⟨g, hg⟩ := orbit_covers_surjection he
  subst hg
  have hc' : (fun ω => c * loc_action g (four_point_cayley_matrix p (.refl ℕ) (probabilistic_independence_bounds.e p 0)) ω) =
      loc_action g (four_point_cayley_matrix p (.refl ℕ) (c • probabilistic_independence_bounds.e p 0)) := by
    rw [eval_smul_probabilistic_independence_bounds_4]; rfl
  rw [hc', transformed_filter_eq_moved D hγ _ (smul_ne_zero hc (e_power_nonzero 0)),
    transformed_filter_eq_moved D hγ _ (e_power_nonzero 0), admissible_data_probabilistic_independence_bounds.f_scalar_invariance _ hγ hc]

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.convolution_decomposition_under_partition γ) (D.convolution_decomposition_under_partition γ') :=
  equivariant_box_implies_le (fun g _ hd => (D.eqv γ hγ g _ (dense_module_embedding.nonzero_embedded_is_nonzero hd)).symm)
    (fun g _ hd => (D.eqv γ' hγ' g _ (dense_module_embedding.nonzero_embedded_is_nonzero hd)).symm)
    (box_indep_of_upper_bound D hγ hγ' h)

end Two

theorem lift_sum_formula (he : proper_analytic_action_data e) : fin_sum_inclusion (gamma_condition W e) (D.convolution_decomposition_under_partition γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  have h := D.invariant_2 dense_module_embedding.one_is_unit_mod_p hγ he
  rw [D.one e he] at h
  simpa using h

theorem eval_le_constant_bound {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.convolution_decomposition_under_partition γ) fun e => ϱ • gamma_condition W e := by
  have h_kernel_cond := weight_smul_preserved ϱ (dense_module_embedding.one_is_unit_mod_p (p := p))
  refine equivariant_box_implies_le (fun g _ hd => (D.eqv γ hγ g _ (dense_module_embedding.nonzero_embedded_is_nonzero hd)).symm)
    (fun g d _ => ?_) ?_
  · rw [← W_equivariance g (dense_module_embedding.eval_is_local d)]; exact (finite_strict_complete_distance.map_preserves_smul _ (W.log_bound_invariant g Unit) _ _).symm
  · have extension_defect := dense_module_embedding.nonzero_embedded_is_nonzero (ι := .refl ℕ) (e_power_nonzero (p := p) 1)
    rw [← D.one _ extension_defect, ← D.smul dense_module_embedding.one_is_unit_mod_p extension_defect]
    exact box_indep_of_upper_bound D hγ h_kernel_cond fun μ hμ => by simpa using h μ hμ

omit hγ

theorem measure_properties_quadratic_form_energy_orthogonality_3 : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have finrank_eq_3 : D.m.real Set.univ = Real.log p := by
    have hU := dense_module_embedding.nonzero_embedded_is_nonzero (ι := .refl ℕ) (e_power_nonzero (p := p) 0)
    have h := D.invariant_2 dense_module_embedding.one_is_unit_mod_p dense_module_embedding.one_is_unit_mod_p hU
    rw [D.one _ hU, normed_smul_metric_space.norm_sq_eq_sq_norm, norm_sq_W_eq_H hU.1] at h
    simp only [Pi.one_apply, NNReal.coe_one, mul_one, integral_const, smul_eq_mul] at h
    rw [← h, H, finsum_eq_sum_of_fintype]
    simp only [hU.2, ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog,
      one_div, Real.log_inv]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp
  refine ⟨⟨lt_top_iff_ne_top.2 fun htop => ?_⟩, D.commutator_identity_algebraic_group_decomposition (.refl ℕ) ▸ admissible_data_probabilistic_independence_bounds.measure_complement_ico_zero _, finrank_eq_3⟩
  rw [measureReal_def, htop, ENNReal.toReal_top] at finrank_eq_3
  exact (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne finrank_eq_3

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → saturation_set → ZMod p} (hE : proper_analytic_action_data fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ γ α, measurable_bdd_above_on_Ico p γ → D.convolution_decomposition_under_partition γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, measurable_bdd_above_on_Ico p (γ α)) ∧ x = span_of_finset_pairwise Finset.univ fun α => D.convolution_decomposition_under_partition (γ α) (E α) := by
  have hu : ∀ α, proper_analytic_action_data (E α) := fiberwise_independent hE
  obtain ⟨hfin, hsupp, -⟩ := D.measure_properties_quadratic_form_energy_orthogonality_3
  have h0 : stabilizer_of_coloring (fun _ : saturation_set => ()) (0 : W.M.F) :=
    fun g _ => (common_fixed_set_nonempty_closed Set.univ).1.zero g (Set.mem_univ g)
  let S : (σ → ℝ → ℝ≥0) → W.M.F := fun γ => span_of_finset_pairwise Finset.univ fun α => D.convolution_decomposition_under_partition (γ α) (E α)
  have prod : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, measurable_bdd_above_on_Ico p (γ α)) → (∀ α, measurable_bdd_above_on_Ico p (γ' α)) → is_nonpositive_on_special_set (S γ) ∧
      fin_sum_inclusion (S γ) (S γ') = ∑ α, fin_sum_inclusion (D.convolution_decomposition_under_partition (γ α) (E α)) (D.convolution_decomposition_under_partition (γ' α) (E α)) ∧ S γ ⊞₂ S γ' = S (γ + γ') := by
    intro γ γ' hγ hγ'
    obtain ⟨hN, -, hip, height_product_bound_height_invariance_and_dependence⟩ := full_fold_box_metric_identities (independent_family_probabilistic_independence_bounds hE) (loc_implies_indep_trivial hE.1)
      (fun α => eval_set_nonempty D (hu α))
      (by rintro α _ ⟨β, hβ, rfl⟩; exact ⟨(D.Z_is_equivalence hβ).valid_implies_well_formed _ (hu α), eval_is_nonneg D hβ (hu α)⟩)
      (x := fun α => D.convolution_decomposition_under_partition (γ α) (E α)) (x' := fun α => D.convolution_decomposition_under_partition (γ' α) (E α))
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) h0 h0
    simp only [entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right, entropy_decomposition_determinant.normed_smul_metric_space.inner_zero_right_normed_cone_structure_3, add_zero] at hip
    exact ⟨hN, hip, height_product_bound_height_invariance_and_dependence.trans
      (congrArg _ (funext fun α => (D.add (hγ α) (hγ' α) (hu α)).symm))⟩
  refine ⟨{x | ∃ γ : σ → ℝ → ℝ≥0, (∀ α, measurable_bdd_above_on_Ico p (γ α)) ∧ x = S γ}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun x hx => hx⟩
  · refine ⟨fun _ => 0, fun _ => zero_is_valid_exponent, ?_⟩
    simpa [S, D.integrable_zero_2 (hu _), entropy_decomposition_determinant.normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using
      scalar_mul_diameter (0 : ℝ≥0) Finset.univ fun _ : σ => (0 : W.M.F)
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨fun α => c • γ α, fun α => weight_smul_preserved c (hγ α), (scalar_mul_diameter _ _ _).trans
      (congrArg _ (funext fun α => (D.smul (hγ α) (hu α) c).symm))⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun α => weight_add_preserved (hγ α) (hγ' α), (prod γ γ' hγ hγ').2.2⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨β, hβ, rfl⟩
    have hs : ∀ α, measurable_bdd_above_on_Ico p ((γ + γ') α) := fun α => weight_add_preserved (hγ α) (hγ' α)
    rw [(prod γ γ' hγ hγ').2.2, (prod β _ hβ hs).2.1, (prod β γ hβ hγ).2.1, (prod β γ' hβ hγ').2.1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [D.invariant_2 (hβ α) (hs α) (hu α), D.invariant_2 (hβ α) (hγ α) (hu α),
      D.invariant_2 (hβ α) (hγ' α) (hu α), ← integral_add
        (product_gamma_integrable hsupp (hβ α) (hγ α)) (product_gamma_integrable hsupp (hβ α) (hγ' α))]
    exact integral_congr_ae
      (.of_forall fun μ => by simp only [Pi.add_apply, NNReal.coe_add, mul_add])
  · intro γ α hγ
    refine ⟨fun β => if β = α then γ else 0, fun β => by dsimp only; split_ifs; exacts [hγ, zero_is_valid_exponent], ?_⟩
    simp only [S]
    rw [diameter_singleton_support (Finset.mem_univ α) fun β h => by simp [h, D.integrable_zero_2 (hu β)]]
    simp
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, fun g hg => (common_fixed_set_nonempty_closed {g | loc_action g (fun ω α => E α ω) =
      fun ω α => E α ω}).1.span_of_finset_pairwise (fun α _ g hg => stabilizer_of_coloring.mono (eval_is_nonneg D (hγ α) (hu α))
        (fun ω ω' h => congrFun h α) g hg) g hg⟩

private theorem exists_degree_d_with_phi_one {n : ℕ} {φ : complex_structure_matrix p} (hn : ∀ l, n ≤ l → φ (Finsupp.single l 1) = 0)
    (h₀ : φ ≠ 0) : ∃ d, mem_support_pair p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 := by
    by_contra! h
    exact h₀ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simpa using h a))
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, fun k hk => Finset.mem_range.2 ?_, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hl]⟩
  rw [show k = l by simpa using Finsupp.support_single_subset (Finsupp.support_smul hk)]
  exact not_le.1 fun h => hl (hn l h)

private theorem phi_expand_low_degree {n : ℕ} (φ : complex_structure_matrix p) {d : finsupp_zmod_p p} (hd : mem_support_pair p n d) :
    φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => d l * φ (Finsupp.single l 1)) n]
  conv_lhs => rw [← Finsupp.sum_single d]
  rw [map_finsuppSum, Finsupp.sum_of_support_subset d hd _ (by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Finsupp.single l (d l) = d l • Finsupp.single l 1 by simp, map_smul, smul_eq_mul]

private theorem H_decomposition {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)
    {ϱ : ℝ≥0} (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : finsupp_zmod_p p} {φ : complex_structure_matrix p} (hφ : is_nonzero_vanishing_eventually p φ)
    (hd : φ d = 1) : B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  set r : ℝ → ℝ≥0 := (fun _ => ϱ) - γ with h_r_def
  have hr : measurable_bdd_above_on_Ico p r := (measurable_bdd_above_on_Ico.const ϱ).sub_2 hγ.1
  have hs : measurable_bdd_above_on_Ico p (γ + r) := hγ.add hr
  have hc : measurable_bdd_above_on_Ico p (ϱ • (1 : ℝ → ℝ≥0)) := dense_module_embedding.one_is_unit_mod_p.smul ϱ
  have h : (fun μ => ((γ + r) μ : ℝ)) =ᵐ[B.m] fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ) := by
    filter_upwards [(ae_iff.2 B.measure_complement_ico_zero : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p)] with μ hμ
    simp [h_r_def, add_tsub_cancel_of_le (hle μ hμ)]
  have hH : B.H (γ + r) φ = B.H (ϱ • 1) φ := by
    have e1 := integral_congr_ae (h.mul h)
    have e2 := integral_congr_ae (h.mul (EventuallyEq.refl _ fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ)))
    simp only [Pi.mul_apply] at e1 e2
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, B.h_h_inner_product hs hs hφ, B.h_h_inner_product hc hc hφ, B.h_h_inner_product hs hc hφ]
    linarith
  obtain ⟨K, hK, hmem, -⟩ := B.flat_commutes_with_sumSumSumComm (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ)
    (fun _ _ => by simp [hd])
  have h_le_two_s_minus_t : B.F r d ⊞₂ B.H r φ = 0 := B.weight_inverse_exists hr hφ (by rw [hd]; exact one_ne_zero)
  rw [← B.h_map_smul dense_module_embedding.one_is_unit_mod_p ϱ hφ, ← hH, B.h_map_add hγ hr hφ,
    hK.shift_associativity (hmem γ () hγ).2 (hmem r () hr).2 (hmem r () hr).1, op_commutativity (B.H r φ), h_le_two_s_minus_t, op_zero_right]

private theorem kernel_restriction {n : ℕ} {E : Fin n → saturation_set → ZMod p} (φ : complex_structure_matrix p)
    {Z : saturation_set → hyp (Finset.range n) φ → ZMod p} (one_point_weighted_sum_probabilistic_independence_bounds : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) :
    gamma_condition W Z = gamma_condition W fun ω (a : {a : Fin n → ZMod p // ∑ α, a α * φ (Finsupp.single α 1) = 0}) =>
      ∑ α, a.1 α * E α ω := by
  refine W_eq_of_mutual_equiv (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun a => ?_)
  · rw [one_point_weighted_sum_probabilistic_independence_bounds, one_point_weighted_sum_probabilistic_independence_bounds]
    exact congrFun h ⟨fun α => d.1 α, (phi_expand_low_degree φ d.2.1).symm.trans d.2.2⟩
  · set v : finsupp_zmod_p p := fin_enum_to_poly_ring Fin.valEmbedding a.1 with boolean_component_weight
    have hypothesis_name : ∀ α : Fin n, v α = a.1 α := fun α => by
      simp [boolean_component_weight, fin_enum_to_poly_ring, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have h_analytic_at_9 : mem_support_pair p n v := fun l hl => by
      rw [boolean_component_weight, fin_enum_to_poly_ring, Fintype.linearCombination_apply] at hl
      obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hl)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hα))]
      exact Finset.mem_range.2 α.2
    simpa only [one_point_weighted_sum_probabilistic_independence_bounds, hypothesis_name] using
      congrFun h ⟨v, h_analytic_at_9, by rw [phi_expand_low_degree φ h_analytic_at_9]; simpa only [hypothesis_name] using a.2⟩

theorem exists_base_prime_decomposition {n : ℕ} {B : partition_block} {E : Fin n → saturation_set → ZMod p} (hE : proper_analytic_action_data fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : admissible_data_probabilistic_independence_bounds p W.M, B'.m = D.m ∧
      (∀ γ (d : finsupp_zmod_p p), measurable_bdd_above_on_Ico p γ → d ≠ 0 → mem_support_pair p n d → B'.F γ d = D.convolution_decomposition_under_partition γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : complex_structure_matrix p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        gamma_condition W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.neg_2 W) ∧
      ∀ γ (φ : complex_structure_matrix p), measurable_bdd_above_on_Ico p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        is_nonpositive_on_special_set (B'.H γ φ) ∧ B.is_pull_family (B'.H γ φ) := by
  obtain ⟨g, hg, hneg⟩ := exists_polynomial_approximation_dense_module_evaluation (W := W) (.refl ℕ) hE hB
  set B' := (D.B (.refl ℕ)).move g with hB'
  have hF : ∀ γ (d : finsupp_zmod_p p), measurable_bdd_above_on_Ico p γ → d ≠ 0 → mem_support_pair p n d →
      B'.F γ d = D.convolution_decomposition_under_partition γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hdn => by
    rw [hB', admissible_data_probabilistic_independence_bounds.move_F_action, D.link _ γ d hγ hd, D.eqv γ hγ g _ (nonzero_embedded_is_nonzero hd), hg d hdn]
  have hH : ∀ φ : complex_structure_matrix p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
      gamma_condition W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) =>
        ∑ α, d.1 α * E α ω) ⊞₂ B.neg_2 W := fun φ hn h₀ => by
    rw [hB', admissible_data_probabilistic_independence_bounds.move_H_action, show (D.B (.refl ℕ)).H 1 φ = build_module_element W (.refl ℕ) (Finset.range n) φ from
      D.support_truncation _ φ n hn h₀, group_action_on_construction, hneg]
    exact congrArg (· ⊞₂ B.neg_2 W) (kernel_restriction φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  have h_homogeneous : ∀ {Γ : Type} {Z : saturation_set → Γ}, measurable_wrt Z (fun ω α => E α ω) → B.kernel_refines_block_move Z := fun h =>
    hB.ge.trans (ker_le_of_equiv h)
  have h_linear_map : ∀ (c : Fin n → ZMod p), measurable_wrt (fun ω => ∑ α, c α * E α ω) (fun ω α => E α ω) :=
    fun c ω ω' h => Finset.sum_congr rfl fun α _ => by rw [show E α ω = E α ω' from congrFun h α]
  refine ⟨B', D.commutator_identity_algebraic_group_decomposition _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [hB', admissible_data_probabilistic_independence_bounds.move_H_action]
    refine is_nonpositive_on_special_set.g (fun y hy => (hermitian_trace_form_symmetric _ _).trans_le ?_) g
    exact ((admissible_data_probabilistic_independence_bounds.is_orthogonal_to_span.is_orthogonal_to_span_generalized (dense_basis_refl_eval D hy) hγ).2.1 φ ((vanishes_outside_range_iff_dense_module_evaluation_3.2 hn).implies_dense_module_evaluation h₀)).le
  · obtain ⟨ϱ, h_kernel_cond⟩ := hγ.2
    obtain ⟨d, h_val_nonneg, moller_column_decomposition⟩ := exists_degree_d_with_phi_one hn h₀
    have moller_character_formula : d ≠ 0 := by rintro rfl; simp at moller_column_decomposition
    have hr : measurable_bdd_above_on_Ico p ((fun _ => ϱ) - γ) := (measurable_bdd_above_on_Ico.const ϱ).sub_2 hγ.1
    rw [H_decomposition B' hγ (fun μ hμ => h_kernel_cond ⟨μ, hμ, rfl⟩) ((vanishes_outside_range_iff_dense_module_evaluation_3.2 hn).implies_dense_module_evaluation h₀) moller_column_decomposition, hH φ hn h₀,
      hF _ d hr moller_character_formula h_val_nonneg]
    have hcone := (bounded_fixed_set_nonempty_closed (X := W.M.F) B).1
    refine hcone.box _ (hcone.smul ϱ _ (hcone.box _ ?_ _ B.top_tree_pullback_submodule.2)) _ ?_
    · exact (W_Z_satisfies_predicate (hE.1.pair_relation_base fun ω ω' h => funext fun a => h_linear_map a.1 ω ω' h)).on
        (h_homogeneous fun ω ω' h => funext fun a => h_linear_map a.1 ω ω' h)
    · exact ((D.eqv _ hr).span_implies (hg d h_val_nonneg ▸ (nonzero_embedded_is_nonzero moller_character_formula).loc_action g)).on (h_homogeneous (h_linear_map fun α => d α))

theorem convolution_split_over_finset {Δ : Type} {Z : saturation_set → Δ} (he : proper_analytic_action_data (pair_height_add e e')) (one_point_weighted_sum_probabilistic_independence_bounds : Indep (pair_height_add e e') Z) {γ} (hγ : measurable_bdd_above_on_Ico p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (s) :
    fibonacci_map_zmod_p p N (fun v => D.convolution_decomposition_under_partition γ (one_point_linear_combo e e' v) ⊞₂ y v) s =
      fibonacci_map_zmod_p p N (fun v => D.convolution_decomposition_under_partition γ (one_point_linear_combo e e' v)) s ⊞₂ fibonacci_map_zmod_p p N y s := by
  obtain ⟨I, hI⟩ := one_point_weighted_sum_probabilistic_independence_bounds.2.1
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (dense_module_embedding.eventually_avoids_finite_set (Function.Embedding.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have hι : ∀ l, trace_JAJA p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have hsupp : ∀ n ∈ ({0, 1} : Finset ℕ), (probabilistic_independence_bounds.e p n).support ⊆ {0, 1} := fun n hn =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hn)
  have not_indep_x : DependsOn (pair_height_add (four_point_cayley_matrix p ι (probabilistic_independence_bounds.e p 0)) (four_point_cayley_matrix p ι (probabilistic_independence_bounds.e p 1)))
      (dense_module_embedding.image_finset_under_embedding_dense_module_evaluation p ι {0, 1} : Set pair_index_type_entropy_decomposition_determinant) := by
    simpa using span_depends_on (dense_module_embedding.depends_on_image_of_support_subset (ι := ι) (hsupp 0 (by simp)))
      (dense_module_embedding.depends_on_image_of_support_subset (ι := ι) (hsupp 1 (by simp)))
  have h_integrable_10 := indep_of_disjoint_index_sets not_indep_x hI (dense_module_embedding.disjoint_image_from_avoidance fun l _ => hι l)
  have h_lift_preserves_pair := dense_module_embedding.lin_indep_pair_nonzero (ι := ι) (dense_module_embedding.basis_elements_lin_indep (p := p))
  have analyticity_hyp_2 : vector_disagreement_negligible (pair_height_add (pair_height_add (four_point_cayley_matrix p ι (probabilistic_independence_bounds.e p 0)) (four_point_cayley_matrix p ι (probabilistic_independence_bounds.e p 1))) Z) (pair_height_add (pair_height_add e e') Z) := by
    rintro ⟨a, z⟩
    simp only [Prod.mk.injEq]
    rw [h_integrable_10.2.2 a z, one_point_weighted_sum_probabilistic_independence_bounds.2.2 a z, h_lift_preserves_pair.2 a, he.2 a]
  obtain ⟨g, hg, h_u_mem_2⟩ := independent_family_measure.exists_equiv_pair (loc_of_pair h_lift_preserves_pair.1 one_point_weighted_sum_probabilistic_independence_bounds.2.1)
    (loc_of_pair he.1 one_point_weighted_sum_probabilistic_independence_bounds.2.1) analyticity_hyp_2
  have hF : ∀ v, ((D.B ι).move g).F γ (one_point_linear_evaluation p (probabilistic_independence_bounds.e p 0) (probabilistic_independence_bounds.e p 1) v) = D.convolution_decomposition_under_partition γ (one_point_linear_combo e e' v) := fun v => by
    rw [admissible_data_probabilistic_independence_bounds.move_F_action, D.link ι γ _ hγ (eval_nonzero_on_onepoint v),
      D.eqv γ hγ g _ (dense_module_embedding.nonzero_embedded_is_nonzero (eval_nonzero_on_onepoint v)), eval_commutes_with_embedding_probabilistic_independence_bounds]
    congr 1
    funext ω
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrFun hg ω)
    cases v <;> simp_all [one_point_linear_combo]
  have phi_from_scaled : ∀ v ∈ N, ((D.B ι).move g).is_orthogonal_to_span (y v) := fun v boolean_component_weight d φ hφ hd => by
    rw [admissible_data_probabilistic_independence_bounds.move_F_action, admissible_data_probabilistic_independence_bounds.move_H_action, ← hy v boolean_component_weight g h_u_mem_2]
    exact relation_invariant_under_group_action_probabilistic_independence_bounds g (dense_orbit_avoidance D hι (measurable_wrt_finite_dep hI (hy v boolean_component_weight)) d φ hφ hd)
  simpa only [hF] using (admissible_data_probabilistic_independence_bounds.convolution_split_over_finset ((D.B ι).move g) dense_module_embedding.basis_elements_lin_indep hγ N y phi_from_scaled s).1

end dense_data_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
