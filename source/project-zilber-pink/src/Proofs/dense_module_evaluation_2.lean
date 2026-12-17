module
public import Proofs.dense_module_evaluation_4

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds (F_one_d_eq h_at_one_decomposition f_d0_membership f_f_inner_product measure_determined_by_scaled_norm scaled_norm_sq_fourier_mellin_transform_3)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.admissible_data_probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block (exists_vanishing_index)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_basis_fixing_subgroup
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_basis_fixing_subgroup (exists_extension_mod_p_pow)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.eventually_basis_fixing_subgroup
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (basis_ne_zero_x exists_zero_extension dual_basis_exists_for_independent smul_preserves_distance ker_indicator_eq_partition transport_y_along_coloring)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (section_action_gives_group_action slice_preserves_validity one_point_to_finsupp one_point_embedding_nonzero)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
namespace dense_module_embedding
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {ι ι' : ℕ ↪ ℕ}

theorem phi_expand_low_degree {n : ℕ} {d : finsupp_zmod_p p} (hd : mem_support_pair p n d) :
    four_point_cayley_matrix p ι d = fun ω => ∑ α : Fin n, d α * submodule_finite_support_basis p (ι α) ω := by
  funext ω
  exact (Finsupp.sum_of_support_subset d hd _ (by simp)).trans (Finset.sum_range _)
theorem eventually_nonzero_direction (d : finsupp_zmod_p p) : ∀ᶠ n in atTop, mem_support_pair p n d :=
  ((eventually_all_finset _).2 fun l _ => eventually_gt_atTop l).mono fun _ h l hl =>
    Finset.mem_range.2 (h l hl)
omit [Fact p.Prime] in
theorem disjoint_image_from_avoidance {s : Finset ℕ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : ∀ l ∈ s, trace_JAJA p (ι l) ∉ I) :
    Disjoint (image_finset_under_embedding_dense_module_evaluation p ι s) I :=
  by simpa [image_finset_under_embedding_dense_module_evaluation, Finset.disjoint_left] using h
omit [Fact p.Prime] in
theorem eventually_avoids_finite_set (ι : ℕ ↪ ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : ∀ᶠ l in atTop, trace_JAJA p (ι l) ∉ I := by
  rw [← Nat.cofinite_eq_atTop]
  exact Tendsto.eventually (f := fun l => trace_JAJA p (ι l)) (Function.Injective.tendsto_cofinite
    ((Prod.mk_right_injective _).comp ι.injective)) I.eventually_cofinite_notMem
theorem exists_polynomial_approximation_dense_module_evaluation (ι : ℕ ↪ ℕ) {n : ℕ} {B : partition_block} {E : Fin n → saturation_set → ZMod p}
    (hE : proper_analytic_action_data fun ω α => E α ω) (hB : B.Is fun ω α => E α ω) : ∃ g : equiv_relabeling_as_monodromy_matrix,
      (∀ d, mem_support_pair p n d → loc_action g (four_point_cayley_matrix p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • indexed_module_construction W (image_finset_under_embedding_dense_module_evaluation p ι (Finset.range n)) = B.neg_2 W := by
  obtain ⟨g, hg, block_to_move_alt⟩ := partition_block.exists_vanishing_index prime_at_least_two hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · rw [phi_expand_low_degree hd]
    funext ω
    exact Finset.sum_congr rfl fun α _ => congrArg (d α * ·) (congrFun (hg α) ω)
  · have : image_finset_under_embedding_dense_module_evaluation p ι (Finset.range n) =
        Finset.univ.image fun α : Fin n => trace_JAJA p (Fin.valEmbedding.trans ι α) := by
      ext; simp [image_finset_under_embedding_dense_module_evaluation, Fin.exists_iff]
    rw [this]
    exact partition_block.congr_block_move_decomposition_3 block_to_move_alt
theorem exists_preimage_under_e {d : finsupp_zmod_p p} (hd : d ≠ 0) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = d := by
  obtain ⟨φ, hφ, h⟩ := dual_basis_exists_for_independent ![d] (linearIndependent_unique_iff.2 hd)
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow ![d] φ hφ h
  exact ⟨g, by simpa using (hg 0).1⟩
theorem one_is_unit_mod_p : measurable_bdd_above_on_Ico p 1 := measurable_bdd_above_on_Ico.const 1
variable [W.IsDense]
def dense_module_construction (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (ι : ℕ ↪ ℕ) : admissible_data_probabilistic_independence_bounds p W.M where
  M₀ := W.M
  mass := W.mass
  a := multiplicative_action_instance W ι
  X := dense_embedding_construction_dense_module_evaluation_3 W ι
  B := (exists_zero_extension W.mass (dense_embedding_construction_dense_module_evaluation_3 W ι)).some
  φ := matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth _
  theta_log_map _ _ _ := rfl
theorem F_one_direction_identity {d : finsupp_zmod_p p} (hd : d ≠ 0) : (dense_module_construction W ι).F 1 d = gamma_condition W (four_point_cayley_matrix p ι d) :=
  admissible_data_probabilistic_independence_bounds.F_one_d_eq _ hd
theorem H_one_phi_identity {φ : complex_structure_matrix p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : bounded_support_step s φ) :
    (dense_module_construction W ι).H 1 φ = build_module_element W ι s φ :=
  (admissible_data_probabilistic_independence_bounds.h_at_one_decomposition _ (hs.implies_dense_module_evaluation h₀)).trans (dense_approx_eq_finite_sum hs)
variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ)
include hγ
theorem smul_F_gamma_compatibility (g : eventually_basis_fixing_subgroup p) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    project_all ι g • (dense_module_construction W ι).F γ d = (dense_module_construction W ι).F γ (g.1 d) := by
  unfold admissible_data_probabilistic_independence_bounds.F
  rw [dif_pos hγ, dif_pos hγ]
  exact ((dense_module_construction W ι).B.is_orthogonal_to_span_generalized ⟨γ, hγ⟩).module_map_equiv g d hd
theorem F_gamma_nonzero_direction {d₀ : finsupp_zmod_p p} (h₀ : d₀ ≠ 0) : stabilizer_of_coloring (four_point_cayley_matrix p ι d₀) ((dense_module_construction W ι).F γ d₀) := by
  intro g hg
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, tail_span⟩ :=
    ((eventually_nonzero_direction d₀).and (eventually_forall_ge_atTop.2 (eventually_avoids_finite_set ι I))).exists
  refine admissible_data_probabilistic_independence_bounds.f_d0_membership _ (fixed_point_set_nonempty_probabilistic_independence_bounds_3 {g}) i d₀ h₀ hi (fun c d hd hd' => ?_)
    (fun φ hφ h_phi => ?_) hγ g (Set.mem_singleton g)
  · have ne : c • d₀ + d ≠ 0 := by
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
      have h0 : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h =>
        (Finset.mem_range.1 (hi h)).not_ge (hd' l hl)
      intro h
      exact Finsupp.mem_support_iff.1 hl (by simpa [h0] using DFunLike.congr_fun h l)
    rintro g rfl
    rw [F_one_direction_identity ne, W_equivariance _ (eval_is_local _)]
    have iterated_deriv_eq : ∀ ω, four_point_cayley_matrix p ι d (g.1.symm ω) = four_point_cayley_matrix p ι d ω := fun ω =>
      eval_eq_of_support_agreement fun l hl => eval_eq_iff_pointwise_eq.2 (congrFun (hI.action_preserves_membership.1 ω) ⟨_, tail_span l (hd' l hl)⟩)
    refine congrArg (gamma_condition W) (funext fun ω => ?_)
    have h₁ := congrFun hg ω
    simp only [loc_action, Function.comp_apply, binary_form_additive, eval_smul_probabilistic_independence_bounds_3] at h₁ ⊢
    rw [h₁, iterated_deriv_eq]
  · obtain ⟨n, hn⟩ := (eventually_range hφ).exists
    have hs : bounded_support_step (Finset.Ico i n) φ := fun l hl => (lt_or_ge l i).elim (h_phi l) fun h =>
      hn l fun h' => hl (Finset.mem_Ico.2 ⟨h, Finset.mem_range.1 h'⟩)
    rintro g rfl
    rw [H_one_phi_identity hφ.1 hs]
    exact construction_in_target_set _ φ g I hI
      (disjoint_image_from_avoidance fun l hl => tail_span l (Finset.mem_Ico.1 hl).1)
omit hγ in
theorem embedding_change_tendsto (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → equiv_relabeling_as_monodromy_matrix,
    (∀ d, ∀ᶠ n in atTop, loc_action (g n) (four_point_cayley_matrix p ι d) = four_point_cayley_matrix p ι' d) ∧ ∀ γ, measurable_bdd_above_on_Ico p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (dense_module_construction W ι).F γ d) atTop (𝓝 ((dense_module_construction W ι').F γ d)) := by
  have hB : ∀ n, (partition_block.image_finset_under_embedding_dense_module_evaluation (image_finset_under_embedding_dense_module_evaluation p ι' (Finset.range n))).Is
      fun ω (α : Fin n) => submodule_finite_support_basis p (ι' α) ω := fun n => by
      show Setoid.ker _ = submodule_family_from_aux (image_finset_under_embedding_dense_module_evaluation p ι' (Finset.range n))
      rw [← ker_indicator_eq_partition]
      refine Setoid.ext fun ω ω' => ?_
      rw [Setoid.ker_def, Setoid.ker_def, eval_family_eq_iff_pointwise, funext_iff]
      simp [Fin.forall_iff]
  choose g hg hneg using fun n => exists_polynomial_approximation_dense_module_evaluation (W := W) (E := fun α ω => submodule_finite_support_basis p (ι' α) ω) ι
    (slice_preserves_validity prime_at_least_two (Fin.valEmbedding.trans ι')) (hB n)
  have lim : ∀ d, ∀ᶠ n in atTop, loc_action (g n) (four_point_cayley_matrix p ι d) = four_point_cayley_matrix p ι' d := fun d =>
    (eventually_nonzero_direction d).mono fun n hn => (hg n d hn).trans (phi_expand_low_degree hn).symm
  refine ⟨g, lim, fun γ hγ d hd => ((dense_module_construction W ι).pairing_membership_transfer (dense_module_construction W ι') (orbit_closure_pair_nonempty g) 1 0
    (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1 d hd⟩
  · have hd : d ≠ 0 := fun h => hd (by simp [mem_support_pair, h])
    show Tendsto (fun n => g n • (dense_module_construction W ι).F 1 d) atTop (𝓝 ((dense_module_construction W ι').F 1 d))
    rw [F_one_direction_identity hd, F_one_direction_identity hd]
    refine tendsto_const_nhds.congr' ((lim d).mono fun n hn => ?_)
    beta_reduce
    rw [W_equivariance _ (eval_is_local d), hn]
  · show Tendsto (fun n => g n • (dense_module_construction W ι).H 1 φ) atTop (𝓝 ((dense_module_construction W ι').H 1 φ))
    refine tendsto_const_nhds.congr' ((eventually_range hφ).mono fun n hn => ?_)
    beta_reduce
    rw [H_one_phi_identity hφ.1 hn, H_one_phi_identity hφ.1 hn, group_action_on_construction, (hneg n).trans (one_smul _ _), build_module_element]
    congr 2
    funext ω d
    exact (congrFun ((hg n d.1 d.2.1).trans (phi_expand_low_degree d.2.1).symm) ω).symm
omit hγ in
theorem m_invariant_under_embedding_dense_module_evaluation_3 (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (dense_module_construction W ι).m = (dense_module_construction W ι').m := by
  obtain ⟨g, hg, -⟩ := embedding_change_tendsto W ι ι'
  obtain ⟨n, hn, h₀⟩ := ((eventually_all.2 fun v => hg (one_point_to_finsupp v)).and (hg (e p 0))).exists
  have move : ∀ x, x ≠ 0 → loc_action (g n) (four_point_cayley_matrix p ι x) = four_point_cayley_matrix p ι' x →
      (dense_module_construction W ι').F 1 x = g n • (dense_module_construction W ι).F 1 x := fun x h0 hx => by
    rw [F_one_direction_identity h0, F_one_direction_identity h0, W_equivariance _ (eval_is_local x), hx]
  have line : ∀ v, one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v = one_point_to_finsupp v := fun v => by
    induction v using OnePoint.rec <;> rfl
  refine admissible_data_probabilistic_independence_bounds.measure_determined_by_scaled_norm _ _ ?_ fun l => le_of_eq ?_
  · have h := (dense_module_construction W ι').f_f_inner_product one_is_unit_mod_p one_is_unit_mod_p (basis_ne_zero_x 0)
    rw [move _ (basis_ne_zero_x 0) h₀, smul_preserves_distance, admissible_data_probabilistic_independence_bounds.f_f_inner_product _ one_is_unit_mod_p one_is_unit_mod_p (basis_ne_zero_x 0)] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by simpa [Measure.real] using h)
  · simp only [admissible_data_probabilistic_independence_bounds.scaled_norm_sq_fourier_mellin_transform_3, line, p_adic_norm_formula]
    rw [← _root_.dist_smul (g n) _ 0, smul_zero_eq_zero_indexed_family_kernel_3, sum_map_equivariance]
    simp only [move _ (one_point_embedding_nonzero _) (hn _), smul_comm (g n) l]
theorem F_gamma_embedding_transfer (ι ι' : ℕ ↪ ℕ) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    (dense_module_construction W ι').F γ d = transport_y_along_coloring (four_point_cayley_matrix p ι (e p 0)) ((dense_module_construction W ι).F γ (e p 0)) (four_point_cayley_matrix p ι' d) := by
  obtain ⟨h, rfl⟩ := exists_preimage_under_e hd
  obtain ⟨g, hg, lim⟩ := embedding_change_tendsto W ι ι'
  have fix := F_gamma_nonzero_direction (W := W) (ι := ι) hγ (basis_ne_zero_x 0)
  obtain ⟨n, hn⟩ := (hg (e p 0)).exists
  have eq : (dense_module_construction W ι').F γ (e p 0) = g n • (dense_module_construction W ι).F γ (e p 0) := by
    refine tendsto_nhds_unique (lim γ hγ _ (basis_ne_zero_x 0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg (e p 0)] with m hm
    rw [← section_action_gives_group_action fix, ← section_action_gives_group_action fix, hm, hn]
  rw [← hom_action_compat h (e p 0), ← hn, ← smul_F_gamma_compatibility hγ h (basis_ne_zero_x 0), eq, smul_smul]
  exact (section_action_gives_group_action fix _).symm
end dense_module_embedding

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
