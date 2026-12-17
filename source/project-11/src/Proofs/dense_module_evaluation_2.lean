module

public import Proofs.finite_support_canonical_map

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
namespace dense_module_embedding
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {ι ι' : ℕ ↪ ℕ}

theorem eval_homogenized_poly_expanded {n : ℕ} {d : finsupp_zmod_p p} (hd : support_bounded_by_range_probabilistic_independence_bounds_2 p n d) :
    submodule_x p ι d = fun ω => ∑ α : Fin n, d α * single_entry_row p (ι α) ω := funext fun ω => by
  rw [submodule_x, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
theorem eventually_finitely_supported (d : finsupp_zmod_p p) : ∀ᶠ n in atTop, support_bounded_by_range_probabilistic_independence_bounds_2 p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
theorem disjoint_from_avoiding_set {s : Finset ℕ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : ∀ l ∈ s, index_shift_fn p (ι l) ∉ I) :
    Disjoint (identity_basis p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
theorem embedding_eventually_avoids_finite_set (ι : ℕ ↪ ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) : ∀ᶠ l in atTop, index_shift_fn p (ι l) ∉ I := by
  have inj : Function.Injective fun l => index_shift_fn p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem

theorem existence_of_interpolating_function_dense_module_evaluation (ι : ℕ ↪ ℕ) {n : ℕ} {B : partition_block} {E : Fin n → product_finite_type → ZMod p} (hE : uniform_random_variable fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ g : equiv_relabeling_as_monodromy_matrix,
      (∀ d, support_bounded_by_range_probabilistic_independence_bounds_2 p n d → loc_rename g (submodule_x p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • indexed_module_construction W (identity_basis p ι (Finset.range n)) = B.tag_negate W := by
  obtain ⟨g, hg, block_to_move_alt⟩ := partition_block.exists_represents_zero_val prime_at_least_two hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [eval_homogenized_poly_expanded hd, ← hg]
    rfl
  · rw [← partition_block.depends_on_block_move_decomposition block_to_move_alt, partition_block.tag_negate]
    congr 2
    ext m
    simp [identity_basis, Fin.exists_iff]

theorem surjectivity_onto_nonzero {d : finsupp_zmod_p p} (hd : d ≠ 0) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩ : ∃ φ : monic_homogeneous_degree_condition p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h : d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have : l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨dual_eval_map p 0 + dual_eval_map p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, dual_eval_map, this],
        by simpa [dual_eval_map, h] using hl⟩
      simp [e, dual_eval_map, hn.ne, hn.ne_zero.symm]
    · exact ⟨dual_eval_map p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, dual_eval_map, hn.ne], by simp [e, dual_eval_map], h⟩
  let f : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p := LinearMap.id + φ.smulRight (d - e p 0)
  let f' : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p := LinearMap.id - φ.smulRight ((φ d)⁻¹ • (d - e p 0))
  have inv : f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]

theorem one_is_unit_mod_p : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1

variable [W.IsDense]
def filtration_yields_object (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (ι : ℕ ↪ ℕ) : admissible_data_probabilistic_independence_bounds p W.M where
  M₀ := W.M
  mass := W.mass
  a := base_tag_true W ι
  X := good_pair_to_element W ι
  B := (alg_closed_nonempty_root W.mass (good_pair_to_element W ι)).some
  φ := matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance _
  log_cubed_bound _ _ _ := rfl
theorem F_at_one_eval {d : finsupp_zmod_p p} (hd : d ≠ 0) : (filtration_yields_object W ι).F 1 d = kernel_quotient_path_construction W (submodule_x p ι d) := (filtration_yields_object W ι).F_one_eq_X hd
theorem H_at_one_eval {φ : monic_homogeneous_degree_condition p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : bounded_support_step s φ) :
    (filtration_yields_object W ι).H 1 φ = build_module_element W ι s φ := ((filtration_yields_object W ι).H_one_eq_X (hs.support_implies_nonzero h₀)).trans (canonical_map_equals_given_support hs)

variable {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ)
include hγ
theorem F_scalar_action_compat (g : eventually_basis_fixing_subgroup p) {d : finsupp_zmod_p p} (hd : d ≠ 0) : multi_poly_index_map ι g • (filtration_yields_object W ι).F γ d = (filtration_yields_object W ι).F γ (g.1 d) := by
  rw [admissible_data_probabilistic_independence_bounds.F, admissible_data_probabilistic_independence_bounds.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((filtration_yields_object W ι).B.invariant_extends_to_all_levels ⟨γ, hγ⟩).module_map_equiv g d hd

theorem F_valuation_bound {d₀ : finsupp_zmod_p p} (h₀ : d₀ ≠ 0) : stabilizer_of_fixed_point (submodule_x p ι d₀) ((filtration_yields_object W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, tail_span⟩ :=
    ((eventually_finitely_supported d₀).and (eventually_forall_ge_atTop.2 (embedding_eventually_avoids_finite_set (p := p) ι I))).exists
  refine (filtration_yields_object W ι).field_membership_via_support_decomposition (fixed_point_set_nonempty_probabilistic_independence_bounds_2 {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ h_phi => ?_) hγ g rfl
  · rintro g rfl
    have ne : c • d₀ + d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix : loc_rename g (submodule_x p ι d) = submodule_x p ι d :=
      Renaming.renaming_fixes_disjoint hI (disjoint_from_avoiding_set fun l mem => tail_span l (hl l mem)).symm (eval_depends_on_support_dense_module_evaluation subset_rfl)
    rw [F_at_one_eval ne]
    refine satisfies_probabilistic_independence_bounds_2 (eval_is_loc _) g (funext fun ω => ?_)
    simp only [eval_poly_add_gl2_transform_polynomials, eval_smul_probabilistic_independence_bounds_2]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (eventually_all_ranges hφ).exists
    have exists_bounded : bounded_support_step (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (h_phi l) fun h => hn l (by simpa [h] using hl)
    rw [H_at_one_eval hφ.1 exists_bounded]
    exact divisibility_dense_module_evaluation _ φ g I hI (disjoint_from_avoiding_set fun l hl => tail_span l (Finset.mem_Ico.1 hl).1)

omit hγ in
theorem embedding_independence_existence (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → equiv_relabeling_as_monodromy_matrix,
    (∀ d, ∀ᶠ n in atTop, loc_rename (g n) (submodule_x p ι d) = submodule_x p ι' d) ∧ ∀ γ, measurable_bdd_above_condition p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (filtration_yields_object W ι).F γ d) atTop (𝓝 ((filtration_yields_object W ι').F γ d)) := by
  choose g hg neg using fun n =>
    existence_of_interpolating_function_dense_module_evaluation (W := W) ι (well_behaved_via_embedding prime_at_least_two (Fin.valEmbedding.trans ι')) (variables_are_independent ι' (prime_at_least_two (p := p)) n)
  have carry : ∀ n d, support_bounded_by_range_probabilistic_independence_bounds_2 p n d → loc_rename (g n) (submodule_x p ι d) = submodule_x p ι' d := fun n d hd =>
    (hg n d hd).trans (eval_homogenized_poly_expanded hd).symm
  refine ⟨g, fun d => (eventually_finitely_supported d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((filtration_yields_object W ι).pull_extend_from_level_one_symmetric (filtration_yields_object W ι') (orbit_closure_subgroup g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀ : d ≠ 0 := fun h => hd (by simp [h, support_bounded_by_range_probabilistic_independence_bounds_2])
    refine tendsto_const_nhds.congr' ((eventually_finitely_supported d).mono fun n hn => ?_)
    exact (F_at_one_eval h₀).trans (by simp only [F_at_one_eval h₀, group_action_on _ (eval_is_loc d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((eventually_all_ranges hφ).mono fun n hn => ?_)
    refine (H_at_one_eval hφ.1 hn).trans ?_
    have : loc_rename (g n) (eval_finsupp_at_omega ι (hyp (Finset.range n) φ)) = eval_finsupp_at_omega ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [H_at_one_eval hφ.1 hn, group_action_hyp_product, this, neg]
    exact congrArg (_ ⊞₂ ·) (one_smul _ _).symm

omit hγ in
theorem m_invariant_under_embedding_dense_module_evaluation_2 (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (filtration_yields_object W ι).m = (filtration_yields_object W ι').m := by
  obtain ⟨g, -, lim⟩ := embedding_independence_existence W ι ι'
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have invariant_extends_to_all_levels := (one_is_unit_mod_p (p := p)).admissible_indicator hI
  have T_r_determine_point := (inner_continuous_normed_cone_structure_2.tendsto _).comp ((lim _ invariant_extends_to_all_levels _ h₀).prodMk_nhds (lim 1 one_is_unit_mod_p _ h₀))
  have mass : ∀ ι, inner_product_form ((filtration_yields_object W ι).F (I.indicator 1) (e p 0)) ((filtration_yields_object W ι).F 1 (e p 0)) = (filtration_yields_object W ι).m.real I :=
    fun ι => by
      rw [admissible_data_probabilistic_independence_bounds.f_f_invariant_under_relation _ invariant_extends_to_all_levels one_is_unit_mod_p h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h : μ ∈ I <;> simp [h]
  simp only [Function.comp_def, smul_invariant_pairing, mass] at T_r_determine_point
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds T_r_determine_point)

theorem F_transfer_between_embeddings (ι ι' : ℕ ↪ ℕ) {d : finsupp_zmod_p p} (hd : d ≠ 0) :
    (filtration_yields_object W ι').F γ d = transport_point_along_coloring (submodule_x p ι (e p 0)) ((filtration_yields_object W ι).F γ (e p 0)) (submodule_x p ι' d) := by
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := F_valuation_bound (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := surjectivity_onto_nonzero hd
  obtain ⟨g, carry, lim⟩ := embedding_independence_existence W ι ι'
  rw [← F_scalar_action_compat hγ h h₀, ← hom_action_on_divisors, ← (equiv_and_proj_fixed_point (nonzero_divisor_has_property h₀) fix).1 _ _ (nonzero_divisor_has_property h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, satisfies_eval_eq_smul fix]
end dense_module_embedding

end entropy_decomposition_determinant.probabilistic_independence_bounds
