module
public import Proofs.cone_bound_integrals
public import Proofs.cone_evaluation_embedding
public import Proofs.det_truncation_invariance
public import Proofs.cone_decomposition_validity
public import Proofs.cone_construction_properties
public import Proofs.cone_set_integrability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}

omit [Fact p.Prime] in
private theorem pred_dom_of_le {f γ : ℝ → ℝ≥0} (hf : Measurable f) (hγ : measurable_bdd_above_on_Ico p γ) (hle : ∀ μ, f μ ≤ γ μ) :
    measurable_bdd_above_on_Ico p f := by
  refine ⟨hf, ?_⟩
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hle μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem Lp_sum_closed {f γ : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) (hγ : measurable_bdd_above_on_Ico p γ) : measurable_bdd_above_on_Ico p (f + γ) := by
  refine ⟨hf.1.add hγ.1, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨B + C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hB ⟨μ, hμ, rfl⟩) (hC ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem Lp_scalar_multiple (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) : measurable_bdd_above_on_Ico p (k • f) := by
  have hm : Measurable (k • f) := by
    have : k • f = fun μ => (k : ℝ≥0) * f μ := by
      funext μ
      simp [nsmul_eq_mul]
    rw [this]
    exact measurable_const.mul hf.1
  refine ⟨hm, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  refine ⟨k • B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact nsmul_le_nsmul_right (hB ⟨μ, hμ, rfl⟩) k

private theorem cone_coefficient_Lp_bound {ω c : ℝ → ℝ≥0} (hω : measurable_bdd_above_on_Ico p ω) (hc : measurable_bdd_above_on_Ico p c) (i : Fin (r + 1)) (m : ℕ) :
    approximation_transfer_3 p (additive_combinatorics_sieve.Cone.C_times_triple_nested_bound (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 ω) (additive_combinatorics_sieve.Cone.truncate_at_j 1 c) i) p m) := by
  have hγ : measurable_bdd_above_on_Ico p ((r - (i : ℕ)) • ω + c) := Lp_sum_closed (Lp_scalar_multiple _ hω) hc
  have height_bound_bilinear : ∀ k μ, linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 ω) (additive_combinatorics_sieve.Cone.truncate_at_j 1 c) i k μ ≤
      ((r - (i : ℕ)) • ω + c) μ := by
    intro k μ
    simp only [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hmeas : ∀ k, Measurable (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 ω) (additive_combinatorics_sieve.Cone.truncate_at_j 1 c) i k) := by
    intro k
    have h1 := (Lp_scalar_multiple (r - (i : ℕ)) hω).1
    simp only [linear_weight_family, additive_combinatorics_sieve.Cone.truncate_at_j]
    split_ifs
    · exact h1.add hc.1
    · simp only [_root_.smul_zero, add_zero]
      exact measurable_const
  refine ⟨pred_dom_of_le ?_ hγ fun μ => ?_, fun μ hμ => ?_⟩
  · exact ((hmeas m).sub (hmeas (m + 1))).indicator additive_combinatorics_sieve.Cone.cone_set_is_measurable
  · simp only [additive_combinatorics_sieve.Cone.C_times_triple_nested_bound, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
    exact (Set.indicator_le_self _ _ μ).trans (tsub_le_self.trans (height_bound_bilinear m μ))
  · simp only [additive_combinatorics_sieve.Cone.C_times_triple_nested_bound, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
    exact Set.indicator_of_notMem hμ _

private theorem cone_group_action_commutes {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, approximation_transfer_3 p (additive_combinatorics_sieve.Cone.C_times_triple_nested_bound a p m)) (g : equiv_relabeling_as_monodromy_matrix)
    {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) : g • additive_combinatorics_sieve.mollifier_function_construction S n a E = additive_combinatorics_sieve.mollifier_function_construction S n a (loc_action g E) := by
  rw [additive_combinatorics_sieve.Cone.cone_sum_decomposition_cone_evaluation_decomposition, additive_combinatorics_sieve.Cone.cone_sum_decomposition_cone_evaluation_decomposition, smul_finite_sum]
  exact finset_sum_congr_modular_pair_constructions fun m hm => (S.G_satisfies_property (ha m) (Finset.mem_range.1 hm)).eqv g E hE

private theorem multi_cone_group_action_commutes {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α m, approximation_transfer_3 p (additive_combinatorics_sieve.Cone.C_times_triple_nested_bound (A α) p m)) (g : equiv_relabeling_as_monodromy_matrix) {F : product_finite_type → σ → ZMod (p ^ n)} (hF : uniform_random_variable F) :
    g • additive_combinatorics_sieve.Cone.cone_module_from_family S n A F = additive_combinatorics_sieve.Cone.cone_module_from_family S n A (loc_action g F) := by
  simp only [additive_combinatorics_sieve.Cone.cone_module_from_family, smul_finite_sum]
  exact finset_sum_congr_modular_pair_constructions fun α _ => cone_group_action_commutes S (hA α) g (((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 α)

theorem independent_zeta_function_embedding {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ 1)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {Δ : Type} {Z' : product_finite_type → Δ}
    (h_sets_eq : Indep Z Z') :
    ∃ (ι : ℕ ↪ ℕ) (g : equiv_relabeling_as_monodromy_matrix), loc_action g Z = embedding_zmod_evaluation ι r ∧
      (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).is_compatible_with (loc_action g Z') := by
  classical
  obtain ⟨B, hB, hoff⟩ := uniform_random_variable.indep_implies_exists_basis one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq
  have hq : 2 ≤ p ^ 1 := by rw [pow_one]; exact (Fact.out : p.Prime).two_le
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨g, hg, hcov⟩ := partition_block.exists_move_matching_indexed_family (q := p ^ 1) (E := fun (α : Fin (r + 1)) ω => Z ω α) hq hB one_point_weighted_sum_probabilistic_independence_bounds
    (Fin.valEmbedding.trans (Function.Embedding.refl ℕ))
  refine ⟨Function.Embedding.refl ℕ, g⁻¹, ?_, ?_⟩
  · funext ω l
    have h1 := congrFun (hg l) (g.1 ω)
    simp only [loc_action, Function.comp_apply, Equiv.symm_apply_apply] at h1
    show Z ((g⁻¹ : equiv_relabeling_as_monodromy_matrix).1.symm ω) l = teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0) ω
    have h2 : (g⁻¹ : equiv_relabeling_as_monodromy_matrix).1.symm ω = g.1 ω := by
      rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [h2, ← h1, teichmuller_rep_eval, eval_single_probabilistic_independence_bounds]
    rfl
  · have h2 : (partition_block.mk g (Finset.univ.image fun α : Fin (r + 1) =>
        index_split (p ^ 1) ((Fin.valEmbedding.trans (Function.Embedding.refl ℕ)) α))).is_compatible_with Z' :=
      ⟨hoff.1, hcov ▸ hoff.2⟩
    have h3 := independent_family_measure.preserved_under_move_independent_family_measure_3 h2 g⁻¹
    convert h3 using 1
    simp only [partition_block.move, partition_block.identity_basis, inv_mul_cancel]
    congr 1
    ext x
    simp [character_set_range, Fin.exists_iff]


theorem group_action_preserves_convolution {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ 1)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {ω c : ℝ → ℝ≥0}
    (hω : measurable_bdd_above_on_Ico p ω) (hc : measurable_bdd_above_on_Ico p c) (g : equiv_relabeling_as_monodromy_matrix) (w : option_int_type) :
    g • cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 ω) (additive_combinatorics_sieve.Cone.truncate_at_j 1 c)) Z w =
      cone_family_by_option_int S 1 (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 ω) (additive_combinatorics_sieve.Cone.truncate_at_j 1 c)) (loc_action g Z) w := by
  have hA : ∀ (i : Fin (r + 1)) m,
      approximation_transfer_3 p (additive_combinatorics_sieve.Cone.C_times_triple_nested_bound (linear_weight_family r (additive_combinatorics_sieve.Cone.truncate_at_j 1 ω) (additive_combinatorics_sieve.Cone.truncate_at_j 1 c) i) p m) :=
    cone_coefficient_Lp_bound hω hc
  cases w with
  | none =>
    exact multi_cone_group_action_commutes S (fun α m => hA (Fin.rev α) m) g one_point_weighted_sum_probabilistic_independence_bounds
  | some v =>
    exact multi_cone_group_action_commutes S hA g (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)


end spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
