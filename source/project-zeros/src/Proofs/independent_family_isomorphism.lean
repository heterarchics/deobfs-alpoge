module

public import Proofs.power_map_measurable_approx
public import Proofs.flat_representations_integrability
public import Proofs.call_option_integrability
import Proofs.submodule_lattice_preserve
import Proofs.indicator_matrix_lattice

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

section uniform_random_variable

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → Γ}

theorem uniform_random_variable.stab_one (hE : uniform_random_variable fun ω α => E α ω) (α : σ) : uniform_random_variable (E α) := (indep_pi_iff.mp hE).1 α

theorem uniform_random_variable.equiv_reindex [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : uniform_random_variable fun ω α => E α ω)
    {i : τ → σ} (hi : Function.Injective i) : uniform_random_variable fun ω t => E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t => x (i t), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact uniform_random_variable.comp hE (surjective_add_hom_is_measurable f fun y =>
    ⟨Function.extend i y 0, funext fun t => hi.extend_apply y 0 t⟩)

theorem uniform_random_variable.indep_element_vs_rest (hE : uniform_random_variable fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  Indep.mono (indep_pair_iff_probabilistic_independence_bounds_3.mp (independent_family_measure.indep_equiv_map hE (Equiv.funSplitAt a Γ) :
      uniform_random_variable (shifted_pair (E a) fun ω (b : {b // b ≠ a}) => E b ω))).2.2 (fun _ _ hω => hω)
    fun _ _ hω => funext fun t => congrFun hω ⟨i t, hi t⟩

theorem exists_indep_zmod_family (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → product_finite_type → ZMod p, uniform_random_variable fun ω α => E α ω :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ⟨_, a_measurable (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem uniform_random_variable.equiv_basis_exists {E' : σ → product_finite_type → Γ} (hE : uniform_random_variable fun ω α => E α ω)
    (h_k_exists_2 : uniform_random_variable fun ω α => E' α ω) : ∃ g : equiv_relabeling_as_monodromy_matrix, ∀ α, probabilistic_independence_bounds.loc_action g (E α) = E' α :=
  (conj' hE.1 h_k_exists_2.1 (independent_family_measure.independent_implies_2 hE h_k_exists_2)).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α

end uniform_random_variable

theorem flat_rep_sum {L : Type} [valued_complete_lattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {Φ : step_function_structure_entropy_decomposition_determinant.Flat L ν} {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (span_of_finset_pairwise s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω => (l.map fun α => X α ω).sum)
      (List.foldr (fun u v => normed_smul_metric_space.box u v) 0 (l.map x)) := fun l => by
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.Flat.zero_2 Φ
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [span_of_finset_pairwise, Finset.sum_toList] using key s.toList

section section_context

variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
  (hφ : ∀ S : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit S) = finite_strict_complete_distance.is_pow_of_succ S)

theorem flat_rep_sum_commutes {σ : Type} (s : Finset σ) (x : σ → M.F) :
    finite_strict_complete_distance.lift_filter_from_submodule φ hφ (span_of_finset_pairwise s x) = span_of_finset_pairwise s fun α => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x α) := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => exact finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ hφ
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, ih]

theorem map_preserves_matroid_filtration_valuation_4 (x : M.F) : (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x).pushforward_measure = x.pushforward_measure := finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4 φ hφ x

theorem isometry_preserves_distance_probabilistic_independence_bounds_4 (x y : M.F) (a : ℝ) :
    step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x) (finite_strict_complete_distance.lift_filter_from_submodule φ hφ y) a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold x y a := by
  unfold step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold finite_strict_complete_distance.lift_filter_from_submodule
  rw [step_function_structure_entropy_decomposition_determinant.gauge_preserved _ _ _ φ.hom_map_inf_hom_submodule_lattice_action_3]

theorem isometry_preserves_pointwise_distance {J : Type} {x x' : J → M.F} (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x') :
    step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun j => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x j)) fun j => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x' j) :=
  ⟨fun j => finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation φ hφ (h.top_relation j), fun i j =>
    ⟨finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 φ hφ (h.top_relation i) (h.transitive_via i j).1,
      finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 φ hφ (h.top_relation i) (h.transitive_via i j).2⟩⟩

end section_context

section Model

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type}

theorem group_action_preserves_distance (g : equiv_relabeling_as_monodromy_matrix) (x y : W.M.F) (a : ℝ) :
    step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (g • x) (g • y) a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold x y a :=
  isometry_preserves_distance_probabilistic_independence_bounds_4 (W.act.hom g) (W.log_bound_invariant g Unit) x y a

theorem stabilizer_of_coloring.independent_family_closed_under_step_ops {Z : product_finite_type → Γ} {y z : W.M.F} (hy : stabilizer_of_coloring Z y) (hz : stabilizer_of_coloring Z z) (a b : ℝ) :
    stabilizer_of_coloring Z (step_function_structure_entropy_decomposition_determinant.of_submodule (y.step a ⊓ z.step b) : W.M.F) ∧
      stabilizer_of_coloring Z (step_function_structure_entropy_decomposition_determinant.of_submodule (y.step a ⊔ z.step b) : W.M.F) := by
  have reduce_polynomial_identity_to_S : ∀ {x : W.M.F}, stabilizer_of_coloring Z x → ∀ g : ↥equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z →
      ∀ c, (W.act.hom g).app Unit (x.step c) = x.step c := by
    intro x hx g hg c
    rw [← admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, hx g hg]
  constructor <;> intro g hg <;>
  · rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    unfold admissible_structure_entropy_decomposition_determinant.cyclic_permutation finite_strict_complete_distance.lift_filter_from_submodule
    rw [step_function_structure_entropy_decomposition_determinant.f_preserves_step]
    simp only [OrderHom.coe_mk, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_sup_hom_submodule_lattice_action_3, reduce_polynomial_identity_to_S hy g hg, reduce_polynomial_identity_to_S hz g hg]

theorem val_mul_on_independent_step [W.IsDense] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : stabilizer_of_coloring Z y) (a b : ℝ) :
    val ((kernel_quotient_path_construction W E).step a ⊓ y.step b) = val ((kernel_quotient_path_construction W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.indep_implies_exists_basis h
  have h_all_steps : all_steps_in_complement_family W B.I (B.g⁻¹ • y) := stabilizer_of_coloring.sqrt_2 hy hoff
  have hY : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker (loc_action B.g⁻¹ E)) B.I := by
    unfold tree_node_tree_pullback_submodule.is_pull_family
    rw [← tree_node_tree_pullback_submodule.move_le_iff_le (B.g : Equiv.Perm product_finite_type), ← ker_action_eq_move, independent_family_measure.rename_involutive]
    exact hon
  have hF : B.g⁻¹ • kernel_quotient_path_construction W E = kernel_quotient_path_construction W (loc_action B.g⁻¹ E) := W_equivariance B.g⁻¹ h.1
  have reduce_polynomial_identity_to_S : ∀ (x : W.M.F) (c : ℝ),
      (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ => rfl
  have hU : (kernel_quotient_path_construction W (loc_action B.g⁻¹ E)).step a ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F B.I :=
    ⟨path_x.F (Setoid.ker (loc_action B.g⁻¹ E)), a, ⟨B.I, path_x.map_F_preserves_support hY⟩, path_x.map_F_preserves_support hY, rfl⟩
  have key := of_submodule hU (ι := Unit) (h_all_steps b)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at key
  calc val ((kernel_quotient_path_construction W E).step a ⊓ y.step b)
      = finite_strict_complete_distance.is_pow_of_succ ((B.g⁻¹ • y).step b ⊓ (kernel_quotient_path_construction W (loc_action B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← reduce_polynomial_identity_to_S, ← reduce_polynomial_identity_to_S, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, W.log_bound_invariant]
        rfl
    _ = val ((kernel_quotient_path_construction W E).step a) * val (y.step b) := by
        rw [key, ← hF, ← reduce_polynomial_identity_to_S, ← reduce_polynomial_identity_to_S, W.log_bound_invariant, W.log_bound_invariant]
        exact mul_comm _ _

end Model

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)

namespace dense_data_structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod p} {e : product_finite_type → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem measure_is_finite_quadratic_form_energy_orthogonality : IsFiniteMeasure D.m := (dense_data_structure.measure_properties_quadratic_form_energy_orthogonality_3 D).1

theorem measure_complement_zero : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (dense_data_structure.measure_properties_quadratic_form_energy_orthogonality_3 D).2.1

theorem integral_agrees_on_ico (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') (he : uniform_random_variable e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.filter_set_def γ e = D.filter_set_def γ' e := by
  refine dense_data_structure.congr D hγ hγ' he ?_
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun μ hμ hmem => hμ (h μ hmem)) (dense_data_structure.measure_properties_quadratic_form_energy_orthogonality_3 D).2.1

theorem integral_invariant_under_composition (hγ : measurable_bdd_above_on_Ico p γ) (he : uniform_random_variable e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.filter_set_def (γ ∘ compose_power_map p √q) e = D.filter_set_def γ e := by
  have bounded_integral_power_and_root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  rw [bounded_integral_power_and_root]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  exact D.integral_agrees_on_ico (measurable_bdd_above_on_Ico.compose_power_map hγ hpos) hγ he fun μ hμ => by
    simp only [Function.comp_apply, power_map_idempotent n hμ]

theorem dist_squared_integral (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') (he : uniform_random_variable e) :
    dist (D.filter_set_def γ e) (D.filter_set_def γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have hm := dense_data_structure.measure_properties_quadratic_form_energy_orthogonality_3 D
  have : IsFiniteMeasure D.m := hm.1
  have i_two_ge_one := embedding_homomorphism_construction.mul_integrable hm.2.1 hγ hγ
  have alpha_plus_three_le_two_pow_i_two := embedding_homomorphism_construction.mul_integrable hm.2.1 hγ' hγ'
  have index_type_d_lower_bound_one := embedding_homomorphism_construction.mul_integrable hm.2.1 hγ hγ'
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, ← normed_smul_metric_space.norm_sq_eq_sq_norm, ← normed_smul_metric_space.norm_sq_eq_sq_norm, dense_data_structure.invariant_x D hγ hγ he,
    dense_data_structure.invariant_x D hγ' hγ' he, dense_data_structure.invariant_x D hγ hγ' he, ← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact i_two_ge_one.add alpha_plus_three_le_two_pow_i_two
  · exact index_type_d_lower_bound_one.const_mul 2

def field_element_sum (γ : σ → ℝ → ℝ≥0) (E : σ → product_finite_type → ZMod p) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun α => D.filter_set_def (γ α) (E α)

omit [W.IsDense] in
theorem eval_is_nonneg (hγ : measurable_bdd_above_on_Ico p γ) (hE : uniform_random_variable fun ω α => E α ω) (α : σ) :
    stabilizer_of_coloring (fun ω α => E α ω) (D.filter_set_def γ (E α)) :=
  stabilizer_of_coloring.mono (Eqv.span_implies (D.eqv γ hγ) (uniform_random_variable.stab_one hE α)) fun _ _ hω => congrFun hω α

omit [W.IsDense] in
theorem combined_element_in_independent_family {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_on_Ico p (γ α)) (hE : uniform_random_variable fun ω α => E α ω) :
    stabilizer_of_coloring (fun ω α => E α ω) (D.field_element_sum γ E) := fun g hg => by
  unfold dense_data_structure.field_element_sum; rw [smul_finite_sum]
  exact congrArg _ (funext fun α => D.eval_is_nonneg (hγ α) hE α g hg)

omit [W.IsDense] in
theorem group_action_on_combined_element (g : equiv_relabeling_as_monodromy_matrix) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_on_Ico p (γ α))
    (hE : uniform_random_variable fun ω α => E α ω) : g • D.field_element_sum γ E = D.field_element_sum γ fun α => loc_action g (E α) := by
  unfold dense_data_structure.field_element_sum; rw [smul_finite_sum]
  exact congrArg _ (funext fun α => D.eqv (γ α) (hγ α) g (E α) (uniform_random_variable.stab_one hE α))

theorem orthogonality_of_distinct_indices (hγ : measurable_bdd_above_on_Ico p γ) (hE : uniform_random_variable fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y : W.M.F} (hy : stabilizer_of_coloring (fun ω t => E (i t) ω) y) :
    inner_product_form (D.filter_set_def γ (E a)) y = 0 :=
  inner_indep_families_zero (uniform_random_variable.indep_element_vs_rest hE hi) ((dense_data_structure.output_satisfies D hγ).apply_satisfies _ (uniform_random_variable.stab_one hE a))
    (Eqv.span_implies (D.eqv γ hγ) (uniform_random_variable.stab_one hE a)) hy

theorem exists_flat_measure_rep (hE : uniform_random_variable fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, measurable_bdd_above_on_Ico p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.filter_set_def (γ j) (E (a j))) := by
  obtain ⟨E', h_k_exists_2⟩ := exists_indep_zmod_family p ((α : σ) × Fin ((fun _ : σ => 1) α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ :=
    dense_data_structure.sup_step_equiv D (fun _ => 1) (fun _ => Nat.one_pos) hE h_k_exists_2
  have hc' : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun j => x (a j, ⟨γ j, hγ j⟩)) fun j => x' (a j, ⟨γ j, hγ j⟩) :=
    ⟨fun _ => hc.top_relation _, fun _ _ => hc.transitive_via _ _⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality.exists_flat_measure_rep (isometry_preserves_pointwise_distance φ hφ hc')
  exact ⟨ν, hν, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem nonneg_inner_product_with_gaussian {γ : ℝ → ℝ≥0} {e : product_finite_type → ZMod p} (hγ : measurable_bdd_above_on_Ico p γ) (he : uniform_random_variable e)
    {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {u : W.M.F} (hu : stabilizer_of_coloring Z u) : 0 ≤ inner_product_form (D.filter_set_def γ e) u :=
  nonneg_pairing_probabilistic_independence_bounds_3 (dense_data_structure.output_satisfies D hγ) (dense_data_structure.le D hγ hγ fun _ _ => le_rfl) he
    (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hu one_point_weighted_sum_probabilistic_independence_bounds)

omit [W.IsDense] in
private theorem step_preserves_locally_constant {Δ : Type} {Z : product_finite_type → Δ} {y : W.M.F} (hy : stabilizer_of_coloring Z y) (a : ℝ) :
    stabilizer_of_coloring Z (step_function_structure_entropy_decomposition_determinant.of_submodule (y.step a) : W.M.F) := by
  simpa using (stabilizer_of_coloring.independent_family_closed_under_step_ops hy hy a a).1

private theorem step_preserves_gaussian_orthogonality {γ : ℝ → ℝ≥0} {e : product_finite_type → ZMod p} (hγ : measurable_bdd_above_on_Ico p γ)
    (he : uniform_random_variable e) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {y : W.M.F} (hy : stabilizer_of_coloring Z y)
    (h0 : inner_product_form (D.filter_set_def γ e) y = 0) (a : ℝ) : inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (y.step a) : W.M.F) (D.filter_set_def γ e) = 0 :=
  step_function_structure_entropy_decomposition_determinant.step_preserves_zero_measure (is_nonpositive_on_special_set.step_mean ((dense_data_structure.output_satisfies D hγ).apply_satisfies e he))
    (fun b => by rw [normed_smul_metric_space.inner_symm_normed_cone_structure]; exact nonneg_inner_product_with_gaussian D hγ he one_point_weighted_sum_probabilistic_independence_bounds (step_preserves_locally_constant hy b))
    (by rw [normed_smul_metric_space.inner_symm_normed_cone_structure]; exact h0) a

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν}

theorem flat_independent_product_zero (hγ : measurable_bdd_above_on_Ico p γ) (he : uniform_random_variable e) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    {y z : W.M.F} (successor_x : stabilizer_of_coloring Z y) (cubic_polynomial_log_height_main_inequality : stabilizer_of_coloring Z z) (growth_bound_member : inner_product_form (D.filter_set_def γ e) y = 0)
    (label_set : inner_product_form (D.filter_set_def γ e) z = 0) {f g h : Ω → ℝ} (rho_x_equals_T : Φ.Rep f (D.filter_set_def γ e)) (ry : Φ.Rep g y)
    (derivation_int_unique : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := stabilizer_of_coloring.independent_family_closed_under_step_ops successor_x cubic_polynomial_log_height_main_inequality
  exact step_function_structure_entropy_decomposition_determinant.Flat.flat_independent_product_zero rho_x_equals_T ry derivation_int_unique
    (fun a b => by rw [normed_smul_metric_space.inner_symm_normed_cone_structure]; exact nonneg_inner_product_with_gaussian D hγ he one_point_weighted_sum_probabilistic_independence_bounds (hfix a b).1)
    (fun a b => by rw [normed_smul_metric_space.inner_symm_normed_cone_structure]; exact nonneg_inner_product_with_gaussian D hγ he one_point_weighted_sum_probabilistic_independence_bounds (hfix a b).2)
    (step_preserves_gaussian_orthogonality D hγ he one_point_weighted_sum_probabilistic_independence_bounds successor_x growth_bound_member) (step_preserves_gaussian_orthogonality D hγ he one_point_weighted_sum_probabilistic_independence_bounds cubic_polynomial_log_height_main_inequality label_set) hF int

theorem flat_cross_energy_add (hγ : measurable_bdd_above_on_Ico p γ) (he : uniform_random_variable e) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    {y z : W.M.F} (successor_x : stabilizer_of_coloring Z y) (cubic_polynomial_log_height_main_inequality : stabilizer_of_coloring Z z) (growth_bound_member : inner_product_form (D.filter_set_def γ e) y = 0)
    (label_set : inner_product_form (D.filter_set_def γ e) z = 0) {f g h : Ω → ℝ} (rho_x_equals_T : Φ.Rep f (D.filter_set_def γ e)) (ry : Φ.Rep g y)
    (derivation_int_unique : Φ.Rep h z) (a : ℝ) :
    step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (D.filter_set_def γ e ⊞₂ y) z a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (D.filter_set_def γ e) z a + step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold y z a := by
  refine step_function_structure_entropy_decomposition_determinant.Flat.flat_cross_energy_add rho_x_equals_T ry derivation_int_unique a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.measurable_coe_x derivation_int_unique measurableSet_Ici
  have h_sum_elim_eq : (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) =
      fun ω => f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, h_sum_elim_eq]
  exact D.flat_independent_product_zero hγ he one_point_weighted_sum_probabilistic_independence_bounds successor_x cubic_polynomial_log_height_main_inequality growth_bound_member label_set rho_x_equals_T ry derivation_int_unique
    (F := fun q => if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (h_sum_elim_eq ▸ ((Φ.memLp rho_x_equals_T).integrable_mul (Φ.memLp ry)).indicator hA)

theorem gaussian_power_integrable (hγ : measurable_bdd_above_on_Ico p γ) (he : uniform_random_variable e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.filter_set_def γ e).pushforward_measure := by
  obtain ⟨ρ, hle⟩ := hγ.bounded_probabilistic_independence_bounds
  have hγ' : measurable_bdd_above_on_Ico p (fun μ => ρ - γ μ) := (measurable_bdd_above_on_Ico.const ρ).comp_2 hγ.1
  have house_one_le_one_house_function_and_theta_polynomials : measurable_bdd_above_on_Ico p (1 : ℝ → NNReal) := measurable_bdd_above_on_Ico.const 1
  have height_product_bound_height_invariance_and_dependence : normed_smul_metric_space.box (D.filter_set_def γ e) (D.filter_set_def (fun μ => ρ - γ μ) e) = ρ • kernel_quotient_path_construction W e := by
    rw [← dense_data_structure.add D hγ hγ' he,
      D.integral_agrees_on_ico (hγ.add hγ') (house_one_le_one_house_function_and_theta_polynomials.smul ρ) he
        (fun μ hμ => by simp [add_tsub_cancel_of_le (hle μ hμ)]),
      dense_data_structure.smul D house_one_le_one_house_function_and_theta_polynomials he, D.one e he]
  have hfix : stabilizer_of_coloring e (D.filter_set_def γ e) := fun g hg => by rw [D.eqv γ hγ g e he, hg]
  have co_intertwining := step_function_structure_entropy_decomposition_determinant.integral_inequality_midpoint (x := D.filter_set_def γ e) (y := D.filter_set_def (fun μ => ρ - γ μ) e)
    (fun a => by rw [normed_smul_metric_space.inner_symm_normed_cone_structure]; exact nonneg_inner_product_with_gaussian D hγ' he he.1 (step_preserves_locally_constant hfix a))
  rw [height_product_bound_height_invariance_and_dependence] at co_intertwining
  have analyticity_hyp := W_Z_is_gaussian (W := W) he.1
  have top_val_eq : entropy_decomposition_determinant.top_val (W.M.Sub Unit) = 1 := by rw [← step_function_structure_entropy_decomposition_determinant.marginal_total_mass (kernel_quotient_path_construction W e), analyticity_hyp]; simp
  have h_norm_sq_bound_4 : ∀ x : W.M.F, IsProbabilityMeasure x.pushforward_measure := fun x =>
    isProbabilityMeasure_iff_real.2 (by rw [step_function_structure_entropy_decomposition_determinant.marginal_total_mass, top_val_eq])
  have h_sieve_weight_2 : ∀ x : W.M.F, is_nonpositive_on_special_set x → ∫ t, t ∂x.pushforward_measure = 0 := fun x hx => is_nonpositive_on_special_set.step_mean hx
  refine integrable_abs_pow_of_call_dominance (μ := (D.filter_set_def γ e).pushforward_measure) (μ' := (ρ • kernel_quotient_path_construction W e).pushforward_measure) ?_ ?_ ?_
    co_intertwining n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (step_function_structure_entropy_decomposition_determinant.pair_fst_integrable _ _)
  · intro s
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_orthogonal_pair_lattice_steps, analyticity_hyp, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · rw [h_sieve_weight_2 _ ((dense_data_structure.output_satisfies D hγ).apply_satisfies e he), h_sieve_weight_2 _ (is_nonpositive_on_special_set.smul (loc_implies_of_construction he.1) ρ)]

omit [IsFiniteMeasure ν] in
theorem gaussian_rep_implies_integrable (hγ : measurable_bdd_above_on_Ico p γ) (he : uniform_random_variable e) {f : Ω → ℝ} (rho_x_equals_T : Φ.Rep f (D.filter_set_def γ e)) :
    allMomentsIntegrable ν f :=
  ⟨Φ.measurable_coe_x rho_x_equals_T, fun n => (step_function_structure_entropy_decomposition_determinant.Flat.integrable_iff_comp_integrable rho_x_equals_T (F := fun t => |t| ^ n)
    (by fun_prop)).1 (D.gaussian_power_integrable hγ he n)⟩

end dense_data_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
