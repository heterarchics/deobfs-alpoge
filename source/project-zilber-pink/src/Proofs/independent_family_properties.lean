module

public import Proofs.power_map_lp_approximation
public import Proofs.flat_representations_integrability
public import Proofs.call_option_integrability
import Proofs.submodule_lattice_preserve
import Proofs.indicator_matrix_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Eqv
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Eqv (span_implies)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Eqv
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (independent_implies rename_involutive)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (coloring_stabilizer_with_local_implies_exists_coloring_stabilizer identity_lift_in_equivalence_class)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.is_nonpositive_on_special_set
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.is_nonpositive_on_special_set (step_mean smul)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.is_nonpositive_on_special_set
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (dep_surjective_index mono)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (all_steps_in_complement_family inner_indep_families_zero surjective_add_hom_is_measurable smul_finite_sum lift_equiv nonneg_pairing_probabilistic_independence_bounds_3)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (ker_action_eq_move W_Z_is_gaussian indep_pi_iff)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction (product_gamma_integrable)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data (H loc_action)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.proper_analytic_action_data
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

section proper_analytic_action_data

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → saturation_set → Γ}

theorem proper_analytic_action_data.one_2 (hE : proper_analytic_action_data fun ω α => E α ω) (α : σ) : proper_analytic_action_data (E α) := (indep_pi_iff.mp hE).1 α

theorem proper_analytic_action_data.indep_family_reindex [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : proper_analytic_action_data fun ω α => E α ω)
    {i : τ → σ} (hi : Function.Injective i) : proper_analytic_action_data fun ω t => E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t => x (i t), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact proper_analytic_action_data.comp hE (surjective_add_hom_is_measurable f fun y =>
    ⟨Function.extend i y 0, funext fun t => hi.extend_apply y 0 t⟩)

theorem proper_analytic_action_data.indep_element_vs_rest (hE : proper_analytic_action_data fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  Indep.mono (indep_pair_iff_probabilistic_independence_bounds_3.mp (independent_family_measure.equiv_preserves_valid_config hE (Equiv.funSplitAt a Γ) :
      proper_analytic_action_data (pair_height_add (E a) fun ω (b : {b // b ≠ a}) => E b ω))).2.2 (fun _ _ hω => hω)
    fun _ _ hω => funext fun t => congrFun hω ⟨i t, hi t⟩

theorem exists_indep_zmod_family (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → saturation_set → ZMod p, proper_analytic_action_data fun ω α => E α ω :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ⟨_, slice_preserves_validity (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem proper_analytic_action_data.equiv_basis_exists {E' : σ → saturation_set → Γ} (hE : proper_analytic_action_data fun ω α => E α ω)
    (h_k_exists_3 : proper_analytic_action_data fun ω α => E' α ω) : ∃ g : equiv_relabeling_as_monodromy_matrix, ∀ α, probabilistic_independence_bounds.loc_action g (E α) = E' α :=
  (conj' hE.1 h_k_exists_3.1 (independent_family_measure.independent_implies hE h_k_exists_3)).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α

end proper_analytic_action_data

theorem flat_rep_sum {L : Type} [valued_complete_lattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {Φ : step_function_structure_entropy_decomposition_determinant.Flat L ν} {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → step_function_structure_entropy_decomposition_determinant L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (span_of_finset_pairwise s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω => (l.map fun α => X α ω).sum)
      (List.foldr (fun u v => normed_smul_metric_space.box u v) 0 (l.map x)) := fun l => by
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.Flat.integrable_zero_2 Φ
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [span_of_finset_pairwise, Finset.sum_toList] using key s.toList

section section_context_2

variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
  (hφ : ∀ S : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit S) = finite_strict_complete_distance.theta_log_map S)

theorem flat_rep_sum_commutes {σ : Type} (s : Finset σ) (x : σ → M.F) :
    finite_strict_complete_distance.lift_filter_from_submodule φ hφ (span_of_finset_pairwise s x) = span_of_finset_pairwise s fun α => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x α) := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => exact finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ hφ
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, ih]

theorem isometry_preserves_norm_probabilistic_independence_bounds_3 (x : M.F) : (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x).measure_m_equals_opaque_constant = x.measure_m_equals_opaque_constant := finite_strict_complete_distance.isometry_preserves_norm_probabilistic_independence_bounds_3 φ hφ x

theorem isometry_preserves_distance_probabilistic_independence_bounds_4 (x y : M.F) (a : ℝ) :
    step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x) (finite_strict_complete_distance.lift_filter_from_submodule φ hφ y) a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold x y a := by
  unfold step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold finite_strict_complete_distance.lift_filter_from_submodule
  rw [step_function_structure_entropy_decomposition_determinant.gauge_preserved _ _ _ φ.hom_map_inf_hom_submodule_lattice_action_3]

theorem isometry_preserves_pointwise_distance {J : Type} {x x' : J → M.F} (h : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x') :
    step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun j => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x j)) fun j => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (x' j) :=
  ⟨fun j => finite_strict_complete_distance.map_preserves_relation_matroid_filtration_valuation φ hφ (h.weight_inverse_exists j), fun i j =>
    ⟨finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 φ hφ (h.weight_inverse_exists i) (h.transitive_via i j).1,
      finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 φ hφ (h.weight_inverse_exists i) (h.transitive_via i j).2⟩⟩

end section_context_2

section Model

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type}

theorem group_action_preserves_distance (g : equiv_relabeling_as_monodromy_matrix) (x y : W.M.F) (a : ℝ) :
    step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (g • x) (g • y) a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold x y a :=
  isometry_preserves_distance_probabilistic_independence_bounds_4 (W.act.hom g) (W.log_bound_invariant g Unit) x y a

theorem stabilizer_of_coloring.independent_family_closed_under_step_ops {Z : saturation_set → Γ} {y z : W.M.F} (hy : stabilizer_of_coloring Z y) (hz : stabilizer_of_coloring Z z) (a b : ℝ) :
    stabilizer_of_coloring Z (step_function_structure_entropy_decomposition_determinant.lift_equiv (y.step a ⊓ z.step b) : W.M.F) ∧
      stabilizer_of_coloring Z (step_function_structure_entropy_decomposition_determinant.lift_equiv (y.step a ⊔ z.step b) : W.M.F) := by
  have reduce_polynomial_identity_to_S : ∀ {x : W.M.F}, stabilizer_of_coloring Z x → ∀ g : ↥equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z →
      ∀ c, (W.act.hom g).app Unit (x.step c) = x.step c := by
    intro x hx g hg c
    rw [← admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, hx g hg]
  constructor <;> intro g hg <;>
  · rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    unfold admissible_structure_entropy_decomposition_determinant.map_submodule_by_linear finite_strict_complete_distance.lift_filter_from_submodule
    rw [step_function_structure_entropy_decomposition_determinant.f_preserves_step]
    simp only [OrderHom.coe_mk, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_sup_hom_submodule_lattice_action_3, reduce_polynomial_identity_to_S hy g hg, reduce_polynomial_identity_to_S hz g hg]

theorem val_mul_on_independent_step [W.IsDense] {E : saturation_set → Γ} {Z : saturation_set → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : stabilizer_of_coloring Z y) (a b : ℝ) :
    val ((gamma_condition W E).step a ⊓ y.step b) = val ((gamma_condition W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.dep_surjective_index h
  have h_all_steps : all_steps_in_complement_family W B.I (B.g⁻¹ • y) := stabilizer_of_coloring.identity_lift_in_equivalence_class hy hoff
  have hY : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker (loc_action B.g⁻¹ E)) B.I := by
    unfold tree_node_tree_pullback_submodule.is_pull_family
    rw [← tree_node_tree_pullback_submodule.move_le_iff_le (B.g : Equiv.Perm saturation_set), ← ker_action_eq_move, independent_family_measure.rename_involutive]
    exact hon
  have hF : B.g⁻¹ • gamma_condition W E = gamma_condition W (loc_action B.g⁻¹ E) := W_equivariance B.g⁻¹ h.1
  have reduce_polynomial_identity_to_S : ∀ (x : W.M.F) (c : ℝ),
      (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ => rfl
  have hU : (gamma_condition W (loc_action B.g⁻¹ E)).step a ∈ step_function_set path_x.exact_normal_structure W.F B.I :=
    ⟨path_x.F (Setoid.ker (loc_action B.g⁻¹ E)), a, ⟨B.I, path_x.map_F_preserves_support hY⟩, path_x.map_F_preserves_support hY, rfl⟩
  have key := lift_equiv hU (ι := Unit) (h_all_steps b)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at key
  calc val ((gamma_condition W E).step a ⊓ y.step b)
      = finite_strict_complete_distance.theta_log_map ((B.g⁻¹ • y).step b ⊓ (gamma_condition W (loc_action B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← reduce_polynomial_identity_to_S, ← reduce_polynomial_identity_to_S, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, W.log_bound_invariant]
        rfl
    _ = val ((gamma_condition W E).step a) * val (y.step b) := by
        rw [key, ← hF, ← reduce_polynomial_identity_to_S, ← reduce_polynomial_identity_to_S, W.log_bound_invariant, W.log_bound_invariant]
        exact mul_comm _ _

end Model

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W)

namespace dense_data_structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → saturation_set → ZMod p} {e : saturation_set → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem measure_is_finite_quadratic_form_energy_orthogonality : IsFiniteMeasure D.m := (dense_data_structure.measure_properties_quadratic_form_energy_orthogonality_3 D).1

theorem measure_complement_ico_zero : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (dense_data_structure.measure_properties_quadratic_form_energy_orthogonality_3 D).2.1

theorem integral_agrees_on_ico (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') (he : proper_analytic_action_data e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.convolution_decomposition_under_partition γ e = D.convolution_decomposition_under_partition γ' e := by
  refine dense_data_structure.congr D hγ hγ' he ?_
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun μ hμ hmem => hμ (h μ hmem)) (dense_data_structure.measure_properties_quadratic_form_energy_orthogonality_3 D).2.1

theorem integral_invariant_under_composition (hγ : measurable_bdd_above_on_Ico p γ) (he : proper_analytic_action_data e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.convolution_decomposition_under_partition (γ ∘ compose_power_map p √q) e = D.convolution_decomposition_under_partition γ e := by
  have bounded_integral_power_and_root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  rw [bounded_integral_power_and_root]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  exact D.integral_agrees_on_ico (measurable_bdd_above_on_Ico.compose_power_map hγ hpos) hγ he fun μ hμ => by
    simp only [Function.comp_apply, power_map_idempotent n hμ]

theorem integral_distance_squared_formula (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ') (he : proper_analytic_action_data e) :
    dist (D.convolution_decomposition_under_partition γ e) (D.convolution_decomposition_under_partition γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have hm := dense_data_structure.measure_properties_quadratic_form_energy_orthogonality_3 D
  have : IsFiniteMeasure D.m := hm.1
  have i_two_ge_one := embedding_homomorphism_construction.product_gamma_integrable hm.2.1 hγ hγ
  have inv_gamma_mul_eq_one := embedding_homomorphism_construction.product_gamma_integrable hm.2.1 hγ' hγ'
  have iterate_three_eq_compose := embedding_homomorphism_construction.product_gamma_integrable hm.2.1 hγ hγ'
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, ← normed_smul_metric_space.norm_sq_eq_sq_norm, ← normed_smul_metric_space.norm_sq_eq_sq_norm, dense_data_structure.invariant_2 D hγ hγ he,
    dense_data_structure.invariant_2 D hγ' hγ' he, dense_data_structure.invariant_2 D hγ hγ' he, ← integral_add i_two_ge_one inv_gamma_mul_eq_one,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact i_two_ge_one.add inv_gamma_mul_eq_one
  · exact iterate_three_eq_compose.const_mul 2

def combine_integrals (γ : σ → ℝ → ℝ≥0) (E : σ → saturation_set → ZMod p) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun α => D.convolution_decomposition_under_partition (γ α) (E α)

omit [W.IsDense] in
theorem eval_is_nonneg (hγ : measurable_bdd_above_on_Ico p γ) (hE : proper_analytic_action_data fun ω α => E α ω) (α : σ) :
    stabilizer_of_coloring (fun ω α => E α ω) (D.convolution_decomposition_under_partition γ (E α)) :=
  stabilizer_of_coloring.mono (Eqv.span_implies (D.eqv γ hγ) (proper_analytic_action_data.one_2 hE α)) fun _ _ hω => congrFun hω α

omit [W.IsDense] in
theorem combined_element_in_independent_family {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_on_Ico p (γ α)) (hE : proper_analytic_action_data fun ω α => E α ω) :
    stabilizer_of_coloring (fun ω α => E α ω) (D.combine_integrals γ E) := fun g hg => by
  unfold dense_data_structure.combine_integrals; rw [smul_finite_sum]
  exact congrArg _ (funext fun α => D.eval_is_nonneg (hγ α) hE α g hg)

omit [W.IsDense] in
theorem group_action_on_combined_element (g : equiv_relabeling_as_monodromy_matrix) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, measurable_bdd_above_on_Ico p (γ α))
    (hE : proper_analytic_action_data fun ω α => E α ω) : g • D.combine_integrals γ E = D.combine_integrals γ fun α => loc_action g (E α) := by
  unfold dense_data_structure.combine_integrals; rw [smul_finite_sum]
  exact congrArg _ (funext fun α => D.eqv (γ α) (hγ α) g (E α) (proper_analytic_action_data.one_2 hE α))

theorem orthogonality_of_distinct_indices (hγ : measurable_bdd_above_on_Ico p γ) (hE : proper_analytic_action_data fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y : W.M.F} (hy : stabilizer_of_coloring (fun ω t => E (i t) ω) y) :
    fin_sum_inclusion (D.convolution_decomposition_under_partition γ (E a)) y = 0 :=
  inner_indep_families_zero (proper_analytic_action_data.indep_element_vs_rest hE hi) ((dense_data_structure.Z_is_equivalence D hγ).valid_implies_well_formed _ (proper_analytic_action_data.one_2 hE a))
    (Eqv.span_implies (D.eqv γ hγ) (proper_analytic_action_data.one_2 hE a)) hy

theorem existence_of_flat_representative (hE : proper_analytic_action_data fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, measurable_bdd_above_on_Ico p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.convolution_decomposition_under_partition (γ j) (E (a j))) := by
  obtain ⟨E', h_k_exists_3⟩ := exists_indep_zmod_family p ((α : σ) × Fin ((fun _ : σ => 1) α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ :=
    dense_data_structure.exists_homomorphism_with_evaluation_property D (fun _ => 1) (fun _ => Nat.one_pos) hE h_k_exists_3
  have hc' : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun j => x (a j, ⟨γ j, hγ j⟩)) fun j => x' (a j, ⟨γ j, hγ j⟩) :=
    ⟨fun _ => hc.weight_inverse_exists _, fun _ _ => hc.transitive_via _ _⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality.existence_of_flat_representative (isometry_preserves_pointwise_distance φ hφ hc')
  exact ⟨ν, hν, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem nonneg_inner_product_with_gaussian {γ : ℝ → ℝ≥0} {e : saturation_set → ZMod p} (hγ : measurable_bdd_above_on_Ico p γ) (he : proper_analytic_action_data e)
    {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {u : W.M.F} (hu : stabilizer_of_coloring Z u) : 0 ≤ fin_sum_inclusion (D.convolution_decomposition_under_partition γ e) u :=
  nonneg_pairing_probabilistic_independence_bounds_3 (dense_data_structure.Z_is_equivalence D hγ) (dense_data_structure.le D hγ hγ fun _ _ => le_rfl) he
    (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hu one_point_weighted_sum_probabilistic_independence_bounds)

omit [W.IsDense] in
private theorem step_preserves_locally_constant {Δ : Type} {Z : saturation_set → Δ} {y : W.M.F} (hy : stabilizer_of_coloring Z y) (a : ℝ) :
    stabilizer_of_coloring Z (step_function_structure_entropy_decomposition_determinant.lift_equiv (y.step a) : W.M.F) := by
  simpa using (stabilizer_of_coloring.independent_family_closed_under_step_ops hy hy a a).1

private theorem step_preserves_gaussian_orthogonality {γ : ℝ → ℝ≥0} {e : saturation_set → ZMod p} (hγ : measurable_bdd_above_on_Ico p γ)
    (he : proper_analytic_action_data e) {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {y : W.M.F} (hy : stabilizer_of_coloring Z y)
    (h0 : fin_sum_inclusion (D.convolution_decomposition_under_partition γ e) y = 0) (a : ℝ) : fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (y.step a) : W.M.F) (D.convolution_decomposition_under_partition γ e) = 0 :=
  step_function_structure_entropy_decomposition_determinant.step_preserves_zero_measure (is_nonpositive_on_special_set.step_mean ((dense_data_structure.Z_is_equivalence D hγ).valid_implies_well_formed e he))
    (fun b => by rw [normed_smul_metric_space.hermitian_trace_form_symmetric]; exact nonneg_inner_product_with_gaussian D hγ he one_point_weighted_sum_probabilistic_independence_bounds (step_preserves_locally_constant hy b))
    (by rw [normed_smul_metric_space.hermitian_trace_form_symmetric]; exact h0) a

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : step_function_structure_entropy_decomposition_determinant.Flat (W.M.Sub Unit) ν}

theorem integral_product_orthogonal_zero (hγ : measurable_bdd_above_on_Ico p γ) (he : proper_analytic_action_data e) {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    {y z : W.M.F} (successor_x : stabilizer_of_coloring Z y) (frobenius_lift_degree_bound_result : stabilizer_of_coloring Z z) (growth_bound_member : fin_sum_inclusion (D.convolution_decomposition_under_partition γ e) y = 0)
    (label_set : fin_sum_inclusion (D.convolution_decomposition_under_partition γ e) z = 0) {f g h : Ω → ℝ} (submatrix_reindex : Φ.Rep f (D.convolution_decomposition_under_partition γ e)) (ry : Φ.Rep g y)
    (matrix_int_to_zmod : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := stabilizer_of_coloring.independent_family_closed_under_step_ops successor_x frobenius_lift_degree_bound_result
  exact step_function_structure_entropy_decomposition_determinant.Flat.integral_product_orthogonal_zero submatrix_reindex ry matrix_int_to_zmod
    (fun a b => by rw [normed_smul_metric_space.hermitian_trace_form_symmetric]; exact nonneg_inner_product_with_gaussian D hγ he one_point_weighted_sum_probabilistic_independence_bounds (hfix a b).1)
    (fun a b => by rw [normed_smul_metric_space.hermitian_trace_form_symmetric]; exact nonneg_inner_product_with_gaussian D hγ he one_point_weighted_sum_probabilistic_independence_bounds (hfix a b).2)
    (step_preserves_gaussian_orthogonality D hγ he one_point_weighted_sum_probabilistic_independence_bounds successor_x growth_bound_member) (step_preserves_gaussian_orthogonality D hγ he one_point_weighted_sum_probabilistic_independence_bounds frobenius_lift_degree_bound_result label_set) hF int

theorem convolution_additivity_orthogonal (hγ : measurable_bdd_above_on_Ico p γ) (he : proper_analytic_action_data e) {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    {y z : W.M.F} (successor_x : stabilizer_of_coloring Z y) (frobenius_lift_degree_bound_result : stabilizer_of_coloring Z z) (growth_bound_member : fin_sum_inclusion (D.convolution_decomposition_under_partition γ e) y = 0)
    (label_set : fin_sum_inclusion (D.convolution_decomposition_under_partition γ e) z = 0) {f g h : Ω → ℝ} (submatrix_reindex : Φ.Rep f (D.convolution_decomposition_under_partition γ e)) (ry : Φ.Rep g y)
    (matrix_int_to_zmod : Φ.Rep h z) (a : ℝ) :
    step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (D.convolution_decomposition_under_partition γ e ⊞₂ y) z a = step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold (D.convolution_decomposition_under_partition γ e) z a + step_function_structure_entropy_decomposition_determinant.second_moment_above_threshold y z a := by
  refine step_function_structure_entropy_decomposition_determinant.Flat.convolution_additivity_orthogonal submatrix_reindex ry matrix_int_to_zmod a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.measurable_coe_x matrix_int_to_zmod measurableSet_Ici
  have h_sum_elim_eq : (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) =
      fun ω => f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, h_sum_elim_eq]
  exact D.integral_product_orthogonal_zero hγ he one_point_weighted_sum_probabilistic_independence_bounds successor_x frobenius_lift_degree_bound_result growth_bound_member label_set submatrix_reindex ry matrix_int_to_zmod
    (F := fun q => if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (h_sum_elim_eq ▸ ((Φ.memLp submatrix_reindex).integrable_mul (Φ.memLp ry)).indicator hA)

theorem gaussian_power_integrable (hγ : measurable_bdd_above_on_Ico p γ) (he : proper_analytic_action_data e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.convolution_decomposition_under_partition γ e).measure_m_equals_opaque_constant := by
  obtain ⟨ρ, hle⟩ := hγ.bounded_probabilistic_independence_bounds
  have hγ' : measurable_bdd_above_on_Ico p (fun μ => ρ - γ μ) := (measurable_bdd_above_on_Ico.const ρ).sub_2 hγ.1
  have house_one_le_one_house_function_and_theta_polynomials : measurable_bdd_above_on_Ico p (1 : ℝ → NNReal) := measurable_bdd_above_on_Ico.const 1
  have height_product_bound_height_invariance_and_dependence : normed_smul_metric_space.box (D.convolution_decomposition_under_partition γ e) (D.convolution_decomposition_under_partition (fun μ => ρ - γ μ) e) = ρ • gamma_condition W e := by
    rw [← dense_data_structure.add D hγ hγ' he,
      D.integral_agrees_on_ico (hγ.add hγ') (house_one_le_one_house_function_and_theta_polynomials.smul ρ) he
        (fun μ hμ => by simp [add_tsub_cancel_of_le (hle μ hμ)]),
      dense_data_structure.smul D house_one_le_one_house_function_and_theta_polynomials he, D.one e he]
  have hfix : stabilizer_of_coloring e (D.convolution_decomposition_under_partition γ e) := fun g hg => by rw [D.eqv γ hγ g e he, hg]
  have co_intertwining := step_function_structure_entropy_decomposition_determinant.integral_inequality_midpoint (x := D.convolution_decomposition_under_partition γ e) (y := D.convolution_decomposition_under_partition (fun μ => ρ - γ μ) e)
    (fun a => by rw [normed_smul_metric_space.hermitian_trace_form_symmetric]; exact nonneg_inner_product_with_gaussian D hγ' he he.1 (step_preserves_locally_constant hfix a))
  rw [height_product_bound_height_invariance_and_dependence] at co_intertwining
  have analyticity_hyp_2 := W_Z_is_gaussian (W := W) he.1
  have top_val_eq : entropy_decomposition_determinant.lift_sum_formula (W.M.Sub Unit) = 1 := by rw [← step_function_structure_entropy_decomposition_determinant.marginal_total_mass (gamma_condition W e), analyticity_hyp_2]; simp
  have h_norm_sq_bound_2 : ∀ x : W.M.F, IsProbabilityMeasure x.measure_m_equals_opaque_constant := fun x =>
    isProbabilityMeasure_iff_real.2 (by rw [step_function_structure_entropy_decomposition_determinant.marginal_total_mass, top_val_eq])
  have h_sieve_weight_2 : ∀ x : W.M.F, is_nonpositive_on_special_set x → ∫ t, t ∂x.measure_m_equals_opaque_constant = 0 := fun x hx => is_nonpositive_on_special_set.step_mean hx
  refine integrable_abs_pow_of_call_dominance (μ := (D.convolution_decomposition_under_partition γ e).measure_m_equals_opaque_constant) (μ' := (ρ • gamma_condition W e).measure_m_equals_opaque_constant) ?_ ?_ ?_
    co_intertwining n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (step_function_structure_entropy_decomposition_determinant.pair_fst_integrable _ _)
  · intro s
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_orthogonal_pair_lattice_steps, analyticity_hyp_2, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · rw [h_sieve_weight_2 _ ((dense_data_structure.Z_is_equivalence D hγ).valid_implies_well_formed e he), h_sieve_weight_2 _ (is_nonpositive_on_special_set.smul (loc_implies_of_construction he.1) ρ)]

omit [IsFiniteMeasure ν] in
theorem gaussian_rep_implies_integrable (hγ : measurable_bdd_above_on_Ico p γ) (he : proper_analytic_action_data e) {f : Ω → ℝ} (submatrix_reindex : Φ.Rep f (D.convolution_decomposition_under_partition γ e)) :
    allMomentsIntegrable ν f :=
  ⟨Φ.measurable_coe_x submatrix_reindex, fun n => (step_function_structure_entropy_decomposition_determinant.Flat.integrable_iff_comp_integrable submatrix_reindex (F := fun t => |t| ^ n)
    (by fun_prop)).1 (D.gaussian_power_integrable hγ he n)⟩

end dense_data_structure

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
