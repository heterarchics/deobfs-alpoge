module

public import Proofs.probabilistic_independence_bounds
import Proofs.spectral_sum_isometry
import Proofs.spectral_sum_isometry_embedding
import Proofs.ultrafilter_bounded_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open full_equivalence_data
def ultrafilter_extension_data_probabilistic_independence_bounds_2.residue_map_abbrev {G G' : Type} [Group G] [Group G'] {S T : partial_rref_form K G} (E : ultrafilter_extension_data_probabilistic_independence_bounds_2 𝒰 S T) (ρ : G' →* G) :
    ultrafilter_extension_data_probabilistic_independence_bounds_2 𝒰 (S.residue_map_abbrev ρ) (T.residue_map_abbrev ρ) :=
  { toExt := E.toExt.residue_map_abbrev ρ, U := E.U, U' := E.U', hom_app_eq := E.hom_app_eq, hom_app_eq_cls := E.hom_app_eq_cls, full_step_window_sub := E.full_step_window_sub
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem stewart_theorem_identity.is_unit_dilation {N : I → finite_strict_complete_distance.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) : stewart_theorem_identity 𝒰 fun i => (x i).is_unit_dilation A :=
  ultrafilter_limit_structure.ultrafilter_approximable.step_constant_implies_bounded (.of_forall fun i => step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support (x i) A)
theorem ultrafilter_limit_structure_probabilistic_independence_bounds_2.tendsto_evaluation_at_limit {N : I → finite_strict_complete_distance.{0} K} {Ω} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 N Ω) (h : ∀ i, (N i).top_val = 1) {x} (hx : stewart_theorem_identity 𝒰 x) :
    Tendsto (fun i => norm_from_origin (x i)) 𝒰 (𝓝 (norm_from_origin (U.lim x))) := by
  obtain ⟨V, -, lim⟩ := U.cls_and_lim_compatible_with h
  rw [← lim x hx]
  exact (V.limit_submodule_lattice_hom Unit).tendsto_evaluation_at_limit hx
namespace ultrafilter_extension_data_probabilistic_independence_bounds_2
variable {G : Type} [Group G] {S T : partial_rref_form K G} (E : ultrafilter_extension_data_probabilistic_independence_bounds_2 𝒰 S T) {x : I → S.src.M.F} (hx : stewart_theorem_identity 𝒰 x)
include hx
theorem tendsto_pairing_continuous (y : S.src.M.F) : Tendsto (fun n => inner_product_form (x n) y) 𝒰 (𝓝 (inner_product_form (E.U.lim x) (E.i.to_module_map y))) :=
  E.constant_seq_limit_eq_embedding_i y ▸ E.U.inner_product_tendsto (fun _ => S.src.one) hx (stewart_theorem_identity.const y)
theorem bounded_shift_and_limit_additive (y : S.src.M.F) :
    stewart_theorem_identity 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.to_module_map y :=
  ⟨hx.box (fun _ => S.src.one) (stewart_theorem_identity.const y), E.constant_seq_limit_eq_embedding_i y ▸ E.U.ultrafilter_limit_add (fun _ => S.src.one) hx (stewart_theorem_identity.const y)⟩
theorem tendsto_trilinear_form (y y' : S.src.M.F) :
    Tendsto (fun n => negative_inner_sum y y' (x n)) 𝒰 (𝓝 (negative_inner_sum (E.i.to_module_map y) (E.i.to_module_map y') (E.U.lim x))) :=
  ((E.tendsto_pairing_continuous hx y).add (E.tendsto_pairing_continuous hx y')).neg
theorem tendsto_distance_truncation (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).is_unit_dilation A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).is_unit_dilation A))) :=
  E.U.ultralim_val_commutes (fun _ => S.src.one) A hx ▸ E.U.distance_tendsto (fun _ => S.src.one) hx (stewart_theorem_identity.is_unit_dilation x A)
end ultrafilter_extension_data_probabilistic_independence_bounds_2
end Ultra
variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
theorem tendsto_summation_over_index {N : I → finite_strict_complete_distance.{0} K} {Ω} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 N Ω) (h : ∀ i, (N i).top_val = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, stewart_theorem_identity 𝒰 (z s)) :
    Tendsto (fun i => norm_at_infty fun s => z s i) 𝒰 (𝓝 (norm_at_infty fun s => U.lim (z s))) := by
  obtain ⟨V, -, lim⟩ := U.cls_and_lim_compatible_with h
  have membership_implies_cauchy : ∀ v ∈ Finset.univ.map (lattice_span_set (K := K) p), step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (z (Function.invFun (lattice_span_set p) v)) := fun _ _ => hz _
  simp only [← fun s => lim (z s) (hz s), norm_at_infty, evaluate_at_infty]
  rw [product_map_commutes_with_ultrafilter_map p _ _ V (fun i => (h i).le) _ membership_implies_cauchy]
  exact (V.limit_submodule_lattice_hom Unit).tendsto_evaluation_at_limit (product_map_preserves_measurable p _ _ (fun i => (h i).le) _ membership_implies_cauchy)
variable {S T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : ultrafilter_extension_data_probabilistic_independence_bounds_2 𝒰 S T) {X : full_equivalence_data S.src.a} {ε : I → ℝ}
open partial_spectral_sum_embedding
omit [IsAlgClosed K] in
private theorem approximation_structure_probabilistic_independence_bounds.higher_coefficients_stabilize {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} {η : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X η) {j} (hj : j ≠ 0) :
    (Φ.H j).C_measure_equals = Φ.H₀.C_measure_equals := by
  obtain ⟨g, rfl⟩ := shifted_map_pairing_identities.gamma_exists_for_related_forms hj
  rw [← Φ.module_map_eq g _ (basis_ne_zero_x 0)]
  exact finite_strict_complete_distance.map_preserves_first_component _ _ _
omit [IsAlgClosed K] in
private theorem bounded_higher_coefficients (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, approximation_structure_probabilistic_independence_bounds X (ε n)) {j} (hj : j ≠ 0) :
    stewart_theorem_identity 𝒰 fun n => (Φ n).H j := by
  refine stewart_theorem_identity.bounded_respects (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => (Φ n).higher_coefficients_stabilize hj
  obtain ⟨A, hA⟩ := stewart_theorem_identity.const (𝒰 := 𝒰) X.compose_with_map (δ / 2) (half_pos hδ)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem approximation_structure_probabilistic_independence_bounds.limit_of_coefficients_exists (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, approximation_structure_probabilistic_independence_bounds X (ε n)) :
    ∃ Φ' : approximation_structure_probabilistic_independence_bounds (X.le_map_bounded_linear_combination_extremality_3 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.top_val = 1 := fun _ => S.src.one
  have h₀ := bounded_higher_coefficients hε Φ (basis_ne_zero_x 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    module_map_eq g j hj := by simp only [E.map_commutes_with_ultrafilter_limit _ (bounded_higher_coefficients hε Φ hj), fun n => (Φ n).module_map_eq g j hj]
    H_nnreal_smul c j hc := by simp only [fun n => (Φ n).H_nnreal_smul c j hc]
    tail A := by
      rw [commutes_with_embedding_partial_spectral_sum_embedding_3, dist_to_preserved]
      exact le_of_tendsto_of_tendsto' (E.tendsto_distance_truncation h₀ A) (hε.const_add _) fun n => (Φ n).tail A
    norm := by
      rw [commutes_with_embedding_partial_spectral_sum_embedding_3, norm_preserved_under_embedding]
      exact le_of_tendsto_of_tendsto' ((E.U.tendsto_evaluation_at_limit one h₀).sub_const _).abs hε fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.norm_tendsto one h₀).abs hε fun n => (Φ n).mean
    eval_with_bound i hi := le_of_tendsto_of_tendsto' (E.tendsto_trilinear_form h₀ _ _) hε fun n => (Φ n).eval_with_bound i hi
    h_bound_9 := by
      simp only [map_isometry_F, norm_preserved_under_embedding]
      exact le_of_tendsto_of_tendsto' (((E.tendsto_pairing_continuous h₀ _).add (E.tendsto_pairing_continuous h₀ _)).sub_const _).abs hε
        fun n => (Φ n).h_bound_9
    half_module := ?_ }, fun _ => rfl⟩
  have label := fun s => E.bounded_shift_and_limit_additive (bounded_higher_coefficients hε Φ (one_point_map_nonzero_probabilistic_independence_bounds s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  have lim := tendsto_summation_over_index E.U one _ fun s => (label s).1
  simp only [fun s => (label s).2, smul_preserved_under_embedding] at lim
  simp only [preserved_under_embedding_partial_spectral_sum_embedding_5, map_isometry_F, norm_preserved_under_embedding]
  exact ge_of_tendsto' ((lim.pow 2).add hε) fun n => (Φ n).half_module
theorem approximation_structure_probabilistic_independence_bounds.full_limit_construction (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, approximation_structure_probabilistic_independence_bounds X (ε n)) :
    ∃ Φ' : approximation_structure_probabilistic_independence_bounds (X.le_map_bounded_linear_combination_extremality_3 E.i) 0,
      (stewart_theorem_identity 𝒰 (fun n => (Φ n).interleaved_element_construction) ∧ Φ'.interleaved_element_construction = E.U.lim fun n => (Φ n).interleaved_element_construction) ∧
      (stewart_theorem_identity 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).bounded_pairwise_condition G (ε n)) → Φ'.bounded_pairwise_condition (G.le_map_bounded_linear_combination_extremality_3 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 (ε n) Z) → Φ'.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 0 (E.i.to_module_map Z)) ∧
      ∀ Y, (∀ n, (Φ n).tree_node_tree_pullback_submodule (ε n) Y) → Φ'.tree_node_tree_pullback_submodule 0 (Y.le_map_bounded_linear_combination_extremality_3 E.i) := by
  obtain ⟨Φ', hH⟩ := approximation_structure_probabilistic_independence_bounds.limit_of_coefficients_exists E hε Φ
  have h₀ := bounded_higher_coefficients hε Φ (basis_ne_zero_x 0)
  have depends_on_union_smul : swap_isometry_property fun k => E.U.lim fun n => (Φ n).H (e p k) := by simpa only [hH] using Φ'.depends_on_union_smul
  obtain ⟨h_transcendence_basis_3, h_ultralim_commutes⟩ := E.U.ultralim_commutes (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) h₀ (fun n => (Φ n).depends_on_union_smul)
    (fun k n => (Φ n).higher_coefficients_stabilize (basis_ne_zero_x k)) depends_on_union_smul
  have hb : Φ'.b = E.U.lim fun n => (Φ n).b := by simpa only [approximation_structure_probabilistic_independence_bounds.b, hH] using h_ultralim_commutes.symm
  obtain ⟨bounded_shift_exists, h_bounded_shift_limit⟩ := E.bounded_shift_and_limit_additive h_transcendence_basis_3 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  obtain ⟨bounded_shift, h_shift_limit⟩ := E.bounded_shift_and_limit_additive h₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨bounded_shift_exists, ?_⟩, ⟨bounded_shift, ?_⟩, fun G hG i hi => ?_, fun Z morphism_evaluation_at_points hk => ?_, fun Y hY hk => ?_⟩
  · rw [approximation_structure_probabilistic_independence_bounds.interleaved_element_construction, hb, full_equivalence_data.h, map_isometry_H, ← smul_preserved_under_embedding]
    exact h_bounded_shift_limit.symm
  · rw [approximation_structure_probabilistic_independence_bounds.sig, approximation_structure_probabilistic_independence_bounds.H₀, hH, lattice_action_compatibility, ← smul_preserved_under_embedding]
    exact h_shift_limit.symm
  · rw [approximation_structure_probabilistic_independence_bounds.H₀, hH]
    exact le_of_tendsto_of_tendsto' (E.tendsto_trilinear_form h₀ _ _) hε fun n => hG n i hi
  · simp only [hH, map_isometry_F, inner_preserved_under_embedding, norm_preserved_under_embedding]
    exact le_of_tendsto_of_tendsto' ((hε.mul_const _).const_sub _) (E.tendsto_pairing_continuous h₀ Z)
      fun n => morphism_evaluation_at_points n ((preserved_under_embedding_partial_spectral_sum_embedding_3 E.i).1 hk)
  · simp only [hH, preserved_under_embedding_partial_spectral_sum_embedding_5, map_isometry_F, map_isometry_H, ← add_preserved_under_embedding, norm_preserved_under_embedding]
    exact ge_of_tendsto' (((((E.tendsto_pairing_continuous h₀ _).const_mul _).const_add _).add_const _).add (hε.mul_const _))
      fun n => hY n ((preserved_under_embedding_partial_spectral_sum_embedding_3 E.i).1 hk)

end entropy_decomposition_determinant.probabilistic_independence_bounds
