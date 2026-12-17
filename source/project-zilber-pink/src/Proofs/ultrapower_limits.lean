module

public import Proofs.quadratic_embedding_construction
import Proofs.isometry_action_invariance
import Proofs.spectral_embedding_isometry
import Proofs.ultrafilter_bounded_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open full_equivalence_data
def ultrafilter_extension_data_probabilistic_independence_bounds_3.lift_zmod_equidistribution_approximation {G G' : Type} [Group G] [Group G'] {S T : partial_rref_form K G} (E : ultrafilter_extension_data_probabilistic_independence_bounds_3 𝒰 S T) (ρ : G' →* G) :
    ultrafilter_extension_data_probabilistic_independence_bounds_3 𝒰 (S.lift_zmod_equidistribution_approximation ρ) (T.lift_zmod_equidistribution_approximation ρ) :=
  { toExt := E.toExt.lift_zmod_equidistribution_approximation ρ, U := E.U, U' := E.U', hom_app_eq := E.hom_app_eq, hom_app_eq_cls := E.hom_app_eq_cls, to_onnf_abbrev := E.to_onnf_abbrev
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem stewart_theorem_identity.is_rat_trunc {N : I → finite_strict_complete_distance.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) :
    stewart_theorem_identity 𝒰 fun i => (x i).is_rat_trunc A :=
  ultrafilter_limit_structure.ultrafilter_approximable.integer_step_implies_bounded (.of_forall fun i => step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (x i) A)
theorem ultrafilter_limit_structure_probabilistic_independence_bounds_3.tendsto_norm_smul_seq {N : I → finite_strict_complete_distance.{0} K} {Ω} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 N Ω) (h : ∀ i, (N i).lift_sum_formula = 1) {x}
    (hx : stewart_theorem_identity 𝒰 x) : Tendsto (fun i => p_adic_norm_formula (x i)) 𝒰 (𝓝 (p_adic_norm_formula (U.lim x))) := by
  have hsq := (U.binary_op_continuous h hx hx).sqrt
  simpa only [norm_sq_eq_sq_norm, Real.sqrt_sq (dist_nonneg : (0 : ℝ) ≤ dist _ _), p_adic_norm_formula] using hsq
namespace ultrafilter_extension_data_probabilistic_independence_bounds_3
variable {G : Type} [Group G] {S T : partial_rref_form K G} (E : ultrafilter_extension_data_probabilistic_independence_bounds_3 𝒰 S T) {x : I → S.src.M.F}
  (hx : stewart_theorem_identity 𝒰 x)
include hx
theorem tendsto_inner_product_ultrafilter_limit_continuity (y : S.src.M.F) :
    Tendsto (fun n => fin_sum_inclusion (x n) y) 𝒰 (𝓝 (fin_sum_inclusion (E.U.lim x) (E.i.to_module_map y))) := by
  rw [E.extension_source_morphism_eval_is_limit]
  exact E.U.binary_op_continuous (fun _ => S.src.one) hx (stewart_theorem_identity.const y)
theorem tendsto_and_lim_add (y : S.src.M.F) :
    stewart_theorem_identity 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.to_module_map y := by
  rw [E.extension_source_morphism_eval_is_limit]
  exact ⟨stewart_theorem_identity.box (fun _ => S.src.one) hx (stewart_theorem_identity.const y),
    E.U.lim_add_x (fun _ => S.src.one) hx (stewart_theorem_identity.const y)⟩
theorem tendsto_trilinear_form (y y' : S.src.M.F) :
    Tendsto (fun n => codimension_irreducible_component_dimension_3 y y' (x n)) 𝒰 (𝓝 (codimension_irreducible_component_dimension_3 (E.i.to_module_map y) (E.i.to_module_map y') (E.U.lim x))) :=
  ((E.tendsto_inner_product_ultrafilter_limit_continuity hx y).add (E.tendsto_inner_product_ultrafilter_limit_continuity hx y')).neg
theorem tendsto_dist_to_ball (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).is_rat_trunc A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).is_rat_trunc A))) := by
  rw [← E.U.lim_apply_operator (fun _ => S.src.one) A hx]
  exact E.U.lift_distance_convergence (fun _ => S.src.one) hx (stewart_theorem_identity.is_rat_trunc x A)
end ultrafilter_extension_data_probabilistic_independence_bounds_3
end Ultra
variable [IsAlgClosed K]
theorem ultrapower_tendsto_sum {N : I → finite_strict_complete_distance.{0} K} {Ω} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 N Ω) (h : ∀ i, (N i).lift_sum_formula = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, stewart_theorem_identity 𝒰 (z s)) :
    Tendsto (fun i => norm_at_infty fun s => z s i) 𝒰 (𝓝 (norm_at_infty fun s => U.lim (z s))) := by
  obtain ⟨V, -, hV⟩ := U.exists_limit_object_matching_cls_and_lim h
  have hy : ∀ v ∈ Finset.univ.map (proportional_entries_from (K := K) p), matrix_step_filtration_foundations.ultrafilter_approximable 𝒰 (z (Function.invFun (proportional_entries_from p) v)) :=
    fun _ _ => hz _
  have ht := ultrafilter_membership_preserved p _ OnePoint.infty (fun i => (h i).le) _ hy
  have e := product_map_commutes_with_ultrafilter_map p _ OnePoint.infty V (fun i => (h i).le) _ hy
  simp only [fun s => hV _ (hz s), hV _ ht] at e
  simpa only [norm_at_infty, evaluate_at_infty, e] using U.tendsto_norm_smul_seq h ht
variable {S T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : ultrafilter_extension_data_probabilistic_independence_bounds_3 𝒰 S T) {X : full_equivalence_data S.src.a} {ε : I → ℝ}
open partial_spectral_sum_embedding
omit [IsAlgClosed K] in
private theorem approximation_structure_probabilistic_independence_bounds.phi_H_nonzero_eq_H0 {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X : full_equivalence_data a} {η : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X η)
    {j} (hj : j ≠ 0) : (Φ.H j).measure_m_equals_opaque_constant = Φ.H₀.measure_m_equals_opaque_constant := by
  obtain ⟨g, rfl⟩ := shifted_map_pairing_identities.exists_gamma_property hj
  rw [← Φ.module_map_eq g _ (basis_ne_zero_x 0)]
  exact finite_strict_complete_distance.isometry_preserves_norm_probabilistic_independence_bounds_3 _ _ _
omit [IsAlgClosed K] in
private theorem phi_H_eventually (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, approximation_structure_probabilistic_independence_bounds X (ε n)) {j} (hj : j ≠ 0) :
    stewart_theorem_identity 𝒰 fun n => (Φ n).H j := by
  refine stewart_theorem_identity.ultraconvergent_congr (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => approximation_structure_probabilistic_independence_bounds.phi_H_nonzero_eq_H0 (Φ n) hj
  refine (stewart_theorem_identity.const (𝒰 := 𝒰) X.compose_with_map (δ / 2) (half_pos hδ)).imp fun A hA => ?_
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem approximation_structure_probabilistic_independence_bounds.phi_limit_exists (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, approximation_structure_probabilistic_independence_bounds X (ε n)) :
    ∃ Φ' : approximation_structure_probabilistic_independence_bounds (X.map_isometry_bounded_linear_combination_extremality_2 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.lift_sum_formula = 1 := fun _ => S.src.one
  have t₀ := phi_H_eventually hε Φ (basis_ne_zero_x (p := p) 0)
  have hz := fun s =>
    E.tendsto_and_lim_add (phi_H_eventually hε Φ (one_point_embedding_nonzero s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    module_map_eq g j hj := by
      rw [E.ultra_limit_torsion_action_formula _ (phi_H_eventually hε Φ hj)]
      exact congrArg E.U.lim (funext fun n => (Φ n).module_map_eq g j hj)
    h_map_smul c j hc := congrArg E.U.lim (funext fun n => (Φ n).h_map_smul c j hc)
    tail A := by
      rw [commutes_with_embedding_partial_spectral_sum_embedding_4, dist_to_preserved, add_zero]
      exact le_of_tendsto_of_tendsto' (E.tendsto_dist_to_ball t₀ A)
        (by simpa using tendsto_const_nhds.add hε) fun n => (Φ n).tail A
    norm := by
      rw [commutes_with_embedding_partial_spectral_sum_embedding_4, norm_preserved_under_embedding]
      exact le_of_tendsto_of_tendsto' (((E.U.tendsto_norm_smul_seq one t₀).sub_const _).abs) hε
        fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_underlying_value one t₀).abs hε fun n => (Φ n).mean
    phi_from_scaled i hi := le_of_tendsto_of_tendsto' (E.tendsto_trilinear_form t₀ (X.f i) (X.h i)) hε
      fun n => (Φ n).phi_from_scaled i hi
    h_bound_13 := by
      have := (((E.tendsto_inner_product_ultrafilter_limit_continuity t₀ (X.f 0)).add (E.tendsto_inner_product_ultrafilter_limit_continuity t₀ (X.f 1))).sub_const
        ((p + 1) * p_adic_norm_formula (X.f 0) ^ 2)).abs
      rw [show (X.map_isometry_bounded_linear_combination_extremality_2 E.i).f 0 = E.i.to_module_map (X.f 0) from rfl, norm_preserved_under_embedding]
      exact le_of_tendsto_of_tendsto' this hε fun n => (Φ n).h_bound_13
    lift_additivity_formula := by
      have key := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (((ultrapower_tendsto_sum E.U one _ fun s => (hz s).1).pow 2).add hε) fun n => (Φ n).lift_additivity_formula
      simp only [fun s => (hz s).2, hom_preserves_smul] at key
      rw [invariant_under_embedding_partial_spectral_sum_embedding]
      simpa only [full_equivalence_data.f, full_equivalence_data.h, map_isometry_F, map_isometry_H, norm_preserved_under_embedding] using key }, fun _ => rfl⟩
theorem approximation_structure_probabilistic_independence_bounds.existence_of_phi_good_function_structure (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, approximation_structure_probabilistic_independence_bounds X (ε n)) :
    ∃ Φ' : approximation_structure_probabilistic_independence_bounds (X.map_isometry_bounded_linear_combination_extremality_2 E.i) 0,
      (stewart_theorem_identity 𝒰 (fun n => (Φ n).reindex_family_via_equiv_structure_transfer_via_reindexing) ∧ Φ'.reindex_family_via_equiv_structure_transfer_via_reindexing = E.U.lim fun n => (Φ n).reindex_family_via_equiv_structure_transfer_via_reindexing) ∧
      (stewart_theorem_identity 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).bounded_pairwise_condition G (ε n)) → Φ'.bounded_pairwise_condition (G.map_isometry_bounded_linear_combination_extremality_2 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).transcendence_setup_transcendence_approximation_main (ε n) Z) → Φ'.transcendence_setup_transcendence_approximation_main 0 (E.i.to_module_map Z)) ∧
      ∀ Y, (∀ n, (Φ n).tree_node_tree_pullback_submodule (ε n) Y) → Φ'.tree_node_tree_pullback_submodule 0 (Y.map_isometry_bounded_linear_combination_extremality_2 E.i) := by
  obtain ⟨Φ', diagonalize_cover_result⟩ := approximation_structure_probabilistic_independence_bounds.phi_limit_exists E hε Φ
  have t₀ := phi_H_eventually hε Φ (basis_ne_zero_x (p := p) 0)
  have h_mem_ideal : Φ'.H₀ = E.U.lim fun n => (Φ n).H₀ := diagonalize_cover_result _
  have tb := E.U.lim_ultrafilter_limit_structure_2_3 (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) t₀
    (fun n => (Φ n).H_property)
    (fun k n => approximation_structure_probabilistic_independence_bounds.phi_H_nonzero_eq_H0 (Φ n) (basis_ne_zero_x k)) (by simp only [← diagonalize_cover_result]; exact Φ'.H_property)
  have hb := E.tendsto_and_lim_add tb.1 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  have hs := E.tendsto_and_lim_add t₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hb.1, ?_⟩, ⟨hs.1, ?_⟩, fun G hG i hi => ?_, fun Z one_point_weighted_sum_probabilistic_independence_bounds hk => ?_, fun Y hY hk => ?_⟩
  · simp only [← diagonalize_cover_result] at tb
    simp only [approximation_structure_probabilistic_independence_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing, approximation_structure_probabilistic_independence_bounds.b]
    rw [hb.2, tb.2, hom_preserves_smul]
    rfl
  · simp only [approximation_structure_probabilistic_independence_bounds.sig, hs.2, hom_preserves_smul, V_prime_commutes_with_embedding, h_mem_ideal]
  · rw [h_mem_ideal]
    exact le_of_tendsto_of_tendsto' (E.tendsto_trilinear_form t₀ _ _) hε fun n => hG n i hi
  · have hk' : X.pairwise_condition_abbreviation 0 Z := (preserves_relation_matroid_filtration_valuation_3 E.i.hom (E.i.theta_log_map Unit)).1 hk
    simp only [map_isometry_F, inner_preserved_under_embedding, norm_preserved_under_embedding, h_mem_ideal]
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hε.mul_const _))
      (E.tendsto_inner_product_ultrafilter_limit_continuity t₀ Z) fun n => one_point_weighted_sum_probabilistic_independence_bounds n hk'
  · have hk' : X.pairwise_condition_abbreviation 0 (Y.f 0) := (preserves_relation_matroid_filtration_valuation_3 E.i.hom (E.i.theta_log_map Unit)).1 hk
    simp only [invariant_under_embedding_partial_spectral_sum_embedding, full_equivalence_data.f, full_equivalence_data.h, map_isometry_F, map_isometry_H, ← hom_preserves_binary_op, norm_preserved_under_embedding, h_mem_ideal]
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := (𝒰 : Filter I))) ?_ fun n => hY n hk'
    exact ((tendsto_const_nhds.add ((E.tendsto_inner_product_ultrafilter_limit_continuity t₀ _).const_mul _)).add
      tendsto_const_nhds).add (hε.mul_const _)
end entropy_decomposition_determinant.probabilistic_independence_bounds
