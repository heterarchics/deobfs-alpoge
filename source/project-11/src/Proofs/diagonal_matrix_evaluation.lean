module

public import Proofs.coprime_valuation_identity
public import Proofs.frobenius_collinearity
import Proofs.coprime_lift_optimal

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem preserves_relation_under_map (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) {x : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations x R) : is_step_function_matrix_step_filtration_foundations (unit_action_on_F u x) R := by
  refine ⟨fun a => by rw [unit_action_step_eq_mul, unit_action_step_eq_mul, ← h.1], ?_, ?_⟩
  · rw [unit_action_step_eq_mul, h.2.1]
    exact finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 le_top (unit_cardinality_invariance u _).ge
  · rw [unit_action_step_eq_mul, h.2.2, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_2]

theorem scaled_element_satisfies_relation {S : sl2_compatible_structure M} {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) (n : ℕ) (l : OnePoint K) :
    is_step_function_matrix_step_filtration_foundations (((2 * n : ℕ) : ℝ≥0) • S.one_point_to_flag l) (2 * n * m) := by
  rw [sl2_compatible_structure.one_point_to_flag, ← unit_action_smul]
  exact preserves_relation_under_map _ (hS.scaling_preserves_degree n)

theorem norm_preserved_by_construction (S : sl2_compatible_structure M) (l : OnePoint K) : norm_from_origin (S.one_point_to_flag l) = norm_from_origin S.toorthogonal_decomposition_probabilistic_independence_bounds.step_filtration_upper := by
  rw [← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _), ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, sl2_compatible_structure.one_point_to_flag, unit_action_preserves_metric]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem evaluation_formula_via_diagonal [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = onepoint_embedding_zmodp_to_k p v) (z : OnePoint K → weight_support_and_adic_conditions M)
    (D : matrix_step_function_data_structure M C.card) (hg : ∀ v, D.g v = one_point_to_matrix_matrix_step_filtration_foundations (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (onepoint_embedding_zmodp_to_k p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z (onepoint_embedding_zmodp_to_k p s) = D.mk_step_function_data.support_pair (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • onepoint_embedding_zmodp_to_k p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  rw [← agg_gl_invariant p _ z _ γ⁻¹, back]
  refine eq_of_divisor_data_no_bound p _ _ _ D (fun v => (b (C.equivFin.symm v) : OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply, back]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm u).2, rfl⟩, back _⟩
  · simp [matrix_step_function_data_structure.linear_2, hg, one_point_to_matrix_matrix_step_filtration_foundations, embed_pair_at_index]
  · rw [hz, inv_inv, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem diagram_data_existence (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → weight_support_and_adic_conditions M) (hz : ∀ v ∈ C, ∃ R, is_step_function_matrix_step_filtration_foundations (z (onepoint_embedding_zmodp_to_k p v)) R) : ∃ D : matrix_step_function_data_structure M C.card,
      (∀ v, D.g v = one_point_to_matrix_matrix_step_filtration_foundations (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (onepoint_embedding_zmodp_to_k p (C.equivFin.symm v)) := by
  choose R hR using fun v : Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => one_point_to_matrix_matrix_step_filtration_foundations (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w h => ?_, _, R, hR⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
  · simpa [one_point_to_matrix_matrix_step_filtration_foundations, hb.eq_iff, Subtype.val_inj, eq_comm] using h

theorem scalar_shift_of_aggregated_point {S : sl2_compatible_structure M} {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (uniform_valuation_bound_valuation_bound_construction : optimal_coprime_pair (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → weight_support_and_adic_conditions M} (int : ∀ v ∈ C, ∃ R, is_step_function_matrix_step_filtration_foundations (z (onepoint_embedding_zmodp_to_k p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.filter_structure_shift_lift_convexity ((z (onepoint_embedding_zmodp_to_k p v)).step a))
    (hz : ∀ v ∈ C, z' (onepoint_embedding_zmodp_to_k p v) = ((2 * n v : ℕ) : ℝ≥0) • S.one_point_to_flag (onepoint_embedding_zmodp_to_k p v) ⊞₂ z (onepoint_embedding_zmodp_to_k p v)) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z' (onepoint_embedding_zmodp_to_k p s) = ((global_weighted_sum (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.one_point_to_flag (onepoint_embedding_zmodp_to_k p (reduce_modulo_place f g s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) z (onepoint_embedding_zmodp_to_k p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := exists_gl_action_extending_phi (algebraMap (ZMod p) K)
  have inj : Function.Injective b := fun v w h => (onepoint_embedding_zmodp_to_k (K := K) p).injective (by
    rw [← show γ • (b v : OnePoint K) = onepoint_embedding_zmodp_to_k p v from hb v, h]; exact hb w)
  obtain ⟨F, G, co, distance_p1X_2L, val, max⟩ := optimal_coprime_lift_exists (algebraMap (ZMod p) K) uniform_valuation_bound_valuation_bound_construction γ (fun v => b v) hb
  obtain ⟨D, hg, hD⟩ := diagram_data_existence p C inj z int
  obtain ⟨D', hg', hD'⟩ := diagram_data_existence p C inj z' fun v boolean_component_weight => by
    obtain ⟨R, hR⟩ := int v boolean_component_weight
    exact ⟨_, hz v boolean_component_weight ▸ (scaled_element_satisfies_relation hS _ _).box hR⟩
  have idx := equiv_fin_reindex (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (onepoint_embedding_zmodp_to_k p)
  have := S.coprime_polynomial_valuation_identity hS D D' (fun v => b (C.equivFin.symm v)) (fun v => onepoint_embedding_zmodp_to_k p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD, hD', hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx, idx]; exact (max F' G' h).trans distance_p1X_2L.ge) (b s)
  rw [evaluation_formula_via_diagonal p C hb z D hg hD, evaluation_formula_via_diagonal p C hb z' D' hg' hD', this, idx, val]
  exact congrArg (fun t : ℤ => (t.toNat : ℝ≥0) • _ ⊞₂ _) distance_p1X_2L

end entropy_decomposition_determinant.probabilistic_independence_bounds.scaled_weighted_decomposition
