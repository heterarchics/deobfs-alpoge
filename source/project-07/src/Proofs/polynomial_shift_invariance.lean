module
public import Proofs.hilbert_irreducibility_bivariate

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial IntermediateField

namespace shift_invariance

theorem shift_injective_shift_invariance (a : ℚ) : Function.Injective (compRingHom (X + C a) : ℚ[X] →+* ℚ[X]) := by
  intro p q h
  have h' := congrArg (fun r : ℚ[X] => r.comp (X - C a)) h
  simpa [comp_assoc, sub_add_cancel] using h'

theorem shift_preserves_degree_shift_invariance (G : ℚ[X][X]) (a b : ℚ) : (shift G a b).natDegree = G.natDegree := by
  unfold shift
  rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_map_eq_of_injective (shift_injective_shift_invariance a)]

variable {K : Type} [Field K] [Algebra ℚ K]

theorem transcendental_shift_shift_invariance {t : K} (ht : Transcendental ℚ t) (a : ℚ) :
    Transcendental ℚ (t - algebraMap ℚ K a) := by
  intro h
  apply ht
  simpa using h.add (isAlgebraic_algebraMap (A := K) a)

theorem adjoin_shift_single (t : K) (a : ℚ) : ℚ⟮t - algebraMap ℚ K a⟯ = ℚ⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self ℚ t) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self ℚ (t - algebraMap ℚ K a)) (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a⟯ a)
    simpa using this

theorem adjoin_shift_pair (t y : K) (a b : ℚ) :
    ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ = ℚ⟮t, y⟯ := by
  apply le_antisymm
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨sub_mem (subset_adjoin ℚ {t, y} (Set.mem_insert t {y})) (IntermediateField.algebraMap_mem _ a),
      sub_mem (subset_adjoin ℚ {t, y} (Set.mem_insert_of_mem t rfl)) (IntermediateField.algebraMap_mem _ b)⟩
  · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · simpa using add_mem (subset_adjoin ℚ {t - algebraMap ℚ K a, y - algebraMap ℚ K b} (Set.mem_insert _ _))
        (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ a)
    · simpa using add_mem (subset_adjoin ℚ {t - algebraMap ℚ K a, y - algebraMap ℚ K b} (Set.mem_insert_of_mem _ rfl))
        (IntermediateField.algebraMap_mem ℚ⟮t - algebraMap ℚ K a, y - algebraMap ℚ K b⟯ b)

theorem shift_eval_commute_shift_invariance (G : ℚ[X][X]) (t y : K) (a b : ℚ) :
    (shift G a b).eval₂ (aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom (y - algebraMap ℚ K b) =
      G.eval₂ (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom y := by
  unfold shift
  rw [eval₂_comp, eval₂_map]
  have hy : (X + C (C b) : ℚ[X][X]).eval₂ (aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom
      (y - algebraMap ℚ K b) = y := by simp
  have hf : ((aeval (t - algebraMap ℚ K a) : ℚ[X] →ₐ[ℚ] K).toRingHom.comp (compRingHom (X + C a))) =
      (aeval t : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    ext
    · simp
    · simp
  rw [hy, hf]

theorem shift_preserves_transcendental_condition {G : ℚ[X][X]} {t y : K} (h : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y) (a b : ℚ) :
    valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full (shift G a b) (t - algebraMap ℚ K a) (y - algebraMap ℚ K b) where
  transcendental := transcendental_shift_shift_invariance h.transcendental a
  adjoin_eq := (adjoin_shift_pair t y a b).trans h.adjoin_eq
  root := (shift_eval_commute_shift_invariance G t y a b).trans h.root
  natDegree_pos := (shift_preserves_degree_shift_invariance G a b).symm ▸ h.natDegree_pos
  natDegree_eq := by rw [shift_preserves_degree_shift_invariance, h.natDegree_eq, adjoin_shift_single]

end shift_invariance

open shift_invariance in
theorem shift_preserves_g_property_holds : shift_invariance := by
  rintro G a b g ⟨K, _, _, t, y, hm, hc, hg⟩
  exact ⟨K, _, _, _, _, shift_preserves_transcendental_condition hm a b, hc, hg⟩

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
