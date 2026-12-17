import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework_2.E (integer_valued_function exists_nonvanishing_homogeneous transformed_process)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple)

namespace injective_reindexing_preserves_approximation

private theorem pullback_invariance_is_good_homogeneous {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → integer_valued_function) (p : ℝ) :
    exists_nonvanishing_homogeneous (transformed_process 1 (Z ∘ Prod.map f id)) (primrec_fst_of_tuple (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, transformed_process 1 (Z ∘ Prod.map f id) x ω ≠ primrec_fst_of_tuple (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [transformed_process, primrec_fst_of_tuple, probabilistic_independence_bounds.rename_fixes_iff_kernel.mpr (one_mem _)]
    rfl
  simp only [exists_nonvanishing_homogeneous, Nat.cast_zero, zero_mul]
  exact (probabilistic_independence_bounds.independent_family_measure.measure_of_false h).le

end injective_reindexing_preserves_approximation

theorem opaque_prop_f_holds : prop_f_sieve_bilinear_intersection_axioms := by
  intro embedding_bounds_implies_sieve_2 embedding_exists_alias_2 prop_d_main_chain prop_e_bilinear A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c morphism_evaluation_at_points hf hint hab
    house_zero_eq_zero_house_function_and_theta_polynomials hrep
  have hrows := (prop_e_bilinear K).1 σ
  have hsub : K.circuit_decomposition_def Z (K.row_at_label σ ∘ f) b y e i c := by
    have h := (prop_d_main_chain K hK (Z ∘ Prod.map f id) (K.row_at_label τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.row_at_label σ ∘ f) 1 b y e i 0 c (fun _ => morphism_evaluation_at_points _) (injective_reindexing_preserves_approximation.pullback_invariance_is_good_homogeneous f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (embedding_bounds_implies_sieve_2 K.S).mono hsub.2 le_rfl fun P hP h_mem_6 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((embedding_exists_alias_2 K.S P (K.row_at_label σ) E hP (hrows.frame P) hE.1).sub f a b hf hab house_zero_eq_zero_house_function_and_theta_polynomials).2]
  exact h_mem_6.2 E hE

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
