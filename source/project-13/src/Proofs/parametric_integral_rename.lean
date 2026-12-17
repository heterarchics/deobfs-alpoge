import Proofs.family_reindex_expansion
import Proofs.witt_vector_valuation_rename
import Proofs.witt_filtration_frobenius
import Proofs.frobenius_lift_filtration

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section telescoping_section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem rename_composition :
    pair_shift (κ := κ) (φ := φ) (s := s) p n =
      rename (witt_filtration_valuation_bound.reindex_dependency_map (h_dep := fun _ : ι => n) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem maps_into_target_set {γ : ℝ} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 γ) :
    pair_shift (κ := κ) (φ := φ) (s := s) p n Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := by
  rw [rename_composition]
  exact witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound _ hQ

theorem total_degree_polynomial_in_filtered_set (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (hP : P.totalDegree ≤ k) :
    map_stab p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := algebra_map_homogeneous_degree_bound (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [mem_valuation_set_iff_val_eq.1 h a ha]
  have h_k_delta_bound : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast h_k_delta_bound

end telescoping_section

end bounded_height_framework.hilbert_nullstellensatz_core
