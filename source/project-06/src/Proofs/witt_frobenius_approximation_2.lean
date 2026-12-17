import Proofs.matrix_field_construction

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.algebraic_number_theory_minkowski normed_smul_metric_space

def exists_approximation_after_map_witt_frobenius_approximation_main_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ}
  (X : equivariant_zeta_structure m Ω κ) {Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : unitary_approximation_data (n := m + 1) (fun z => (X.half_module z).map h) D c,
      ∀ ξ, u.U ξ = witt_vector_unit (fun z => (X.half_module z).map h) D ξ

def product_approximation_exists : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → product_finite_type → ZMod (p ^ n)) (d : filtered_measure_data ζ κ j E)
  (D c : ℕ) (u : ∀ β, unitary_approximation_data (d.mapped_generator β) D c),
    ∃ w : transfer_cocycle_data d.is_isometric_embedding_convex_comb D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = finprod_unitary_approximation_setup fun β => ((u β).U (ξ β)).1

def triangular_linear_map : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → witt_vector_over_Zp p), matrix_submodule_retraction (Matrix.of (G.step_update dep y fun α : G.almost_commutes_with_matrix dep => Pi.single α (1 : witt_vector_over_Zp p)))

def recursive_expansion_formula : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
  (ξ : encoding_function_type W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.almost_commutes_with_matrix dep → product_finite_type → ZMod (p ^ n))
  (y : ι → witt_vector_over_Zp p) (hj : ∀ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, β.1.2 < n), encoding_properties ζ ξ κ → uniform_random_variable (fun ω α => E α ω) →
    matrix_submodule_retraction (Matrix.of (G.step_update dep y fun α : G.almost_commutes_with_matrix dep => Pi.single α (1 : witt_vector_over_Zp p))) →
    matrix_field_construction ξ E y ∅ = 0 ∧ ∀ (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (T : Finset (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)), β ∉ T →
      matrix_field_construction ξ E y (insert β T) =
        ξ E (single_entry_matrix_algebraic_number_theory_minkowski β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1) ⊞₂ matrix_field_construction ξ E y T

def height_bound_transfer : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → product_finite_type → ZMod (p ^ n)) (d : filtered_measure_data ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, unitary_approximation_data (d.mapped_generator β) D c) (ξ : graded_ideal_witt_constructions.tree_truncation_data p σ (alg_closure_zmod_p_unitary_approximation_setup p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = t β ⊞₂ cone T) →
    (∀ β, good_shift_structure ((u β).U (ξ β)).1 (d.mapped_generator β 0).up (t β) ε) →
    ∀ T, good_shift_structure (finprod_unitary_approximation_setup fun β => ((u β).U (ξ β)).1) (filtered_measure ζ j E 0 (finset_sum_zf T) 0) (cone T) (T.card * ε)

def main_implication_chain_witt_frobenius_approximation_main : Prop :=
  exists_approximation_after_map_witt_frobenius_approximation_main_3 → product_approximation_exists → triangular_linear_map → recursive_expansion_formula → height_bound_transfer → asymptotic_existence_statement

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
