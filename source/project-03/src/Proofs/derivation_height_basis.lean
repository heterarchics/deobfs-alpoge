module
public import Proofs.valuation_heights_kahler
public import Proofs.weighted_bilinear_bounds
public import Proofs.number_field_product_formula_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.derivation_height_bounds
open NumberField Module Polynomial IntermediateField bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_3.heights_valuations_kahler

def derivation_height_bound_existence : Prop := ∀ (k L F : Type) [Field k] [Field L] [Algebra k L] [Field F] [NumberField F] (M : Type)
  [Fintype M] (D : M → Derivation k L L) (z : pointed_stalk_hom L F) (S : Finset L) (Ξ : M → Finset L) (E : ℝ),
    (∀ i, (Ξ i).Nonempty) → (∀ i, ∀ u ∈ Ξ i, z.val (D i u / u) ≠ 0) →
    (∀ (w : FinitePlace F) i, (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ i, w (z.val u) = 1) →
    choice_admissibility D z S Ξ E → ∃ (μ : M → InfinitePlace F → ℝ) (ν : M → FinitePlace F → ℝ),
      (∀ i v, 0 < μ i v) ∧ (∀ i w, 0 < ν i w) ∧ (∀ i, (Function.mulSupport (ν i)).Finite) ∧
      (∀ i v, ∀ u ∈ Ξ i, v (z.val (D i u / u)) ≤ μ i v) ∧
      (∀ i w, ∀ u ∈ Ξ i, ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) → w (z.val (D i u / u)) ≤ ν i w) ∧
      (∀ i v, ∃ u ∈ Ξ i, v (z.val (D i u / u)) = μ i v) ∧
      ∑ i, (∑ v, v.mult * Real.log (μ i v) + ∑ᶠ w, Real.log (ν i w)) / finrank ℚ F ≤ E

open Classical in
def basis_extension_with_prime_divisors : Prop := nondegeneracy_conditions_heights_valuations_kahler → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ 𝓑 : witt_polynomial_data k K, 𝓑.bezout_condition → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M))
    (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type), o ∉ Set.range j → a₀ ≠ a₁ → ∀ (h_choice_fn_2 : M → Finset P.L)
    (finite_subset_k0 orthogonal_pair_2 : Finset K), (∀ i, ∀ u ∈ h_choice_fn_2 i, u ∈ P.sub_2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ finite_subset_k0, 𝓑.D u ≠ 0) → (∀ u ∈ orthogonal_pair_2, 𝓑.D u ≠ 0) → ∃ Ξ h_dense_subspace : M → Finset P.L,
      block_matrix_determinant_condition_matrix_quadratic_forms (P.pd ∘ Sum.inr) Ξ ∧ block_matrix_determinant_condition_matrix_quadratic_forms (P.pd ∘ Sum.inr) h_dense_subspace ∧
      (∀ i, h_choice_fn_2 i ∪ (finite_subset_k0 ∪ orthogonal_pair_2).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ h_dense_subspace i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_dense_subspace i) ∧
      ∀ i ∉ insert o (Set.range j), boltzmann_factor P j o a₀ a₁ i ∈ Ξ i

def frame_prop_implication_chain : Prop := basis_extension_with_prime_divisors → derivation_height_bound_existence → normalized_surplus_bounds → max_zero_difference_bound → weighted_sum_inequality_2 → nonarchimedean_determinant_bound_derivation_height_bounds →
  bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_element → prop_triple_implies_heights_valuations_kahler_4

end bounded_height_framework.valuation_transcendence_main.derivation_height_bounds
