import Proofs.witt_vector_reduction

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system

abbrev triple_sum_type (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev pair_sum_type (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def triple_sum_elim (z : ι → R) (U V : Fin s → R) : triple_sum_type ι s → R := Sum.elim z (Sum.elim U V)

def quadratic_aux_polynomial (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : pair_sum_type κ s → MvPolynomial (triple_sum_type ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def variable_index_map_filtration_height_bounds (u : ℕ → ι) (s : ℕ) : ℕ → triple_sum_type ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def weight_function_triple (τ : ι → ℝ) : triple_sum_type ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def degree_bound_sq_filtration_height_bounds (k : ℕ) : ℕ := 8 * k ^ 2

def number_field_height_bound_filtration_height_bounds (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)

def bounded_by_height {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, number_field_height_bound_filtration_height_bounds F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * number_field_height_bound_filtration_height_bounds F * c

def free_algebra_rename_map (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : ι => n) →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (fun _ : ι' => n) :=
  rename fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule (fun _ : ι' => n))

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
