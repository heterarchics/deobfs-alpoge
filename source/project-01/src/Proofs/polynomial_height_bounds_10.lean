import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators
open Fintype (card)

namespace polynomial_height_bounds_3

variable {σ : Type}

theorem poly_degree_monotone_algebraic_independence_bounding (hL : polynomial_l1_norm_height) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (hL σ σ g g' P P).1 h hP

theorem coeff_bound_zero_coefficient_bound_shift (hL : polynomial_l1_norm_height) (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem coeff_bound_variable_coefficient_bound_shift (hL : polynomial_l1_norm_height) (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem one_has_property (hL : polynomial_l1_norm_height) : bounded_height_number_field_conditions 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem degree_pderiv (hL : polynomial_l1_norm_height) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (i : σ) :
    bounded_height_number_field_conditions (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem height_rename_height_degree_bounds_2 {τ : Type} (hL : polynomial_l1_norm_height) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P)
    (f : σ → τ) : bounded_height_number_field_conditions g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem height_matrix_det_bound (hL : polynomial_l1_norm_height) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, bounded_height_number_field_conditions g (M i j)) : bounded_height_number_field_conditions (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem height_matrix_entry (hL : polynomial_l1_norm_height) {s r : ℕ} {φ γ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    bounded_height_number_field_conditions 1 (P.extend_derivations_to_adjoin (variable_bundle (γ := γ) (φ := φ)) j l k) := by
  unfold elimination_data_witt_vector_valuation_filtration_3.extend_derivations_to_adjoin
  split_ifs
  · exact coeff_bound_variable_coefficient_bound_shift hL _
  · exact one_has_property hL
  · exact coeff_bound_zero_coefficient_bound_shift hL 1

theorem height_matrix_transform (hL : polynomial_l1_norm_height) {s r : ℕ} {φ γ : Type} (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : ℕ) :
    bounded_height_number_field_conditions ((s + r) * (1 + (s + r))) (determinant_polynomial_polynomial_variable_generators (γ := γ) (φ := φ) P j) :=
  height_matrix_det_bound hL _ fun _ _ => height_matrix_entry hL P j _ _

theorem height_lattice_construction (hL : polynomial_l1_norm_height) {s r g : ℕ} {φ : Type} (𝓛 : system_data (Fin s) r)
    (h : 𝓛.size_bound_class g) : bounded_height_number_field_conditions (r * (2 * g + r)) (labeled_matrix_polynomial (φ := φ) 𝓛) := by
  unfold labeled_matrix_polynomial det_ratio_def
  refine height_rename_height_degree_bounds_2 hL (height_matrix_det_bound hL _ fun i j => ?_) _
  exact degree_pderiv hL (height_rename_height_degree_bounds_2 hL (h.2.2 i) _) _

end polynomial_height_bounds_3

open polynomial_height_bounds_3 in
theorem height_module_assembly : polynomial_height_bounds_3 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact poly_degree_monotone_algebraic_independence_bounding hL h1 (coeff_bound_variable_coefficient_bound_shift hL _)
  · exact poly_degree_monotone_algebraic_independence_bounding hL h1 (coeff_bound_variable_coefficient_bound_shift hL _)
  · exact poly_degree_monotone_algebraic_independence_bounding hL h1 (by simpa [indexed_polynomial_family, size] using coeff_bound_variable_coefficient_bound_shift hL _)
  · refine poly_degree_monotone_algebraic_independence_bounding hL ?_ (height_matrix_transform hL P j)
    nlinarith
  · refine poly_degree_monotone_algebraic_independence_bounding hL h1 ?_
    show bounded_height_number_field_conditions 1 (pair_generator _ _ _)
    simpa [pair_generator] using coeff_bound_variable_coefficient_bound_shift hL _
  · refine poly_degree_monotone_algebraic_independence_bounding hL ?_ (height_lattice_construction hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end bounded_height_framework_2.witt_vector_valuation_filtration
