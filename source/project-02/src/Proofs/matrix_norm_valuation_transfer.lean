import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

namespace matrix_update_col_instances

open Filter

variable {K : Type} [Field K] {A : Subfield K}

theorem matrix_update_col_preserves_property {r : ℕ} (M : ∀ τ : valuation_data_valuation_norm_height_bounds K, Matrix (Fin r) (Fin r) τ.k)
    (p : ∀ τ : valuation_data_valuation_norm_height_bounds K, Fin r → τ.k) (c : Fin r) (hM : ∀ i j, polynomial_data_structure A fun τ => M τ i j)
    (hp : ∀ i, polynomial_data_structure A fun τ => p τ i) (i j : Fin r) :
    polynomial_data_structure A fun τ => (M τ).updateCol c (p τ) i j := by
  by_cases h : j = c
  · subst h
    simpa [Matrix.updateCol_self] using hp i
  · simpa [Matrix.updateCol_ne h] using hM i j

variable (hA : ring_valuation_class A) (hm : multiplicative_valuation_class A) {J : Type} [Fintype J] {r : ℕ}
  (M : ∀ τ : valuation_data_valuation_norm_height_bounds K, Matrix (Fin r) J τ.k) (ω : valuation_data_valuation_norm_height_bounds K → J → ℝ)
  (hM : ∀ i j, polynomial_data_structure A fun τ => M τ i j) (hω : ∀ j, grid_index_type A fun τ => ω τ j)
include hA hm hM hω

theorem instance_matrix_update_col_instances_2 : grid_index_type A fun τ => top_determinant_sup τ.v (M τ) (ω τ) :=
  hm.sup (Fin r → J) (fun σ τ => τ.v ((M τ).submatrix id σ).det * ∏ j, ω τ (σ j)) fun σ =>
    hm.mul _ _ (hm.atom _ (hA.det r (fun τ => (M τ).submatrix id σ) fun i j => hM i (σ j)))
      (hm.prod (Fin r) Finset.univ (fun j τ => ω τ (σ j)) fun j _ => hω (σ j))

omit hA in
theorem top_instance : grid_index_type A fun τ => top τ.v (M τ) (ω τ) :=
  hm.sup (Fin r × J) (fun q τ => τ.v (M τ q.1 q.2) * ω τ q.2) fun q =>
    hm.mul _ _ (hm.atom _ (hM q.1 q.2)) (hω q.2)

theorem instance_matrix_update_col_instances_3 : grid_index_type A fun τ => height_bound_valuation_norm_height_bounds τ.v (M τ) (ω τ) :=
  hm.mul _ _ (hm.pow _ r (hm.max _ _ hm.one (top_instance hm M ω hM hω)))
    (hm.max _ _ hm.one (hm.inv _ (instance_matrix_update_col_instances_2 hA hm M ω hM hω)))

theorem bounded_family_evaluation (p : ∀ τ : valuation_data_valuation_norm_height_bounds K, Fin r → τ.k) (hp : ∀ i, polynomial_data_structure A fun τ => p τ i) :
    grid_index_type A fun τ => column_update_ratio τ.v (M τ) (ω τ) (p τ) := by
  have hs : grid_index_type A fun τ => ⨆ x : (Fin r → J) × Fin r,
      τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j) :=
    hm.sup ((Fin r → J) × Fin r) (fun x τ => τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j)) fun x =>
      hm.mul _ _ (hm.atom _ (hA.det r _ (matrix_update_col_preserves_property (fun τ => (M τ).submatrix id x.1) p x.2
          (fun i j => hM i (x.1 j)) hp)))
        (hm.prod (Fin r) _ (fun j τ => ω τ (x.1 j)) fun j _ => hω (x.1 j))
  exact hm.congr _ _ (hm.mul _ _ hs (hm.inv _ (instance_matrix_update_col_instances_2 hA hm M ω hM hω)))
    (Eventually.of_forall fun τ => (div_eq_mul_inv _ _).symm)

end matrix_update_col_instances

open matrix_update_col_instances in
theorem statement_d_implies_f_implies_h_unconditional : matrix_norm_and_weighted_sum_from_valuations := fun hA hm K _ _ _ A _ M ω hM hω =>
  ⟨instance_matrix_update_col_instances_2 (hA K A) (hm K A) M ω hM hω, instance_matrix_update_col_instances_3 (hA K A) (hm K A) M ω hM hω,
    fun p hp => bounded_family_evaluation (hA K A) (hm K A) M ω hM hω p hp⟩

end bounded_height_framework.scheme_height_bounds.binary_tree
