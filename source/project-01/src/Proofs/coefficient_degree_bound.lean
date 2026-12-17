module
public import Proofs.witt_vector_jacobian_substitution

@[expose] public section

namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.bounded_pole_structure
open scoped Pointwise

theorem coefficient_degree_bound_theorem : coefficient_degree_bound_number_field_approximation_and_witt_vectors := by
  classical
  intro p _ K _ ι _ n e m D q hc ht a ha l
  let w : (tree_node_tree_pullback_submodule fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 = l then p ^ v.1.2 else 0
  change Finsupp.weight w a ≤ (D + 1) * p ^ m
  unfold frobenius_lift_polynomial at ha
  obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp (support_sum ha)
  obtain ⟨h_pow_le_pow_3, h12, a3, h3, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h12)
  have hM1 := IsWeightedHomogeneous.prod (R := K) (w := w) Finset.univ
    (fun i => X (embed_index_gaussian_theta_transformations m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (weight_exponent p i) b))
    (fun i => (D * p ^ m - Finsupp.weight (weight_exponent p i) b) • w (embed_index_gaussian_theta_transformations m (e.symm i)))
    (fun i _ => (isWeightedHomogeneous_X K w _).pow _)
  have hM2 := IsWeightedHomogeneous.prod (R := K) (w := w) b.support
    (fun v => X (successor_index_embedding m (e.symm v.1, v.2)) ^ b v)
    (fun v => b v • w (successor_index_embedding m (e.symm v.1, v.2)))
    (fun v _ => (isWeightedHomogeneous_X K w _).pow _)
  have exists_lift_with_decomposition := hM1 (mem_support_iff.mp h2)
  have h_decomp_7 := hM2 (mem_support_iff.mp h3)
  have pfaffian_as_determinant_of_submatrix : (∑ i, (D * p ^ m - Finsupp.weight (weight_exponent p i) b) • w (embed_index_gaussian_theta_transformations m (e.symm i))) =
      D * p ^ m - Finsupp.weight (weight_exponent p (e l)) b := by
    have : ∀ i, (D * p ^ m - Finsupp.weight (weight_exponent p i) b) • w (embed_index_gaussian_theta_transformations m (e.symm i)) =
        if i = e l then D * p ^ m - Finsupp.weight (weight_exponent p i) b else 0 := by
      intro i
      simp only [w, embed_index_gaussian_theta_transformations, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_unit_valuation_2 : (∑ v ∈ b.support, b v • w (successor_index_embedding m (e.symm v.1, v.2))) =
      Finsupp.weight (weight_exponent p (e l)) b := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [w, successor_index_embedding, weight_exponent, Equiv.symm_apply_eq]
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp
    ((support_rename_of_injective (p := q.coeff b) (f := fun i => embed_index_gaussian_theta_transformations m (e.symm i)) (by
      intro i j hij
      simpa [embed_index_gaussian_theta_transformations] using congrArg (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.1) hij)) ▸ h1)
  have hw1 :
      Finsupp.weight w (Finsupp.mapDomain (fun i => embed_index_gaussian_theta_transformations m (e.symm i)) a0) ≤ p ^ m := by
    rw [Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
    have hle : a0 ∈ {a : Fin n →₀ ℕ | ∀ i, a i ≤ p ^ m} := by
      have h := hc b
      unfold support_restricted_submodule_number_field_approximation_and_witt_vectors restrictSupport at h
      exact (show ((q.coeff b).support : Set (Fin n →₀ ℕ)) ⊆ _ from h) ha0
    replace hle := hle (e l)
    calc a0.sum (fun i c => c • w (embed_index_gaussian_theta_transformations m (e.symm i)))
        = a0.sum (fun i c => if i = e l then c else 0) := by
          refine Finsupp.sum_congr fun i _ => ?_
          simp only [w, embed_index_gaussian_theta_transformations, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
          split_ifs <;> simp
      _ ≤ a0 (e l) := by
          rw [Finsupp.sum, Finset.sum_ite_eq']
          split_ifs <;> simp
      _ ≤ p ^ m := hle
  have hbl := ht b hb (e l)
  rw [map_add, map_add, exists_lift_with_decomposition, h_decomp_7, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2]
  rw [add_mul, one_mul]
  omega

end bounded_height_framework_2.V.four_distinct_indices
