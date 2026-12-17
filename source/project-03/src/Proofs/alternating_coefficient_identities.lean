module
public import Proofs.graded_complex_coefficient_chain

public section

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma alternating_coefficient_vertex_in_K (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B)
    (K : Finset ι) (l : κ) (a : ι → ℤ) :
    (boundary_operator vertex c K l).coeff a = if vertex a ∈ K then 0 else
      (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a :=
  rfl

omit [Fintype ι] in
private lemma alternating_coefficient_sum_formula (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B) (J : Finset ι) (l : κ)
    (a : ι → ℤ) :
    (alternating_sum_over_subsets c J l).coeff a =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (c (J.erase j) l).coeff a := by
  simp only [alternating_sum_over_subsets, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

omit [Fintype ι] in
private lemma alternating_sign_insert_erase_identity {J : Finset ι} {j v : ι} (hj : j ∈ J) (boolean_component_weight : v ∉ J) :
    (-1 : ℤ) ^ (J.filter (· < v)).card * (-1) ^ ((insert v J).filter (· < j)).card =
      -((-1) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < v)).card) := by
  have index_bound : j ≠ v := fun h => boolean_component_weight (h ▸ hj)
  have h_algebraic_indep : ((insert v J).filter (· < j)).card =
      (J.filter (· < j)).card + if v < j then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_of_notMem (by simp [boolean_component_weight])
    · rfl
  have h_card_eq : ((J.erase j).filter (· < v)).card + (if j < v then 1 else 0) =
      (J.filter (· < v)).card := by
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]
  rw [h_algebraic_indep, ← h_card_eq]
  rcases index_bound.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

theorem inverse_composition_property_holds : inverse_composition_property := by
  intro ι B κ _ _ _ vertex c
  funext J l
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a => ?_)
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, alternating_coefficient_sum_formula,
    alternating_coefficient_vertex_in_K]
  by_cases boolean_component_weight : vertex a ∈ J
  · rw [ite_eq_left boolean_component_weight, add_zero, Finset.sum_eq_single_of_mem _ boolean_component_weight]
    · rw [ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase boolean_component_weight, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp), smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
        one_smul]
    · intro j _ index_bound
      rw [ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm index_bound, boolean_component_weight⟩), smul_zero]
  · rw [ite_eq_right boolean_component_weight, Finset.sum_insert boolean_component_weight, Finset.erase_insert boolean_component_weight, Finset.filter_insert,
      ite_eq_right (lt_irrefl _), smul_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
      one_smul, Finset.smul_sum, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero,
      add_zero]
    intro j hj
    have index_bound : vertex a ≠ j := fun h => boolean_component_weight (h ▸ hj)
    rw [ite_eq_right fun h => boolean_component_weight (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne index_bound,
      smul_smul, smul_smul, alternating_sign_insert_erase_identity hj boolean_component_weight, neg_smul, add_neg_cancel]

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
