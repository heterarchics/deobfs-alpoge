import Proofs.witt_vector_ideal_shift

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices

theorem main_shift_equals_coeff_one : shift_equals_coeff_one := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * teichm_ller_lift p (fun _ : ι => m + 1) S k) =
      valuation_ring_structure.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) x + teichm_ller_lift p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end bounded_height_framework_2.witt_vector_valuation_filtration
