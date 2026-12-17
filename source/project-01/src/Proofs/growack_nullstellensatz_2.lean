import Proofs.abelian_variety_heights
import Proofs.homogeneous_ideal_membership_2
import Proofs.integral_element_criterion_2
import Proofs.bounded_degree_finsupp
import Proofs.bounded_degree_representable
set_option autoImplicit false
open MvPolynomial bounded_height_framework_2.option_elimination_reduction in
theorem theta_abelian_variety_heights.P.growack_properties_imply_nullstellensatz_bound (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) : theta_abelian_variety_heights.nullstellensatz_degree_bound_theta_abelian_variety_heights := by
  intro ι _ R S hι hS hz
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι theta_abelian_variety_heights.Q) S).1 (IsNoetherian.noetherian _)
  choose h d e using fun i => main_result_188 noether_lemma_main_result complexity_bound_B theta_abelian_variety_heights.Q ι (Option s) (R + 1) (fun o => o.elim (X i - 1) Subtype.val) (by
      rintro (_ | P)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (totalDegree_one.trans_le (by omega)))
      · obtain ⟨e, l, p⟩ := hS _ (s1 P.2)
        exact p.totalDegree_le.trans (by omega)) fun y => by_contra fun z => by
      obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := theta_abelian_variety_heights.Q) (K := AlgebraicClosure theta_abelian_variety_heights.Q)).2.comp_left y
      simp only [aeval_algebraMap_apply, map_ne_zero, not_exists, not_not] at z
      have := z none
      rw [hz x fun P a => (Submodule.span_le (p := RingHom.ker (eval x))).2 (fun Q c => z (some ⟨Q, c⟩)) (s2.le (Submodule.subset_span a))] at this
      simp at this
  refine ⟨_, (theta_abelian_variety_heights.P.homogeneous_ideal_membership.le_of_le_default hι (show R + 5 ≤ R + 65536 by omega)).trans (growack_function_properties_holds.2.2.1 0 R _ (growack_function_properties_holds.2.1 0 R)),
    theta_abelian_variety_heights.P.homogeneous_ideal_membership.all fun i => theta_abelian_variety_heights.P.homogeneous_ideal_membership.power_sum_product_bound (fun P m => (hS P m).imp fun _ q => q.2) (d i none) ?_⟩
  have := e i
  rw [Fintype.sum_option] at this
  exact (sub_eq_of_eq_add' this.symm).symm.subst (motive := (· ∈ Ideal.span S)) (Ideal.sum_mem _ fun P _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (s1 P.2)))
