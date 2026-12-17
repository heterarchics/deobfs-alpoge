import Proofs.height_bound_nullstellensatz
set_option autoImplicit false

namespace parametrization_bound_main_framework.integral_dependence_proof
end parametrization_bound_main_framework.integral_dependence_proof
namespace effective_nullstellensatz_2.integral_dependence_proof
open parametrization_bound_main_framework parametrization_bound_main_framework.integral_dependence_proof
variable [height_bound_class]
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
noncomputable section

theorem integral_dependence_property_proof : integral_dependence_property_height_bound_dynamical_systems := fun M κ δ D k G ok => by
  classical
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := tangent_space_structure M dual_algebraic_closure_Q) {P ∈ D.I | P.totalDegree ≤ k}).1
    (IsNoetherian.noetherian _)
  have l := ok.le
  have t2 := D.two
  choose h d e using fun i => bounded_height_framework_2.additive_point_functor.hilbert_nullstellensatz_instance dual_algebraic_closure_Q (Fin (M + 1)) (Option (Fin (M + 1)) ⊕ s) k
    (Sum.elim (fun o => o.elim (X i - 1) D.F) Subtype.val) (by
      rintro ((_ | j) | P)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (totalDegree_one.trans_le k.zero_le))
      · exact (D.map_field_element j).totalDegree_le.trans (by omega)
      · exact (s1 P.2).2) fun y => by_contra fun z => by
      obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := dual_algebraic_closure_Q) (K := AlgebraicClosure dual_algebraic_closure_Q)).2.comp_left y
      simp only [aeval_algebraMap_apply, map_ne_zero, not_exists, not_not] at z
      have := z (.inl none)
      rw [D.nd x (ok.cut x fun P a b => (Submodule.span_le (p := witt_ideal dual_algebraic_closure_Q x)).2 (fun Q c => z (.inr ⟨Q, c⟩))
        (s2.le (Submodule.subset_span ⟨a, b⟩))) (funext fun j => z (.inl (some j)))] at this
      simp at this
  obtain ⟨t, ht⟩ : ∃ t, t = bounded_height_framework_2.option_elimination_reduction.auxiliary_natural_bound (Fintype.card (Fin (M + 1))) k := ⟨_, rfl⟩
  rw [← ht] at d
  obtain ⟨L, _, _, _, x, hx⟩ := reduction_valuation_roth.D.evaluation_2 D.prime
  refine ⟨t, ?_, fun i j => if x i = 0 then 0 else ∑ m ∈ Finset.range (t + 1), X i ^ (t - m) * homogeneousComponent m (h i (.inl (some j))),
    fun i => ?_⟩
  · have a := T_lower_bound_via_x (a := M) (x := k) 0
    have b := shifted_iterate_le_self 0 k
    rw [ht, Fintype.card_fin]
    exact T_inequality_via_sum_indices 5 0 ((((Le.le_of_le_R a).add Le.le_of_le_default).add Le.le_of_le_default).mul (((Le.le_of_le_R b).add Le.le_of_le_default).pow (((Le.le_of_le_R a).add Le.le_of_le_default).add Le.le_of_le_default)))
  have hm : ∀ j, (∑ m ∈ Finset.range (t + 1), X i ^ (t - m) * homogeneousComponent m (h i (.inl (some j)))).IsHomogeneous t := fun j =>
    IsHomogeneous.sum _ _ _ fun m a => (Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 a)).subst
      ((isHomogeneous_X_pow i _).mul (homogeneousComponent_isHomogeneous m _))
  rw [← hx]
  by_cases z : x i = 0
  · simp only [if_pos z, zero_mul, Finset.sum_const_zero, sub_zero]
    exact ⟨Ideal.pow_mem_of_mem _ ((aeval_X x i).trans z) _ (by omega), fun _ => isHomogeneous_zero _ _ _⟩
  simp only [if_neg z]
  refine ⟨?_, hm⟩
  have w : ((x i)⁻¹ • x) i = 1 := inv_mul_cancel₀ z
  have u := congrArg (aeval ((x i)⁻¹ • x)) (e i)
  have v : ∀ P : s, aeval ((x i)⁻¹ • x) P.1 = 0 := fun P => asymptotic_height_bound.ideal_le_scalar_mul D.hom hx.ge _ (s1 P.2).1
  have c : ∀ P : tangent_space_structure M dual_algebraic_closure_Q, P.totalDegree ≤ t → ∑ m ∈ Finset.range (t + 1), aeval ((x i)⁻¹ • x) (homogeneousComponent m P) =
      aeval ((x i)⁻¹ • x) P := fun P b => by
    rw [← map_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ b)) fun m _ q => homogeneousComponent_eq_zero _ _
      (not_le.1 (mt Finset.mem_range_succ_iff.2 q)), sum_homogeneousComponent]
  show aeval x _ = 0
  rw [← smul_inv_smul₀ z x, E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 ((isHomogeneous_X_pow i _).sub (IsHomogeneous.sum _ _ _ fun j _ => (hm j).mul (D.map_field_element j)))]
  refine mul_eq_zero_of_right _ ?_
  simp only [Fintype.sum_sum_type, Fintype.sum_option, map_add, map_sum, map_mul, map_sub, map_one, Sum.elim_inl, Sum.elim_inr,
    Option.elim, aeval_X, w, v, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at u
  simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, w, one_pow, one_mul, c _ (d _ _), sub_eq_zero]
  exact u.symm

end
end effective_nullstellensatz_2.integral_dependence_proof
