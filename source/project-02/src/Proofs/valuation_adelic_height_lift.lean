import Proofs.schmidt_frame_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

open NumberField in
theorem valuation_lift_implies_adelic_height : prop_a8_main_conjecture_and_valuation_frame := by
  intro index_map_fin2_to_fin7 hp E _ _ _ T
  have add (y y') (h : finite_support_adelic_weight T y) (h' : finite_support_adelic_weight T y') :
      finite_support_adelic_weight T (fun v => y v + y' v) ∧ T.sum_phi (fun v => y v + y' v) = T.sum_phi y + T.sum_phi y' := by
    refine ⟨(h.union h').subset (Function.support_add _ _), ?_⟩
    simp only [Ext.sum_phi, mul_add, Finset.sum_add_distrib]
    rw [finsum_add_distrib h h']
    ring
  have zero : finite_support_adelic_weight T (fun _ => 0) ∧ T.sum_phi (fun _ => 0) = 0 := by simp [finite_support_adelic_weight, Ext.sum_phi]
  refine ⟨fun v => ?_, fun y y' h h' => ⟨(add y y' h h').1, (add y y' h h').2, fun c h1 h2 => ?_⟩,
    fun y c h => ⟨h.subset fun v frame_derivative_formula => right_ne_zero_of_mul frame_derivative_formula, ?_⟩, fun ι _ y h => ?_, fun a ha => ?_⟩
  · have hna : IsNonarchimedean (fun x : E => v x) := fun a b => FinitePlace.add_le v a b
    obtain ⟨β, hβ⟩ := index_map_fin2_to_fin7 dual_algebraic_closure_Q (T.fin v) fun n => by
      rw [← map_natCast (algebraMap E dual_algebraic_closure_Q), T.finite_homogeneous_polynomial_vanishing]
      exact hna.apply_natCast_le_one (by simp) (map_one v)
    rw [hβ]
    exact valuation_to_absolute_value_nonarchimedean β
  · have h3 : ∑ᶠ v, y (T.fin v) ≤ ∑ᶠ v, y' (T.fin v) := finsum_le_finsum' h h' h2
    have h4 : ∑ v : InfinitePlace E, v.mult * y (T.inf v) ≤ ∑ v : InfinitePlace E, v.mult * (y' (T.inf v) + c) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h4
    simp only [Ext.sum_phi]
    linarith
  · simp only [Ext.sum_phi, mul_add, Finset.mul_sum, mul_finsum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa using zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨(add _ _ (h i) ih.1).1, by rw [(add _ _ (h i) ih.1).2, ih.2]⟩
  · obtain ⟨c, rfl⟩ := ha
    by_cases hc : c = 0
    · simpa [hc] using zero
    have h1 := (hp.sum E T Unit (fun _ => up c) fun _ => ⟨c, rfl⟩).1 fun h => hc (by simpa using congrFun h ())
    have h2 := hp.rel E Unit fun _ => c
    rw [← h2, Height.logHeight_eq_zero_of_subsingleton] at h1
    simpa [finite_support_adelic_weight] using h1

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
