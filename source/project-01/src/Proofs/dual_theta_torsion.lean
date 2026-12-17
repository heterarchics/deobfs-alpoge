module
public import Proofs.dual_valuation_props
public import Proofs.countability_and_vanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual

open MvPolynomial Filter good_hypothesis

namespace torsion_existence_scheme

theorem aeval_homogeneous_scaling_weighted_dehomogenization_cone {σ A : Type} [CommRing A] [Algebra dual_algebraic_closure_Q A] {P : MvPolynomial σ dual_algebraic_closure_Q} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    aeval (fun c => a * v c) P = a ^ d * aeval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hs]
  ring

end torsion_existence_scheme

open torsion_existence_scheme in
public theorem dual_theta_analytic_implies_torsion_existence_dual_space_heights_3 : dual_theta_analytic_implies_torsion_existence_dual_space_heights_2 := by
  intro hP _ g M hM τ hEven hτ
  obtain ⟨-, -, -, -, -, hθ⟩ := hP g M hM τ hEven hτ
  obtain ⟨z, hz'⟩ := (dense_of_mem_residual (generic_nonvanishing_residual (J := Unit) τ fun c => (hθ c).1)).nonempty
  have hz : generic_nonvanishing_condition_dual_homogenization M τ z := hz'
  have h0 : theta_series_with_shift_gaussian_theta_transformations_3 M τ (z ()) (zero_cocycle hM) ≠ 0 := hz.generic_implies_nonvanishing_at_each (hθ _).2 ()
  let F := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (good_hypothesis.normalized_evaluation hM τ (z ())))
  let x : derivation_rank_kernel_structure g M → F := fun c => ⟨good_hypothesis.normalized_evaluation hM τ (z ()) c, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩
  refine ⟨F, inferInstance, inferInstance, x, ?_, ?_, ?_⟩
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · apply Subtype.ext
    rw [OneMemClass.coe_one]
    exact div_self h0
  · intro P d h_divides_2
    have hcoe := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := dual_algebraic_closure_Q) (f := x) F.val) P
    have h_ratio_in_oval : (fun c => F.val (x c)) =
        fun c => (theta_series_with_shift_gaussian_theta_transformations_3 M τ (z ()) (zero_cocycle hM))⁻¹ * theta_series_with_shift_gaussian_theta_transformations_3 M τ (z ()) c := by
      funext c
      exact div_eq_inv_mul _ _
    rw [h_ratio_in_oval, aeval_homogeneous_scaling_weighted_dehomogenization_cone h_divides_2] at hcoe
    rw [← map_eq_zero_iff F.val Subtype.val_injective, AlgHom.comp_apply] at *
    rw [show F.val (aeval x P) = _ from hcoe, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero h0)),
      ideal_membership_via_vanishing]
    constructor
    · intro h w
      rcases hz (rename (fun c => ((), c)) P) with h' | h'
      · simpa [aeval_rename, Function.comp_def, good_hypothesis.eval_point_pair] using h' fun _ => w
      · exact absurd (by simpa [aeval_rename, Function.comp_def, good_hypothesis.eval_point_pair] using h) h'
    · intro h
      exact h (z ())

end bounded_height_framework_2.gaussian_theta_transformations.Dual
