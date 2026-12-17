import Proofs.height_bound_statements
import Proofs.transcendence_basis_derivations

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V

theorem property_implies_bound_result : property_implies_bound := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := bounded_height_framework.V.algebraic_independence_bounding.combined_six_hypotheses_bundle.main_auxiliary_statement.dual_basis_derivations_exist_transcendence_basis_derivations_5 hD hE
    (bounded_height_framework.V.algebraic_independence_bounding.combined_six_hypotheses_bundle.main_auxiliary_statement.pair_gives_transcendence_basis P T hP)
  have hδ := bounded_height_framework.V.algebraic_independence_bounding.combined_six_hypotheses_bundle.main_auxiliary_statement.one_point_det_ne_zero P.shift_deriv b hbt
  set δ := (Matrix.of fun l j => P.shift_deriv j ((P.x ∘ T) l)).det
  let P' : Pair := { P with shift_deriv := b }
  have det_ratio_eq : ∀ u, P.determinant_ratio u = P'.determinant_ratio u * δ := fun u =>
    bounded_height_framework.V.algebraic_independence_bounding.combined_six_hypotheses_bundle.main_auxiliary_statement.determinant_change_of_basis_formula P.shift_deriv b hb u
  let 𝒞' : height_bound_specialization.group_action_separation_structure P' m k fun i => f i / δ ^ m :=
    { finsupp_from_box := 𝒞.finsupp_from_box, sum_finite_index := 𝒞.sum_finite_index, p_adic_lift_bound := 𝒞.p_adic_lift_bound, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [det_ratio_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change height_bound_specialization.eval_ratio_polynomial P (𝒞.p_adic_lift_bound t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.p_adic_lift_bound t) ^ k) = _
        rw [show height_bound_specialization.eval_ratio_polynomial P (𝒞.p_adic_lift_bound t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.p_adic_lift_bound t) ^ k) =
          height_bound_specialization.eval_ratio_polynomial P (𝒞.p_adic_lift_bound t) (𝒞.s t) * (f i / P.x (𝒞.p_adic_lift_bound t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
