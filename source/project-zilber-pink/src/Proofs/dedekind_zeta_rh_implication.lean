import Mathlib
import Proofs.dedekind_zeta_definitions
import Proofs.dedekind_zeta_dirichlet
import Proofs.zeta_euler_product
import Proofs.analytic_continuation_zeta

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem opaque_implication_dedekind_zeta_analytic (h : dedekind_zeta_rh) : dirichlet_generalized_rh := by
  intro N _ χ s hs0 hs1 house_zero_eq_zero_house_function_and_theta_polynomials
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {N} ℚ K
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨Z, h_diff_on_ball_3, h_diag_decomposition, h_k_witness⟩ := h K
  have hs : s ≠ 1 := by
    intro h1
    rw [h1] at hs1
    simp at hs1
  have hF : DifferentiableOn ℂ (fun t ↦ Z t * partial_euler_product N K t) {(1 : ℂ)}ᶜ :=
    (h_diff_on_ball_3.mul (zeta_function_differentiable (K := K) hN)).differentiableOn
  have hG : DifferentiableOn ℂ
      (fun t ↦ (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t) {(1 : ℂ)}ᶜ := by
    intro t ht
    have ht' : t ≠ 1 := ht
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul (differentiableAt_id.sub_const 1)
    have := DifferentiableAt.fun_finsetProd (u := Finset.univ)
      (f := fun (χ' : DirichletCharacter ℂ N) t ↦ χ'.LFunction t) (x := t)
      (fun χ' _ ↦ DirichletCharacter.differentiableAt_LFunction χ' t (Or.inl ht'))
    simpa using this
  have q_exists : ∀ t : ℂ, 1 < t.re →
      Z t * partial_euler_product N K t = (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t := by
    intro t ht
    rw [h_diag_decomposition t ht, mul_assoc, dedekind_zeta_dirichlet_product (N := N) (K := K) ht]
  have key := analytic_continuation_single_point hF hG q_exists (s := s) hs
  have H_product_rule : ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction s = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ χ) house_zero_eq_zero_house_function_and_theta_polynomials
  simp only [H_product_rule, mul_zero] at key
  rcases mul_eq_zero.mp key with one_point_weighted_sum_probabilistic_independence_bounds | hB
  · exact h_k_witness s hs0 one_point_weighted_sum_probabilistic_independence_bounds
  · exact absurd hB (zeta_function_nonzero (K := K) hN hs0)

end extended_scheme_height_properties

end invariant_function_structure
