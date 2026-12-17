import Proofs.valuation_wronskian_implications

namespace bounded_height_framework.schneider_transcendence_height.derivation_transcendence_basis_extension

open bounded_height_framework.V.extended_scheme_height_properties

theorem wronskian_as_determinant {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (D : Fin p → Derivation k K K) (w : Fin p → K) :
    wit_jacobian_determinant D w = (∏ i, w i)⁻¹ * (Matrix.of fun a i => D a (w i)).det := by
  have hM : (Matrix.of fun a i => D a (w i) / w i) =
      Matrix.of fun a i => (fun j => (w j)⁻¹) i * (Matrix.of fun a i => D a (w i)) a i := by
    ext a i
    simp [div_eq_mul_inv, mul_comm]
  rw [wit_jacobian_determinant, hM, Matrix.det_mul_row, Finset.prod_inv_distrib]

theorem wronskian_expansion_coefficient {k K : Type} [Field k] [Field K] [Algebra k K] {p m t : ℕ} (D : Fin p → Derivation k K K)
    (ev : tensor_exterior_power k K p m →ₗ[K] K)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ z : Fin m → Fin p → K, ev (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k p (z e)) =
      ∏ e, (Matrix.of fun a i => D a (z e i)).det)
    (τ : Fin p → K) (hτ : ∀ a i, D a (τ i) = if a = i then 1 else 0) (f : K) (c : Fin t → K)
    (z : Fin t → Fin m → Fin p → K)
    (h : omega_tprod k m τ f =
      ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k p (z a e) : tensor_exterior_power k K p m)) :
    f = ∑ a, c a * ∏ e, wit_jacobian_determinant D (z a e) := by
  have h1 := congrArg ev h
  have hτ1 : (Matrix.of fun a i => D a (τ i)) = 1 := by
    ext a i
    simp [hτ, Matrix.one_apply]
  simp only [omega_tprod, map_smul, map_sum, homogeneous_form_eval_diophantine_approximation_main_2, hτ1, Matrix.det_one, Finset.prod_const_one, smul_eq_mul,
    mul_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [wronskian_as_determinant, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_assoc]

end bounded_height_framework.schneider_transcendence_height.derivation_transcendence_basis_extension
