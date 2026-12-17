import Proofs.quotient_rank_det_degree
import Proofs.v_function_inclusion_invariance

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : integral_data k d}

theorem monic_factorization_existence (hG : subalgebra_genus_properties) (hF : discriminant_and_separability) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B)
    (hA : order_gap_property A γ) (hB : order_gap_property B γ') (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) {D D' : ℂ[X]}
    (hm : D.Monic) (hm' : D'.Monic) (hD : discriminant_divisibility_discriminant_fiber_algebra k φ D) (hD' : discriminant_divisibility_discriminant_fiber_algebra k (Subalgebra.inclusion i φ) D') :
    ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨b, c, hb, hc, h_derivative_3⟩ := hD
  obtain ⟨b', c', hb', hc', hb_prime⟩ := hD'
  obtain ⟨M, hM⟩ := hb'.equiv_between_generators fun a => Subalgebra.inclusion i (b a)
  have hfin := (hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).2.2.1
  have coefficients_realizable_as_mvpolynomials : C c * D = C c' * D' * M.det ^ 2 := polynomial_equality_from_eventually_agreeing <| by
    filter_upwards [h_derivative_3, hb_prime, v_function_invariance_under_inclusion hF i hA hB hk hφ hf b] with T h₁ h₂ h₃
    rw [eval_mul, eval_C, ← h₁, ← h₃, discriminant_det_squared (hfin T) hM, h₂, eval_mul, eval_mul, eval_C, eval_pow,
      mul_comm]
  have det_bound_divisibility : M.det ≠ 0 := fun h => mul_ne_zero (C_ne_zero.2 hc) hm.ne_zero (by simp [coefficients_realizable_as_mvpolynomials, h])
  have hl := leadingCoeff_ne_zero.2 det_bound_divisibility
  have h_deg : c = c' * M.det.leadingCoeff ^ 2 := by
    simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff coefficients_realizable_as_mvpolynomials
  have hsum : ∀ q : Fin k → ℂ[X], ∑ a, aeval (Subalgebra.inclusion i φ) (q a) * Subalgebra.inclusion i (b a) =
      Subalgebra.inclusion i (∑ a, aeval φ (q a) * b a) := fun q => by
    simp only [map_sum, map_mul, aeval_algHom_apply]
  have hrank := hb'.quotient_rank_equals_det_degree hM det_bound_divisibility (Subalgebra.toSubmodule (A.comap B.val)) fun y =>
    ⟨fun hy => let ⟨q, hq⟩ := (hb ⟨y.1, hy⟩).exists; ⟨q, by rw [hsum, ← hq]; rfl⟩,
      fun ⟨q, hq⟩ => by rw [hq, hsum]; exact (∑ a, aeval φ (q a) * b a).2⟩
  refine ⟨M.det * C M.det.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv det_bound_divisibility, ?_, ?_, fun y hy => ?_⟩
  · refine mul_left_cancel₀ (C_ne_zero.2 hc) ?_
    have h₁ : C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ = (1 : ℂ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hl, C_1]
    rw [coefficients_realizable_as_mvpolynomials, h_deg, C_mul, C_pow]
    linear_combination (-(C c' * D' * M.det ^ 2) * (C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ + 1)) * h₁
  · rw [natDegree_mul_leadingCoeff_inv _ det_bound_divisibility]
    exact (((hG.2 B γ' hB).2.2.1 A i _ hrank).1).unique_2 hA
  · obtain ⟨q, hq⟩ := (hb' ⟨y, hy⟩).exists
    have h₁ := congrArg Subtype.val ((aeval_det_row_expansion hM hq).trans (hsum _))
    rw [Subalgebra.coe_mul, aeval_coe_eq] at h₁
    rw [map_mul, aeval_C, mul_right_comm]
    exact A.mul_mem (h₁ ▸ (∑ a, aeval φ (M.updateRow a q).det * b a).2) (A.algebraMap_mem _)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
