import Proofs.valuation_ring_residue
import Proofs.integral_closure_ring

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

namespace extension_data_valuation_ring_integral_closure
variable (D : extension_data_valuation_ring_integral_closure F K g)

theorem power_of_linear_factor_in_subalgebra (pl : main_hypotheses_bundle_main_approximation_theorem) (m_theorem : analytic_extension_into_cone) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {ψ v f : K}
    (hψ : ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K)) (frame_derivative_formula : v ∈ D.ring ψ) (cons_le_sum_pairs : 0 ≤ (j ψ).order → (j v).coeff 0 = 0)
    (hf : f ∈ D.V) (hoff : field_membership_via_valuation_subring j f) : ∃ d : ℕ, v ^ d * f ∈ D.ring ψ := by
  have h_intertwining_cond : ψ ∈ D.V := by
    obtain rfl | rfl := hψ
    exacts [D.φ.2, D.one_inv_x.2]
  refine ⟨(-(j f).order).toNat + 1, ((m_theorem F K g D).2.2.2 ψ hψ).2 _ |>.2 ⟨D.V.mul_mem _ _ (pow_mem
    (D.ring_b_le_R D.V h_intertwining_cond (fun a => (D.const a).2) frame_derivative_formula) _) hf, (integral_iff_valuation_subring_membership_valuation_order_and_truncation _ _).2 fun P hP psi_not_in_p => ?_⟩⟩
  have neg_j_matrix_linear_form := D.ring_b_le_R P psi_not_in_p (fun a => hP a) frame_derivative_formula
  by_cases h : ∃ y ∈ P, (j y).order < 0
  · exact P.mul_mem _ _ (pow_mem neg_j_matrix_linear_form _) (hoff P hP h)
  push Not at h
  refine (pl F K g j D.genus_2.1 hj).2 P hP h _ ?_
  obtain rfl | h0 := eq_or_ne v 0
  · simp
  obtain rfl | rational_in_zmultiples_implies_zero := eq_or_ne f 0
  · simp
  have h1 := (order_pos_iff_nonzero_const_coeff_zero (h v neg_j_matrix_linear_form)).2 ⟨(map_ne_zero j).2 h0, cons_le_sum_pairs (h ψ psi_not_in_p)⟩
  rw [order_multiplicative_valuation_ring_integral_closure j (pow_ne_zero _ h0) rational_in_zmultiples_implies_zero, order_pow_valuation_ring_integral_closure]
  push_cast
  nlinarith [Int.self_le_toNat (-(j f).order), Int.natCast_nonneg (-(j f).order).toNat]

theorem valuation_subring_closure_adjoin_valuation_ring_extension (P : ValuationSubring D.L) (hκ : ∀ a, algebraMap D.κ D.L a ∈ P) {ψ f : D.V} (hψ : D.ρ ψ ∈ P)
    (hf : f.1 ∈ D.ring ψ.1) : D.ρ f ∈ P := by
  have key : ∀ y : K, y⁻¹ ∉ D.V → y ∈ (P.toSubring.comap D.ρ).map D.V.subtype := fun y hy => by
    refine ⟨⟨y, (D.V.mem_or_inv_mem y).resolve_right hy⟩, ?_, rfl⟩
    rw [← D.V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀] at hy
    change D.ρ _ ∈ P
    rw [(D.rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension _).2 hy.2]
    exact P.zero_mem
  let Q : ValuationSubring K := ⟨(P.toSubring.comap D.ρ).map D.V.subtype, fun x => by
    obtain rfl | h0 := eq_or_ne x 0
    · exact .inl ((P.toSubring.comap D.ρ).map D.V.subtype).zero_mem
    by_cases h : x⁻¹ ∈ D.V
    swap
    · exact .inl (key x h)
    by_cases h' : x ∈ D.V
    swap
    · exact .inr (key _ (by rwa [inv_inv]))
    have e : D.ρ ⟨x⁻¹, h⟩ = (D.ρ ⟨x, h'⟩)⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← D.ρ.map_one]; exact congrArg _ (Subtype.ext (mul_inv_cancel₀ h0)))
    exact (P.mem_or_inv_mem (D.ρ ⟨x, h'⟩)).imp (fun H => ⟨⟨x, h'⟩, H, rfl⟩) fun H => ⟨⟨x⁻¹, h⟩, (e ▸ H : D.ρ ⟨x⁻¹, h⟩ ∈ P), rfl⟩⟩
  obtain ⟨y, hy, e⟩ := D.ring_b_le_R Q ⟨ψ, hψ, rfl⟩
    (fun a => ⟨D.const a, (D.tau_commutes_with_rho a ▸ hκ _ : D.ρ _ ∈ P), rfl⟩) hf
  exact (Subtype.ext e : y = f) ▸ hy

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.height_bound_conjectures_2.Field
