module
public import Proofs.transcendence_wronskian_heights
public import Proofs.dual_derivations_transcendence

@[expose] public section

namespace bounded_height_framework.V.derivation_logarithmic_matrix

theorem derivation_exponential_equality {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : wronskian_determinant_diophantine_approximation_framework_2_2 d u = determinant_ratio d u :=
  (Matrix.det_transpose _).symm

theorem val_finite_eq_eval {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2

theorem implies_from_derivation_logarithmic_matrix_2 (h : existence_dual_derivations) : dual_derivations_exist_diophantine_approximation_framework_2 := fun K _ _ κ s T hT => h K κ (Fin s) T hT

theorem implies_from_derivation_logarithmic_matrix_3 (h : Wronskian_absolute_value_comparison) : bounded_height_framework.V.gamma_sequence_quadratic_weight := by
  classical
  intro X K₀ _ _ h_kernel_3 ι n shift_deriv T₀ hT B _ u _ left_kernel_of_one_minus_eps
  obtain ⟨ψ, S, G, N, hψ, hS, h_s_upper_bound, H⟩ := h X.K X.κ K₀ h_kernel_3 X.fg_condition X.fg ι n X.s shift_deriv T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)))), N, hS,
    fun c hc => by simp [h_s_upper_bound hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [val_finite_eq_eval z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => val_finite_eq_eval z c ▸ hw c hc) a (derivation_exponential_equality shift_deriv (u a) ▸ left_kernel_of_one_minus_eps a)
    have ex : z.val ψ * z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a))) = z.φ x := by
      rw [val_finite_eq_eval z ⟨ψ, m₁⟩, val_finite_eq_eval z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← derivation_exponential_equality]; rfl))
    have eval_mv_poly_map : z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [derivation_exponential_equality, ← hy, val_finite_eq_eval]
    exact ⟨e, eval_mv_poly_map ▸ ne, by rw [ex, eval_mv_poly_map]; exact le₁, by rw [ex, eval_mv_poly_map]; exact le₂⟩

end bounded_height_framework.V.derivation_logarithmic_matrix
