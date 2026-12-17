module

public import Proofs.eta_product_ratio
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Filter Topology EisensteinSeries

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

theorem j_norm_tends_to_infinity :
    Tendsto (fun τ : ℍ ↦ ‖e4_cubed_over_discriminant τ‖) atImInfty atTop := by
  have hE : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
    rwa [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  have lie_adj_intertwining : Tendsto (fun τ : ℍ ↦ ‖E₄ τ ^ 3‖) atImInfty (𝓝 1) := by
    simpa using ((hE.pow 3).norm)
  have hΔ : Tendsto (fun τ : ℍ ↦ discriminant τ) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ discriminant_isZeroAtImInfty
      (Eventually.of_forall discriminant_ne_zero)
  have hinv := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp hΔ
  refine (lie_adj_intertwining.pos_mul_atTop one_pos hinv).congr fun τ ↦ ?_
  simp [e4_cubed_over_discriminant, div_eq_mul_inv]

theorem j_function_range_infinite : (Set.range e4_cubed_over_discriminant).Infinite := by
  intro hfin
  obtain ⟨C, hC⟩ := hfin.isBounded.exists_norm_le
  obtain ⟨τ, hτ⟩ := (j_norm_tends_to_infinity.eventually_gt_atTop C).exists
  exact (hC _ ⟨τ, rfl⟩).not_gt hτ

theorem polynomial_identity_on_j_range {P Q : ℂ[X]}
    (h : ∀ τ : ℍ, P.eval (e4_cubed_over_discriminant τ) = Q.eval (e4_cubed_over_discriminant τ)) : P = Q := by
  refine sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ (j_function_range_infinite.mono ?_))
  rintro _ ⟨τ, rfl⟩
  simp [IsRoot, h τ]

end modular_forms_q_expansion
