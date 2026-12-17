module
public import Proofs.dual_valuation_props

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped NNReal ENNReal

public theorem dual_dual_space_heights : dual_chain_to_uniqueness_galois := by
  intro hG hP hN _ g M hM τ he hτ E _ _ x hx z ev hz
  obtain ⟨ne, inj, -⟩ := hP g M hM τ he hτ
  have infinite_place_coefficient_data : ∀ {w} {κ : ℂ} {y}, theta_series_with_shift_gaussian_theta_transformations_3 M τ w = κ • y → κ ≠ 0 := fun h e => ne _ (by rw [h, e, zero_smul])
  have uniq : ∀ {w} {a b : E →ₐ[dual_algebraic_closure_Q] ℂ}, theta_evaluation_condition τ x w a → theta_evaluation_condition τ x w b → a = b := by
    rintro w a b ⟨κ, h⟩ ⟨κ', h'⟩
    obtain rfl : κ = κ' := by simpa [hx.2.1] using congrFun (h.symm.trans h') (zero_cocycle hM)
    have e : ∀ c, a (x c) = b (x c) := fun c => mul_left_cancel₀ (infinite_place_coefficient_data h) (congrFun (h.symm.trans h') c)
    refine AlgHom.ext fun y => ?_
    have hy : y ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range x) := hx.1 ▸ IntermediateField.mem_top
    induction hy using IntermediateField.adjoin_induction with
    | mem _ h => exact h.elim fun c h => h ▸ e c
    | algebraMap c => rw [a.commutes, b.commutes]
    | add _ _ _ _ p q => rw [map_add, map_add, p, q]
    | inv _ _ p => rw [map_inv₀, map_inv₀, p]
    | mul _ _ _ _ p q => rw [map_mul, map_mul, p, q]
  obtain ⟨κ, hκ⟩ := id hz
  have existence_of_bilinear_forms : ∀ (σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ) w, row_op_closed_property τ M σ z w ↔ theta_evaluation_condition τ x w ((σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp ev) := fun σ w => by
    have e : (fun c => σ (theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)) = σ κ • fun c => σ (ev (x c)) :=
      funext fun c => by rw [hκ]; exact map_mul σ _ _
    refine ⟨fun ⟨d, hd⟩ => ?_, fun ⟨d, hd⟩ => ⟨σ κ * d⁻¹, ?_⟩⟩
    · have d₀ : d ≠ 0 := fun h => ne z (funext fun c => σ.injective (by simpa [h] using congrFun hd c))
      exact ⟨d⁻¹ * σ κ, by rw [mul_smul, eq_inv_smul_iff₀ d₀, ← hd, e]; rfl⟩
    · rw [e, hd, smul_smul, inv_mul_cancel_right₀ (infinite_place_coefficient_data hd)]
      rfl
  refine ⟨fun _ h => uniq h hz, existence_of_bilinear_forms, fun w => ?_, fun a => ⟨?_, fun h => ?_⟩⟩
  · rw [← inj z w]
    refine ⟨fun ⟨d, hd⟩ => ⟨κ * d⁻¹, ?_⟩, fun ⟨d, hd⟩ => ⟨d⁻¹ * κ, ?_⟩⟩
    · rw [hκ, hd, smul_smul, inv_mul_cancel_right₀ (infinite_place_coefficient_data hd)]
    · rw [mul_smul, eq_inv_smul_iff₀ (infinite_place_coefficient_data hd), ← hd, hκ]
  · rintro ⟨y, rfl⟩ σ h
    exact DFunLike.congr_fun (uniq ((existence_of_bilinear_forms σ z).1 h) hz) y
  · have := (hN g M hM τ he hτ E x hx).1
    refine (hG E ev).1 a fun σ k => h σ ((existence_of_bilinear_forms σ z).2 ?_)
    rwa [show (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp ev = ev from AlgHom.ext k]

end bounded_height_framework_2.gaussian_theta_transformations.Dual
