module
public import Proofs.modular_form_slash_action

@[expose] public section

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois.mobius_slash_action

open valuation_height_bounds_4 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

def mobius_action_mobius_slash_action (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

lemma sl2_denom_eq_j (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (γ : GL (Fin 2) ℝ) τ = mobius_action_mobius_slash_action γ τ := by
  simp [mobius_action_mobius_slash_action, ModularGroup.denom_apply]

lemma j_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : mobius_action_mobius_slash_action γ τ ≠ 0 := by
  rw [← sl2_denom_eq_j]
  exact denom_ne_zero _ τ

lemma j_cocycle (α β : SL(2, ℤ)) (τ : ℍ) :
    mobius_action_mobius_slash_action (α * β) τ = mobius_action_mobius_slash_action α (β • τ) * mobius_action_mobius_slash_action β τ := by
  have hβ := j_ne_zero β τ
  have hz : ((β • τ : ℍ) : ℂ) * mobius_action_mobius_slash_action β τ = ((β 0 0 : ℤ) : ℂ) * τ + ((β 0 1 : ℤ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp only [mobius_action_mobius_slash_action] at hβ ⊢
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    exact div_mul_cancel₀ _ hβ
  simp only [mobius_action_mobius_slash_action, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul] at hz ⊢
  linear_combination (-((α 1 0 : ℤ) : ℂ)) * hz

lemma slash_action_eval (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) (x : ℍ × ℂ) :
    slash_action γ F x = F (γ • x.1, x.2 / mobius_action_mobius_slash_action γ x.1) := rfl

lemma slash_action_one (F : ℍ × ℂ → ℂ) : slash_action 1 F = F := by
  funext x
  simp [slash_action_eval, mobius_action_mobius_slash_action]

lemma slash_action_mul (α β : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) :
    slash_action (α * β) F = slash_action β (slash_action α F) := by
  funext x
  simp only [slash_action_eval, mul_smul, j_cocycle, div_div, mul_comm]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois.mobius_slash_action

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 UpperHalfPlane Matrix CongruenceSubgroup mobius_slash_action
open scoped MatrixGroups ModularForm

theorem main_theorem_slash : mobius_slash_action := by
  intro h_homogeneous_in_ideal_2 h_iterated_exp_prop hInv h_extra_40 N ι _ k g σ u hN hk h_deformation hσ c₄ c₆ τ τ' μ μ' infimum_related_value h_j_related
  have hstab : ∀ F ∈ adjoin_generators_subalgebra k (fun i => g i), ∀ γ : SL(2, ℤ),
      slash_action γ F ∈ adjoin_generators_subalgebra k (fun i => g i) ∧ (γ ∈ Gamma N → slash_action γ F = F) :=
    h_iterated_exp_prop N ι k g hN h_deformation
  let B := adjoin_generators_subalgebra k (fun i => g i)
  let action : MulSemiringAction SL(2, ℤ) B :=
    { smul := fun γ b => ⟨slash_action γ⁻¹ b, (hstab b b.2 γ⁻¹).1⟩
      one_smul := fun b => Subtype.ext (by
        change slash_action 1⁻¹ (b : ℍ × ℂ → ℂ) = b
        rw [inv_one, slash_action_one])
      mul_smul := fun α β b => Subtype.ext (by
        change slash_action (α * β)⁻¹ (b : ℍ × ℂ → ℂ) = slash_action α⁻¹ (slash_action β⁻¹ b)
        rw [_root_.mul_inv_rev, slash_action_mul])
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      smul_one := fun _ => rfl
      smul_mul := fun _ _ _ => rfl }
  have : SMulCommClass SL(2, ℤ) ℂ B := ⟨fun _ _ _ => rfl⟩
  have : NeZero N := ⟨by omega⟩
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (γ : SL(2, ℤ)) (b : B), ((γ • b : B) : ℍ × ℂ → ℂ) = slash_action γ⁻¹ b := fun _ _ => rfl
  obtain ⟨φ, hφ, phi_c4_eq, h_phi_c6_eq⟩ := h_extra_40 N ι k g σ u τ μ hN hk hσ
  let ψ : B →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) (τ', μ')).comp B.val
  have hψ : ∀ b : B, ψ b = (b : ℍ × ℂ → ℂ) (τ', μ') := fun _ => rfl
  have posDef_trivial_identity : ∀ h ∈ Gamma N, ∀ b : B, h • b = b := fun h hh b =>
    Subtype.ext ((hstab b b.2 h⁻¹).2 (inv_mem hh))
  have h_log_height_bound_9 : ∀ b : B, (∀ γ : SL(2, ℤ), γ • b = b) → φ b = ψ b := by
    intro b hb
    have hfix : ∀ γ : SL(2, ℤ), slash_action γ (b : ℍ × ℂ → ℂ) = b := fun γ => by
      simpa [aeval_scaling_homogeneous_norm_and_integral_dependence] using congrArg Subtype.val (hb γ⁻¹)
    have hmem := hInv N ι k g hN b b.2 hfix
    let s : Set B := {generator_in_subalgebra_modular_forms_eisenstein_galois k (fun i => g i) (.inr 0), generator_in_subalgebra_modular_forms_eisenstein_galois k (fun i => g i) (.inr 1)}
    have h_zero_locus_prop : B.val '' s = {slash_weight_k 4 ModularForm.E₄, slash_weight_k 6 ModularForm.E₆} := by
      simp [s, generator_in_subalgebra_modular_forms_eisenstein_galois, generators_with_eisenstein]
    rw [← h_zero_locus_prop, Algebra.adjoin_image] at hmem
    obtain ⟨c, hc, hcb⟩ := hmem
    have h_coeff_bound_7 : c = b := Subtype.val_injective hcb
    subst h_coeff_bound_7
    have hle : Algebra.adjoin ℂ s ≤ AlgHom.equalizer φ ψ := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl)
      · change φ _ = ψ _
        rw [phi_c4_eq, hψ, ← infimum_related_value.2.1, h_j_related.2.1]
        simp [generator_in_subalgebra_modular_forms_eisenstein_galois, generators_with_eisenstein, slash_weight_k]
      · change φ _ = ψ _
        rw [h_phi_c6_eq, hψ, ← infimum_related_value.2.2, h_j_related.2.2]
        simp [generator_in_subalgebra_modular_forms_eisenstein_galois, generators_with_eisenstein, slash_weight_k]
    exact hle hc
  obtain ⟨γ, hγ⟩ := h_homogeneous_in_ideal_2 SL(2, ℤ) (Gamma N) B φ ψ inferInstance posDef_trivial_identity h_log_height_bound_9
  refine ⟨γ, fun i => ?_⟩
  have complex_sign_to_zmod2 := hγ (γ⁻¹ • generator_in_subalgebra_modular_forms_eisenstein_galois k (fun i => g i) (.inl (u i)))
  rw [smul_inv_smul, hφ, hψ, aeval_scaling_homogeneous_norm_and_integral_dependence, inv_inv, slash_action_eval] at complex_sign_to_zmod2
  rw [complex_sign_to_zmod2]
  simp only [generator_in_subalgebra_modular_forms_eisenstein_galois, generators_with_eisenstein, Sum.elim_inl, slash_weight_k, ModularForm.SL_slash_apply, hk]
  rw [show denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ' =
      mobius_action_mobius_slash_action γ τ' from sl2_denom_eq_j γ τ', _root_.zpow_neg, zpow_natCast, div_pow,
    div_eq_mul_inv]
  ring

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
