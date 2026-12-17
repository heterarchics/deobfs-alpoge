module
public import Proofs.theta_series_modular_lift

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace slash_operator_modular_group

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem operator_identity (φ : (Fin 3 → ZMod p) → ℂ) : weil_tensor_action ρ 1 φ = φ := by
  funext x
  simp only [weil_tensor_action, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem operator_linearity_slash_operator_modular_group (g : SL(2, ZMod p)) (c : ℂ) (φ : (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) : weil_tensor_action ρ g (fun y => c * φ y) x = c * weil_tensor_action ρ g φ x := by
  simp only [weil_tensor_action, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem operator_zero_preservation (g : SL(2, ZMod p)) : weil_tensor_action ρ g (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [weil_tensor_action]

theorem slash_scalar_mul_commute (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (g : SL(2, ZMod p)) (c : ℂ)
    (γ : SL(2, ℤ)) (x : Fin 3 → ZMod p) (τ : ℍ) :
    ((fun τ => c * weil_tensor_action ρ g (fun y => F y τ) x) ∣[k] γ) τ =
      c * weil_tensor_action ρ g (fun y => (F y ∣[k] γ) τ) x := by
  simp only [ModularForm.SL_slash_apply, weil_tensor_action, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

def slash_equiv_reduction (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (c : ℂ) (γ : SL(2, ℤ)) : Prop :=
  ∀ x τ, (F x ∣[k] γ) τ =
    c * weil_tensor_action ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

theorem slash_equiv_reduction.mul (hm : representation_composition_law) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {c d : ℂ}
    {γ δ : SL(2, ℤ)} (hγ : slash_equiv_reduction ρ k F c γ) (hδ : slash_equiv_reduction ρ k F d δ) : slash_equiv_reduction ρ k F (c * d) (γ * δ) := by
  intro x τ
  have h_sum_elim_eq : F x ∣[k] γ = fun τ =>
      c * weil_tensor_action ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x :=
    funext (hγ x)
  rw [SlashAction.slash_mul, h_sum_elim_eq, slash_scalar_mul_commute]
  simp only [hδ _ τ, operator_linearity_slash_operator_modular_group, map_mul, hm p ρ]
  ring

theorem slash_equiv_reduction.mem_inv_x (hm : representation_composition_law) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {γ : SL(2, ℤ)}
    (hγ : slash_equiv_reduction ρ k F 1 γ) : slash_equiv_reduction ρ k F 1 γ⁻¹ := by
  intro x τ
  have h_rk_apply : ∀ y, F y τ = weil_tensor_action ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) y := by
    intro y
    have h_sum_elim_eq : F y ∣[k] γ = fun τ =>
        1 * weil_tensor_action ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun z => F z τ) y :=
      funext (hγ y)
    have h1 : F y = (F y ∣[k] γ) ∣[k] γ⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [congrFun h1 τ, h_sum_elim_eq, slash_scalar_mul_commute, one_mul]
  rw [one_mul, show (fun y => F y τ) = weil_tensor_action ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) from funext h_rk_apply, ← hm p ρ, ← map_mul, inv_mul_cancel, map_one,
    operator_identity]

theorem modular_group_st_relation : ModularGroup.S * ModularGroup.T * (ModularGroup.S * ModularGroup.T) *
    (ModularGroup.S * ModularGroup.T) = ModularGroup.S * ModularGroup.S := by
  decide

theorem modular_group_s_squared_order : ModularGroup.S * ModularGroup.S * (ModularGroup.S * ModularGroup.S) = 1 := by
  decide

theorem slash_equiv_constant_one (hm : representation_composition_law) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {C : ℂ}
    (kernel_nonzero : ∃ x τ, F x τ ≠ 0) (hT : slash_equiv_reduction ρ k F 1 ModularGroup.T) (hS : slash_equiv_reduction ρ k F C ModularGroup.S) :
    C = 1 := by
  obtain ⟨x₀, τ₀, h₀⟩ := kernel_nonzero
  have hST := hS.mul ρ hm hT
  have h3 := (hST.mul ρ hm hST).mul ρ hm hST
  rw [modular_group_st_relation] at h3
  have h2 := hS.mul ρ hm hS
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (ModularGroup.S * ModularGroup.S)
    with hg
  have hinv : ∀ φ, weil_tensor_action ρ g (weil_tensor_action ρ g φ) = φ := by
    intro φ
    rw [← hm p ρ, hg, ← map_mul, modular_group_s_squared_order, map_one, operator_identity]
  obtain ⟨x, hx⟩ : ∃ x, weil_tensor_action ρ g (fun y => F y τ₀) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e := hinv (fun y => F y τ₀)
    rw [funext hcon, operator_zero_preservation] at e
    exact h₀ (congrFun e x₀).symm
  have e : C * 1 * (C * 1) * (C * 1) = C * C := mul_right_cancel₀ hx ((h3 x τ₀).symm.trans (h2 x τ₀))
  have coefficients_realizable_as_mvpolynomials : C ^ 2 * (C - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 coefficients_realizable_as_mvpolynomials with h | h
  · have hC : C = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
    have house_zero_eq_zero_house_function_and_theta_polynomials : F x₀ ∣[k] ModularGroup.S = 0 := funext fun τ => by rw [hS, hC, zero_mul]; rfl
    have h_rk_apply : F x₀ = (F x₀ ∣[k] ModularGroup.S) ∣[k] ModularGroup.S⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, SlashAction.zero_slash] at h_rk_apply
    exact absurd (congrFun h_rk_apply τ₀) h₀
  · exact sub_eq_zero.1 h

end slash_operator_modular_group

open slash_operator_modular_group in
theorem main_result_modular_forms_eisenstein_galois_2 (h : representation_composition_law) : slash_operator_modular_group := by
  intro p _ k ρ F C kernel_nonzero hT hS γ x τ
  have h_lattice_le_t : slash_equiv_reduction ρ k F 1 ModularGroup.T := fun x τ => by rw [hT, one_mul]
  have phi_one_is_lift : slash_equiv_reduction ρ k F C ModularGroup.S := hS
  obtain rfl := slash_equiv_constant_one ρ h kernel_nonzero h_lattice_le_t phi_one_is_lift
  have cubic_diophantine_bound_for_helper_fn : ∀ γ : SL(2, ℤ), slash_equiv_reduction ρ k F 1 γ := by
    intro γ
    have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      simp [SpecialLinearGroup.SL2Z_generators]
    induction hmem using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact phi_one_is_lift
      · exact h_lattice_le_t
    | one =>
      intro x τ
      simp [operator_identity]
    | mul g g' _ _ hg hg' =>
      have H_product_rule := hg.mul ρ h hg'
      rwa [one_mul] at H_product_rule
    | inv g _ hg => exact hg.mem_inv_x ρ h
  rw [cubic_diophantine_bound_for_helper_fn γ x τ, one_mul]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
