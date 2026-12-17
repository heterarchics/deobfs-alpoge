module
public import Proofs.theta_series_modular_lift

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace dot_product_modular_action

variable {p : ℕ} [Fact p.Prime]

theorem product_of_squares_equals_dot_product (x : Fin 3 → ZMod p) :
    ∏ i, scaled_additive_character (1 * 1 * x i ^ 2) = scaled_additive_character (x ⬝ᵥ x) := by
  unfold scaled_additive_character
  rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three]
  ring

theorem sl2_action_on_dot_product_function (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hρ : is_valid_weil_representation ρ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    weil_tensor_action ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) φ x =
      scaled_additive_character (x ⬝ᵥ x) * φ x := by
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T
  have eval_sum_result : g 1 0 = 0 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp [ModularGroup.coe_T]
  have h_val_bound_13 : g 0 0 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1
    simp [ModularGroup.coe_T]
  have height_zero_one_bound : g 0 1 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1
    simp [ModularGroup.coe_T]
  obtain ⟨c, hc, h_extra_31⟩ := hρ.2.2.2 g eval_sum_result
  have hc1 : c = 1 := hc h_val_bound_13
  have hentry : ∀ a b, ρ g a b = if b = a then scaled_additive_character (1 * 1 * a ^ 2) else 0 := by
    intro a b
    rw [h_extra_31, hc1, h_val_bound_13, height_zero_one_bound, one_mul, one_mul]
  unfold weil_tensor_action
  rw [Finset.sum_eq_single x]
  · simp only [hentry, ite_true]
    rw [product_of_squares_equals_dot_product]
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      exact hy (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hentry, hi]), zero_mul]
  · simp

end dot_product_modular_action

theorem main_implication_chain_holds_modular_forms_eisenstein_galois : main_implication_chain_modular_forms_eisenstein_galois_2 := by
  intro hT hS computable_expression h_intro_12 h_intro_34 p n s k _ κ ρ hp hType computable_bound hρ
  refine ⟨?_, computable_expression p n s k κ hp hType computable_bound⟩
  obtain ⟨C, hC⟩ := hS p n s k κ ρ hp hType computable_bound hρ
  have h_intro_78 := h_intro_34 p k ρ (fun x τ => eta_power_theta_series κ s τ x) C ?_ ?_ ?_
  · intro γ τ x
    exact h_intro_78 γ x τ
  · obtain ⟨x, τ, hx⟩ := h_intro_12 p n κ hp hType.1 computable_bound
    refine ⟨x, τ, ?_⟩
    exact mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2))
  · intro x τ
    rw [hT p n s k κ hp hType computable_bound τ x, dot_product_modular_action.sl2_action_on_dot_product_function ρ hρ]
  · intro x τ
    exact hC τ x

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
