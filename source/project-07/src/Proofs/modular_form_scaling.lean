module
public import Proofs.qexp_companion_matrix

@[expose] public section
namespace valuation_height_bounds_4

open UpperHalfPlane
open scoped Manifold

private lemma slash_l_none_coe_eq_mul {l : ℕ} (hl : 0 < l) (τ : ℍ) :
    (farey_transform l none τ : ℂ) = (l : ℂ) * τ := by
  have hasFDeriv_im_of_hasDerivAt : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  simp only [farey_transform]
  rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]

private lemma slash_l_none_mdiff {l : ℕ} (hl : 0 < l) :
    MDiff (farey_transform l none) := by
  intro τ
  have hasFDeriv_im_of_hasDerivAt : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  have hmul : MDiff fun σ : ℍ => (l : ℂ) * σ := by
    rw [mdifferentiable_iff]
    exact (differentiable_id.const_mul (l : ℂ)).differentiableOn.congr fun z hz => by
      simp [ofComplex_apply_of_im_pos hz]
  exact (mdifferentiableAt_ofComplex hasFDeriv_im_of_hasDerivAt).comp τ (hmul τ)

private lemma q_param_mul_pow (N l : ℕ) (z : ℂ) :
    Function.Periodic.qParam N ((l : ℂ) * z) = Function.Periodic.qParam N z ^ l := by
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem qparam_expansion_property.scaling_preserves_modular_form {N A l : ℕ} (hl : 0 < l) {f : ℍ → ℂ} {β : ℕ → ℂ}
    (h : qparam_expansion_property N A f β) :
    qparam_expansion_property N (l * A) (fun τ => f (farey_transform l none τ)) fun n =>
      if l ∣ n then β (n / l) else 0 := by
  refine ⟨fun τ => (h.1 _).comp τ (slash_l_none_mdiff hl τ), fun τ => ?_⟩
  have hs := h.2 (farey_transform l none τ)
  rw [slash_l_none_coe_eq_mul hl, q_param_mul_pow] at hs
  have hinj : Function.Injective fun m : ℕ => l * m := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hl hab
  rw [← hinj.hasSum_iff]
  · rw [pow_mul]
    convert hs using 1
    funext m
    simp [Function.comp, Nat.mul_div_cancel_left m hl, pow_mul]
  · intro n hn
    have : ¬ l ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [this]

theorem growth_with_coefficients_in_subgroup.scaling_preserves_modular_form {N l : ℕ} (hl : 0 < l) {I : AddSubgroup ℂ} {f : ℍ → ℂ}
    (h : growth_with_coefficients_in_subgroup N I f) : growth_with_coefficients_in_subgroup N I fun τ => f (farey_transform l none τ) := by
  obtain ⟨A, β, hβ, hA⟩ := h
  refine ⟨l * A, _, fun n => ?_, hA.scaling_preserves_modular_form hl⟩
  split_ifs
  · exact hβ _
  · exact I.zero_mem

end valuation_height_bounds_4
