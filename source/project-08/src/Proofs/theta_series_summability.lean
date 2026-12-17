module
public import Proofs.theta_series_gaussian_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open Real UpperHalfPlane valuation_height_bounds_4
open scoped Classical

namespace sum_abs_le_theta

lemma norm_complex_exp_quadratic_gaussian_summability (p : ℕ) (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      exp (-(2 * π * τ.im / (48 * p)) * (m : ℝ) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * π * Complex.I * τ * m ^ 2 / (48 * p) =
      ((2 * π * (m : ℝ) ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul]
  simp [UpperHalfPlane.coe_im]
  ring

lemma gaussian_sum_summable {β : ℝ} (hβ : 0 < β) :
    Summable fun m : ℤ => exp (-β * (m : ℝ) ^ 2) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := β / π) (div_pos hβ pi_pos) 0
  refine h.congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  congr 1
  field_simp

end sum_abs_le_theta

open sum_abs_le_theta in
theorem sum_abs_theta_series_component_le_theta_series : sum_abs_le_theta := by
  intro p _ c τ
  set β : ℝ := 2 * π * τ.im / (48 * p) with h_degree_bound_19
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hβ : 0 < β := by
    rw [h_degree_bound_19]; exact div_pos (by have := τ.im_pos; positivity) (by positivity)
  set g : ℤ → ℝ := fun m => exp (-β * (m : ℝ) ^ 2) with hg
  have hgs : Summable g := gaussian_sum_summable hβ
  set F : ZMod p → ℤ → ℝ := fun x m =>
    if (m : ZMod 48) = c ∧ (m : ZMod p) = x then g m else 0 with hF
  have hFs : ∀ x, Summable (F x) := fun x =>
    Summable.of_nonneg_of_le (fun m => by simp only [hF]; split_ifs <;> positivity)
      (fun m => by simp only [hF]; split_ifs <;> simp [hg, (exp_pos _).le]) hgs
  have mixed_sub : ∀ x : ZMod p, ‖theta_series_component c τ x‖ ≤ ∑' m, F x m := by
    intro x
    unfold theta_series_component
    have hn : (fun m : ℤ => ‖if (m : ZMod 48) = c ∧ (m : ZMod p) = x then
        Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖) = F x := by
      funext m; simp only [hF, hg, h_degree_bound_19]; split_ifs <;> simp [norm_complex_exp_quadratic_gaussian_summability]
    rw [← hn]
    exact norm_tsum_le_tsum_norm (hn ▸ hFs x)
  have second_order_expansion_identity_derivation_extension : ∑ x : ZMod p, ∑' m, F x m = ∑' m : ℤ, if (m : ZMod 48) = c then g m else 0 := by
    rw [← Summable.tsum_finsetSum (fun x _ => hFs x)]
    congr 1; funext m
    simp only [hF]
    split_ifs with h
    · simp [h]
    · simp [h]
  have step3 : (∑' m : ℤ, if (m : ZMod 48) = c then g m else 0) = theta_series_bound_modular_forms_eisenstein_galois c β := by
    unfold theta_series_bound_modular_forms_eisenstein_galois
    have hinj : Function.Injective fun k : ℤ => (c.val : ℤ) + 48 * k := by
      intro a b h; simpa using h
    rw [← hinj.tsum_eq]
    · congr 1; funext k
      have : (((c.val : ℤ) + 48 * k : ℤ) : ZMod 48) = c := by
        push_cast
        rw [show (48 : ZMod 48) = 0 by decide, zero_mul, add_zero, ZMod.natCast_zmod_val]
      simp only [this, ite_true, hg]; push_cast; ring_nf
    · intro m hm
      have unitary_inverse_product : (m : ZMod 48) = c := by
        by_contra h; exact hm (by simp [h])
      have hd : ((48 : ℕ) : ℤ) ∣ m - c.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [unitary_inverse_product, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨k, hk⟩ := hd
      exact ⟨k, by simp only; omega⟩
  calc ∑ x : ZMod p, ‖theta_series_component c τ x‖ ≤ ∑ x : ZMod p, ∑' m, F x m :=
        Finset.sum_le_sum fun x _ => mixed_sub x
    _ = theta_series_bound_modular_forms_eisenstein_galois c β := by rw [second_order_expansion_identity_derivation_extension, step3]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
