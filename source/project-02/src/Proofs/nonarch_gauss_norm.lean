import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Polynomial
open scoped NNReal

namespace nonarchimedean_gauss_norm

variable {k : Type} [Field k] (β : Valuation k ℝ≥0)

def nonarchimedean_abs_val : AbsoluteValue k ℝ where
  toFun a := (β a : ℝ)
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ max (β a) (β b) := β.map_add a b
    have h' : (β (a + b) : ℝ) ≤ max (β a : ℝ) (β b : ℝ) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem nonarch_abs_val_apply (a : k) : nonarchimedean_abs_val β a = (β a : ℝ) := rfl

theorem nonarch_abs_val_is_nonarchimedean : IsNonarchimedean (nonarchimedean_abs_val β) := by
  intro a b
  simp only [nonarch_abs_val_apply]
  exact_mod_cast β.map_add a b

theorem gauss_norm_taylor_eq (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ = (taylor c p).gaussNorm (nonarchimedean_abs_val β) ρ := by
  unfold val_ev_dominated_by_const
  apply le_antisymm
  · exact ciSup_le fun j => (taylor c p).le_gaussNorm (nonarchimedean_abs_val β) hρ j
  · obtain ⟨i, hi⟩ := (taylor c p).exists_eq_gaussNorm (nonarchimedean_abs_val β) ρ
    rw [hi]
    refine le_ciSup (f := fun j => weight_function_sieve_bilinear_intersection_axioms β ((taylor c p).coeff j) * ρ ^ j)
      ⟨(taylor c p).gaussNorm (nonarchimedean_abs_val β) ρ, ?_⟩ i
    rintro _ ⟨j, rfl⟩
    exact (taylor c p).le_gaussNorm (nonarchimedean_abs_val β) hρ j

theorem valuation_natCast_le_one (n : ℕ) : β (n : k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact β.map_add_le ih (by simp)

theorem taylor_commutes_with_derivative_nonarchimedean_gauss_norm (c : k) (p : k[X]) : taylor c (derivative p) = derivative (taylor c p) := by
  simp [taylor_apply, derivative_comp]

theorem coeff_bound_via_house (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) (j : ℕ) :
    β ((taylor c p).coeff j) * ρ ^ j ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ := by
  rw [gauss_norm_taylor_eq β p c hρ]
  exact (taylor c p).le_gaussNorm (nonarchimedean_abs_val β) hρ j

theorem is_match_at (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : k[X]) :
    ∃ j, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j := by
  rw [gauss_norm_taylor_eq β p c hρ]
  exact (taylor c p).exists_eq_gaussNorm (nonarchimedean_abs_val β) ρ

end nonarchimedean_gauss_norm

open nonarchimedean_gauss_norm in
theorem main_result_197 : valuation_extension_property_alias_valuation_main_theorems := by
  intro k _ β c ρ hρ
  have h0 : (0 : ℝ) ≤ ρ := hρ.le
  refine ⟨coeff_bound_via_house β c h0, is_match_at β c h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [gauss_norm_taylor_eq β p c h0, gaussNorm_eq_zero_iff _ _ (fun x hx => by simpa [nonarch_abs_val_apply] using hx) hρ,
      taylor_eq_zero]
  · intro p q
    rw [gauss_norm_taylor_eq β _ c h0, gauss_norm_taylor_eq β p c h0, gauss_norm_taylor_eq β q c h0, map_add]
    exact isNonarchimedean_gaussNorm _ (nonarch_abs_val_is_nonarchimedean β) h0 _ _
  · intro p q
    rw [gauss_norm_taylor_eq β _ c h0, gauss_norm_taylor_eq β p c h0, gauss_norm_taylor_eq β q c h0, taylor_mul]
    exact gaussNorm_mul (nonarch_abs_val_is_nonarchimedean β) hρ _ _
  · intro a
    rw [gauss_norm_taylor_eq β _ c h0, taylor_C, gaussNorm_C, nonarch_abs_val_apply]
  · intro a
    have ht : taylor c (X - C a) = X + C (c - a) := by
      rw [map_sub, taylor_X, taylor_C, C_sub]; ring
    apply le_antisymm
    · obtain ⟨j, hj⟩ := is_match_at β c h0 (X - C a)
      rw [hj, ht]
      rcases j with _ | _ | j
      · simp
      · simp
      · simp only [coeff_add, coeff_X, coeff_C]
        simp
    · apply max_le
      · have h1 := coeff_bound_via_house β c h0 (X - C a) 1
        rw [ht] at h1
        simpa using h1
      · have h1 := coeff_bound_via_house β c h0 (X - C a) 0
        rw [ht] at h1
        simpa using h1
  · intro p
    obtain ⟨j, hj⟩ := is_match_at β c h0 (derivative p)
    rw [hj, taylor_commutes_with_derivative_nonarchimedean_gauss_norm, coeff_derivative]
    calc (β ((taylor c p).coeff (j + 1) * ((j : k) + 1)) : ℝ) * ρ ^ j * ρ
        ≤ β ((taylor c p).coeff (j + 1)) * ρ ^ (j + 1) := by
          rw [pow_succ, ← mul_assoc, map_mul, NNReal.coe_mul]
          gcongr
          have := valuation_natCast_le_one β (j + 1)
          push_cast at this
          calc (β ((taylor c p).coeff (j + 1)) : ℝ) * β ((j : k) + 1)
              ≤ β ((taylor c p).coeff (j + 1)) * 1 := by gcongr; exact_mod_cast this
            _ = _ := mul_one _
      _ ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ := coeff_bound_via_house β c h0 p (j + 1)

end bounded_height_framework.scheme_height_bounds.Val
