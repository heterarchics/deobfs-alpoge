module
public import Proofs.abc_conjecture_fermat

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Real Module

private lemma delta_fraction_bounds {δ : ℝ} (hδ : 0 < δ) :
    0 < δ / (36 + 5 * δ) ∧ δ / (36 + 5 * δ) < 1 / 5 := by
  have hc : 0 < 36 + 5 * δ := by linarith
  refine ⟨div_pos hδ hc, ?_⟩
  rw [div_lt_div_iff₀ hc (by norm_num)]
  linarith

private lemma inequality_bound_from_fractional {δ X L A D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * X ≤
      (1 + δ / (36 + 5 * δ)) * (L + 8) + A * (1 + D)) :
    X ≤ (6 + δ) * L + ((36 + 5 * δ) / 6 * max A 0 + 8 * (6 + δ)) * (1 + D) := by
  have hc : 0 < 36 + 5 * δ := by linarith
  have e1 : (1 - 5 * (δ / (36 + 5 * δ))) / 6 = 6 / (36 + 5 * δ) := by
    field_simp; ring
  have e2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp; ring
  rw [e1, e2] at h
  have h' : X ≤ (6 + δ) * (L + 8) + (36 + 5 * δ) / 6 * (A * (1 + D)) := by
    have hk : 0 < (36 + 5 * δ) / 6 := by positivity
    have := mul_le_mul_of_nonneg_left h hk.le
    have l1 : (36 + 5 * δ) / 6 * (6 / (36 + 5 * δ) * X) = X := by field_simp
    have q_times_H1_times_exp_le_H1_pi : (36 + 5 * δ) / 6 * ((36 + 6 * δ) / (36 + 5 * δ) * (L + 8) + A * (1 + D)) =
        (6 + δ) * (L + 8) + (36 + 5 * δ) / 6 * (A * (1 + D)) := by
      field_simp; ring
    linarith
  have hA : A * (1 + D) ≤ max A 0 * (1 + D) :=
    mul_le_mul_of_nonneg_right (le_max_left A 0) (by linarith)
  have hA' : (36 + 5 * δ) / 6 * (A * (1 + D)) ≤ (36 + 5 * δ) / 6 * (max A 0 * (1 + D)) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have z_sub_x_ne_zero : 8 * (6 + δ) ≤ 8 * (6 + δ) * (1 + D) := by nlinarith
  nlinarith

private lemma discriminant_log_nonneg_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem conjecture_A_implies_opaque_properties : epsilon_approximation_implies_height_and_j_invariant_bounds := by
  intro h_extra_19
  have key : ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ,
      ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        naive_height W ≤ (6 + δ) * conductor_height_valuation_height_bounds_5 W + A * (1 + log |(discr F : ℝ)|) ∧
        ht (j_invariant_variant W) ≤ (6 + δ) * conductor_height_valuation_height_bounds_5 W + A * (1 + log |(discr F : ℝ)|) := by
    intro δ hδ d
    obtain ⟨hε0, epsilon_minus_one_mem⟩ := delta_fraction_bounds hδ
    obtain ⟨A, hA⟩ := h_extra_19 _ hε0 epsilon_minus_one_mem d
    refine ⟨(36 + 5 * δ) / 6 * max A 0 + 8 * (6 + δ) + log 1728, ?_⟩
    intro F _ _ hd W hW
    have hD := discriminant_log_nonneg_valuation_height_bounds_5 F
    have h := hA F hd W hW
    have hmax := inequality_bound_from_fractional hδ hD h
    have nonvanishing_log_representation : 0 ≤ log (1728 : ℝ) := Real.log_nonneg (by norm_num)
    have h_log_nonneg_5 : 0 ≤ log 1728 * (1 + log |(discr F : ℝ)|) := by positivity
    have hM : naive_height W ≤ max (naive_height W) (ht (j_invariant_variant W) - log 1728) := le_max_left _ _
    have left_kernel_of_one_minus_eps : ht (j_invariant_variant W) - log 1728 ≤ max (naive_height W) (ht (j_invariant_variant W) - log 1728) :=
      le_max_right _ _
    constructor <;> nlinarith
  exact ⟨fun δ hδ d => (key δ hδ d).imp fun A hA F _ _ hd W hW => (hA F hd W hW).1,
    fun δ hδ d => (key δ hδ d).imp fun A hA F _ _ hd W hW => (hA F hd W hW).2⟩

end valuation_height_bounds_4
