module
public import Proofs.sieve_parameter_context
public import Proofs.theta_growth_prime_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

theorem prime_weight_structure.frame_prop_condition.shift_error_bound {ω : prime_weight_structure} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.frame_prop_condition Y ζ) (hζ : ζ ≤ ζ') :
    ω.frame_prop_condition Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  nlinarith

theorem existence_of_special_omega_bound :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → 4 / ζ + 8 ≤ x →
      ∃ (ω : prime_weight_structure) (lo : ℕ), x - 1 ≤ lo ∧ (lo : ℝ) ≤ 4 * x ∧ ω.frame_prop_condition lo ζ ∧
        ω.bounded_support_step lo (2 * lo) ∧ ζ * x / 40 ≤ ω.Λ := by
  classical
  obtain ⟨x₁, hx₁⟩ := exists_b_join
  refine ⟨x₁, fun x hx ζ zeta_nonneg hζ1 h_def_specialization => ?_⟩
  have h_div_pos : 0 < 4 / ζ := div_pos (by norm_num) zeta_nonneg
  have h_x_le_pow8 : 8 ≤ x := by linarith
  obtain ⟨Y, h_y_exists_4, top_val_eq⟩ := hx₁ x hx (ζ / 2) (half_pos zeta_nonneg) (by linarith) ∅
    (by simp only [Finset.filter_empty, Finset.sum_empty]; linarith)
  obtain ⟨h_eval_nonzero_3, h_valid_pair⟩ := h_y_exists_4
  set I := Finset.Icc ⌈Y⌉₊ ⌊Y * (1 + ζ / 2)⌋₊ with hI
  set S : Finset Nat.Primes := I.subtype Nat.Prime with hS
  set Λ : ℝ := ∑ P ∈ S, Real.log ((P : ℕ) : ℝ) with hΛ
  have h_intro_16 : ∑ p ∈ I with (p.Prime ∧ p ∉ (∅ : Finset ℕ)), Real.log p = Λ := by
    have hsub := Finset.sum_subtype_eq_sum_filter (s := I) (fun p : ℕ => Real.log (p : ℝ)) (p := Nat.Prime)
    have hf : (I.filter fun p => p.Prime ∧ p ∉ (∅ : Finset ℕ)) = I.filter Nat.Prime :=
      Finset.filter_congr (fun p _ => by simp)
    rw [hf, hΛ, hS]
    exact hsub.symm
  have h_lambda_pos : 0 < Λ := by
    have : 0 < ζ / 2 * x / 20 := div_pos (mul_pos (half_pos zeta_nonneg) (by linarith)) (by norm_num)
    linarith
  have nonvanishing_log_representation : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  have image_in_v : ∀ P ∈ S, ⌈Y⌉₊ ≤ (P : ℕ) ∧ (P : ℕ) ≤ ⌊Y * (1 + ζ / 2)⌋₊ := by
    intro P hP
    rw [hS] at hP
    have h1 : (P : ℕ) ∈ I := (Finset.mem_subtype (p := Nat.Prime) (s := I) (a := P)).1 hP
    exact Finset.mem_Icc.1 h1
  have log_height_nonneg_2 : 0 ≤ Y := by linarith
  have hceil : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have h_ceiling_le_r : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one log_height_nonneg_2
  have hc1 : 1 ≤ ⌈Y⌉₊ := by
    have : (0 : ℝ) < ⌈Y⌉₊ := by linarith
    exact_mod_cast this
  have hlo : (((⌈Y⌉₊ - 1 : ℕ)) : ℝ) = (⌈Y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  let ω : prime_weight_structure :=
    { S := S
      w := fun P => if P ∈ S then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      h_lambda_positive := h_lambda_pos
      prime_lower_bound_2 := by
        intro P hP
        have h1 : ((⌈Y⌉₊ : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (image_in_v P hP).1
        have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h7
      nonneg := by
        intro P
        by_cases hP : P ∈ S
        · simp only [hP, if_true]
          exact div_nonneg (nonvanishing_log_representation P) h_lambda_pos.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      gaussian_sum_one_dim_bound := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self h_lambda_pos.ne']
      schwarz_lemma_with_log_term := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  refine ⟨ω, ⌈Y⌉₊ - 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlo]; linarith
  · rw [hlo]; linarith
  · intro P hP
    have hP' := image_in_v P hP
    refine ⟨by omega, ?_⟩
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg log_height_nonneg_2 (by linarith))
    have h_subset_span : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have h_ineq : 4 + 8 * ζ ≤ Y * ζ := by
      have h1 : (4 / ζ + 8) * ζ ≤ Y * ζ := mul_le_mul_of_nonneg_right (by linarith) zeta_nonneg.le
      have h2 : (4 / ζ + 8) * ζ = 4 + 8 * ζ := by field_simp
      linarith
    rw [hlo]
    nlinarith [mul_le_mul_of_nonneg_right hceil (by linarith : (0 : ℝ) ≤ 1 + ζ)]
  · intro P hP
    have hP' := image_in_v P hP
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg log_height_nonneg_2 (by linarith))
    have h_subset_span : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have eval_homogenized : (⌈Y⌉₊ : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hP'.1
    rw [hlo]
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hζ1 log_height_nonneg_2]
  · show ζ * x / 40 ≤ Λ
    linarith

end additive_combinatorics_sieve
