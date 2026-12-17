module
public import Mathlib

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
open MvPolynomial

variable {K : Type} [Field K]

theorem homogeneous_two_var_decomposition {n : ℕ} {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous n) :
    ∃ (c : K) (r : MvPolynomial (Fin 2) K), r.IsHomogeneous (n - 1) ∧ (n = 0 → r = 0) ∧
      F = C c * X 0 ^ n + X 1 * r := by
  have hw : ∀ d : Fin 2 →₀ ℕ, Finsupp.weight 1 d = d 0 + d 1 := fun d => by
    change Finsupp.weight (fun _ => 1) d = _
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have total_coeff_degree : ∀ d, F.coeff d ≠ 0 → d 0 + d 1 = n := fun d hd => (hw d).symm.trans (hF hd)
  refine ⟨F.coeff (Finsupp.single 0 n), F.divMonomial (Finsupp.single 1 1), ?_, fun hn => ?_, ?_⟩
  · intro d hd
    have := total_coeff_degree _ hd
    rw [hw]
    simp at this; omega
  · ext d
    by_contra hd
    have := total_coeff_degree _ hd
    simp at this; omega
  · conv_lhs => rw [← modMonomial_add_divMonomial_single F 1]
    congr 1
    ext d
    rw [C_mul_X_pow_eq_monomial, coeff_monomial]
    by_cases h1 : 1 ≤ d 1
    · rw [coeff_modMonomial_of_le _ (Finsupp.single_le_iff.2 h1), if_neg]
      rintro rfl; simp at h1
    · rw [coeff_modMonomial_of_not_le _ (mt Finsupp.single_le_iff.1 h1)]
      have key : F.coeff d ≠ 0 → Finsupp.single 0 n = d := fun hc => by
        have := total_coeff_degree d hc
        refine Finsupp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp <;> omega
      by_cases e : Finsupp.single 0 n = d
      · rw [if_pos e, e]
      · rw [if_neg e]; exact not_not.1 (mt key e)

theorem homogeneous_factor_with_linear_form {d N : ℕ} {a : K} (ha : a ≠ 0) {s F : MvPolynomial (Fin 2) K}
    (hs : s.IsHomogeneous (d - 1)) (hs0 : d = 0 → s = 0) (hF : F.IsHomogeneous N) (k : ℕ)
    (hk : d + k ≤ N) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (N - d) ∧ q₂.IsHomogeneous (N - k) ∧
      F = (C a * X 0 ^ d + X 1 * s) * q₁ + X 1 ^ k * q₂ := by
  induction k with
  | zero => exact ⟨0, F, isHomogeneous_zero _ _ _, hF, by simp⟩
  | succ k ih =>
    obtain ⟨q₁, q₂, h₁, h₂, rfl⟩ := ih (by omega)
    obtain ⟨c, r, hr, -, rfl⟩ := homogeneous_two_var_decomposition h₂
    have hm : (C (c / a) * X 0 ^ (N - k - d) : MvPolynomial (Fin 2) K).IsHomogeneous (N - k - d) :=
      by simpa using (isHomogeneous_C (Fin 2) (c / a)).mul (isHomogeneous_X_pow (0 : Fin 2) _)
    refine ⟨q₁ + X 1 ^ k * (C (c / a) * X 0 ^ (N - k - d)), r - C (c / a) * X 0 ^ (N - k - d) * s,
      h₁.add (by convert (isHomogeneous_X_pow (1 : Fin 2) k).mul hm using 1; omega), hr.sub ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [hs0 rfl, mul_zero]; exact isHomogeneous_zero _ _ _
      · convert hm.mul hs using 1; omega
    · have hc : (C c : MvPolynomial (Fin 2) K) = C (c / a) * C a := by
        rw [← map_mul, div_mul_cancel₀ _ ha]
      have ht : (X 0 : MvPolynomial (Fin 2) K) ^ (N - k) = X 0 ^ (N - k - d) * X 0 ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hc, ht]; ring

private theorem peel {δ : ℕ} {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ o ≤ δ, ∃ (a : K) (s : MvPolynomial (Fin 2) K), a ≠ 0 ∧ s.IsHomogeneous (δ - o - 1) ∧
      (δ - o = 0 → s = 0) ∧ h = X 1 ^ o * (C a * X 0 ^ (δ - o) + X 1 * s) := by
  induction δ generalizing h with
  | zero =>
    obtain ⟨c, r, hr, hr0, rfl⟩ := homogeneous_two_var_decomposition hh
    refine ⟨0, le_rfl, c, r, ?_, by simpa using hr, fun _ => hr0 rfl, by simp⟩
    rintro rfl; exact h0 (by rw [hr0 rfl]; simp)
  | succ δ ih =>
    obtain ⟨c, r, hr, -, rfl⟩ := homogeneous_two_var_decomposition hh
    by_cases hc : c = 0
    · subst hc
      obtain ⟨o, ho, a, s, ha, hs, hs0, rfl⟩ := ih (fun e => h0 (by rw [e]; simp)) hr
      refine ⟨o + 1, by omega, a, s, ha, by convert hs using 1; omega, fun e => hs0 (by omega), ?_⟩
      rw [Nat.add_sub_add_right, map_zero]; ring
    · exact ⟨0, by omega, c, r, hc, by simpa using hr, fun e => absurd e (by omega), by simp⟩

theorem x1_power_times_homogeneous_decomposition {δ M : ℕ} {h F : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hF : F.IsHomogeneous M) {G : ℕ} (hG : G ≤ M) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous M ∧ q₂.IsHomogeneous (M + δ - G) ∧
      X 1 ^ δ * F = h * q₁ + X 1 ^ G * q₂ := by
  obtain ⟨o, ho, a, s, ha, hs, hs0, rfl⟩ := peel h0 hh
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ :=
    homogeneous_factor_with_linear_form ha hs hs0 ((isHomogeneous_X_pow (1 : Fin 2) (δ - o)).mul hF) G (by omega)
  refine ⟨q₁, X 1 ^ o * q₂, by convert h₁ using 1; omega,
    by convert (isHomogeneous_X_pow (1 : Fin 2) o).mul h₂ using 1; omega, ?_⟩
  have hp : (X 1 : MvPolynomial (Fin 2) K) ^ δ = X 1 ^ o * X 1 ^ (δ - o) := by
    rw [← pow_add, Nat.add_sub_cancel' ho]
  rw [hp, mul_assoc, e]; ring

theorem x1_x0_plus_x1_power_decomposition {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧
      q₂.IsHomogeneous (2 * G' - G) ∧ (X 1 * (X 0 + X 1)) ^ G' = h * q₁ + X 1 ^ G * q₂ := by
  have hl := ((isHomogeneous_X K (0 : Fin 2)).add (isHomogeneous_X K 1)).pow G'
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ :=
    x1_power_times_homogeneous_decomposition h0 hh ((isHomogeneous_X_pow (1 : Fin 2) (G' - δ)).mul hl) (G := G) (by omega)
  refine ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega, ?_⟩
  have hp : (X 1 : MvPolynomial (Fin 2) K) ^ G' = X 1 ^ δ * X 1 ^ (G' - δ) := by
    rw [← pow_add, Nat.add_sub_cancel' h1]
  rw [mul_pow, hp, mul_assoc, e]

variable (K) in
def involution_alg_equiv : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![-X 0, X 0 + X 1]

theorem involution_involutive_weight_submodule_polynomial_decomposition (f : MvPolynomial (Fin 2) K) : involution_alg_equiv K (involution_alg_equiv K f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [involution_alg_equiv]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => fin_cases i <;> simp_all [involution_alg_equiv]

theorem involution_preserves_homogeneity {f : MvPolynomial (Fin 2) K} {n : ℕ} (hf : f.IsHomogeneous n) :
    (involution_alg_equiv K f).IsHomogeneous n := by
  simpa [involution_alg_equiv] using hf.aeval (![-X 0, X 0 + X 1] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1)
    (Fin.forall_fin_two.2
      ⟨(isHomogeneous_X K 0).neg, (isHomogeneous_X K 0).add (isHomogeneous_X K 1)⟩)

theorem x0_plus_x1_power_decomposition {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧
      q₂.IsHomogeneous (2 * G' - G) ∧ (X 1 * (X 0 + X 1)) ^ G' = h * q₁ + (X 0 + X 1) ^ G * q₂ := by
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ :=
    x1_x0_plus_x1_power_decomposition (fun e => h0 (by rw [← involution_involutive_weight_submodule_polynomial_decomposition h, e, map_zero])) (involution_preserves_homogeneity hh) h1 h2
  refine ⟨involution_alg_equiv K q₁, involution_alg_equiv K q₂, involution_preserves_homogeneity h₁, involution_preserves_homogeneity h₂, ?_⟩
  have e' := congrArg (involution_alg_equiv K) e
  simp only [map_pow, map_mul, map_add, involution_involutive_weight_submodule_polynomial_decomposition] at e'
  simpa [involution_alg_equiv, mul_comm] using e'

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
