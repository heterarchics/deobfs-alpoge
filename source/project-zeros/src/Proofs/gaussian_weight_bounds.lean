module
public import Proofs.gaussian_sum_bound
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace spectral_character_approximation.Filter.fiber_chart_growth

def gaussian_weight {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (z : Fin m → ℤ) : ℝ :=
  Real.exp (-(∑ k, (M *ᵥ fun l => (z l : ℝ)) k ^ 2) / (2 * s ^ 2))

theorem exp_linear_substitution (d c s b : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) =
      Real.exp (-(b - -c / d) ^ 2 / (2 * (s / |d|) ^ 2)) := by
  congr 1
  rw [div_pow, sq_abs]
  field_simp
  ring

theorem gaussian_sum_approximation_gaussian_sum_quadratic_forms_2 (d c s : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Summable (fun b : ℤ => Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2))) ∧
      |∑' b : ℤ, Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) - s / |d| * Real.sqrt (2 * Real.pi)|
        ≤ 1 := by
  simp only [exp_linear_substitution d c s _ hd hs]
  exact gaussian_sum_approximation_gaussian_sum_quadratic_forms_3 (s / |d|) (-c / d) (div_pos hs (abs_pos.mpr hd))

def fin_succ_equiv_prod (m : ℕ) : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last m))
  left_inv p := by simp
  right_inv z := by simp

theorem gaussian_weight_upper_triangular_factorization {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hM : ∀ k l : Fin (m + 1), k < l → M k l = 0) (s : ℝ) (a : Fin m → ℤ) (b : ℤ) :
    gaussian_weight M s (fin_succ_equiv_prod m (a, b)) =
      gaussian_weight (fun i j => M i.castSucc j.castSucc) s a *
        Real.exp (-(M (Fin.last m) (Fin.last m) * b +
          ∑ j : Fin m, M (Fin.last m) j.castSucc * a j) ^ 2 / (2 * s ^ 2)) := by
  have height_bound_bilinear : ∀ i : Fin m,
      (M *ᵥ fun l => ((fin_succ_equiv_prod m (a, b) l : ℤ) : ℝ)) i.castSucc =
        ((fun i j => M i.castSucc j.castSucc : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun l => (a l : ℝ)) i := by
    intro i
    simp [fin_succ_equiv_prod, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      hM _ _ (Fin.castSucc_lt_last i)]
  have hlast : (M *ᵥ fun l => ((fin_succ_equiv_prod m (a, b) l : ℤ) : ℝ)) (Fin.last m) =
      M (Fin.last m) (Fin.last m) * b + ∑ j : Fin m, M (Fin.last m) j.castSucc * a j := by
    simp [fin_succ_equiv_prod, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    ring
  unfold gaussian_weight
  rw [← Real.exp_add, Fin.sum_univ_castSucc, hlast]
  simp only [height_bound_bilinear]
  ring_nf

theorem lower_triangular_matrix_summable_bound {s : ℝ} (hs : 0 < s) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) :
    Summable (gaussian_weight M s) ∧
      ∑' z, gaussian_weight M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) ∧
      ((∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) →
        ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑' z, gaussian_weight M s z) := by
  induction m with
  | zero =>
    have hg : ∀ z, gaussian_weight M s z = 1 := fun z => by simp [gaussian_weight]
    refine ⟨Summable.of_finite, ?_, fun _ => ?_⟩ <;> simp [hg, tsum_fintype]
  | succ m ih =>
    let M' : Matrix (Fin m) (Fin m) ℝ := fun i j => M i.castSucc j.castSucc
    obtain ⟨hsum', h_upper_bound_15, low_bound_apply⟩ := ih M'
      (fun k l h => hM _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun l => hd _)
    let d := M (Fin.last m) (Fin.last m)
    let c : (Fin m → ℤ) → ℝ := fun a => ∑ j : Fin m, M (Fin.last m) j.castSucc * a j
    let K := s / |d| * Real.sqrt (2 * Real.pi)
    let h : (Fin m → ℤ) → ℤ → ℝ := fun a b => Real.exp (-(d * b + c a) ^ 2 / (2 * s ^ 2))
    have has_deriv_at_smul_single : ∀ a, Summable (h a) ∧ |∑' b, h a b - K| ≤ 1 :=
      fun a => gaussian_sum_approximation_gaussian_sum_quadratic_forms_2 d (c a) s (hd _) hs
    have hK0 : 0 ≤ K := mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    have height_bound : ∀ a, ∑' b, h a b ≤ K + 1 := fun a => by
      have := (abs_le.mp (has_deriv_at_smul_single a).2).2; linarith
    have height_upper_bound : ∀ a, K - 1 ≤ ∑' b, h a b := fun a => by
      have := (abs_le.mp (has_deriv_at_smul_single a).2).1; linarith
    have hg0 : ∀ a, 0 ≤ gaussian_weight M' s a := fun a => (Real.exp_pos _).le
    have height_bound_with_discriminant_height_and_lattice_definitions : ∀ a b, 0 ≤ h a b := fun a b => (Real.exp_pos _).le
    let F : (Fin m → ℤ) × ℤ → ℝ := fun p => gaussian_weight M' s p.1 * h p.1 p.2
    have hF0 : 0 ≤ F := fun p => mul_nonneg (hg0 _) (height_bound_with_discriminant_height_and_lattice_definitions _ _)
    have last_component_7 : ∀ a, Summable fun b => F (a, b) := fun a => (has_deriv_at_smul_single a).1.mul_left (gaussian_weight M' s a)
    have tsum_factor : ∀ a, ∑' b, F (a, b) = gaussian_weight M' s a * ∑' b, h a b := fun a =>
      tsum_mul_left (f := h a) (a := gaussian_weight M' s a)
    have h_circle_avg : Summable F := by
      rw [summable_prod_of_nonneg hF0]
      refine ⟨last_component_7, Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (hsum'.mul_right (K + 1))⟩
      · rw [tsum_factor]; exact mul_nonneg (hg0 a) (tsum_nonneg (height_bound_with_discriminant_height_and_lattice_definitions a))
      · rw [tsum_factor]; exact mul_le_mul_of_nonneg_left (height_bound a) (hg0 a)
    have hcomp : gaussian_weight M s ∘ fin_succ_equiv_prod m = F := funext fun p => gaussian_weight_upper_triangular_factorization M hM s p.1 p.2
    have hsum : Summable (gaussian_weight M s) := by
      rw [← (fin_succ_equiv_prod m).summable_iff, hcomp]; exact h_circle_avg
    have h_has_good_limit_3 : ∑' z, gaussian_weight M s z = ∑' a, gaussian_weight M' s a * ∑' b, h a b := by
      rw [← (fin_succ_equiv_prod m).tsum_eq]
      change ∑' p, (gaussian_weight M s ∘ fin_succ_equiv_prod m) p = _
      rw [hcomp, h_circle_avg.tsum_prod' last_component_7]
      exact tsum_congr tsum_factor
    have hGH : Summable fun a => gaussian_weight M' s a * ∑' b, h a b := by
      simpa only [tsum_factor] using ((summable_prod_of_nonneg hF0).mp h_circle_avg).2
    refine ⟨hsum, ?_, fun h1 => ?_⟩
    · rw [h_has_good_limit_3, Fin.prod_univ_castSucc]
      calc ∑' a, gaussian_weight M' s a * ∑' b, h a b ≤ ∑' a, gaussian_weight M' s a * (K + 1) :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (height_bound a) (hg0 a)) hGH
              (hsum'.mul_right _)
        _ = (∑' a, gaussian_weight M' s a) * (K + 1) := tsum_mul_right
        _ ≤ (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right h_upper_bound_15 (by linarith)
    · have hK1 : 1 ≤ K := h1 (Fin.last m)
      rw [h_has_good_limit_3, Fin.prod_univ_castSucc]
      calc (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) - 1)) * (K - 1)
            ≤ (∑' a, gaussian_weight M' s a) * (K - 1) :=
            mul_le_mul_of_nonneg_right (low_bound_apply fun l => h1 l.castSucc) (by linarith)
        _ = ∑' a, gaussian_weight M' s a * (K - 1) := tsum_mul_right.symm
        _ ≤ ∑' a, gaussian_weight M' s a * ∑' b, h a b :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (height_upper_bound a) (hg0 a))
              (hsum'.mul_right _) hGH

theorem lower_triangular_finite_sum_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l : Fin m, k < l → M k l = 0)
    (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s) (t : Finset (Fin m → ℤ)) :
    ∑ z ∈ t, gaussian_weight M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) := by
  obtain ⟨hsum, bound_monotone_exponent, -⟩ := lower_triangular_matrix_summable_bound hs M hM hd
  exact (hsum.sum_le_tsum t fun z _ => (Real.exp_pos _).le).trans bound_monotone_exponent

theorem lower_triangular_sum_approximation {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin m → ℤ),
      ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑ z ∈ t, gaussian_weight M s z + δ := by
  obtain ⟨hsum, -, ideal_restriction_norm_bound⟩ := lower_triangular_matrix_summable_bound hs M hM hd
  have hlt : ∑' z, gaussian_weight M s z - δ < ∑' z, gaussian_weight M s z := by linarith
  obtain ⟨t, ht⟩ := (hsum.hasSum.eventually (Ioi_mem_nhds hlt)).exists
  have ht' : ∑' z, gaussian_weight M s z - δ < ∑ z ∈ t, gaussian_weight M s z := ht
  exact ⟨t, by have := ideal_restriction_norm_bound h1; linarith⟩

end spectral_character_approximation.Filter.fiber_chart_growth
