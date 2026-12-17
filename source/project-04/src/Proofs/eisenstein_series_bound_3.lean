module

public import Proofs.torsion_height_diophantine
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds

private noncomputable def lattice_index_map (ρ : ℝ) (z : ℂ) : Fin 2 → ℤ :=
  ![⌊2 * z.re / ρ⌋, ⌊2 * z.im / ρ⌋]

private lemma same_index_implies_close_diophantine_approximation_and_torsion {ρ : ℝ} (hρ : 0 < ρ) {z w : ℂ}
    (h : lattice_index_map ρ z = lattice_index_map ρ w) : ‖z - w‖ < ρ := by
  have hasFDeriv_re_of_hasDerivAt := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h 0)
  have hasFDeriv_im_of_hasDerivAt := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h 1)
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hρ, div_lt_one hρ] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < ρ := by simp only [Complex.sub_re, Complex.sub_im]; norm_num at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt; linarith

private lemma floor_abs_bound (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x, le_abs_self x, neg_abs_le x]

private lemma lattice_index_norm_bound {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    ρ * ‖lattice_index_map ρ z‖ ≤ 2 * ‖z‖ + ρ := by
  rw [← le_div_iff₀' hρ, pi_norm_le_iff_of_nonneg (by positivity)]
  have key (x : ℝ) (hx : |x| ≤ ‖z‖) : ‖⌊2 * x / ρ⌋‖ ≤ (2 * ‖z‖ + ρ) / ρ := by
    rw [Int.norm_eq_abs, add_div, div_self hρ.ne']
    refine (floor_abs_bound _).trans ?_
    rw [abs_div, abs_mul, abs_two, abs_of_pos hρ]
    gcongr
  intro i
  fin_cases i
  · exact key _ (Complex.abs_re_le_norm z)
  · exact key _ (Complex.abs_im_le_norm z)

private lemma summable_inverse_norm_power {k : ℕ} (hk : 3 ≤ k) :
    Summable fun n : Fin 2 → ℤ ↦ (‖n‖ ^ k)⁻¹ := by
  have hk' : (2 : ℝ) < k := by exact_mod_cast hk
  refine (EisensteinSeries.summable_one_div_norm_rpow hk').congr fun n ↦ ?_
  rw [Real.rpow_neg (norm_nonneg n), Real.rpow_natCast]

private lemma eisenstein_series_bound (L : PeriodPair) {ρ : ℝ} (hρ : 0 < ρ)
    (hL : ∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) {k : ℕ} (hk : 3 ≤ k) :
    ‖L.G k‖ ≤ (3 / ρ) ^ k * ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ := by
  set e : L.lattice → Fin 2 → ℤ := fun l ↦ lattice_index_map ρ l
  have he : Function.Injective e := by
    intro l l' h
    by_contra kernel_nonzero
    have hmem : (l : ℂ) - l' ∈ L.lattice := sub_mem l.2 l'.2
    have hne' : (l : ℂ) - l' ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne kernel_nonzero)
    exact (hL _ hmem hne').not_gt (same_index_implies_close_diophantine_approximation_and_torsion hρ h)
  have he0 : e 0 = 0 := by ext i; fin_cases i <;> simp [e, lattice_index_map]
  have hg := summable_inverse_norm_power hk
  have log_height_bound (l : L.lattice) : (‖(l : ℂ)‖ ^ k)⁻¹ ≤ (3 / ρ) ^ k * (‖e l‖ ^ k)⁻¹ := by
    rcases eq_or_ne l 0 with rfl | hl
    · rw [ZeroMemClass.coe_zero, norm_zero, zero_pow (by omega), inv_zero]
      positivity
    have hl' : (l : ℂ) ≠ 0 := by simpa using hl
    have h_apply_7 := hL _ l.2 hl'
    have hn : 0 < ‖e l‖ := norm_pos_iff.mpr fun h ↦ hl (he (h.trans he0.symm))
    have hle : ρ * ‖e l‖ / 3 ≤ ‖(l : ℂ)‖ := by
      linarith [lattice_index_norm_bound hρ (l : ℂ)]
    calc (‖(l : ℂ)‖ ^ k)⁻¹ ≤ ((ρ * ‖e l‖ / 3) ^ k)⁻¹ := by gcongr
      _ = (3 / ρ) ^ k * (‖e l‖ ^ k)⁻¹ := by
        rw [← inv_pow, ← inv_pow, ← mul_pow]
        congr 1
        field_simp
  have hf : Summable fun l : L.lattice ↦ (‖(l : ℂ)‖ ^ k)⁻¹ :=
    .of_nonneg_of_le (fun _ ↦ by positivity) log_height_bound ((hg.comp_injective he).mul_left _)
  calc ‖L.G k‖ ≤ ∑' l : L.lattice, ‖((l : ℂ) ^ k)⁻¹‖ :=
        norm_tsum_le_tsum_norm (by simpa using hf)
    _ = ∑' l : L.lattice, (‖(l : ℂ)‖ ^ k)⁻¹ := by simp
    _ ≤ ∑' n, (3 / ρ) ^ k * (‖n‖ ^ k)⁻¹ :=
        hf.tsum_le_tsum_of_inj e he (fun _ _ ↦ by positivity) log_height_bound (hg.mul_left _)
    _ = (3 / ρ) ^ k * ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ := tsum_mul_left

public theorem discriminant_bound_from_norm_sum : main_implication_1_diophantine_approximation_and_torsion := by
  intro hS L ρ hρ hL
  set S : ℕ → ℝ := fun k ↦ ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹
  have h4 := eisenstein_series_bound L hρ hL (k := 4) (by norm_num)
  have reduction_coordinate_height_dichotomy := eisenstein_series_bound L hρ hL (k := 6) (by norm_num)
  have alg_dep_matroid_closure : S 4 ≤ 25 := hS 4 (by norm_num)
  have c6_norm_bound : S 6 ≤ 25 := hS 6 (by norm_num)
  have s_four_nonneg : 0 ≤ S 4 := tsum_nonneg fun _ ↦ by positivity
  have s6_nonneg : 0 ≤ S 6 := tsum_nonneg fun _ ↦ by positivity
  calc ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ ‖L.g₂‖ ^ 3 + 27 * ‖L.g₃‖ ^ 2 := by
        refine (norm_sub_le _ _).trans_eq ?_
        simp [norm_pow]
    _ = (60 * ‖L.G 4‖) ^ 3 + 27 * (140 * ‖L.G 6‖) ^ 2 := by
        simp [PeriodPair.g₂, PeriodPair.g₃]
    _ ≤ (60 * ((3 / ρ) ^ 4 * S 4)) ^ 3 + 27 * (140 * ((3 / ρ) ^ 6 * S 6)) ^ 2 := by
        gcongr
    _ = 3 ^ 12 * (60 ^ 3 * S 4 ^ 3 + 27 * 140 ^ 2 * S 6 ^ 2) / ρ ^ 12 := by
        field_simp
    _ ≤ 3 ^ 12 * (60 ^ 3 * 25 ^ 3 + 27 * 140 ^ 2 * 25 ^ 2) / ρ ^ 12 := by
        gcongr
    _ ≤ exponent_51 / ρ ^ 12 := by
        gcongr
        norm_num [exponent_51]

end valuation_height_bounds_4.diophantine_approximation_and_torsion
