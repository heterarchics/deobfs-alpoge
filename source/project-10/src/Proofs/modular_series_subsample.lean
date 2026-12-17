module
public import Proofs.modular_transform_shift
public import Proofs.cusp_form_q_expansion_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem sum_decomposition_modular_series {a : ℕ → ℤ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n) {h : ℕ} (hh : 0 < h) (τ : ℍ) :
    ∑ i ∈ Finset.range h, period_function a (modular_transform_shift_divide h i τ) = period_function (fun n => a (h * n)) τ := by
  have height_bound_with_discriminant_height_and_lattice_definitions : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / h) with h_zeta_def
  set w : ℂ := Function.Periodic.qParam (h : ℝ) τ with h_w_def
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
  have hw1 : ‖w‖ < 1 := Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hh) τ.im_pos
  have linear_map_diff : w ^ h = Function.Periodic.qParam 1 τ := by
    simp only [h_w_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have existence_special_eigenvector : ∀ i : ℕ, Function.Periodic.qParam 1 (modular_transform_shift_divide h i τ) = ζ ^ i * w := by
    intro i
    simp only [Function.Periodic.qParam, modular_transform_shift_divide_coe hh, h_zeta_def, h_w_def, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hnorm : ∀ i : ℕ, ‖ζ ^ i * w‖ < 1 := by
    intro i
    rw [norm_mul, norm_pow, hζ.norm'_eq_one hh.ne', one_pow, one_mul]
    exact hw1
  have h_geom_sum : ∀ n : ℕ, ∑ i ∈ Finset.range h, (ζ ^ n) ^ i = if h ∣ n then (h : ℂ) else 0 := by
    intro n
    split_ifs with hdvd
    · rw [(hζ.pow_eq_one_iff_dvd n).mpr hdvd]
      simp
    · have kernel_nonzero : ζ ^ n ≠ 1 := fun h1 => hdvd ((hζ.pow_eq_one_iff_dvd n).mp h1)
      rw [geom_sum_eq kernel_nonzero, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]
  set g : ℕ → ℂ := fun n => if h ∣ n then (h : ℂ) * ((a n : ℂ) / n * w ^ n) else 0 with g_def
  have hswap : ∑ i ∈ Finset.range h, period_function a (modular_transform_shift_divide h i τ) = ∑' n : ℕ, g n := by
    simp only [period_function, formal_l_series, existence_special_eigenvector]
    rw [← Summable.tsum_finsetSum (fun i _ => summable_div_n_preserved (ha _ (hnorm i)))]
    refine tsum_congr fun n => ?_
    have log_height_bound : ∀ i : ℕ, (a n : ℂ) / n * (ζ ^ i * w) ^ n = (a n : ℂ) / n * w ^ n * (ζ ^ n) ^ i := by
      intro i
      rw [mul_pow, ← pow_mul, mul_comm i n, pow_mul]
      ring
    simp only [log_height_bound, ← Finset.mul_sum, h_geom_sum, g_def]
    split_ifs <;> ring
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ => h * m) := by
    intro n hn
    by_contra hnot
    apply hn
    have hdvd : ¬ h ∣ n := fun ⟨m, hm⟩ => hnot ⟨m, hm.symm⟩
    simp [g_def, hdvd]
  rw [hswap, ← (mul_right_injective₀ hh.ne').tsum_eq hsupp]
  simp only [period_function, formal_l_series]
  refine tsum_congr fun m => ?_
  simp only [g_def, dvd_mul_right, ite_true, ← linear_map_diff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    rw [← pow_mul]
    field_simp

end valuation_height_bounds_4
