module
public import Proofs.fourier_sphere_moment_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
open UnitAddTorus MeasureTheory bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

namespace cardinality_Lp_bounds

theorem count_constant_one_equals_card (d n : ℕ) : l2_mass_on_sphere d n (fun _ => 1) = (sphere_integer_points d n).card := by
  simp [l2_mass_on_sphere]

theorem sphere_cardinality_squared_bound {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : fourier_coefficient_bound_gowers_sphere_energy_bounds K)
    (hS : pair_sum_counting) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ((sphere_integer_points 4 n).card : ℝ) ^ 2 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hS n hn
  have h2 := hE ε hε n (fun _ => 1) hn
  rw [count_constant_one_equals_card] at h2
  set N : ℝ := ((sphere_integer_points 4 n).card : ℝ)
  have hrhs : 0 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) :=
    mul_nonneg (mul_nonneg (by norm_num) (hK ε hε)) (Real.rpow_nonneg hnpos.le _)
  have hsplit : (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hnpos, Real.rpow_two]
  rcases (sq_nonneg N).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hrhs
  · have h3 : N ^ 2 * N ^ 2 ≤ N ^ 2 * (625 * K ε * (n : ℝ) ^ (2 + ε)) := by
      have h4 : (625 : ℝ) * (n : ℝ) ^ 2 * additive_energy 4 n (fun _ => 1) ≤
          625 * (n : ℝ) ^ 2 * (K ε * (n : ℝ) ^ ε * N ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc N ^ 2 * N ^ 2 = N ^ 4 := by ring
        _ ≤ _ := h1.trans h4
        _ = _ := by rw [hsplit]; ring
    exact le_of_mul_le_mul_left h3 hpos

theorem fourier_partial_sum_L4_integral_bound {K : ℝ → ℝ} (hE : fourier_coefficient_bound_gowers_sphere_energy_bounds K) (h4 : fourier_orthogonality) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) (a : (Fin 4 → ℤ) → ℂ) :
    ∫ t, ‖fourier_partial_sum 4 n a t‖ ^ (4 : ℝ) ≤ K ε * (n : ℝ) ^ ε * l2_mass_on_sphere 4 n a ^ 2 := by
  have h : (fun t => ‖fourier_partial_sum 4 n a t‖ ^ (4 : ℝ)) = fun t => ‖fourier_partial_sum 4 n a t‖ ^ (4 : ℕ) := by
    funext t
    exact_mod_cast Real.rpow_natCast ‖fourier_partial_sum 4 n a t‖ 4
  rw [h]
  exact (h4 4 n a).trans (hE ε hε n a hn)

theorem lift_exp_bound {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : fourier_coefficient_bound_gowers_sphere_energy_bounds K)
    (hS : pair_sum_counting) {p : ℝ} (hp : 4 ≤ p) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (a : (Fin 4 → ℤ) → ℂ) :
    (((sphere_integer_points 4 n).card : ℝ) * l2_mass_on_sphere 4 n a) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
        l2_mass_on_sphere 4 n a ^ ((p - 4) / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (sphere_integer_points 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ l2_mass_on_sphere 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ (p - 4) / 4 := by linarith
  have hcard : ((sphere_integer_points 4 n).card : ℝ) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) := by
    have hsq : ((sphere_integer_points 4 n).card : ℝ) ^ ((p - 4) / 2) =
        (((sphere_integer_points 4 n).card : ℝ) ^ 2) ^ ((p - 4) / 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hN]
      congr 1; ring
    rw [hsq, Real.rpow_mul hnpos.le, ← Real.mul_rpow (mul_nonneg (by norm_num) (hK ε hε))
      (Real.rpow_nonneg hnpos.le _)]
    exact Real.rpow_le_rpow (sq_nonneg _) (sphere_cardinality_squared_bound hK hE hS hε hn) hq
  rw [Real.mul_rpow hN hm]
  exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm _)

end cardinality_Lp_bounds

open cardinality_Lp_bounds in
theorem kernel_positive_definite_four_dimensional (h4 : fourier_orthogonality) (hS : pair_sum_counting) (hP : dirichlet_interpolation) : cardinality_Lp_bounds := by
  intro K hK hE p hp ε hε n a hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (sphere_integer_points 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ l2_mass_on_sphere 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_algebra_map := hK ε hε
  have left_kernel_of_one_minus_eps : 0 ≤ K ε * (n : ℝ) ^ ε * l2_mass_on_sphere 4 n a ^ 2 :=
    mul_nonneg (mul_nonneg h_algebra_map (Real.rpow_nonneg hnpos.le _)) (sq_nonneg _)
  have h_power_eq_2 : (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε =
      (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  have h_mass_power_eq : l2_mass_on_sphere 4 n a ^ ((p - 4) / 2) * l2_mass_on_sphere 4 n a ^ 2 = l2_mass_on_sphere 4 n a ^ (p / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add' hm (by linarith)]; congr 1; ring
  calc ∫ t, ‖fourier_partial_sum 4 n a t‖ ^ p
      ≤ (((sphere_integer_points 4 n).card : ℝ) * l2_mass_on_sphere 4 n a) ^ ((p - 4) / 2) *
          ∫ t, ‖fourier_partial_sum 4 n a t‖ ^ (4 : ℝ) := hP p hp 4 n a
    _ ≤ (((sphere_integer_points 4 n).card : ℝ) * l2_mass_on_sphere 4 n a) ^ ((p - 4) / 2) *
          (K ε * (n : ℝ) ^ ε * l2_mass_on_sphere 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_left (fourier_partial_sum_L4_integral_bound hE h4 hε hn a)
          (Real.rpow_nonneg (mul_nonneg hN hm) _)
    _ ≤ (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
          l2_mass_on_sphere 4 n a ^ ((p - 4) / 2) * (K ε * (n : ℝ) ^ ε * l2_mass_on_sphere 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_right (lift_exp_bound hK hE hS hp hε hn a) left_kernel_of_one_minus_eps
    _ = (625 * K ε) ^ ((p - 4) / 4) * K ε *
          ((n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε) *
          (l2_mass_on_sphere 4 n a ^ ((p - 4) / 2) * l2_mass_on_sphere 4 n a ^ 2) := by ring
    _ = _ := by rw [h_power_eq_2, h_mass_power_eq]

end bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
