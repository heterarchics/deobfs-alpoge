import Proofs.mahler_measure_lattice_reduction
import Mathlib

set_option autoImplicit false

noncomputable section
namespace gaussian_sum_bounds
open bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

theorem sum_decompose_sigma {a α : ℝ} (ha : 0 < a) (h0 : 0 ≤ α) (h1 : α ≤ 1) (s : Finset ℤ) :
    ∑ k ∈ s, Real.exp (-(a * ((k : ℝ) + α) ^ 2)) ≤ 2 + 2 / a := by
  have hr0 := (Real.exp_pos (-a)).le
  have hr1 : Real.exp (-a) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hs := (hasSum_geometric_of_lt_one hr0 hr1).int_rec (hasSum_geometric_of_lt_one hr0 hr1)
  have hn : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) ^ 2 := fun n => by exact_mod_cast Nat.le_self_pow two_ne_zero n
  refine (Finset.sum_le_sum fun k _ => ?_).trans ((sum_le_hasSum s (fun k _ => ?_) hs).trans ?_)
  · rcases k with n | n
    · show _ ≤ Real.exp (-a) ^ n
      rw [← Real.exp_nat_mul, Real.exp_le_exp, Int.ofNat_eq_natCast, Int.cast_natCast]
      have : (n : ℝ) ≤ ((n : ℝ) + α) ^ 2 := (hn n).trans (pow_le_pow_left₀ n.cast_nonneg (by linarith) 2)
      nlinarith
    · show _ ≤ Real.exp (-a) ^ n
      rw [← Real.exp_nat_mul, Real.exp_le_exp, Int.cast_negSucc]
      have : (n : ℝ) ≤ ((n : ℝ) + (1 - α)) ^ 2 := (hn n).trans (pow_le_pow_left₀ n.cast_nonneg (by linarith) 2)
      push_cast
      nlinarith
  · rcases k with n | n <;> exact pow_nonneg hr0 n
  · have h2 : Real.exp (-a) * (a + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) hr0).trans (by rw [← Real.exp_add]; simp)
    have h3 : (1 - Real.exp (-a))⁻¹ ≤ (a + 1) / a := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) ha]; nlinarith
    have h4 : (a + 1) / a = 1 + 1 / a := by field_simp
    have h5 : 2 / a = 2 * (1 / a) := by ring
    linarith

theorem gaussian_sum_multidim_bound {g : ℕ} {a : ℝ} {α : Fin g → ℝ} (ha : 0 < a) (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1)
    (s : Finset (Fin g → ℤ)) : ∑ n ∈ s, Real.exp (-(a * ∑ i, ((n i : ℝ) + α i) ^ 2)) ≤ (2 + 2 / a) ^ g := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn)
    fun _ _ _ => (Real.exp_pos _).le).trans ?_
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [← Finset.prod_univ_sum (fun i => s.image (· i)) fun i (k : ℤ) => Real.exp (-(a * ((k : ℝ) + α i) ^ 2))]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    fun i _ => sum_decompose_sigma ha (h0 i) (h1 i) _).trans ?_
  simp

theorem gaussian_sum_alternative_bound {g n : ℕ} (hn : 0 < n) {a : ℝ} (ha : Real.pi * (1 / (n : ℝ)) ^ 2 / 4 ≤ a) {α : Fin g → ℝ}
    (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1) (s : Finset (Fin g → ℤ)) :
    ∑ m ∈ s, Real.exp (-(a * ∑ i, ((m i : ℝ) + α i) ^ 2)) ≤ (6 * (n : ℝ) ^ 2) ^ g := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn'
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h3 : Real.pi ≤ a * (4 * (n : ℝ) ^ 2) := by
    have := mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2)
    refine le_trans (le_of_eq ?_) this
    field_simp
  refine (gaussian_sum_multidim_bound ha0 h0 h1 s).trans (pow_le_pow_left₀ (by positivity) ?_ g)
  have : 2 / a ≤ 4 * (n : ℝ) ^ 2 := by rw [div_le_iff₀ ha0]; nlinarith [Real.pi_gt_three]
  linarith

def auxiliary_bound_n (g n : ℕ) : ℕ := 4 * n ^ 2 * (6 * n ^ 2) ^ g + 2

def auxiliary_bound_gn (g n : ℕ) : ℕ := 4 * g * n ^ 2 + 4 * (g ^ 2 + 2) * ((2 * g + 3) * (8 * n ^ 4) * (2 * n ^ 2 * (6 * n ^ 2) ^ g)) + 2

theorem theta_bound_at_reciprocal_le_gaussian_coefficient (g : ℕ) {n : ℕ} (hn : 0 < n) : theta_bound_formula g (1 / n) ≤ auxiliary_bound_n g n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : theta_series_sum_height_discriminant_degree_bounds g (1 / n) ≤ (6 * (n : ℝ) ^ 2) ^ g :=
    tsum_le_of_sum_le' (by positivity) fun s => by
      simpa only [Pi.zero_apply, add_zero] using gaussian_sum_alternative_bound (α := 0) hn le_rfl (fun _ => le_rfl) (fun _ => zero_le_one) s
  refine Nat.add_le_add_right (Nat.floor_le_of_le ?_) 2
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have e : 4 * (n : ℝ) ^ 2 * (6 * (n : ℝ) ^ 2) ^ g * (Real.pi * (1 / n) ^ 2 / 4) = Real.pi * (6 * (n : ℝ) ^ 2) ^ g := by
    field_simp
  have h2 : (0 : ℝ) ≤ (6 * (n : ℝ) ^ 2) ^ g := by positivity
  rw [e]
  nlinarith [Real.pi_gt_three]

theorem frame_bound_at_reciprocal_le_alternative_gaussian_coefficient (g : ℕ) {n : ℕ} (hn : 0 < n) : frame_bound_formula g (1 / n) ≤ auxiliary_bound_gn g n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  obtain ⟨a, ha⟩ : ∃ a, a = Real.pi * (1 / (n : ℝ)) ^ 2 / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have imaginary_part_inequality : a * (2 * (n : ℝ) ^ 2) = Real.pi := by rw [ha]; field_simp
  have main_composite_result_height_bounds := Real.pi_gt_three
  have primrec2_pair_fst := Real.pi_lt_four
  have h1 : gaussian_lattice_sum_height_discriminant_degree_bounds g (1 / n) ≤ 2 * (n : ℝ) ^ 2 * (6 * (n : ℝ) ^ 2) ^ g := by
    rw [gaussian_lattice_sum_height_discriminant_degree_bounds, ← ha]
    refine tsum_le_of_sum_le' (by positivity) fun s => ?_
    have := gaussian_sum_alternative_bound (α := 0) (a := a / 2) hn (by rw [ha]; linarith) (fun _ => le_rfl) (fun _ => zero_le_one) s
    simp only [Pi.zero_apply, add_zero] at this
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hx : 0 ≤ ∑ i, (m i : ℝ) ^ 2 := by positivity
    generalize ∑ i, (m i : ℝ) ^ 2 = x at hx ⊢
    have e : Real.exp (-(a / 2 * x)) = Real.exp (a / 2 * x) * Real.exp (-(a * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / 2 * x)) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2)
    have h7 : 2 * (n : ℝ) ^ 2 * (a / 2 * x + 1) = Real.pi / 2 * x + 2 * (n : ℝ) ^ 2 := by rw [← imaginary_part_inequality]; ring
    nlinarith
  have h3 : 2 * Real.exp a / a ^ 2 ≤ 8 * (n : ℝ) ^ 4 := by
    have h4 : Real.exp a ≤ 8 := by
      have h5 : Real.exp a ≤ Real.exp (1 + 1) := Real.exp_le_exp.2 (by nlinarith)
      rw [Real.exp_add] at h5
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have z_sub_x_ne_zero : 8 * (n : ℝ) ^ 4 * a ^ 2 = 2 * Real.pi ^ 2 := by rw [← imaginary_part_inequality]; ring
    rw [div_le_iff₀ (by positivity), z_sub_x_ne_zero]
    nlinarith
  have h4 : (Fintype.card (Option (upper_triangle_indices g)) : ℝ) + 1 ≤ (g : ℝ) ^ 2 + 2 := by
    have : Fintype.card (upper_triangle_indices g) ≤ g ^ 2 := (Fintype.card_subtype_le _).trans (by simp [sq])
    have h' : (Fintype.card (upper_triangle_indices g) : ℝ) ≤ (g : ℝ) ^ 2 := by exact_mod_cast this
    rw [Fintype.card_option]; push_cast; linarith
  have h0 : 0 ≤ gaussian_lattice_sum_height_discriminant_degree_bounds g (1 / n) := tsum_nonneg fun _ => by positivity
  refine Nat.add_le_add_right (Nat.floor_le_of_le ?_) 1
  rw [← ha]
  have e : 4 * (g : ℝ) / (1 / n) ^ 2 = 4 * g * n ^ 2 := by field_simp
  rw [e]
  push_cast
  gcongr

end gaussian_sum_bounds
