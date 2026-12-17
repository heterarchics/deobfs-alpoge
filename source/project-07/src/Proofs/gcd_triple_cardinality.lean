module
public import Proofs.diophantine_count_growth_bound

public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds

namespace gcd_triple_cardinality

def gcd_of_nat_and_triple (a : ℕ) (y : Fin 3 → ℤ) : ℕ := Int.gcd a (Int.gcd (y 0) (Int.gcd (y 1) (y 2)))

lemma gcd_divides_component (a : ℕ) (y : Fin 3 → ℤ) :
    (gcd_of_nat_and_triple a y : ℤ) ∣ a ∧ ∀ i, (gcd_of_nat_and_triple a y : ℤ) ∣ y i := by
  have h0 : (gcd_of_nat_and_triple a y : ℤ) ∣ ((Int.gcd (y 0) (Int.gcd (y 1) (y 2)) : ℕ) : ℤ) := Int.gcd_dvd_right ..
  have h1 : ((Int.gcd (y 0) (Int.gcd (y 1) (y 2)) : ℕ) : ℤ) ∣ y 0 := Int.gcd_dvd_left ..
  have h2 : ((Int.gcd (y 0) (Int.gcd (y 1) (y 2)) : ℕ) : ℤ) ∣ ((Int.gcd (y 1) (y 2) : ℕ) : ℤ) :=
    Int.gcd_dvd_right ..
  have h3 : ((Int.gcd (y 1) (y 2) : ℕ) : ℤ) ∣ y 1 := Int.gcd_dvd_left ..
  have h4 : ((Int.gcd (y 1) (y 2) : ℕ) : ℤ) ∣ y 2 := Int.gcd_dvd_right ..
  refine ⟨Int.gcd_dvd_left .., fun i => ?_⟩
  fin_cases i
  · exact h0.trans h1
  · exact h0.trans (h2.trans h3)
  · exact h0.trans (h2.trans h4)

lemma gcd_of_nat_and_triple_greatest {a : ℕ} {y : Fin 3 → ℤ} {k : ℤ} (ha : k ∣ a) (hy : ∀ i, k ∣ y i) :
    k ∣ (gcd_of_nat_and_triple a y : ℤ) := by
  unfold gcd_of_nat_and_triple
  exact Int.dvd_coe_gcd ha (Int.dvd_coe_gcd (hy 0) (Int.dvd_coe_gcd (hy 1) (hy 2)))

lemma cubic_form_scales_by_cube (g a u v w : ℤ) : cubic_form_a_u_v_w (g * a) (g * u) (g * v) (g * w) = g ^ 3 * cubic_form_a_u_v_w a u v w := by
  unfold cubic_form_a_u_v_w; ring

lemma bounded_triple_cardinality_fixed_gcd (K : ℕ → ℕ) (hK : diophantine_count_bound K) (n a g : ℕ) (ha : 1 ≤ a) (hg : g ∣ a)
    (m : ℤ) (S : Finset (Fin 3 → ℤ))
    (hS : ∀ y ∈ S, (∀ i, 3 * |y i| ≤ a) ∧ cubic_form_a_u_v_w a (y 0) (y 1) (y 2) = m ∧ gcd_of_nat_and_triple a y = g) :
    (S.card : ℝ) ≤ K n * (a : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg ha
  have h_cond : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
  set s := a / g with hs
  have map_4 : (a : ℤ) = g * s := by rw [hs]; exact_mod_cast (Nat.mul_div_cancel' hg).symm
  have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd ha hg) hg0
  have hinj : Set.InjOn (fun y : Fin 3 → ℤ => fun i => y i / g) S := by
    intro y hy y' hy' h
    funext i
    have e := congrFun h i
    simp only at e
    obtain ⟨_, _, hc⟩ := hS y hy
    obtain ⟨_, _, hc'⟩ := hS y' hy'
    have d := (gcd_divides_component a y).2 i
    have d' := (gcd_divides_component a y').2 i
    rw [hc] at d
    rw [hc'] at d'
    rw [← Int.ediv_mul_cancel d, ← Int.ediv_mul_cancel d', e]
  have key := hK n s hs1 (m / (g : ℤ) ^ 3) (S.image fun y i => y i / g) (by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨height_product_bound_height_invariance_and_dependence, hm, hc⟩ := hS y hy
    have hd := (gcd_divides_component a y).2
    rw [hc] at hd
    have hy' : ∀ i, y i = g * (y i / g) := fun i => (Int.mul_ediv_cancel' (hd i)).symm
    refine ⟨fun i => ?_, ?_, ?_⟩
    · have h1 := height_product_bound_height_invariance_and_dependence i
      rw [hy' i, map_4, abs_mul, abs_of_pos (by exact_mod_cast hg0 : (0 : ℤ) < g)] at h1
      have : (g : ℤ) * (3 * |y i / g|) ≤ g * s := by linarith
      exact le_of_mul_le_mul_left this (by exact_mod_cast hg0)
    · rw [← hm, map_4, hy' 0, hy' 1, hy' 2, cubic_form_scales_by_cube, Int.mul_ediv_cancel_left _ (pow_ne_zero 3 h_cond)]
    · intro p hp ⟨hps, hpy⟩
      have hmul : (g : ℤ) * p ∣ (gcd_of_nat_and_triple a y : ℤ) := by
        refine gcd_of_nat_and_triple_greatest ?_ fun i => ?_
        · rw [map_4]; exact mul_dvd_mul_left _ hps
        · rw [hy' i]; exact mul_dvd_mul_left _ (hpy i)
      rw [hc] at hmul
      have h1 : (g : ℤ) * p ∣ g * 1 := by simpa using hmul
      have h2 : (p : ℤ) ∣ 1 := (mul_dvd_mul_iff_left h_cond).mp h1
      have : p ∣ 1 := by exact_mod_cast h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp this))
  rw [Finset.card_image_of_injOn hinj] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self a g) (by positivity)

lemma bounded_triple_cardinality_sum_over_divisors (K : ℕ → ℕ) (hK : diophantine_count_bound K) (n a : ℕ) (ha : 1 ≤ a) (m : ℤ)
    (S : Finset (Fin 3 → ℤ)) (hS : ∀ y ∈ S, (∀ i, 3 * |y i| ≤ a) ∧ cubic_form_a_u_v_w a (y 0) (y 1) (y 2) = m) :
    (S.card : ℝ) ≤ a.divisors.card * (K n * (a : ℝ) ^ (1 / (n + 1) : ℝ)) := by
  have hmaps : ∀ y ∈ S, gcd_of_nat_and_triple a y ∈ a.divisors := by
    intro y _
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    exact_mod_cast (gcd_divides_component a y).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun g hg => ?_
  refine bounded_triple_cardinality_fixed_gcd K hK n a g ha (Nat.dvd_of_mem_divisors hg) m _ fun y hy => ?_
  obtain ⟨hyS, hyg⟩ := Finset.mem_filter.mp hy
  exact ⟨(hS y hyS).1, (hS y hyS).2, hyg⟩

def preimage_coeff (x : Fin 4 → ℤ) : Fin 3 → ℤ :=
  ![x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3, x 0 - x 1 - x 2 + x 3]

lemma four_to_three_map_injective_on_sum_set (a : ℤ) (T : Finset (Fin 4 → ℤ)) (hT : ∀ x ∈ T, ∑ i, x i = a) : Set.InjOn preimage_coeff T := by
  intro x hx x' hx' h
  have s := hT x hx
  have s' := hT x' hx'
  simp only [Fin.sum_univ_four] at s s'
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp [preimage_coeff] at e0 e1 e2
  funext i
  fin_cases i <;> simp <;> linarith

lemma power_bound_by_constant (a N : ℕ) (n : ℕ) (haN : a ≤ 8 * N) :
    (a : ℝ) ^ (1 / (n + 1) : ℝ) ≤ 8 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have he : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have he1 : (1 / (n + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc (a : ℝ) ^ (1 / (n + 1) : ℝ) ≤ ((8 : ℝ) * N) ^ (1 / (n + 1) : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast haN) he
    _ = (8 : ℝ) ^ (1 / (n + 1) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ 8 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (8 : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (8 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 8 := Real.rpow_one 8

end gcd_triple_cardinality

open gcd_triple_cardinality in
theorem diophantine_bound_implies_growth_cubic_moment_bounds_3 (hD : bounded_height_framework.divisor_bound_lattice_geometry.prime_power_epsilon_bounds) (hC : interval_difference_bound) :
    gcd_triple_cardinality := by
  intro K hK n N hN a b T hT
  have hrhs : (0 : ℝ) ≤ ((8 * divisor_bound_exponent_pair_correlation_hypotheses n * K (2 * n + 1) : ℕ) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
    positivity
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa using hrhs
  have h_card_icc : ∀ x ∈ T, ∀ i, x i ∈ Finset.Icc (N : ℤ) (2 * N) := fun x hx i =>
    Finset.mem_Icc.mpr ((hT x hx).1 i)
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have ha4 : 4 * (N : ℤ) ≤ a ∧ a ≤ 8 * N := by
    obtain ⟨hb₀, hs₀, -⟩ := hT x₀ hx₀
    rw [← hs₀]
    simp only [Fin.sum_univ_four]
    obtain ⟨relative_measure_of_cell_submodule, u0⟩ := hb₀ 0
    obtain ⟨l1, u1⟩ := hb₀ 1
    obtain ⟨q_times_H1_times_exp_le_H1_pi, primrec_snd_unpair⟩ := hb₀ 2
    obtain ⟨H1_pi_plus_terms_le_exp_T, witt_vector_generator_root_height_bounds_3_2⟩ := hb₀ 3
    constructor <;> linarith
  lift a to ℕ using (by linarith)
  have imaginary_part_inequality : 1 ≤ a := by
    have : (1 : ℤ) ≤ a := by linarith
    exact_mod_cast this
  have haN : a ≤ 8 * N := by exact_mod_cast ha4.2
  have hS : ∀ y ∈ T.image preimage_coeff, (∀ i, 3 * |y i| ≤ (a : ℤ)) ∧
      cubic_form_a_u_v_w a (y 0) (y 1) (y 2) = cubic_form_a_u_v_w a (preimage_coeff x₀ 0) (preimage_coeff x₀ 1) (preimage_coeff x₀ 2) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h0, h1, h2, h3⟩ := hC N x (h_card_icc x hx)
    obtain ⟨-, -, -, h_fourth_result⟩ := hC N x₀ (h_card_icc x₀ hx₀)
    simp only [(hT x hx).2.1, (hT x hx).2.2] at h0 h1 h2 h3
    simp only [(hT x₀ hx₀).2.1, (hT x₀ hx₀).2.2] at h_fourth_result
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simpa [preimage_coeff] using h0
      · simpa [preimage_coeff] using h1
      · simpa [preimage_coeff] using h2
    · have e : 3 * cubic_form_a_u_v_w a (preimage_coeff x 0) (preimage_coeff x 1) (preimage_coeff x 2) =
          3 * cubic_form_a_u_v_w a (preimage_coeff x₀ 0) (preimage_coeff x₀ 1) (preimage_coeff x₀ 2) := by
        simp only [cubic_form_a_u_v_w, preimage_coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination h3 - h_fourth_result
      exact mul_left_cancel₀ three_ne_zero e
  have hcard := bounded_triple_cardinality_sum_over_divisors K hK (2 * n + 1) a imaginary_part_inequality _ (T.image preimage_coeff) hS
  rw [Finset.card_image_of_injOn (four_to_three_map_injective_on_sum_set a T fun x hx => (hT x hx).2.1)] at hcard
  have he : (1 / (((2 * n + 1 : ℕ) : ℝ) + 1) : ℝ) = 1 / (2 * n + 2) := by push_cast; ring
  rw [he] at hcard
  have h_a_pos : (0 : ℝ) < a := Nat.cast_pos.mpr imaginary_part_inequality
  have house_pow_le_pow_house : (a : ℝ) ^ (1 / (2 * n + 2) : ℝ) * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ) =
      (a : ℝ) ^ (1 / (n + 1) : ℝ) := by
    rw [← Real.rpow_add h_a_pos]
    congr 1
    field_simp
    ring
  calc (T.card : ℝ) ≤ a.divisors.card * (K (2 * n + 1) * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ)) := hcard
    _ ≤ (divisor_bound_exponent_pair_correlation_hypotheses n * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ)) * (K (2 * n + 1) * (a : ℝ) ^ (1 / (2 * n + 2) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hD n a imaginary_part_inequality) (by positivity)
    _ = divisor_bound_exponent_pair_correlation_hypotheses n * K (2 * n + 1) * (a : ℝ) ^ (1 / (n + 1) : ℝ) := by rw [← house_pow_le_pow_house]; ring
    _ ≤ divisor_bound_exponent_pair_correlation_hypotheses n * K (2 * n + 1) * (8 * (N : ℝ) ^ (1 / (n + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left (power_bound_by_constant a N n haN) (by positivity)
    _ = ((8 * divisor_bound_exponent_pair_correlation_hypotheses n * K (2 * n + 1) : ℕ) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by push_cast; ring

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
