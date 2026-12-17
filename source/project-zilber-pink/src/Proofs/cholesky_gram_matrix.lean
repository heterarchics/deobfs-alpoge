import Mathlib

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.analysis_matrix_tools
open Finset Matrix
variable {g : ℕ}

def closure_implies_universe_membership (Y : Fin g → Fin g → ℝ) (i j : Fin g) : ℝ :=
  Y i j - ∑ k ∈ (Iio i).attach, closure_implies_universe_membership Y k i * closure_implies_universe_membership Y k j / closure_implies_universe_membership Y k k
termination_by i
decreasing_by all_goals exact (mem_Iio.1 k.2 : k.1 < i)

theorem alt_pair_fiber_at_most_two (Y : Fin g → Fin g → ℝ) (i j : Fin g) :
    closure_implies_universe_membership Y i j = Y i j - ∑ k ∈ Iio i, closure_implies_universe_membership Y k i * closure_implies_universe_membership Y k j / closure_implies_universe_membership Y k k := by
  rw [closure_implies_universe_membership, sum_attach (Iio i) fun k => closure_implies_universe_membership Y k i * closure_implies_universe_membership Y k j / closure_implies_universe_membership Y k k]

structure good_action_structure (ν : Fin g → Fin g → ℝ) : Prop where
  one : ∀ i, ν i i = 1
  zero : ∀ i j, j < i → ν i j = 0
  le : ∀ i j, |ν i j| ≤ 1

def gram_matrix_analysis_matrix_tools (ν : Fin g → Fin g → ℝ) (d : Fin g → ℝ) (i j : Fin g) : ℝ := ∑ k, d k * ν k i * ν k j

variable {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ}

theorem gram_matrix_symmetric (i j : Fin g) : gram_matrix_analysis_matrix_tools ν d i j = gram_matrix_analysis_matrix_tools ν d j i := sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem gram_matrix_split (h : good_action_structure ν) (i j : Fin g) : gram_matrix_analysis_matrix_tools ν d i j = d i * ν i j + ∑ k ∈ Iio i, d k * ν k i * ν k j := by
  rw [gram_matrix_analysis_matrix_tools, ← sum_subset (subset_univ (insert i (Iio i))) fun k _ hk => ?_, sum_insert (by simp), h.one, mul_one]
  rw [h.zero k i (by simpa [Iio_insert] using hk), mul_zero, zero_mul]

theorem ratio_approximation_bound_analysis_matrix_tools {a b c d x y η : ℝ} (ha : |a - d * x| ≤ η) (hb : |b - d * y| ≤ η) (hc : |c - d * 1| ≤ η)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hd : 0 < d) (hη : η ≤ d / 2) : |a * b / c - d * x * y| ≤ 7 * η := by
  have eta_pos := (abs_nonneg _).trans ha
  have c0 : d / 2 ≤ c := by linarith [(abs_le.1 hc).1]
  have c1 : 0 < c := by linarith
  have m : ∀ u v, |u| ≤ 1 → |v| ≤ η → |d * u * v| ≤ d * η := fun u v hu boolean_component_weight => by
    rw [abs_mul, abs_mul, abs_of_pos hd]
    exact mul_le_mul (mul_le_of_le_one_right hd.le hu) boolean_component_weight (abs_nonneg _) hd.le
  have m1 := abs_le.1 (m _ _ hx hb)
  have double_poly_map := abs_le.1 (m _ _ hy ha)
  have ad_J_is_idempotent_cubed := abs_le.1 (m (x * y) _ ((abs_mul x y).trans_le ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hy)) hc)
  have galois_division_valuation := abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul ha (hb.trans hη) (abs_nonneg _) eta_pos))
  have transfer_integral_closure := mul_le_mul_of_nonneg_left c0 eta_pos
  rw [div_sub' c1.ne', abs_div, abs_of_pos c1, div_le_iff₀ c1, abs_le]
  constructor <;> nlinarith [m1.1, m1.2, double_poly_map.1, double_poly_map.2, ad_J_is_idempotent_cubed.1, ad_J_is_idempotent_cubed.2, galois_division_valuation.1, galois_division_valuation.2]

theorem sum_abs_bound_analysis_matrix_tools (s : Finset (Fin g)) {f : Fin g → ℝ} {η : ℝ} (eta_pos : 0 ≤ η) (h : ∀ k ∈ s, |f k| ≤ η) :
    |∑ k ∈ s, f k| ≤ g * η := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (s.card_le_univ.trans_eq (Fintype.card_fin g))) eta_pos

theorem cholesky_approximation_bound (h : good_action_structure ν) {δ ε : ℝ} (hd : ∀ i, δ ≤ d i) (h0 : 0 < δ) (hε : 0 ≤ ε)
    (hY : ∀ i j, i ≤ j → |Y i j - gram_matrix_analysis_matrix_tools ν d i j| ≤ ε) (hs : (7 * g + 1 : ℝ) ^ g * ε ≤ δ / 2) (i j : Fin g) (hij : i ≤ j) :
    |closure_implies_universe_membership Y i j - d i * ν i j| ≤ (7 * g + 1 : ℝ) ^ g * ε := by
  have a1 : (1 : ℝ) ≤ 7 * g + 1 := by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  have up : ∀ a b : ℕ, a ≤ b → (7 * g + 1 : ℝ) ^ a * ε ≤ (7 * g + 1 : ℝ) ^ b * ε := fun a b hab =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a1 hab) hε
  refine le_trans ?_ (up (i + 1) g i.2)
  induction i using WellFoundedLT.induction generalizing j with
  | ind i ih =>
  have matrix_right_inverse := up 0 i (Nat.zero_le _)
  have matrix_left_inverse := sum_abs_bound_analysis_matrix_tools (Iio i) (η := 7 * ((7 * g + 1 : ℝ) ^ (i : ℕ) * ε))
    (f := fun k => closure_implies_universe_membership Y k i * closure_implies_universe_membership Y k j / closure_implies_universe_membership Y k k - d k * ν k i * ν k j) (by positivity) fun k hk =>
      have hk := mem_Iio.1 hk
      have u := up (k + 1) i hk
      ratio_approximation_bound_analysis_matrix_tools ((ih k hk i hk.le).trans u) ((ih k hk j (hk.le.trans hij)).trans u)
        (by simpa only [h.one] using (ih k hk k le_rfl).trans u) (h.le _ _) (h.le _ _) (h0.trans_le (hd k))
        (((up i g i.2.le).trans hs).trans (by linarith [hd k]))
  have unit_shift_lemma := abs_le.1 (hY i j hij)
  rw [sum_sub_distrib, abs_le] at matrix_left_inverse
  rw [gram_matrix_split h] at unit_shift_lemma
  rw [alt_pair_fiber_at_most_two, pow_succ, abs_le]
  rw [pow_zero] at matrix_right_inverse
  constructor <;> nlinarith [matrix_left_inverse.1, matrix_left_inverse.2, unit_shift_lemma.1, unit_shift_lemma.2]

theorem cholesky_exact (h : good_action_structure ν) (hd : ∀ i, 0 < d i) (hY : ∀ i j, i ≤ j → Y i j = gram_matrix_analysis_matrix_tools ν d i j) (i j : Fin g) (hij : i ≤ j) :
    closure_implies_universe_membership Y i j = d i * ν i j := by
  obtain ⟨k, -, hk⟩ := exists_min_image univ d ⟨i, mem_univ i⟩
  have := cholesky_approximation_bound (Y := Y) h (fun i => hk i (mem_univ i)) (hd k) le_rfl (fun i j hij => by simp [hY i j hij])
    (by linarith [hd k]) i j hij
  rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at this

theorem four_point_cayley_matrix (m : Fin g → ℝ) : m ⬝ᵥ of (gram_matrix_analysis_matrix_tools ν d) *ᵥ m = ∑ k, d k * (∑ j, ν k j * m j) ^ 2 := by
  simp only [dotProduct, mulVec, of_apply, gram_matrix_analysis_matrix_tools, sq, mul_sum, sum_mul]
  rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
  refine (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans ?_)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem conjugate_sandwich_eq_id (h : good_action_structure ν) {m : Fin g → ℝ} {U : ℝ} (upper_sub : 0 ≤ U) {a : Fin g} (hu : ∀ k, a ≤ k → |∑ j, ν k j * m j| ≤ U) :
    |m a| ≤ (g + 1 : ℝ) ^ g * U := by
  have a1 : (1 : ℝ) ≤ g + 1 := by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  have up : ∀ a b : ℕ, a ≤ b → (g + 1 : ℝ) ^ a * U ≤ (g + 1 : ℝ) ^ b * U := fun a b hab =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a1 hab) upper_sub
  refine le_trans ?_ (up (g - (a + 1) + 1) g (by omega))
  induction a using WellFoundedGT.induction with
  | ind a ih =>
  have matrix_right_inverse := up 0 (g - (a + 1)) (Nat.zero_le _)
  have matrix_left_inverse := sum_abs_bound_analysis_matrix_tools (univ.erase a) (η := (g + 1 : ℝ) ^ (g - (a + 1)) * U) (f := fun j => ν a j * m j)
    (by positivity) fun j hj => by
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with l | l
      · rw [h.zero a j l, zero_mul, abs_zero]; positivity
      · have l' : (a : ℕ) < j := l
        exact (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h.le _ _)).trans
          ((ih j l fun k hk => hu k (l.le.trans hk)).trans (up _ _ (by omega))))
  have unit_shift_lemma := hu a le_rfl
  rw [← add_sum_erase _ _ (mem_univ a), h.one, one_mul, abs_le] at unit_shift_lemma
  rw [abs_le] at matrix_left_inverse
  rw [pow_zero] at matrix_right_inverse
  rw [pow_succ, abs_le]
  constructor <;> nlinarith [matrix_left_inverse.1, matrix_left_inverse.2, unit_shift_lemma.1, unit_shift_lemma.2]

structure is_doubling_weight (c : ℝ) (d : Fin g → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  one : ∀ i, 1 ≤ c * d i
  le : ∀ k i, k ≤ i → d k ≤ c * d i

theorem gram_diagonal_lower_bound (h : good_action_structure ν) (hd : ∀ i, 0 < d i) (i : Fin g) : d i ≤ gram_matrix_analysis_matrix_tools ν d i i := by
  rw [gram_matrix_split h, h.one, mul_one]
  exact le_add_of_nonneg_right (sum_nonneg fun k _ => by rw [mul_assoc]; exact mul_nonneg (hd k).le (mul_self_nonneg _))

theorem matrix_entry_bound_analysis_matrix_tools (h : good_action_structure ν) {c : ℝ} (hd : is_doubling_weight c d) (i j : Fin g) : |gram_matrix_analysis_matrix_tools ν d i j| ≤ g * (c * d i) :=
  sum_abs_bound_analysis_matrix_tools univ (zero_le_one.trans (hd.one i)) fun k _ => by
    rcases le_or_gt k i with l | l
    · rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (hd.pos k)]
      exact (mul_le_of_le_one_right (hd.pos k).le ((mul_le_of_le_one_left (abs_nonneg _) (h.le _ _)).trans (h.le _ _))).trans (hd.le k i l)
    · rw [h.zero k i l, mul_zero, zero_mul, abs_zero]; exact zero_le_one.trans (hd.one i)

theorem le_iff_gen_mem (h : good_action_structure ν) {c : ℝ} (c0 : 0 ≤ c) (hd : is_doubling_weight c d) (m : Fin g → ℝ) (i : Fin g) :
    d i * m i ^ 2 ≤ ((g + 1 : ℝ) ^ g) ^ 2 * c * (m ⬝ᵥ of (gram_matrix_analysis_matrix_tools ν d) *ᵥ m) := by
  rw [four_point_cayley_matrix]
  have p : ∀ k ∈ univ, 0 ≤ d k * (∑ j, ν k j * m j) ^ 2 := fun k _ => mul_nonneg (hd.pos k).le (sq_nonneg _)
  have q := sum_nonneg p
  have s := fun k => single_le_sum p (mem_univ k)
  generalize ∑ k, d k * (∑ j, ν k j * m j) ^ 2 = Q at q s ⊢
  have d0 := hd.pos i
  have k := conjugate_sandwich_eq_id h (Real.sqrt_nonneg (c * Q / d i)) (a := i) (m := m) fun k hk => Real.abs_le_sqrt (by
    rw [le_div_iff₀ d0]
    nlinarith [mul_le_mul_of_nonneg_left (s k) c0, mul_le_mul_of_nonneg_left (hd.le i k hk) (sq_nonneg (∑ j, ν k j * m j))])
  have matrix_left_inverse := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ d0] at matrix_left_inverse
  linarith

theorem Z_satisfies_relation (h : good_action_structure ν) {c N : ℝ} (c1 : 1 ≤ c) (hd : is_doubling_weight c d) (hN : 4 * ((g + 1 : ℝ) ^ (g + 1) * c) ^ 2 ≤ N)
    (hY : ∀ i j, |Y i j - gram_matrix_analysis_matrix_tools ν d i j| ≤ 1 / N ^ 3) : (∀ i, d i ≤ 2 * Y i i) ∧ (∀ i, 1 < N * Y i i) ∧
      (∀ i j, |Y i j| < N * Y i i) ∧ ∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, Y i i * m i ^ 2 < N * (m ⬝ᵥ of Y *ᵥ m) := by
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have A1 : (1 : ℝ) ≤ (g + 1) ^ g := one_le_pow₀ (by linarith)
  rw [pow_succ _ g, mul_assoc _ _ c] at hN
  have dl := le_iff_gen_mem h (zero_le_one.trans c1) hd
  generalize (g + 1 : ℝ) ^ g = A at A1 hN dl
  have germ_valuation_axioms : 1 ≤ (g + 1) * c := by nlinarith
  have height_bound_implications : 4 * ((g + 1) * c) ≤ N := by nlinarith [one_le_mul_of_one_le_of_one_le A1 germ_valuation_axioms, le_mul_of_one_le_left (zero_le_one.trans germ_valuation_axioms) A1]
  have triangular_action_conditions : 0 < N := by linarith
  have r1 : N ^ 3 * (1 / N ^ 3) = 1 := mul_one_div_cancel (by positivity)
  have height_zero_real : 0 < 1 / N ^ 3 := by positivity
  generalize 1 / N ^ 3 = ρ at hY r1 height_zero_real
  have minimum_exponential_sum_implies_zero_derivative : N ^ 2 * ρ ≤ 1 := by nlinarith [mul_pos (pow_pos triangular_action_conditions 2) height_zero_real]
  have r2 : N * ρ ≤ 1 := by nlinarith [mul_pos triangular_action_conditions height_zero_real]
  have cN : 4 * c ≤ N := by nlinarith
  have D4_vec_mul_injective : ∀ i, 4 ≤ N * d i := fun i => by nlinarith [hd.one i, hd.pos i]
  have to_matrix_map : ∀ i, 4 * ρ ≤ d i := fun i => le_of_mul_le_mul_left (by nlinarith [D4_vec_mul_injective i]) triangular_action_conditions
  have one_le_y_x : ∀ i, d i ≤ 2 * Y i i := fun i => by linarith [gram_diagonal_lower_bound h hd.pos i, (abs_le.1 (hY i i)).1, to_matrix_map i]
  have y2 : ∀ i j, |Y i j| ≤ (g + 1) * c * d i := fun i j => by
    have := abs_sub_abs_le_abs_sub (Y i j) (gram_matrix_analysis_matrix_tools ν d i j)
    nlinarith [hY i j, matrix_entry_bound_analysis_matrix_tools h hd i j, to_matrix_map i, hd.pos i, le_mul_of_one_le_left (hd.pos i).le c1]
  refine ⟨one_le_y_x, fun i => by nlinarith [D4_vec_mul_injective i, one_le_y_x i], fun i j => by nlinarith [y2 i j, one_le_y_x i, D4_vec_mul_injective i, hd.pos i], fun m hm => ?_⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hm
  generalize hQ : m ⬝ᵥ of (gram_matrix_analysis_matrix_tools ν d) *ᵥ m = Q
  have dl := fun i => hQ ▸ dl m i
  have Q_nonneg_diagonal : 0 < A ^ 2 * c * Q := (mul_pos (hd.pos a) (sq_pos_of_ne_zero ha)).trans_le (dl a)
  have bad_prime_condition : 0 < Q := (mul_pos_iff_of_pos_left (by positivity)).1 Q_nonneg_diagonal
  generalize hR : A ^ 2 * c * Q = R at dl Q_nonneg_diagonal
  have s1 := (le_abs_self _).trans (sum_abs_bound_analysis_matrix_tools univ (f := fun i => Y i i * m i ^ 2) (η := (g + 1) * c * R) (by positivity)
    fun i _ => by
      rw [abs_mul, abs_sq]
      exact (mul_le_mul_of_nonneg_right (y2 i i) (sq_nonneg _)).trans
        ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (dl i) (zero_le_one.trans germ_valuation_axioms))))
  have m1 : ∀ i, m i ^ 2 ≤ c * R := fun i => by
    nlinarith [mul_le_mul_of_nonneg_right (hd.one i) (sq_nonneg (m i)), mul_le_mul_of_nonneg_left (dl i) (zero_le_one.trans c1)]
  have s2 : |m ⬝ᵥ of Y *ᵥ m - Q| ≤ g * (g * (ρ * (c * R))) := by
    rw [← hQ]
    simp only [dotProduct, mulVec, of_apply, mul_sum, ← sum_sub_distrib]
    refine sum_abs_bound_analysis_matrix_tools _ (by positivity) fun i _ => sum_abs_bound_analysis_matrix_tools _ (by positivity) fun j _ => ?_
    rw [show m i * (Y i j * m j) - m i * (gram_matrix_analysis_matrix_tools ν d i j * m j) = (Y i j - gram_matrix_analysis_matrix_tools ν d i j) * (m i * m j) by ring, abs_mul]
    refine mul_le_mul (hY i j) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) height_zero_real.le <;>
      nlinarith [m1 i, m1 j, sq_nonneg (m i + m j), sq_nonneg (m i - m j)]
  have cancellation_mod_three : 4 * ((g + 1) ^ 2 * (c * R)) ≤ N * Q := by
    rw [← hR]; nlinarith [mul_le_mul_of_nonneg_right hN bad_prime_condition.le]
  have existence_bound_nat_param := mul_le_mul_of_nonneg_left (abs_le.1 s2).1 triangular_action_conditions.le
  have nat_matrix_to_real : 0 < c * R := by positivity
  rw [mul_assoc] at s1
  generalize c * R = T at s1 cancellation_mod_three existence_bound_nat_param nat_matrix_to_real
  have iterated_ack_right_bound := mul_le_mul_of_nonneg_right r2 (show 0 ≤ (g : ℝ) * g * T by positivity)
  nlinarith [mul_nonneg g_at_base nat_matrix_to_real.le, mul_nonneg g_at_base (mul_nonneg g_at_base nat_matrix_to_real.le)]

theorem theta_ratio_finset (g : ℕ) : 4 * ((g + 1) ^ (g + 1) * 4 ^ g) ^ 2 ≤ 2 ^ (g + 4) ^ 2 ∧ (7 * g + 1) ^ g ≤ 2 ^ (g + 4) ^ 2 := by
  have h1 : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have h2 : (g + 1) ^ 2 ≤ 2 ^ (g + 2) := by
    induction g with
    | zero => norm_num
    | succ g ih =>
      have := ih Nat.lt_two_pow_self
      have h3 : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
      rw [pow_add 2 g 2] at this
      rw [show g + 1 + 2 = g + 3 from rfl, pow_add 2 g]
      nlinarith
  constructor
  · calc 4 * ((g + 1) ^ (g + 1) * 4 ^ g) ^ 2 = 2 ^ 2 * (((g + 1) ^ 2) ^ (g + 1) * 2 ^ (4 * g)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm g 2, pow_mul 4, pow_mul 2, mul_comm (g + 1) 2]; norm_num
      _ ≤ 2 ^ 2 * ((2 ^ (g + 2)) ^ (g + 1) * 2 ^ (4 * g)) := by gcongr
      _ ≤ _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by nlinarith)
  · calc (7 * g + 1) ^ g ≤ (2 ^ (g + 3)) ^ g := Nat.pow_le_pow_left (by rw [pow_add]; omega) g
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith)

end approximation_growth_bounds.analysis_matrix_tools
