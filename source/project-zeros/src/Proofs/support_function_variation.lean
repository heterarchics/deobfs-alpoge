module

public import Proofs.trig_integral_bounds

@[expose] public section

open Finset Real
noncomputable section
namespace entropy_decomposition_determinant.approximation_lower_bounds.support_function_variation
open indexed_norm_entropy_fiber indexed_norm_entropy_fiber.support_function_geometry
variable {V : Type} [Fintype V] [Nonempty V]

private theorem total_variation_lower_bound (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem cyclic_total_variation_bound_support_function_variation_3 (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this hj hi (by omega)
  have h1 := total_variation_lower_bound g (Nat.zero_le i)
  have h2 := total_variation_lower_bound g hij
  have h3 := total_variation_lower_bound g hj
  rw [range_zero, sum_empty, sub_zero] at h1
  rw [hn] at h3
  linarith [abs_sub_le (g i) (g 0) (g j), abs_sub_comm (g i) (g j)]

def support_function_maximizer_membership (y : V → euclidean_plane) (θ : ℝ) (p : euclidean_plane) : Prop := p ∈ Set.range y ∧ ∀ v, support_function_theta θ (y v) ≤ support_function_theta θ p

omit [Fintype V] [Nonempty V] in
theorem support_function_maximizer_membership.le {y : V → euclidean_plane} {θ θ' : ℝ} {p q : euclidean_plane} (hp : support_function_maximizer_membership y θ p) (hq : support_function_maximizer_membership y θ' q) :
    support_function_theta θ q ≤ support_function_theta θ p := by
  obtain ⟨v, rfl⟩ := hq.1
  exact hp.2 v

theorem support_function_maximizer_membership.pos_image_theta_eq_pos_s_theta {y : V → euclidean_plane} {θ : ℝ} {p : euclidean_plane} (hp : support_function_maximizer_membership y θ p) :
    support_function_set (Set.range y) θ = support_function_theta θ p := by
  obtain ⟨v, rfl⟩ := hp.1
  exact le_antisymm (support_function_le_of_pointwise_bound hp.2) (support_function_ge_support_point y v θ)

theorem exists_new_index_pair (y : V → euclidean_plane) : ∃ P : ℝ → euclidean_plane, (∀ θ, support_function_maximizer_membership y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose v boolean_component_weight using fun f : euclidean_plane → ℝ => Finite.exists_max (f ∘ y)
  have h : support_function_theta (2 * π) = support_function_theta 0 := by funext p; simp [support_function_theta]
  exact ⟨fun θ => y (v (support_function_theta θ)), fun θ => ⟨⟨_, rfl⟩, boolean_component_weight (support_function_theta θ)⟩, congrArg (y ∘ v) h⟩

omit [Fintype V] [Nonempty V] in
theorem support_function_maximizer_membership.mono_order {y : V → euclidean_plane} {φ a b : ℝ} {p q : euclidean_plane} (hp : support_function_maximizer_membership y a p) (hq : support_function_maximizer_membership y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : support_function_theta φ q ≤ support_function_theta φ p := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hp.le hq
  have h1 := hp.le hq
  have h2 := hq.le hp
  have s1 := sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  have s2 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have main_theorem_chain_2_main_implication_chains : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : sin (b - a) * (support_function_theta φ q - support_function_theta φ p) =
      sin (b - φ) * (support_function_theta a q - support_function_theta a p) - sin (a - φ) * (support_function_theta b q - support_function_theta b p) := by
    simp only [support_function_theta, sin_sub]; ring
  nlinarith [mul_nonneg s2 (sub_nonneg.2 h1), mul_nonneg main_theorem_chain_2_main_implication_chains (sub_nonneg.2 h2)]

private def iterate_i_steps (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem support_function_total_variation_bound {y : V → euclidean_plane} {P : ℝ → euclidean_plane} (hP : ∀ θ, support_function_maximizer_membership y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |support_function_theta φ (P b) - support_function_theta φ (P a)| ≤
      iterate_i_steps (fun θ => support_function_theta φ (P θ)) φ (support_function_set (Set.range y) φ) (support_function_set (Set.range y) (φ + π)) b -
      iterate_i_steps (fun θ => support_function_theta φ (P θ)) φ (support_function_set (Set.range y) φ) (support_function_set (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, support_function_theta φ (P θ) ≤ support_function_set (Set.range y) φ ∧
      -support_function_theta φ (P θ) ≤ support_function_set (Set.range y) (φ + π) := fun θ => by
    obtain ⟨v, boolean_component_weight⟩ := (hP θ).1
    rw [← boolean_component_weight, ← shift_pi]; exact ⟨support_function_ge_support_point y v φ, support_function_ge_support_point y v _⟩
  have hsub : ∀ p, support_function_theta (φ - π) p = -support_function_theta φ p := fun p => by
    have := shift_pi (φ - π) p; rw [sub_add_cancel] at this; linarith
  have exponential_decay_bound_on_set : b ≤ φ → support_function_theta φ (P a) ≤ support_function_theta φ (P b) := fun h => by
    have := support_function_maximizer_membership.mono_order (φ := φ - π) (hP a) (hP b) (by linarith [hφ.2]) hab (by linarith)
    rw [hsub, hsub] at this; linarith
  have down : φ < a → b ≤ φ + π → support_function_theta φ (P b) ≤ support_function_theta φ (P a) := fun h h' =>
    support_function_maximizer_membership.mono_order (hP a) (hP b) h.le hab h'
  have tower_step_of_pair : φ + π < a → support_function_theta φ (P a) ≤ support_function_theta φ (P b) := fun h => by
    have := support_function_maximizer_membership.mono_order (φ := φ + π) (hP a) (hP b) h.le hab (by linarith [hφ.1])
    rw [shift_pi, shift_pi] at this; linarith
  obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := hM a
  obtain ⟨hb1, hb2⟩ := hM b
  simp only [iterate_i_steps]
  rw [abs_le]
  rcases le_or_gt b φ with h1 | h1
  · rw [if_pos h1, if_pos (hab.le.trans h1)]; constructor <;> linarith [exponential_decay_bound_on_set h1]
  rcases le_or_gt a φ with h2 | h2
  · rw [if_neg (not_le.2 h1), if_pos h2]; split_ifs <;> constructor <;> linarith
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
  rcases le_or_gt b (φ + π) with h3 | h3
  · rw [if_pos h3, if_pos (hab.le.trans h3)]; constructor <;> linarith [down h2 h3]
  rw [if_neg (not_le.2 h3)]
  rcases le_or_gt a (φ + π) with h4 | h4
  · rw [if_pos h4]; constructor <;> linarith
  · rw [if_neg (not_le.2 h4)]; constructor <;> linarith [tower_step_of_pair h4]

omit [Nonempty V] in
theorem periodic_path_partition_variation_bound {y : V → euclidean_plane} {P : ℝ → euclidean_plane} (hP : ∀ θ, support_function_maximizer_membership y θ (P θ))
    (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |support_function_theta φ (P (t (i + 1)) - P (t i))| ≤
      2 * (support_function_set (Set.range y) φ + support_function_set (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => ∑ i ∈ range n, |support_function_theta φ (P (t (i + 1)) - P (t i))| -
      2 * (support_function_set (Set.range y) φ + support_function_set (Set.range y) (φ + π))) π := fun φ => by
    simp only [shift_pi, abs_neg, add_assoc, ← two_mul, support_function_of_set_periodic (Set.range y) φ]; ring
  rw [← sub_nonpos]
  obtain ⟨φ, hφ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  refine e.trans_le (sub_nonpos.2 ?_)
  set C := iterate_i_steps (fun θ => support_function_theta φ (P θ)) φ (support_function_set (Set.range y) φ) (support_function_set (Set.range y) (φ + π))
    with hC
  calc _ ≤ ∑ i ∈ range n, (C (t (i + 1)) - C (t i)) := sum_le_sum fun i hi => by
        rw [sub_support_function_geometry]
        exact support_function_total_variation_bound hP hφ (h0 ▸ ht.monotone i.zero_le) (ht i.lt_succ_self)
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = C (t n) - C (t 0) := sum_range_sub (fun i => C (t i)) n
    _ = _ := by
        rw [hn, h0, hC]
        simp only [iterate_i_steps]
        rw [if_neg (show ¬ 2 * π ≤ φ by linarith [hφ.2, pi_pos]),
          if_neg (show ¬ 2 * π ≤ φ + π by linarith [hφ.2]), if_pos hφ.1, hP0]
        ring

private theorem approximation_by_reals {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hα : 0 < 2 * π / n := div_pos two_pi_pos (Nat.cast_pos.2 hn)
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα]
    have : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    linarith [hθ.2]
  have h1 := Nat.floor_le (div_nonneg hθ.1 hα.le)
  have h2 := Nat.lt_floor_add_one (θ / (2 * π / n))
  rw [le_div_iff₀ hα] at h1
  rw [div_lt_iff₀ hα] at h2
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

theorem polygonal_approximation_existence (y : V → euclidean_plane) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → euclidean_plane), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |support_function_theta φ (p (i + 1) - p i)| ≤
      2 * (support_function_set (Set.range y) φ + support_function_set (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, support_function_set (Set.range y) θ ≤ support_function_theta θ (p i) + η := by
  obtain ⟨R, hR, hy⟩ := (range_isBounded y).exists_pos_norm_le
  obtain ⟨P, hP, hP0⟩ := exists_new_index_pair y
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := (div_pos (by positivity) hη).trans hn
  set α := 2 * π / n with adjoin_def
  have hα : 0 < α := div_pos two_pi_pos quadratic_form_real_part_nonnegativity
  have hnα : (n : ℝ) * α = 2 * π := by rw [adjoin_def]; field_simp
  have hR' : 4 * R * α < η := by
    rw [div_lt_iff₀ hη] at hn
    have := congrArg (4 * R * ·) hnα
    nlinarith
  refine ⟨n, fun i => P (i * α), by simp [hnα, hP0], fun φ => ?_, fun θ => ?_⟩
  · exact periodic_path_partition_variation_bound hP hP0 (t := fun i => i * α)
      (fun a b h => mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hα) (by simp) hnα φ
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  obtain ⟨i, hi, hd⟩ := approximation_by_reals (Nat.cast_pos.1 quadratic_form_real_part_nonnegativity) hk
  rw [← adjoin_def] at hd
  have e : ∀ q, support_function_theta θ q = support_function_theta (θ - k • (2 * π)) q := fun q => by
    simp [support_function_theta, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  refine ⟨i, hi, support_function_le_of_pointwise_bound fun v => ?_⟩
  simp only [e]
  have h1 := support_function_lipschitz_in_angle_support_function_geometry_3 (θ - k • (2 * π)) (i * α) (y v)
  have h2 := support_function_lipschitz_in_angle_support_function_geometry_3 (i * α) (θ - k • (2 * π)) (P (i * α))
  rw [dist_comm] at h2
  have h3 := (hP (i * α)).2 v
  have moller_character_formula := dist_nonneg (x := θ - k • (2 * π)) (y := (i : ℝ) * α)
  linarith [mul_le_mul (hy _ ⟨v, rfl⟩) hd moller_character_formula hR.le, mul_le_mul (hy _ (hP (i * α)).1) hd moller_character_formula hR.le]

end entropy_decomposition_determinant.approximation_lower_bounds.support_function_variation
