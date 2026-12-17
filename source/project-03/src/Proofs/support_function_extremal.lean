module

public import Proofs.sin_cos_integral_bounds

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

theorem cyclic_total_variation_bound_support_function_variation_2 (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := total_variation_lower_bound g (Nat.zero_le i)
  have h2 := total_variation_lower_bound g hij
  have h3 := total_variation_lower_bound g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith

def support_function_maximizer_membership (y : V → euclidean_plane) (θ : ℝ) (p : euclidean_plane) : Prop := p ∈ Set.range y ∧ ∀ v, support_function_theta θ (y v) ≤ support_function_theta θ p

omit [Fintype V] [Nonempty V] in
theorem support_function_maximizer_membership.le {y : V → euclidean_plane} {θ θ' : ℝ} {p q : euclidean_plane} (hp : support_function_maximizer_membership y θ p) (hq : support_function_maximizer_membership y θ' q) :
    support_function_theta θ q ≤ support_function_theta θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v

theorem support_function_maximizer_membership.extremal_value_equals_sup {y : V → euclidean_plane} {θ : ℝ} {p : euclidean_plane} (hp : support_function_maximizer_membership y θ p) : support_function_set (Set.range y) θ = support_function_theta θ p :=
  le_antisymm (support_of_range_le_uniform_bound hp.2) (support_function_le_support_function_upper (range_is_bounded y) hp.1 θ)

theorem exists_periodic_extremal_path (y : V → euclidean_plane) : ∃ P : ℝ → euclidean_plane, (∀ θ, support_function_maximizer_membership y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose pick approx_z_exists using fun g : euclidean_plane → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (support_function_theta θ)), fun θ => ⟨⟨_, rfl⟩, approx_z_exists _⟩, ?_⟩
  have : support_function_theta (2 * π) = support_function_theta 0 := by
    funext p
    simp [support_function_theta]
  simp only [this]

private theorem sine_difference_support_function_identity (φ a b : ℝ) (e : euclidean_plane) :
    sin (b - a) * support_function_theta φ e = sin (b - φ) * support_function_theta a e - sin (a - φ) * support_function_theta b e := by
  simp only [support_function_theta, sin_sub]
  ring

omit [Fintype V] [Nonempty V] in
theorem support_function_maximizer_membership.prop_antitone_in_c {y : V → euclidean_plane} {φ a b : ℝ} {p q : euclidean_plane} (hp : support_function_maximizer_membership y a p) (hq : support_function_maximizer_membership y b q) (ha : φ ≤ a) (hab : a < b)
    (hb : b ≤ φ + π) : support_function_theta φ q ≤ support_function_theta φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : support_function_theta a (q - p) ≤ 0 := by rw [sub_support_function_geometry]; linarith [hp.le hq]
  have h4 : 0 ≤ support_function_theta b (q - p) := by rw [sub_support_function_geometry]; linarith [hq.le hp]
  have h5 : sin (b - a) * support_function_theta φ (q - p) ≤ 0 := by
    rw [sine_difference_support_function_identity]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have reduction_coordinate_height_dichotomy := nonpos_of_mul_nonpos_right h5 hpos
  rw [sub_support_function_geometry] at reduction_coordinate_height_dichotomy
  linarith

private def iterate_lift_bounded (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem variation_bound_by_reflection {y : V → euclidean_plane} {P : ℝ → euclidean_plane} (hP : ∀ θ, support_function_maximizer_membership y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |support_function_theta φ (P b) - support_function_theta φ (P a)| ≤
      iterate_lift_bounded (fun θ => support_function_theta φ (P θ)) φ (support_function_set (Set.range y) φ) (support_function_set (Set.range y) (φ + π)) b -
      iterate_lift_bounded (fun θ => support_function_theta φ (P θ)) φ (support_function_set (Set.range y) φ) (support_function_set (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, support_function_theta φ (P θ) ≤ support_function_set (Set.range y) φ := fun θ => support_function_le_support_function_upper (range_is_bounded y) (hP θ).1 φ
  have hm : ∀ θ, -support_function_theta φ (P θ) ≤ support_function_set (Set.range y) (φ + π) := fun θ =>
    shift_pi φ (P θ) ▸ support_function_le_support_function_upper (range_is_bounded y) (hP θ).1 (φ + π)
  have exponential_decay_bound_on_set : b ≤ φ → support_function_theta φ (P a) ≤ support_function_theta φ (P b) := fun h => by
    have := (hP a).prop_antitone_in_c (φ := φ - π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => shift_pi (φ - π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down : φ < a → b ≤ φ + π → support_function_theta φ (P b) ≤ support_function_theta φ (P a) := fun h h' => (hP a).prop_antitone_in_c (hP b) h.le hab h'
  have tower_step_of_pair : φ + π < a → support_function_theta φ (P a) ≤ support_function_theta φ (P b) := fun h => by
    have := (hP a).prop_antitone_in_c (φ := φ + π) (hP b) h.le hab (by linarith [hφ.1])
    rw [shift_pi, shift_pi] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [iterate_lift_bounded]
  by_cases h1 : b ≤ φ
  · have := exponential_decay_bound_on_set h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2 : b ≤ φ + π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := tower_step_of_pair (not_le.1 h4)
    constructor <;> linarith

omit [Nonempty V] in
theorem total_variation_of_extremal_path {y : V → euclidean_plane} {P : ℝ → euclidean_plane} (hP : ∀ θ, support_function_maximizer_membership y θ (P θ)) (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |support_function_theta φ (P (t (i + 1)) - P (t i))| ≤
      2 * (support_function_set (Set.range y) φ + support_function_set (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => 2 * (support_function_set (Set.range y) φ + support_function_set (Set.range y) (φ + π)) -
      ∑ i ∈ range n, |support_function_theta φ (P (t (i + 1)) - P (t i))|) π := fun φ => by
    simp only [shift_pi, abs_neg]
    rw [add_assoc φ, ← two_mul π, support_function_periodic, add_comm (support_function_set _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := iterate_lift_bounded (fun θ => support_function_theta ψ (P θ)) ψ (support_function_set (Set.range y) ψ) (support_function_set (Set.range y) (ψ + π)) with hG
  calc ∑ i ∈ range n, |support_function_theta ψ (P (t (i + 1)) - P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i + 1)) - G (t i)) := sum_le_sum fun i hi => by
        rw [sub_support_function_geometry]
        exact variation_bound_by_reflection hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2 * π) - G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, iterate_lift_bounded]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring

private theorem approximation_by_integral_element_gaussian_theta_transformations {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hq : 0 ≤ θ / (2 * π / n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ / (2 * π / n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem approximation_path_existence (y : V → euclidean_plane) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → euclidean_plane), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |support_function_theta φ (p (i + 1) - p i)| ≤ 2 * (support_function_set (Set.range y) φ + support_function_set (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, support_function_set (Set.range y) θ ≤ support_function_theta θ (p i) + η := by
  obtain ⟨P, hP, hP0⟩ := exists_periodic_extremal_path y
  obtain ⟨R, r_nonneg, hR⟩ := (range_is_bounded y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have multi_index_state_construction : (n : ℝ) * (2 * π / n) = 2 * π := mul_div_cancel₀ _ hn'.ne'
  have h_j_bound_2 : 4 * R * (2 * π / n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i * (2 * π / n)), by simp [multi_index_state_construction, hP0], ?_, fun θ => ?_⟩
  · exact total_variation_of_extremal_path hP hP0 (t := fun i => i * (2 * π / n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) multi_index_state_construction
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have group_convolution_form : ∀ q, support_function_theta θ q = support_function_theta (θ - k • (2 * π)) q := fun q => by
    simp only [support_function_theta, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := approximation_by_integral_element_gaussian_theta_transformations (Nat.cast_pos.1 hn') hk
  have homogeneous_component_preserved_under_move : ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ - k • (2 * π)) (i * (2 * π / n)) ≤ 2 * R * (2 * π / n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, support_of_range_le_uniform_bound fun v => ?_⟩
  have h1 := support_function_lipschitz_in_angle_support_function_geometry_2 (θ - k • (2 * π)) (i * (2 * π / n)) (y v)
  have h2 := support_function_lipschitz_in_angle_support_function_geometry_2 (i * (2 * π / n)) (θ - k • (2 * π)) (P (i * (2 * π / n)))
  rw [dist_comm] at h2
  rw [group_convolution_form, group_convolution_form]
  linarith [(hP (i * (2 * π / n))).2 v, homogeneous_component_preserved_under_move _ ⟨v, rfl⟩, homogeneous_component_preserved_under_move _ (hP (i * (2 * π / n))).1]

end entropy_decomposition_determinant.approximation_lower_bounds.support_function_variation
