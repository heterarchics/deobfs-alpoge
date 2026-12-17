import Proofs.flat_one_index_poly

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.One.flat_one_key_inequalities
open NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module bounded_height_framework.height_bound_framework bounded_height_framework.height_bound_framework.step_case

private theorem nat_subtraction_real_le (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast le_tsub_add

private theorem two_sided_bound_flat_one_key_inequalities {r : ℕ} (f : combinatorial_data_structure r) (s l m : ℕ) :
    (spectral_decomposition_core m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + (m + 1)) ≤ f.modified_energy_functional s l m ∧
      (f.modified_energy_functional s l m : ℝ) ≤ spectral_decomposition_core m * (f.e * l) := by
  constructor
  · have h₁ := nat_subtraction_real_le (spectral_decomposition_core m * ((f.e - 1) * l - s * f.e)) (f.e + m + 1)
    have h₂ := nat_subtraction_real_le ((f.e - 1) * l) (s * f.e)
    have h₃ := mul_le_mul_of_nonneg_right (nat_subtraction_real_le f.e 1) (Nat.cast_nonneg (α := ℝ) l)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one] at h₁
    rw [Nat.cast_mul, Nat.cast_mul] at h₂
    rw [Nat.cast_one] at h₃
    have h₄ := mul_le_mul_of_nonneg_left ((sub_le_sub_right h₃ ((s : ℝ) * f.e)).trans h₂) (Nat.cast_nonneg (α := ℝ) (spectral_decomposition_core m))
    unfold combinatorial_data_structure.modified_energy_functional
    linarith
  · exact_mod_cast (Nat.sub_le _ _).trans
      (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))))

private theorem e_at_least_one {r : ℕ} (hr : 1 ≤ r) (f : combinatorial_data_structure r) : 1 ≤ f.e := by
  obtain ⟨j, _ | i⟩ := f
  · exact hr
  · exact Nat.le_add_left _ _

private theorem key_inequality_T_l_o_le_g_y {T r l n o y g : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (hr : 1 ≤ r) (hl₀ : 0 ≤ l) (hl : l ≤ 83 * r)
    (hy : 0 ≤ y) (h₁ : r * y ≤ o) (h₂ : o ≤ r * y + r) (h₃ : r ^ 2 ≤ o) (hg : T * ((r - 1) * l - 61 * r) - (r + n) ≤ g) :
    T * (l - 228) * o ≤ g * y := by
  have hyo : y ≤ o := by nlinarith
  have a₁ : l * o ≤ l * (r * y) + 83 * o := by nlinarith [mul_le_mul_of_nonneg_left h₂ hl₀]
  have a₂ : l * y ≤ 83 * o := by nlinarith [mul_le_mul_of_nonneg_right hl hy]
  have a₃ : (r + n) * y ≤ T * o := by nlinarith [mul_le_mul_of_nonneg_left hyo hn, mul_le_mul_of_nonneg_right hT (hy.trans hyo)]
  have a₄ : T * ((l - 227) * o) ≤ T * (((r - 1) * l - 61 * r) * y) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hg hy]

private theorem simplified_lower_bound_for_g {T l n o g : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (ho : 1 ≤ o)
    (hg : T * ((o - 1) * l - 61 * o) - (o + n) ≤ g) : T * (l - 228) * o - T * l ≤ g := by
  have a₁ := mul_le_mul_of_nonneg_right hT (zero_le_one.trans ho)
  have a₂ := mul_le_mul_of_nonneg_left ho hn
  linarith

private theorem two_sided_bound_with_absolute_value {T r l n g x C : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (hr : 1 ≤ r) (hl₀ : 228 ≤ l)
    (hl : l ≤ 83 * r) (hx : 0 ≤ x) (hC : 0 ≤ C) (lo : T * ((r - 1) * l - 61 * r) - (r + n) ≤ g) (hi : g ≤ T * (r * l)) :
    T * (l - 228) * x - 2 * r * C ≤ g * x / r - 2 * r * C ∧ |g * x / r - 2 * r * C| ≤ T * l * x + 2 * r * C := by
  have r₀ : 0 < r := by linarith
  have T₀ : 0 ≤ T := by linarith
  have a₁ : T * (l - 228) * x ≤ g * x / r := by
    rw [le_div_iff₀ r₀, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hx
    linarith [mul_le_mul_of_nonneg_right hT r₀.le, mul_le_mul_of_nonneg_left hl T₀, mul_le_mul_of_nonneg_left hr hn]
  have a₂ : g * x / r ≤ T * l * x := by
    rw [div_le_iff₀ r₀, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hx
  have a₃ : 0 ≤ T * (l - 228) * x := mul_nonneg (mul_nonneg T₀ (by linarith)) hx
  have a₄ : 0 ≤ r * C := by positivity
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

private theorem size_le_iff {T r l n C k θ : ℝ} (hT : 0 ≤ T) (hr : 1 ≤ r) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hC : C = T * (n * (2 * (l + 61)))) (hk : 20 * r ^ 2 * C ≤ k) (hθ : 1 ≤ θ) : T * l * (3 * θ) + 2 * r * C ≤ k * θ := by
  have c₁ : T * l ≤ C := hC ▸ mul_le_mul_of_nonneg_left (by nlinarith) hT
  have c₀ : 0 ≤ C := (mul_nonneg hT hl).trans c₁
  have c₂ := mul_le_mul_of_nonneg_right (show 3 + 2 * r ≤ 20 * r ^ 2 by nlinarith) c₀
  linarith [mul_le_mul_of_nonneg_right (c₂.trans hk) (zero_le_one.trans hθ),
    mul_le_mul_of_nonneg_right c₁ (zero_le_one.trans hθ), mul_le_mul_of_nonneg_left hθ (show 0 ≤ r * C by positivity)]

private theorem error_term_def {u r l n h ν N L : ℝ} (hu : 1 ≤ u) (hr : r = 18 * u) (hl : l = 1488 * u) (hn : 0 ≤ n)
    (hL : 4 * L ≤ ν) (hν : r ≤ ν) (size : r * (r ^ 2 + n) * ν ≤ h) (hN : N ≤ (1 - 1 / u) * h) :
    (2 * (l + 61) + 1) * (h + ν) ≤
      (l - 228) * (3 * h - 20) - l * N - (n * (2 * (l + 61)) + l * r ^ 2) * L - 2 * r * (n * (2 * (l + 61))) := by
  have r₀ : 18 ≤ r := by linarith
  have w_measure : 0 ≤ ν := by linarith
  have l₁ : l + 61 ≤ 87 * r := by linarith
  have b₀ : 0 ≤ r * n * ν := by positivity
  have b₁ : 0 ≤ r ^ 3 * ν := by positivity
  have b₂ : r ^ 3 * ν + r * n * ν ≤ h := by linarith
  have a₁ : l * N ≤ (l - 1488) * h := by
    have : l * ((1 - 1 / u) * h) = (l - 1488) * h := by
      rw [hl]
      field_simp
    exact (mul_le_mul_of_nonneg_left hN (by linarith)).trans this.le
  have a₂ : (n * (2 * (l + 61)) + l * r ^ 2) * L ≤ 44 * h := by
    have c₁ : n * (2 * (l + 61)) + l * r ^ 2 ≤ 174 * (r * n) + 87 * r ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left l₁ hn, mul_le_mul_of_nonneg_right (show l ≤ 87 * r by linarith) (sq_nonneg r)]
    have c₀ : 0 ≤ n * (2 * (l + 61)) + l * r ^ 2 := by
      have : 0 ≤ l := by linarith
      positivity
    have c₂ := mul_le_mul_of_nonneg_left (show L ≤ ν / 4 by linarith) c₀
    have c₃ := mul_le_mul_of_nonneg_right c₁ (show 0 ≤ ν / 4 by linarith)
    linarith
  have a₃ : 2 * r * (n * (2 * (l + 61))) ≤ 348 * h := by
    have c₁ := mul_le_mul_of_nonneg_left (show l + 61 ≤ 87 * ν by linarith) (show 0 ≤ r * n by positivity)
    linarith
  have a₄ : 324 * (r * ν) ≤ h := by
    have c₁ := mul_le_mul_of_nonneg_right (show 324 ≤ r ^ 2 by nlinarith) (show 0 ≤ r * ν by positivity)
    linarith
  have a₅ : (2 * (l + 61) + 1) * ν ≤ 175 * (r * ν) := by
    have c₁ := mul_le_mul_of_nonneg_right (show 2 * (l + 61) + 1 ≤ 175 * r by linarith) w_measure
    linarith
  have a₆ : 18 * r ≤ r * ν := by nlinarith
  linarith

theorem order_bound_by_exponential_number_field (t : ℕ) (F : Type) [Field F] [NumberField F] : (digit_weight t : ℝ) ≤ m3_bound_coefficient (order t) F := by
  have h₁ : digit_weight t ≤ order t := by
    have := Nat.lt_pow_self (n := (composite_bound_at_three_flat_one_main t + offset_q_plus_four 3 + 1) / 2) (show 1 < 4 by norm_num)
    have hl : composite_bound_at_three_flat_one_main t = 1488 * (t + 1) := by
      show 6 * (t + 1) * (3 + 1) * (61 + 1) = _
      ring
    unfold order half_power_of_two digit_weight q_t_bound
    omega
  have h₂ : (digit_weight t : ℝ) ≤ (order t : ℝ) ^ 3 := by exact_mod_cast h₁.trans (Nat.le_self_pow three_ne_zero _)
  have h₃ : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
  have h₄ := Real.log_natCast_nonneg (finrank ℚ F)
  have h₅ : (0 : ℝ) ≤ (order t : ℝ) ^ 3 := by positivity
  have h₆ : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + normalized_log_discriminant_algebraic_number_theory_minkowski F := by nlinarith
  unfold m3_bound_coefficient
  nlinarith [mul_le_mul_of_nonneg_left h₆ h₅]

theorem flat_one_main_conclusion {P Q : Type} [Fintype Q] (t : ℕ) {S₀ S : Finset P} (sub : S ⊆ S₀) (o δ y : P → ℕ)
    (cls : P → combinatorial_data_structure (digit_weight t)) (μ : P → ℝ) (j : Q → Fin 3) (mult h_weights : Q → ℝ) {d h ν N L : ℝ} (hμ : ∀ v, 0 ≤ μ v)
    (h_nonzero_conductor : ∀ v, 0 ≤ mult v) (hd : ∑ v, mult v = d) (h_sum_split_2 : ∀ v, 0 ≤ h_weights v)
    (eval_with_bound : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = digit_weight t ∧ y v = o v / digit_weight t ∧ digit_weight t ^ 2 ≤ o v)
    (dropped : ∀ v ∈ S₀, v ∉ S → o v ≤ digit_weight t ^ 2 * δ v)
    (lower : d * (3 * h - 20) ≤ ∑ v ∈ S₀, o v * μ v + ∑ v, mult v * h_weights v)
    (upper : ∑ v ∈ S₀, o v * μ v + ∑ v, mult v * h_weights v ≤ d * (3 * (h + ν)))
    (max_distance : ∑ v ∈ S₀, μ v ≤ d * N) (pair_difference_element : ∑ v ∈ S₀, δ v * μ v ≤ d * L) (hL : 4 * L ≤ ν) (hν : (digit_weight t : ℝ) ≤ ν)
    (size : ratio_def t * ν ≤ h) (hN : N ≤ (1 - 1 / (t + 1)) * h) :
    let g : combinatorial_data_structure (digit_weight t) → ℕ := fun f => f.modified_energy_functional (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t))
    let C : ℕ := bound_m_times_base (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t))
    let V : Q → ℝ := fun v => g (j v, none) * h_weights v / digit_weight t - 2 * digit_weight t * C
    ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * μ v + ∑ v, mult v * |V v| ≤ d * ((frame_degree t : ℝ) ^ 3 * (h + ν)) ∧
      d * (((bound_s_l_m (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) : ℕ) + 4) * (h + ν)) ≤
        ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - (C * δ v : ℕ)) * μ v + ∑ v, mult v * V v := by
  classical
  intro g C V
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t + 1 := ⟨_, rfl⟩
  have u₁ : 1 ≤ u := hu ▸ le_add_of_nonneg_left (Nat.cast_nonneg t)
  have r₁ : 1 ≤ digit_weight t := by unfold digit_weight q_t_bound; omega
  have hr : (digit_weight t : ℝ) = 18 * u := by rw [hu, digit_weight, q_t_bound]; push_cast; ring
  have hl : (composite_bound_at_three_flat_one_main t : ℝ) = 1488 * u := by
    rw [hu, show composite_bound_at_three_flat_one_main t = 6 * (t + 1) * (3 + 1) * (61 + 1) from rfl]; push_cast; ring
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (half_power_of_two 3 (composite_bound_at_three_flat_one_main t) : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = spectral_decomposition_core (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) := ⟨_, rfl⟩
  have n₁ : 1 ≤ n := hn ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h_witness_1_2 : T = 8 * n ^ 2 := by rw [hT, hn, spectral_decomposition_core]; push_cast; ring
  have T₁ : n + 1 ≤ T := by nlinarith
  have h_rho_bound_2 : 4 ≤ T := by nlinarith
  have hs : ((shifted_composite_expr 3 : ℕ) : ℝ) = 61 := by rw [show shifted_composite_expr 3 = 61 from rfl]; norm_num
  have hD : ((bound_s_l_m (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) : ℕ) : ℝ) = T * (2 * (composite_bound_at_three_flat_one_main t + 61)) := by
    rw [bound_s_l_m, hT, ← hs]; push_cast; ring
  have hC : (C : ℝ) = T * (n * (2 * (composite_bound_at_three_flat_one_main t + 61))) := by
    rw [show C = (half_power_of_two 3 (composite_bound_at_three_flat_one_main t) + 1) * bound_s_l_m (shifted_composite_expr 3) (composite_bound_at_three_flat_one_main t) (half_power_of_two 3 (composite_bound_at_three_flat_one_main t)) from rfl,
      Nat.cast_mul, hD, hn]
    push_cast; ring
  have hk : 20 * (digit_weight t : ℝ) ^ 2 * C ≤ frame_degree t := by exact_mod_cast Nat.le_add_right _ _
  have h_ratio_in_oval : (ratio_def t : ℝ) = digit_weight t * (digit_weight t ^ 2 + n) := by rw [ratio_def, order, hn]; push_cast; ring
  have hg : ∀ f, T * (((f.e : ℝ) - 1) * composite_bound_at_three_flat_one_main t - 61 * f.e) - (f.e + n) ≤ g f ∧ (g f : ℝ) ≤ T * (f.e * composite_bound_at_three_flat_one_main t) :=
    fun f => by rw [hT, hn, ← hs]; exact two_sided_bound_flat_one_key_inequalities f _ _ _
  have hg' : ∀ v, T * (((digit_weight t : ℝ) - 1) * composite_bound_at_three_flat_one_main t - 61 * digit_weight t) - (digit_weight t + n) ≤ g (j v, none) ∧
      (g (j v, none) : ℝ) ≤ T * (digit_weight t * composite_bound_at_three_flat_one_main t) := fun v => hg (j v, none)
  have hV : ∀ v, V v = g (j v, none) * h_weights v / digit_weight t - 2 * digit_weight t * C := fun _ => rfl
  have fin : ∀ v ∈ S, T * (composite_bound_at_three_flat_one_main t - 228) * o v - T * composite_bound_at_three_flat_one_main t ≤ ((g (cls v) * y v : ℕ) : ℝ) ∧
      ((g (cls v) * y v : ℕ) : ℝ) ≤ T * composite_bound_at_three_flat_one_main t * o v := fun v frame_derivative_formula => by
    obtain ⟨lo, hi⟩ := hg (cls v)
    have l₀ : (0 : ℝ) ≤ T * composite_bound_at_three_flat_one_main t := by positivity
    rw [Nat.cast_mul]
    rcases eval_with_bound v frame_derivative_formula with ⟨he, hy⟩ | ⟨he, hy, ho⟩
    · have o₁ : (1 : ℝ) ≤ o v := by exact_mod_cast he ▸ e_at_least_one r₁ (cls v)
      rw [he] at lo hi
      rw [hy, Nat.cast_one, mul_one]
      exact ⟨simplified_lower_bound_for_g (zero_le_one.trans n₁) T₁ o₁ lo, by linarith⟩
    · rw [he] at lo hi
      have a₁ : (digit_weight t : ℝ) * y v ≤ o v := by exact_mod_cast hy ▸ Nat.mul_div_le _ _
      have a₂ : (o v : ℝ) ≤ digit_weight t * y v + digit_weight t := by
        exact_mod_cast hy ▸ (Nat.lt_mul_div_succ (o v) r₁).le.trans (Nat.mul_succ _ _).le
      have a₃ := key_inequality_T_l_o_le_g_y (by linarith) T₁ (by linarith) (Nat.cast_nonneg _) (by linarith) (Nat.cast_nonneg _) a₁ a₂
        (by exact_mod_cast ho) lo
      have a₄ := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (y v))
      have a₅ := mul_le_mul_of_nonneg_left a₁ l₀
      exact ⟨by linarith, by linarith⟩
  have drop : ∀ v ∈ S₀, v ∉ S → (o v : ℝ) ≤ digit_weight t ^ 2 * δ v := fun v frame_derivative_formula hv' => by exact_mod_cast dropped v frame_derivative_formula hv'
  rw [hD]
  rw [h_ratio_in_oval] at size
  rw [← hu] at hN
  simp only [Nat.cast_mul C]
  clear_value V C g
  generalize (digit_weight t : ℝ) = r at hr hk hg' hV drop hν size
  generalize (composite_bound_at_three_flat_one_main t : ℝ) = l at hl hC hg' fin ⊢
  have r₀ : 0 < r := by linarith
  have l₀ : 228 ≤ l := by linarith
  have d₀ : 0 ≤ d := hd ▸ Finset.sum_nonneg fun v _ => h_nonzero_conductor v
  have C₀ : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have auxiliary_data_weight_decomposition_proximity : 0 ≤ T * l := by positivity
  have inf : ∀ v, T * (l - 228) * h_weights v - 2 * r * C ≤ V v ∧ |V v| ≤ T * l * h_weights v + 2 * r * C := fun v =>
    hV v ▸ two_sided_bound_with_absolute_value (zero_le_one.trans n₁) T₁ (by linarith) l₀ (by linarith) (h_sum_split_2 v) C₀ (hg' v).1 (hg' v).2
  have w_measure : 0 ≤ ν := r₀.le.trans hν
  have h₀ : 0 ≤ h := le_trans (by positivity) size
  clear hg hg' hV hD h_ratio_in_oval h_witness_1_2 hT hn hs hu
  constructor
  · have s₁ : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * μ v ≤ T * l * ∑ v ∈ S₀, o v * μ v := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun v frame_derivative_formula => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
        mul_nonneg auxiliary_data_weight_decomposition_proximity (mul_nonneg (Nat.cast_nonneg _) (hμ v)))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (fin v frame_derivative_formula).2 (hμ v)
    have s₂ : ∑ v, mult v * |V v| ≤ T * l * ∑ v, mult v * h_weights v + 2 * r * C * d := by
      rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (inf v).2 (h_nonzero_conductor v)]
    have s₃ := mul_le_mul_of_nonneg_left upper auxiliary_data_weight_decomposition_proximity
    have c₁ : (frame_degree t : ℝ) ≤ (frame_degree t : ℝ) ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero _
    have c₂ := size_le_iff (θ := h + ν) (by linarith) (by linarith) (by linarith) n₁ hC (hk.trans c₁) (by linarith)
    linarith [mul_le_mul_of_nonneg_left c₂ d₀]
  · have α₀ : 0 ≤ T * (l - 228) := mul_nonneg (by linarith) (by linarith)
    have β₀ : 0 ≤ C + T * l * r ^ 2 := by positivity
    have s₁ : T * (l - 228) * ∑ v ∈ S₀, o v * μ v - T * l * ∑ v ∈ S₀, μ v - (C + T * l * r ^ 2) * ∑ v ∈ S₀, δ v * μ v ≤
        ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - C * δ v) * μ v := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sdiff sub]
      refine (add_le_add (Finset.sum_nonpos fun v frame_derivative_formula => ?_) (Finset.sum_le_sum fun v frame_derivative_formula => ?_)).trans (zero_add _).le
      · obtain ⟨frame_derivative_formula, hv'⟩ := Finset.mem_sdiff.1 frame_derivative_formula
        have a₁ := mul_le_mul_of_nonneg_left (drop v frame_derivative_formula hv') auxiliary_data_weight_decomposition_proximity
        have a₂ : 0 ≤ T * o v := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have a₃ : (0 : ℝ) ≤ C * δ v := by positivity
        have a₄ : T * (l - 228) * o v - T * l - (C + T * l * r ^ 2) * δ v ≤ 0 := by linarith
        linarith [mul_nonpos_of_nonpos_of_nonneg a₄ (hμ v)]
      · have a₁ : 0 ≤ T * l * r ^ 2 * δ v * μ v := mul_nonneg (by positivity) (hμ v)
        linarith [mul_le_mul_of_nonneg_right (fin v frame_derivative_formula).1 (hμ v)]
    have s₂ : T * (l - 228) * ∑ v, mult v * h_weights v - 2 * r * C * d ≤ ∑ v, mult v * V v := by
      rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (inf v).1 (h_nonzero_conductor v)]
    have s₃ := mul_le_mul_of_nonneg_left lower α₀
    have s₄ := mul_le_mul_of_nonneg_left max_distance auxiliary_data_weight_decomposition_proximity
    have s₅ := mul_le_mul_of_nonneg_left pair_difference_element β₀
    have c₁ := mul_le_mul_of_nonneg_left (error_term_def u₁ hr hl (by linarith) hL hν size hN) (show 0 ≤ T by linarith)
    have c₂ : (T * (2 * (l + 61)) + 4) * (h + ν) ≤
        T * (l - 228) * (3 * h - 20) - T * l * N - (C + T * l * r ^ 2) * L - 2 * r * C := by
      rw [hC]
      linarith [mul_le_mul_of_nonneg_right h_rho_bound_2 (show 0 ≤ h + ν by linarith)]
    linarith [mul_le_mul_of_nonneg_left c₂ d₀]

end bounded_height_framework.Flat.One.flat_one_key_inequalities
