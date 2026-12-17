module
public import Proofs.exponential_eta_beta
public import Proofs.depth_sum_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open additive_combinatorics_sieve.CoefficientData

def m_div_four_minus_one (m : ℕ) : ℕ := m / 4 - 1

def composite_parameter_function (m A k a : ℕ) : ℕ := threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A a) (1 / (2 * k))

def tile_count_sequence (g : Parameters) (L m A k : ℕ) (wd r : ℝ) (commuting_subalgebra_def a i : ℕ) : ℕ :=
  if i < L then composite_parameter_function m A k a
  else if i < commuting_subalgebra_def then
    threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

def depth_ratio (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (four_times_b_plus_one (m_div_four_minus_one m)) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

structure tiling_hypotheses (g : Parameters) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA commuting_subalgebra_def : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  cartan_matrix_positive_definite : 1 ≤ A
  m_le_a : m ≤ A
  L_pos : 1 ≤ L
  h_tiling_bound : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  positivity_entropy_determinant_bounds : 0 < wd
  mem_ultraproduct_valuation_ring_iff : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ commuting_subalgebra_def α ∧ commuting_subalgebra_def α ≤ g.K
  wd_2 : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.beta_times_exponential L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (commuting_subalgebra_def α * g.η)
  low_bound_le_K_component : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma f_m_ge_two {m : ℕ} (hm : 12 ≤ m) : 2 ≤ m_div_four_minus_one m := by
  unfold m_div_four_minus_one; omega

private lemma le_m {m : ℕ} (hm : 12 ≤ m) : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by
  have : four_times_b_plus_one (m_div_four_minus_one m) ≤ m := by unfold four_times_b_plus_one m_div_four_minus_one; omega
  exact_mod_cast this

private lemma ge_one_additive_combinatorics_sieve_2 (B₁ : ℕ) : (1 : ℝ) ≤ four_times_b_plus_one B₁ := by
  have : 1 ≤ four_times_b_plus_one B₁ := by unfold four_times_b_plus_one; omega
  exact_mod_cast this

private lemma nonneg_additive_combinatorics_sieve_3 (B₁ : ℕ) : 0 ≤ six_log_four_b_plus_one B₁ := by
  unfold six_log_four_b_plus_one
  exact mul_nonneg (by norm_num) (Real.log_nonneg (ge_one_additive_combinatorics_sieve_2 B₁))

private lemma nonneg_additive_combinatorics_sieve_4 (B₁ A a : ℕ) : 0 ≤ scaled_depth_param B₁ A a := by
  unfold scaled_depth_param
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (nonneg_additive_combinatorics_sieve_3 B₁)) (Nat.cast_nonneg _)

private lemma monotone_additive_combinatorics_sieve_2 (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    scaled_depth_param B₁ A a ≤ scaled_depth_param B₁ A b := by
  unfold scaled_depth_param
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (nonneg_additive_combinatorics_sieve_3 B₁)

private lemma antitone_in_c_additive_combinatorics_sieve (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    threshold_time B₁ c' μ ≤ threshold_time B₁ c μ := by
  unfold threshold_time count_above_threshold_depth_threshold_counting
  apply max_le_max (le_refl 1)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt hc hi.2⟩

private lemma exp_beta_monotone (g : Parameters) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.h_eta_pos_3.le)) g.beta_pos_x.le

private lemma eq_exp (g : Parameters) (L : ℕ) : g.beta_times_exponential L = g.β * Real.exp (L * g.η) := rfl

private lemma le_additive_combinatorics_sieve_2 (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) y ≤ composite_parameter_function m A k a := by
  unfold composite_parameter_function
  exact (antitone_in_c_additive_combinatorics_sieve _ (monotone_additive_combinatorics_sieve_2 _ _ (Nat.le_succ a)) y).trans
    (clamped_count_antitone_in_mu _ _ hy)

theorem tile_count_antitone_2.tile_count_antitone {g : Parameters} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA commuting_subalgebra_def : ℕ → ℕ}
    (h : tiling_hypotheses g L m A k wd r iA commuting_subalgebra_def) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (tile_count_sequence g L m A k wd (r α) (commuting_subalgebra_def α) a) := by
  have hr : 0 < r α * wd := mul_pos (by linarith [(h.mem_ultraproduct_valuation_ring_iff α hα).1]) h.positivity_entropy_determinant_bounds
  intro i j hij
  simp only [tile_count_sequence]
  by_cases hj : j < L
  · simp only [hj, lt_of_le_of_lt hij hj, ↓reduceIte, le_refl]
  · by_cases j_plus_one_le_t : j < commuting_subalgebra_def α
    · simp only [hj, j_plus_one_le_t, ↓reduceIte]
      by_cases hi : i < L
      · simp only [hi, ↓reduceIte]
        apply le_additive_combinatorics_sieve_2
        refine (h.wd_2 α hα).trans (div_le_div_of_nonneg_right ?_ hr.le)
        rw [eq_exp]
        exact exp_beta_monotone g (by exact_mod_cast (not_lt.mp hj))
      · simp only [hi, lt_of_le_of_lt hij j_plus_one_le_t, ↓reduceIte]
        exact clamped_count_antitone_in_mu _ _
          (div_le_div_of_nonneg_right (exp_beta_monotone g (by exact_mod_cast hij)) hr.le)
    · simp only [hj, j_plus_one_le_t, ↓reduceIte]
      exact Nat.zero_le _

private lemma depth_ratio_bounds {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) y / y ≤
        threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) y ∧
      (threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) y : ℝ) ≤
        depth (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) y / y + 6 := by
  have hB := f_m_ge_two hm
  have h1 := depth_upper_bound_via_clamped_count hB (nonneg_additive_combinatorics_sieve_4 (m_div_four_minus_one m) A (a + 1)) hy
  have h2 := clamped_count_lower_bound_on_depth hB (nonneg_additive_combinatorics_sieve_4 (m_div_four_minus_one m) A (a + 1)) hy
  constructor
  · rw [div_le_iff₀ hy]
    linarith
  · rw [show depth (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) y / y + 6 =
        (depth (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) y + 6 * y) / y by
        rw [add_div, mul_div_assoc, div_self hy.ne', mul_one], le_div_iff₀ hy]
    linarith

def make_tile {g : Parameters} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA commuting_subalgebra_def : ℕ → ℕ}
    (h : tiling_hypotheses g L m A k wd r iA commuting_subalgebra_def) (α a : ℕ) (hα : α < A) : flat_sequence g L where
  amf_construction := tile_count_sequence g L m A k wd (r α) (commuting_subalgebra_def α) a
  anti := tile_count_antitone_2.tile_count_antitone h hα a
  flat := by
    intro i hi
    have := h.L_pos
    unfold tile_count_sequence
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold tile_count_sequence
    split_ifs <;> first | rfl | omega

variable {g : Parameters} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA commuting_subalgebra_def : ℕ → ℕ} (h : tiling_hypotheses g L m A k wd r iA commuting_subalgebra_def)
include h

private lemma lam_sq_times_j_positive {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.beta_times_exponential L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hr0 : 0 < r α := by linarith [(h.mem_ultraproduct_valuation_ring_iff α hα).1]
  have hrw := mul_pos hr0 h.positivity_entropy_determinant_bounds
  have hj : 0 < g.beta_times_exponential L := by
    rw [eq_exp]
    exact mul_pos g.beta_pos_x (Real.exp_pos _)
  exact ⟨hrw, hj.trans_le hμ, (h.wd_2 α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem construction_n_equals_target {α : ℕ} (hα : α < A) (a : ℕ) : (make_tile h α a hα).n = composite_parameter_function m A k a := by
  have := h.L_pos
  show tile_count_sequence g L m A k wd (r α) (commuting_subalgebra_def α) a 0 = _
  unfold tile_count_sequence
  split_ifs <;> first | rfl | omega

theorem counting_function_equals_one {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < commuting_subalgebra_def α) :
    tile_count_sequence g L m A k wd (r α) (commuting_subalgebra_def α) a i = 1 := by
  obtain ⟨h_one_le_pow_10, -, -⟩ := h.tiles α hα
  have norm_inv_two_real_le_one := (h.mem_ultraproduct_valuation_ring_iff α hα).2
  have hr0 : 0 < r α := by linarith [(h.mem_ultraproduct_valuation_ring_iff α hα).1]
  have h_wd_eq := h.positivity_entropy_determinant_bounds
  have hmw := le_m h.m_ge
  have diag_conjugator_low_eigenvalue := (h.low_bound_le_K_component α hα).trans (exp_beta_monotone g (by exact_mod_cast hi : (iA α : ℝ) ≤ i))
  have ik_le_jk_plus_lk : ¬ i < L := by omega
  unfold tile_count_sequence
  simp only [ik_le_jk_plus_lk, hi', ↓reduceIte]
  apply clamped_count_equals_one_large_mu (nonneg_additive_combinatorics_sieve_4 _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 h_wd_eq)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le h_wd_eq.le),
    mul_nonneg (sub_nonneg.2 norm_inv_two_real_le_one) (mul_nonneg h_wd_eq.le (Nat.cast_nonneg (α := ℝ) m))]

theorem bounded_by_2m (a : ℕ) (ha : a < A) : composite_parameter_function m A k a ≤ 2 * m := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := h.k_pos; omega)
  have hμ : (0 : ℝ) < 1 / (2 * (k : ℝ)) := div_pos one_pos (by linarith)
  have hle := power_bound_U_sixty (B₁ := m_div_four_minus_one m) (nonneg_additive_combinatorics_sieve_4 (m_div_four_minus_one m) A a) hμ
  have hmw := le_m h.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (composite_parameter_function m A k a : ℝ) ≤ 2 * m := by
    unfold composite_parameter_function
    linarith
  exact_mod_cast this

theorem measurable_additive_combinatorics_sieve_2 (α a : ℕ) : Measurable (depth_ratio m A wd (r α) a) := by
  have hmono : Monotone (depth (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) (scaled_depth_param (m_div_four_minus_one m) A (a + 1))) :=
    depth_monotone_in_c (by linarith [ge_one_additive_combinatorics_sieve_2 (m_div_four_minus_one m)]) (nonneg_additive_combinatorics_sieve_4 _ _ _)
  have h_linear_map : Measurable fun μ : ℝ => μ / (r α * wd) := measurable_id.div_const _
  exact (hmono.measurable.comp h_linear_map).div h_linear_map

theorem bounds_additive_combinatorics_sieve_2 {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.beta_times_exponential L ≤ μ) :
    0 ≤ depth_ratio m A wd (r α) a μ ∧ depth_ratio m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := lam_sq_times_j_positive h hα hμ
  have norm_inv_two_real_le_one := (h.mem_ultraproduct_valuation_ring_iff α hα).2
  have h_wd_eq := h.positivity_entropy_determinant_bounds
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hmw := le_m h.m_ge
  have ge_one_additive := ge_one_additive_combinatorics_sieve_2 (m_div_four_minus_one m)
  have moller_character_formula : 0 ≤ depth (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) (scaled_depth_param (m_div_four_minus_one m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have h_moller_cond := depth_bound_x (m := (four_times_b_plus_one (m_div_four_minus_one m) : ℝ)) (c := scaled_depth_param (m_div_four_minus_one m) A (a + 1))
    (by linarith) hy
  have exists_orthogonal_nilpotent_element := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ four_times_b_plus_one (m_div_four_minus_one m))
  have sep_poly_cond := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ four_times_b_plus_one (m_div_four_minus_one m))
  unfold depth_ratio
  generalize depth (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) (scaled_depth_param (m_div_four_minus_one m) A (a + 1))
    (μ / (r α * wd)) = D at moller_character_formula h_moller_cond ⊢
  have h_d8_ge_one : D ≤ m / 8 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨div_nonneg moller_character_formula hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_right hmw hy.le, mul_nonneg hm0 hy.le]
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_le_mul h_d8_ge_one (mul_le_mul_of_nonneg_right norm_inv_two_real_le_one h_wd_eq.le) hrw.le
      (by positivity : (0 : ℝ) ≤ m / 8), mul_nonneg hm0 h_wd_eq.le]

theorem monotone_approx_x {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.beta_times_exponential L ≤ μ)
    (hμμ' : μ ≤ μ') : depth_ratio m A wd (r α) a μ' ≤ depth_ratio m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := lam_sq_times_j_positive h hα hμ
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hy' : 0 < μ' / (r α * wd) := div_pos (hμ0.trans_le hμμ') hrw
  have h1 := (depth_ratio_bounds h.m_ge A a hy').1
  have h2 := (depth_ratio_bounds h.m_ge A a hy).2
  have h3 : (threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast clamped_count_antitone_in_mu _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold depth_ratio
  linarith

theorem mu_times_monotone {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.beta_times_exponential L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * depth_ratio m A wd (r α) a μ ≤ μ' * depth_ratio m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := lam_sq_times_j_positive h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * depth_ratio m A wd (r α) a ν =
      r α * wd * depth (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    have := hν.ne'
    have := hrw.ne'
    unfold depth_ratio
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (depth_monotone_in_c (by linarith [ge_one_additive_combinatorics_sieve_2 (m_div_four_minus_one m)])
    (nonneg_additive_combinatorics_sieve_4 _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

theorem upper_bound_by_construction {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.beta_times_exponential L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    depth_ratio m A wd (r α) a μ ≤ (make_tile h α a hα).flat_sequence_weight μ := by
  classical
  obtain ⟨hrw, hμ0, h_nonzero_points_sum⟩ := lam_sq_times_j_positive h hα hμ
  obtain ⟨-, h_mem_subring, hTK⟩ := h.tiles α hα
  have hL := h.L_pos
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hF := (depth_ratio_bounds h.m_ge A a hy).1
  have htop : μ ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) := hμ'.trans_eq (h.top_eq α hα)
  have kernel_witness : g.β < μ := by
    have hypothesis_ref : 0 < (L : ℝ) * g.η := mul_pos (by exact_mod_cast hL) g.h_eta_pos_3
    rw [eq_exp] at hμ
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L : ℝ) * g.η)) g.beta_pos_x.le,
      mul_pos g.beta_pos_x hypothesis_ref]
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := ⟨commuting_subalgebra_def α, htop⟩
  have hspec := Nat.find_spec hex
  have norm_eq_self_2 := Nat.find_min' hex htop
  have exists_orthogonal_nilpotent_element : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = n₀ at hspec norm_eq_self_2 exists_orthogonal_nilpotent_element
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have diag_conjugator_low_eigenvalue : g.β * Real.exp (i₀ * g.η) < μ := not_le.mp (exists_orthogonal_nilpotent_element i₀ (by omega))
  have bound_monotone_exponent : μ ≤ g.β * Real.exp ((i₀ + 1 : ℝ) * g.η) := by exact_mod_cast hspec
  have h_dim_extension : i₀ < g.K := by omega
  have hft : (make_tile h α a hα).flat_sequence_weight μ = (tile_count_sequence g L m A k wd (r α) (commuting_subalgebra_def α) a i₀ : ℝ) := by
    simp only [flat_sequence.flat_sequence_weight, make_tile, not_le.mpr kernel_witness, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · have hmem : μ ∈ g.scaled_indicator i₀ := by
        simp only [Parameters.scaled_indicator, Set.mem_Ioc]
        exact ⟨diag_conjugator_low_eigenvalue, bound_monotone_exponent⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · intro j _ hj
      have hnot : μ ∉ g.scaled_indicator j := by
        intro hm
        simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hm
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := exp_beta_monotone g (by exact_mod_cast (show j + 1 ≤ i₀ by omega) : (j : ℝ) + 1 ≤ i₀)
          linarith [hm.2]
        · have := exp_beta_monotone g (by exact_mod_cast (show i₀ + 1 ≤ j by omega) : (i₀ : ℝ) + 1 ≤ j)
          linarith [hm.1]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr h_dim_extension) hn
  rw [hft]
  unfold depth_ratio
  refine hF.trans ?_
  have hle : threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) A (a + 1)) (μ / (r α * wd)) ≤
      tile_count_sequence g L m A k wd (r α) (commuting_subalgebra_def α) a i₀ := by
    have is_match_at : i₀ < commuting_subalgebra_def α := by omega
    unfold tile_count_sequence
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact le_additive_combinatorics_sieve_2 m A k a h_nonzero_points_sum
    · simp only [hi, is_match_at, ↓reduceIte]
      exact clamped_count_antitone_in_mu _ _ (div_le_div_of_nonneg_right diag_conjugator_low_eigenvalue.le hrw.le)
  exact_mod_cast hle

end additive_combinatorics_sieve
