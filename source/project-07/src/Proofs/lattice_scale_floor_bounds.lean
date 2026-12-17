module
public import Proofs.diophantine_height_bounds

public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds

private def log_norm_floor (R : ℝ) (z : ℂ) : ℕ := ⌊Real.log ‖z‖ + R⌋₊

private def lattice_scale_factor (R θ : ℝ) (z : ℂ) : ℝ := θ * Real.exp (log_norm_floor R z - R) / 2

private def source_lookup (R θ : ℝ) (z : ℂ) : ℕ × ℕ × ℕ :=
  (log_norm_floor R z, ⌊z.re / lattice_scale_factor R θ z + 6 / θ⌋₊, ⌊z.im / lattice_scale_factor R θ z + 6 / θ⌋₊)

private lemma log_norm_floor_bounds {R : ℝ} {z : ℂ} (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    Real.exp (log_norm_floor R z - R) ≤ ‖z‖ ∧ ‖z‖ < 3 * Real.exp (log_norm_floor R z - R) ∧
      log_norm_floor R z ≤ ⌊2 * R⌋₊ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨h1, h2⟩ := abs_le.mp hR
  have h0 : 0 ≤ Real.log ‖z‖ + R := by linarith
  have hlo : (log_norm_floor R z : ℝ) ≤ Real.log ‖z‖ + R := Nat.floor_le h0
  have hhi : Real.log ‖z‖ + R < log_norm_floor R z + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_, Nat.floor_le_floor (by linarith)⟩
  · calc Real.exp (log_norm_floor R z - R) ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr (by linarith)
      _ = ‖z‖ := Real.exp_log hn
  · calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hn).symm
      _ < Real.exp (log_norm_floor R z - R + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ = Real.exp (log_norm_floor R z - R) * Real.exp 1 := Real.exp_add _ _
      _ ≤ Real.exp (log_norm_floor R z - R) * 3 := by
          gcongr; exact Real.exp_one_lt_d9.le.trans (by norm_num)
      _ = 3 * Real.exp (log_norm_floor R z - R) := mul_comm _ _

private lemma scaled_ratio_range {θ E x : ℝ} (hθ : 0 < θ) (hE : 0 < E) (hx : |x| < 3 * E) :
    0 ≤ x / (θ * E / 2) + 6 / θ ∧ x / (θ * E / 2) + 6 / θ ≤ 12 / θ := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have key : x / (θ * E / 2) + 6 / θ = (2 * x + 6 * E) / (θ * E) := by field_simp
  rw [key]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) hθ]
  nlinarith

private lemma floor_eq_implies_close_diophantine_counting_height_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) :
    |x - y| < 1 := by
  have a1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have a2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have exponential_size_bound : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have product_le_exponential : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have e : (⌊x⌋₊ : ℝ) = ⌊y⌋₊ := by rw [h]
  rw [abs_lt]
  constructor <;> linarith

private lemma scaled_floor_eq_implies_close {s c x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x / s + c) (hy : 0 ≤ y / s + c)
    (h : ⌊x / s + c⌋₊ = ⌊y / s + c⌋₊) : |x - y| < s := by
  have := floor_eq_implies_close_diophantine_counting_height_bounds hx hy h
  rw [show x / s + c - (y / s + c) = (x - y) / s by ring, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

private lemma lattice_coords_bounded {R θ : ℝ} {z : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (hR : |Real.log ‖z‖| ≤ R) :
    (0 ≤ z.re / lattice_scale_factor R θ z + 6 / θ ∧ z.re / lattice_scale_factor R θ z + 6 / θ ≤ 12 / θ) ∧
      (0 ≤ z.im / lattice_scale_factor R θ z + 6 / θ ∧ z.im / lattice_scale_factor R θ z + 6 / θ ≤ 12 / θ) := by
  obtain ⟨-, h2, -⟩ := log_norm_floor_bounds hz hR
  have hE := Real.exp_pos (log_norm_floor R z - R)
  exact ⟨scaled_ratio_range hθ hE ((Complex.abs_re_le_norm z).trans_lt h2),
    scaled_ratio_range hθ hE ((Complex.abs_im_le_norm z).trans_lt h2)⟩

private lemma same_lattice_index_close {R θ : ℝ} {z w : ℂ} (hθ : 0 < θ) (hz : z ≠ 0) (h_coord : |Real.log ‖z‖| ≤ R)
    (hw : w ≠ 0) (h_partial_choice : |Real.log ‖w‖| ≤ R) (h : source_lookup R θ z = source_lookup R θ w) : ‖z - w‖ ≤ θ * ‖z‖ := by
  simp only [source_lookup, Prod.mk.injEq] at h
  obtain ⟨hj, hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ := h
  have depth_bound_hypothesis : lattice_scale_factor R θ w = lattice_scale_factor R θ z := by simp only [lattice_scale_factor, hj]
  rw [depth_bound_hypothesis] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  obtain ⟨⟨coordinate_satisfies_H, -⟩, hz2, -⟩ := lattice_coords_bounded (R := R) hθ hz h_coord
  obtain ⟨⟨hw1, -⟩, exists_lift_with_decomposition, -⟩ := lattice_coords_bounded (R := R) hθ hw h_partial_choice
  rw [depth_bound_hypothesis] at hw1 exists_lift_with_decomposition
  have hE := Real.exp_pos (log_norm_floor R z - R)
  have hs : 0 < lattice_scale_factor R θ z := by unfold lattice_scale_factor; positivity
  have real_part_complex_deriv_chain := scaled_floor_eq_implies_close hs coordinate_satisfies_H hw1 hasFDeriv_re_of_hasDerivAt
  have dim := scaled_floor_eq_implies_close hs hz2 exists_lift_with_decomposition hasFDeriv_im_of_hasDerivAt
  have ideal_restriction_norm_bound := (log_norm_floor_bounds hz h_coord).1
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * lattice_scale_factor R θ z := by rw [Complex.sub_re, Complex.sub_im]; linarith
    _ = θ * Real.exp (log_norm_floor R z - R) := by unfold lattice_scale_factor; ring
    _ ≤ θ * ‖z‖ := by gcongr

theorem canonical_chain : pair_with_step_bound := by
  intro α T f R θ M hR hθ h_theta_le_bound hT hM
  classical
  have h_zero_locus_prop : T.image (fun a => source_lookup R θ (f a)) ⊆
      Finset.range (⌊2 * R⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) ×ˢ Finset.range (⌊12 / θ⌋₊ + 1) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨kernel_nonzero, nonvanishing_log_representation⟩ := hT a ha
    obtain ⟨⟨-, h1⟩, -, h2⟩ := lattice_coords_bounded (R := R) hθ kernel_nonzero nonvanishing_log_representation
    simp only [source_lookup, Finset.mem_product, Finset.mem_range, Nat.lt_add_one_iff]
    exact ⟨(log_norm_floor_bounds kernel_nonzero nonvanishing_log_representation).2.2, Nat.floor_le_floor h1, Nat.floor_le_floor h2⟩
  have hcard : T.card ≤ M * ((⌊2 * R⌋₊ + 1) * ((⌊12 / θ⌋₊ + 1) * (⌊12 / θ⌋₊ + 1))) := by
    calc T.card ≤ M * (T.image (fun a => source_lookup R θ (f a))).card := by
          refine Finset.card_le_mul_card_image T M fun c _ => hM _ (Finset.filter_subset _ _) ?_
          intro a ha b hb
          obtain ⟨h_12, hac⟩ := Finset.mem_filter.mp ha
          obtain ⟨h_ball_bound_2, hbc⟩ := Finset.mem_filter.mp hb
          exact same_lattice_index_close hθ (hT a h_12).1 (hT a h_12).2 (hT b h_ball_bound_2).1 (hT b h_ball_bound_2).2 (hac.trans hbc.symm)
      _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_le_card h_zero_locus_prop).trans (by simp [Finset.card_product]))
  have hA : ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * R := by
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * R by linarith)]
  have hB : ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) ≤ 13 / θ := by
    have h1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 12 / θ by positivity)
    have e : 13 / θ = 12 / θ + 1 / θ := by ring
    linarith
  have hB0 : (0 : ℝ) ≤ ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (T.card : ℝ) ≤ M * (((⌊2 * R⌋₊ + 1 : ℕ) : ℝ) * (((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ) * ((⌊12 / θ⌋₊ + 1 : ℕ) : ℝ))) := by
        exact_mod_cast hcard
    _ ≤ M * (3 * R * (13 / θ * (13 / θ))) := by gcongr
    _ = 169 * 3 * R / θ ^ 2 * M := by ring
    _ ≤ 10 ^ 4 * R / θ ^ 2 * M := by gcongr; norm_num

end valuation_height_bounds_4.diophantine_counting_height_bounds
