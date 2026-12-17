module

public import Proofs.step_function_infimum

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations.integer_valued_step_convolution
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {z z' : step_function_structure_entropy_decomposition_determinant L}

def step_is_integer_valued (z : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

theorem step_is_integer_valued.exists_bounded (h : step_is_integer_valued z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    bounded_support_step z R where
  low a ha := top_unique (low.ge.trans (z.anti ha))
  high a ha := by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans high.le)

theorem step_is_integer_valued.sup_inf_formula (h : step_is_integer_valued z) (h' : step_is_integer_valued z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a : ℝ) (inf_le_inf_left _ ?_))
  · have : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉ := by
      have := Int.ceil_add_le (c - a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h' (c - a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h' (c - a), Int.ceil_sub_intCast]

theorem step_is_integer_valued.add_step (h : step_is_integer_valued z) (h' : step_is_integer_valued z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  rw [step_function_structure_entropy_decomposition_determinant.add_step]
  simp only [h.sup_inf_formula h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ) - 1 < c by linarith [Int.ceil_lt_add_one c])
    have T_r_determine_point : ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [T_r_determine_point])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)

theorem step_is_integer_valued.box (h : step_is_integer_valued z) (h' : step_is_integer_valued z') : step_is_integer_valued (z ⊞₂ z') := fun c => by
  rw [h.add_step h', h.add_step h', Int.ceil_intCast]

theorem add_support_bound {R R' : ℝ} (h : bounded_support_step z R) (h' : bounded_support_step z' R') : bounded_support_step (z ⊞₂ z') (R + R') where
  low c hc := by
    have := step_infimum_bounded_by_sum_step z z' (-R) (c + R)
    rwa [h.low _ le_rfl, h'.low _ (by linarith), inf_idem, top_le_iff, show -R + (c + R) = c by ring] at this
  high c hc := by
    obtain ⟨c', low, high⟩ := exists_between hc
    rw [step_function_structure_entropy_decomposition_determinant.add_step]
    refine bot_unique (iInf₂_le_of_le c' high (iSup_le fun a => ?_))
    rcases le_or_gt a R with ha | ha
    · rw [h'.high _ (by linarith), inf_bot_eq]
    · rw [h.high _ ha, bot_inf_eq]

private theorem ceil_div_nat_eq_ceil_div_real (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k * n)

theorem step_is_integer_valued.zero_2 : step_is_integer_valued (0 : step_function_structure_entropy_decomposition_determinant L) := fun a => by
  simp only [zero_step_eq_ite, Int.cast_nonpos, Int.ceil_nonpos]

theorem step_is_integer_valued.smul (h : step_is_integer_valued z) (n : ℕ) : step_is_integer_valued ((n : ℝ≥0) • z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]
    exact step_is_integer_valued.zero_2
  · intro a
    have ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [smul_step_eq_step_div ne, smul_step_eq_step_div ne, h, h (_ / _), NNReal.coe_natCast, ceil_div_nat_eq_ceil_div_real a hn]

theorem step_is_integer_valued.is_unit_translation (h : step_is_integer_valued z) (q : ℤ) : step_is_integer_valued (z.is_unit_translation q) := fun a => by
  rw [shift_step_eq_translate, shift_step_eq_translate, h, Int.ceil_sub_intCast, Int.cast_sub]

private theorem integral_step_function_as_sum_integer_valued_step_convolution {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : (m - (n + 1 : ℕ) : ℝ) ≤ m - n := by push_cast; linarith
    have cell : EqOn g (fun _ => g (m - n)) (Ioc (m - (n + 1 : ℕ) : ℝ) (m - n)) := fun a ha => by
      have : ⌈a⌉ = m - n := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      rw [hg a, this, Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m - n)) (int _ _),
      add_comm, intervalIntegral.integral_of_le le, setIntegral_congr_fun measurableSet_Ioc cell,
      ← intervalIntegral.integral_of_le le]
    simp

theorem step_is_integer_valued.pairing_expansion_via_steps (h : step_is_integer_valued z) {R : ℕ} (hR : bounded_support_step z R) (y : step_function_structure_entropy_decomposition_determinant L) :
    inner_product_form z y = -R * y.step_mean + ∑ i ∈ Finset.range (2 * R), inner_product_form (is_unit_of_is_unit_submodule (z.step (R - i))) y := by
  have := integral_step_function_as_sum_integer_valued_step_convolution (g := fun a => inner_product_form (is_unit_of_is_unit_submodule (z.step a)) y) (fun a => by rw [← h a])
    (interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 z y) R (2 * R)
  rw [integration_by_parts_step R.cast_nonneg (hR.low _ le_rfl) hR.high, ← Int.cast_natCast R, ← this]
  congr 2
  push_cast
  ring

theorem step_is_integer_valued.meet_sum_expansion (h : step_is_integer_valued z) {R : ℕ} (hR : bounded_support_step z R) (S : L) :
    inner_product_form (is_unit_of_is_unit_submodule S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  simp only [dist_symm_normed_cone_structure (is_unit_of_is_unit_submodule S), h.pairing_expansion_via_steps hR, mass_of_L_eq_val, pairing_of_L_eq_inf_val, inf_comm S]
  ring

theorem step_is_integer_valued.F_image_has_zero_mean (h : step_is_integer_valued z) {R : ℕ} (hR : bounded_support_step z R) :
    z.step_mean + R * top_val L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa only [inner_top_eq, top_inf_eq, top_val] using h.meet_sum_expansion hR ⊤

private theorem double_sum_min_reindex (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row : ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift : ∑ i ∈ Finset.range n, (2 * ((n + 1 : ℕ) - i : ℝ) - 1) * f i =
        ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i + 2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring

theorem step_is_integer_valued.rep_norm_squared (h : step_is_integer_valued z) {R : ℕ} (hR : bounded_support_step z R) :
    norm_from_origin z ^ 2 = R ^ 2 * top_val L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have meet : ∀ i k : ℕ, z.step (R - i) ⊓ z.step (R - k) = z.step (R - (min i k : ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have approximating_set : ∀ i : ℕ, inner_product_form (is_unit_of_is_unit_submodule (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - (min i k : ℕ))) - R * val (z.step (R - i)) := fun i => by
    simp only [← meet, ← h.meet_sum_expansion hR, add_sub_cancel_right]
  have split : ∑ i ∈ Finset.range (2 * R), (2 * ((2 * R : ℕ) - i : ℝ) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← dist_self_eq_norm_sq, h.pairing_expansion_via_steps hR]
  simp only [approximating_set, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [double_sum_min_reindex fun i => val (z.step (R - i)), split, ← h.F_image_has_zero_mean hR]
  ring

end entropy_decomposition_determinant.matrix_step_filtration_foundations.integer_valued_step_convolution
