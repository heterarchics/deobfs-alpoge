module
public import Proofs.step_function_convolution_3

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations.integer_valued_step_convolution
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {z z' : step_function_structure_entropy_decomposition_determinant L}

def step_is_integer_valued (z : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

private theorem ceil_div_ceil_eq (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (Int.ceil_le.2 ((div_le_iff₀ hn').2 ?_)) (Int.ceil_mono (by gcongr; exact Int.le_ceil a))
  have : a ≤ ((⌈a / n⌉ * n : ℤ) : ℝ) := by push_cast; exact (div_le_iff₀ hn').1 (Int.le_ceil _)
  exact_mod_cast Int.ceil_le.2 this

private theorem integral_of_step_function_as_sum {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ∫ a in (m - (n + 1 : ℕ) : ℝ)..(m - n), g a = g (m - n) := by
      rw [intervalIntegral.integral_of_le (by push_cast; linarith),
        setIntegral_congr_fun measurableSet_Ioc (g := fun _ => g (m - n)) fun a ha => ?_]
      · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by push_cast; linarith), smul_eq_mul]
        push_cast; ring
      · obtain ⟨h1, h2⟩ := ha; push_cast at h1
        rw [hg a, Int.ceil_eq_iff.2 (⟨by push_cast; linarith, by push_cast; linarith⟩ :
          ((m - n : ℤ) : ℝ) - 1 < a ∧ a ≤ ((m - n : ℤ) : ℝ))]
        push_cast; rfl
    rw [Finset.sum_range_succ, ← ih, ← step]
    exact (intervalIntegral.integral_add_adjacent_intervals (int _ _) (int _ _)).symm.trans (add_comm _ _)

private theorem double_sum_min_identity_integer_valued_step_convolution (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ i ∈ Finset.range n, f (min i n) = f i := fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have h2 : ∀ k ∈ Finset.range n, f (min n k) = f k := fun k hk => by rw [min_eq_right (Finset.mem_range.1 hk).le]
    have e : ∀ i ∈ Finset.range n,
        (2 * (((n + 1 : ℕ) : ℝ) - i) - 1) * f i = (2 * ((n : ℝ) - i) - 1) * f i + 2 * f i :=
      fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, min_self]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ih, Finset.sum_congr rfl e, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    push_cast; ring

theorem step_is_integer_valued.scaled_component_has (h : step_is_integer_valued z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    bounded_support_step z R where
  low a ha := by rw [← top_le_iff, ← low]; exact z.anti ha
  high a ha := by
    rw [h a, ← le_bot_iff, ← high]
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.add_one_le_of_lt (Int.lt_ceil.2 (by exact_mod_cast ha))
    exact z.anti (by exact_mod_cast this)

theorem step_is_integer_valued.sup_conv_real_to_int (h : step_is_integer_valued z) (h' : step_is_integer_valued z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ ?_) (iSup_le fun n => le_iSup_of_le (n - ⌈c⌉ + c) ?_)
  · rw [h a, h' (c - a)]
    refine inf_le_inf_left _ (z'.anti ?_)
    have : ⌈c⌉ ≤ ⌈c - a⌉ + ⌈a⌉ := by simpa using Int.ceil_add_le (c - a) a
    exact_mod_cast (by omega : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉)
  · refine inf_le_inf (z.anti (by linarith [Int.le_ceil c])) (le_of_eq ?_)
    congr 1; push_cast; ring

theorem step_is_integer_valued.add_step_in_D (h : step_is_integer_valued z) (h' : step_is_integer_valued z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  simp only [step_function_structure_entropy_decomposition_determinant.add_step_in_D, h.sup_conv_real_to_int h']
  have lt := Int.ceil_lt_add_one c
  have le := Int.le_ceil c
  refine le_antisymm (iInf₂_le_of_le ((⌈c⌉ - 1 + c) / 2) (by simp only [mem_Iio]; linarith) (le_of_eq ?_))
    (le_iInf₂ fun c' hc => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · rw [(Int.ceil_eq_iff (z := ⌈c⌉)).2 ⟨by linarith, by linarith⟩]
  · exact_mod_cast Int.sub_le_sub_right (Int.ceil_mono (mem_Iio.1 hc).le) a

theorem step_is_integer_valued.box (h : step_is_integer_valued z) (h' : step_is_integer_valued z') : step_is_integer_valued (z ⊞₂ z') := fun c => by
  rw [h.add_step_in_D h', h.add_step_in_D h', Int.ceil_intCast]

theorem bounded_of_sup_convolution {R R' : ℝ} (h : bounded_support_step z R) (h' : bounded_support_step z' R') : bounded_support_step (z ⊞₂ z') (R + R') where
  low a ha := by
    have := step_inf_le_join_step z z' (-R) (a + R)
    rwa [h.low (-R) le_rfl, h'.low (a + R) (by linarith), top_inf_eq, show -R + (a + R) = a by ring,
      top_le_iff] at this
  high a ha := by
    obtain ⟨c, hc, hca⟩ := exists_between ha
    refine le_bot_iff.1 ((step_function_structure_entropy_decomposition_determinant.add_step_in_D z z' a).le.trans (iInf₂_le_of_le c hca (iSup_le fun b => ?_)))
    rcases le_or_gt b R with hb | hb
    · simp [h'.high (c - b) (by linarith)]
    · simp [h.high b hb]

theorem step_is_integer_valued.integrable_zero_2 : step_is_integer_valued (0 : step_function_structure_entropy_decomposition_determinant L) := fun a => by
  simp only [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]

theorem step_is_integer_valued.smul (h : step_is_integer_valued z) (n : ℕ) : step_is_integer_valued ((n : ℝ≥0) • z) := fun a => by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using step_is_integer_valued.integrable_zero_2 (L := L) a
  · have ht : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, NNReal.coe_natCast, h (a / n), h ((⌈a⌉ : ℝ) / n), ceil_div_ceil_eq a hn]

theorem step_is_integer_valued.translate_step (h : step_is_integer_valued z) (q : ℤ) : step_is_integer_valued (z.translate_step q) := fun a => by
  simp only [shift_step_eq_translate]
  rw [h (a - q), h (⌈a⌉ - q), Int.ceil_sub_intCast, Int.ceil_sub_intCast, Int.ceil_intCast]

theorem step_is_integer_valued.pairing_expansion_formula_integer_valued_step_convolution (h : step_is_integer_valued z) {R : ℕ} (hR : bounded_support_step z R) (y : step_function_structure_entropy_decomposition_determinant L) :
    fin_sum_inclusion z y = -R * y.step_mean + ∑ i ∈ Finset.range (2 * R), fin_sum_inclusion (lift_equiv (z.step (R - i))) y := by
  rw [step_integral_formula_orthogonal_pair_lattice_steps_2 (Nat.cast_nonneg R) (hR.low _ le_rfl) hR.high y]
  have := integral_of_step_function_as_sum (g := fun a => fin_sum_inclusion (lift_equiv (z.step a)) y) (fun a => congrArg (fun S => fin_sum_inclusion (lift_equiv S) y) (h a))
    (interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 z y) R (2 * R)
  push_cast at this
  rw [show (R : ℝ) - 2 * R = -R by ring] at this
  rw [this]

theorem step_is_integer_valued.meet_val_sum_identity (h : step_is_integer_valued z) {R : ℕ} (hR : bounded_support_step z R) (S : L) :
    fin_sum_inclusion (lift_equiv S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  have e : ∀ i : ℕ, fin_sum_inclusion (lift_equiv (z.step (R - i))) (lift_equiv S) = val (S ⊓ z.step (R - i)) := fun i => by
    rw [pairing_of_L_eq_inf_val, inf_comm]
  rw [hermitian_trace_form_symmetric, h.pairing_expansion_formula_integer_valued_step_convolution hR, step_mean_eq_val]
  simp only [e]; ring

theorem step_is_integer_valued.eq_integral_step (h : step_is_integer_valued z) {R : ℕ} (hR : bounded_support_step z R) :
    z.step_mean + R * lift_sum_formula L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa [step_top_eq_const_one, pairing_const_left, lift_sum_formula] using h.meet_val_sum_identity hR ⊤

theorem step_is_integer_valued.norm_sq_of_G_eq_j_times_v (h : step_is_integer_valued z) {R : ℕ} (hR : bounded_support_step z R) :
    p_adic_norm_formula z ^ 2 = R ^ 2 * lift_sum_formula L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have e : ∀ i : ℕ, fin_sum_inclusion (lift_equiv (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - min i k)) - R * val (z.step (R - i)) := fun i => by
    rw [eq_sub_iff_add_eq, h.meet_val_sum_identity hR]
    refine Finset.sum_congr rfl fun k _ => congrArg val ?_
    rcases le_total i k with hik | hik
    · have : (i : ℝ) ≤ k := by exact_mod_cast hik
      rw [min_eq_left hik, inf_eq_left.2 (z.anti (by linarith))]
    · have : (k : ℝ) ≤ i := by exact_mod_cast hik
      rw [min_eq_right hik, inf_eq_right.2 (z.anti (by linarith))]
  have key : ∑ i ∈ Finset.range (2 * R), (2 * (((2 * R : ℕ) : ℝ) - i) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← norm_sq_eq_sq_norm, h.pairing_expansion_formula_integer_valued_step_convolution hR, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
    double_sum_min_identity_integer_valued_step_convolution (fun i => val (z.step (R - i))), ← Finset.mul_sum]
  linear_combination key - (R : ℝ) * h.eq_integral_step hR

end entropy_decomposition_determinant.matrix_step_filtration_foundations.integer_valued_step_convolution
