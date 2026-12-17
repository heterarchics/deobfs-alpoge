module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset NumberField IsDedekindDomain Height Module

variable {K : Type} [Field K] [NumberField K]

private lemma finite_place_norm_formula (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk q x = (Ideal.absNorm q.asIdeal : ℝ) ^ (-valuation_log_val q x) := by
  have h0 : q.valuation K x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0,
    WithZero.toAdd_unzero_eq_log]
  simp [valuation_log_val]

private lemma pos_log_finite_place_eq_max_neg_val_times_weight (q : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk q x) = max 0 (-valuation_log_val q x) * local_height_weight q := by
  have hN : (0 : ℝ) ≤ local_height_weight q := Real.log_natCast_nonneg _
  rw [finite_place_norm_formula q hx]
  change max 0 (Real.log _) = _
  rw [Real.log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN, zero_mul]
  rfl

private lemma valuation_div_brunn_minkowski_lattice (q : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_log_val q (x / y) = valuation_log_val q x - valuation_log_val q y := by
  have hx0 : q.valuation K x ≠ 0 := by simpa using hx
  have hy0 : q.valuation K y ≠ 0 := by simpa using hy
  simp only [valuation_log_val, map_div₀, WithZero.log_div hx0 hy0]
  ring

theorem log_height_root_ratio_bound_entropy_axioms_and_sumset_bounds : valuation_ratio_log_bound := by
  intro K _ _ S c c' hc hc' add_order_eq_n gauss_theta_result
  set x := c' / c with h_def_x
  have hx : x ≠ 0 := div_ne_zero hc' hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x) ≤ finrank ℚ K * Real.log 2 := by
    have hw : ∀ w : InfinitePlace K, Real.posLog (w x) ≤ Real.log 2 := fun w => by
      have hpos : 0 < w c := w.pos_iff.mpr hc
      have hlt : w x < 2 := by
        rw [h_def_x, map_div₀, div_lt_iff₀ hpos]
        exact gauss_theta_result w
      calc Real.posLog (w x) ≤ Real.posLog 2 :=
            Real.posLog_le_posLog (by linarith [apply_nonneg w x]) hlt.le
        _ = Real.log 2 := Real.posLog_eq_log (by norm_num)
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log 2 :=
          sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
      _ = finrank ℚ K * Real.log 2 := by
          rw [← sum_mul]; exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * Real.log 2) InfinitePlace.sum_mult_eq
  have hoff : ∀ q ∉ S, Real.posLog (FinitePlace.mk q x) = 0 := fun q hq => by
    rw [pos_log_finite_place_eq_max_neg_val_times_weight q hx, valuation_div_brunn_minkowski_lattice q hc' hc, add_order_eq_n q hq]
    simp
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤
      ∑ q ∈ S, |(valuation_log_val q c' : ℝ) - valuation_log_val q c| * local_height_weight q := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    calc ∑ᶠ q : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk q x)
        = ∑ q ∈ S, Real.posLog (FinitePlace.mk q x) :=
          finsum_eq_sum_of_support_subset _ fun q hq => by
            by_contra hS
            exact hq (hoff q hS)
      _ ≤ ∑ q ∈ S, |(valuation_log_val q c' : ℝ) - valuation_log_val q c| * local_height_weight q := by
          refine sum_le_sum fun q _ => ?_
          rw [pos_log_finite_place_eq_max_neg_val_times_weight q hx, valuation_div_brunn_minkowski_lattice q hc' hc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
          push_cast
          exact max_le (abs_nonneg _) (by rw [← abs_neg]; exact le_abs_self _)
  have h_sum_bound_11 : logHeight₁ x ≤ finrank ℚ K * Real.log 2 + ∑ q ∈ S, |(valuation_log_val q c' : ℝ) - valuation_log_val q c| * local_height_weight q := by
    rw [NumberField.logHeight₁_eq]
    exact add_le_add hinf hfin
  rw [degree_weight_finsupp, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
