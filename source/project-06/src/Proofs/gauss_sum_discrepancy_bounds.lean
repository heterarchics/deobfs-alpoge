module
public import Proofs.gauss_sum_modular_bounds
import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

namespace gauss_sum_counting_bounds

private lemma discrepancy_bound_gauss_sum_counting_bounds {p c : ℕ} [NeZero c] (r : ZMod p) (h : ZMod c) :
    ‖gauss_sum_modular p c r h‖ ≤
      if (h * (p : ZMod c)).val = 0 then 1
      else (2 * ((min (h * (p : ZMod c)).val (c - (h * (p : ZMod c)).val) : ℕ) : ℝ))⁻¹ := by
  split_ifs with boolean_component_weight
  · exact gauss_sum_norm_le_one p c r h
  · have hw : h * (p : ZMod c) ≠ 0 := fun h0 => boolean_component_weight (by rw [h0, ZMod.val_zero])
    have hlt := ZMod.val_lt (h * (p : ZMod c))
    have hk : 1 ≤ min (h * (p : ZMod c)).val (c - (h * (p : ZMod c)).val) := by omega
    have hk' : (1 : ℝ) ≤ ((min (h * (p : ZMod c)).val (c - (h * (p : ZMod c)).val) : ℕ) : ℝ) := by
      exact_mod_cast hk
    have hpos :
        (0 : ℝ) < 2 * ((min (h * (p : ZMod c)).val (c - (h * (p : ZMod c)).val) : ℕ) : ℝ) := by
      linarith
    rw [← one_div, le_div_iff₀ hpos]
    exact gauss_sum_norm_sharper_bound r hw

private lemma discrepancy_inequality_bound {c m : ℕ} :
    (if m = 0 then (1 : ℝ) else (2 * ((min m (c - m) : ℕ) : ℝ))⁻¹) ≤
      (if m = 0 then (1 : ℝ) else 0) + 2⁻¹ * ((m : ℝ)⁻¹ + ((c - m : ℕ) : ℝ)⁻¹) := by
  have h1 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
  have h2 : (0 : ℝ) ≤ ((c - m : ℕ) : ℝ)⁻¹ := by positivity
  split_ifs with hm
  · nlinarith
  · rcases le_total m (c - m) with h | h
    · rw [min_eq_left h, mul_inv]
      nlinarith
    · rw [min_eq_right h, mul_inv]
      nlinarith

private lemma harmonic_sum_shift_bound (c : ℕ) :
    ∑ m ∈ Finset.range c, (m : ℝ)⁻¹ ≤ ∑ i ∈ Finset.range c, ((i : ℝ) + 1)⁻¹ := by
  cases c with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    push_cast
    simp only [inv_zero, add_zero]
    linarith

theorem kloosterman_sum_norm_log_bound {p c : ℕ} [NeZero c] (hpc : p.Coprime c) (r : ZMod p) :
    ∑ h : ZMod c, ‖gauss_sum_modular p c r h‖ ≤ 2 + Real.log c := by
  classical
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  set u := ZMod.unitOfCoprime p hpc with hu
  set F : ℕ → ℝ := fun m => if m = 0 then 1 else (2 * ((min m (c - m) : ℕ) : ℝ))⁻¹ with hF
  have h1 : ∑ h : ZMod c, ‖gauss_sum_modular p c r h‖ ≤ ∑ h : ZMod c, F (h * (p : ZMod c)).val :=
    Finset.sum_le_sum fun h _ => discrepancy_bound_gauss_sum_counting_bounds r h
  have h2 : ∑ h : ZMod c, F (h * (p : ZMod c)).val = ∑ w : ZMod c, F w.val :=
    Fintype.sum_equiv u.mulRight _ _ fun h => by
      rw [Units.mulRight_apply, hu, ZMod.coe_unitOfCoprime]
  have h3 : ∑ w : ZMod c, F w.val = ∑ m ∈ Finset.range c, F m := by
    refine Finset.sum_nbij' (fun w => w.val) (fun m => (m : ZMod c)) ?_ ?_ ?_ ?_ ?_
    · intro w _
      exact Finset.mem_range.2 (ZMod.val_lt w)
    · intro m _
      exact Finset.mem_univ _
    · intro w _
      exact ZMod.natCast_zmod_val w
    · intro m hm
      exact ZMod.val_cast_of_lt (Finset.mem_range.1 hm)
    · intro w _
      rfl
  have h4 : ∑ m ∈ Finset.range c, F m ≤ ∑ m ∈ Finset.range c,
      ((if m = 0 then (1 : ℝ) else 0) + 2⁻¹ * ((m : ℝ)⁻¹ + ((c - m : ℕ) : ℝ)⁻¹)) :=
    Finset.sum_le_sum fun m _ => discrepancy_inequality_bound
  have hrefl : ∑ m ∈ Finset.range c, ((c - m : ℕ) : ℝ)⁻¹ =
      ∑ i ∈ Finset.range c, ((i : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_range_reflect (fun i : ℕ => ((i : ℝ) + 1)⁻¹) c]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have he : c - m = (c - 1 - m) + 1 := by omega
    rw [he]
    push_cast
    rfl
  have sum_inv_le_log : ∑ i ∈ Finset.range c, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log c := by
    have := harmonic_le_one_add_log c
    simp only [harmonic] at this
    push_cast at this
    exact this
  have hsum : ∑ m ∈ Finset.range c,
      ((if m = 0 then (1 : ℝ) else 0) + 2⁻¹ * ((m : ℝ)⁻¹ + ((c - m : ℕ) : ℝ)⁻¹)) =
      1 + 2⁻¹ * (∑ m ∈ Finset.range c, (m : ℝ)⁻¹ + ∑ m ∈ Finset.range c, ((c - m : ℕ) : ℝ)⁻¹) := by
    have h0 : 0 ∈ Finset.range c := Finset.mem_range.2 hc
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range c) 0 (fun _ => (1 : ℝ)),
      ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [h0, ↓reduceIte]
  have hA := harmonic_sum_shift_bound c
  rw [h2, h3] at h1
  rw [hsum, hrefl] at h4
  linarith

end gauss_sum_counting_bounds
