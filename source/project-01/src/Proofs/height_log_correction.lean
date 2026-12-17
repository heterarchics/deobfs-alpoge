module

public import Proofs.fiber_count_weighted
public import Proofs.polynomial_divisibility_factorization

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

theorem log_correction_inequality_limit {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace valuation_structure_indexed_norm_entropy_fiber
variable (φ : valuation_structure_indexed_norm_entropy_fiber V)

theorem valuation_of_zero_exponent_is_zero (T : (∀ v, X v) → ℚ) : φ.val (power_sum_product_bound 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : power_sum_product_bound 0 U ≠ 0 := fun h => by
    simpa [power_sum_product_bound] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (power_sum_product_bound 0 U) ≤ φ.val (power_sum_product_bound 0 W) :=
    φ.mono (multiset_integral_agrees_on_support (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [power_sum_product_bound]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem valuation_bound_by_degree_height_entropy_bounds {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : index_var c T n τ ≠ 0) : φ.val (index_var c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (weighted_count_multiset_integral_equivalence c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [valuation_of_zero_exponent_is_zero]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact weighted_count_nonzero_implies_standard_nonzero hz (by simp [power_sum_product_bound])

def height_bound_with_log_correction_height_entropy_bounds (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, index_var (fun _ a => a) T n τ ≠ 0 →
    φ.val (index_var (fun _ a => a) T n τ) + weighted_type_sum wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem height_bound_with_log_correction_height_entropy_bounds.height_bound_with_log_correction_applied (h : φ.height_bound_with_log_correction_height_entropy_bounds T wt s C)
    (hR : mv_polynomial_weight_bounded R (fun _ => w) (power_sum_product_bound n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ weighted_type_sum wt fun v a => τ v a then index_var (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then power_sum_product_bound n T z else 0 := by
    rw [sum_over_types_reduces_to_single_term (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, homogeneous_independent_count_bound (fun a => a) (z v) = fun a => (count_to_fin_succ (fun _ a => a) z v a : ℕ) := fun _ => rfl
      simp only [hU, weighted_sum_decomposition_indexed_norm_entropy_fiber (c := fun _ a => a) wt hz, ite_apply, weighted_count_matches_when_type_matches _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, weighted_count_zero_when_type_mismatch _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.step_indicator_diff_orthogonal_pair_lattice_steps (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.ne_zero_of_equiv h0)
  · rw [log_card_pi_fin_succ_indexed_norm_entropy_fiber_2] at h1
    have h2 := φ.map_gen_x hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem height_bound_with_log_correction_height_entropy_bounds.le (h : φ.height_bound_with_log_correction_height_entropy_bounds T wt s C)
    (hR : mv_polynomial_weight_bounded R (fun _ => w) (power_sum_product_bound n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine log_correction_inequality_limit (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : mv_polynomial_weight_bounded (power_sum_product_bound m R) (fun _ => m * w) (power_sum_product_bound (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : mv_polynomial_weight_bounded (power_sum_product_bound m R) (fun _ => m * w) (power_sum_product_bound m (power_sum_product_bound n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.power_sum_product_bound m
    refine hp.rename (fun v => (curry_pair_fn (X v) m n).symm) (fun z => by rw [← standard_count_multiplicative]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← sum_over_flattened_index]; simp).le
  have := h.height_bound_with_log_correction_applied hm (tensor_power_nonzero_in_good_family h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem height_ratios_bdd_above (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ index_var (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (index_var (fun _ a => a) T n τ) + weighted_type_sum wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, weighted_sum_decomposition_indexed_norm_entropy_fiber wt (weighted_count_nonzero_implies_type_match hz), mul_sum]
  refine add_le_add (φ.valuation_bound_by_degree_height_entropy_bounds h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem height_bound_with_optimal_s (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : φ.height_bound_with_log_correction_height_entropy_bounds T wt (φ.sup_valuation_ratio T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [weighted_sum_decomposition_indexed_norm_entropy_fiber wt (weighted_count_nonzero_implies_type_match hz)] using φ.valuation_bound_by_degree_height_entropy_bounds h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.height_ratios_bdd_above T wt) ⟨n, τ, hn, h, rfl⟩)

theorem valuation_bound_by_optimal_height (hR : mv_polynomial_weight_bounded R (fun _ => w) (power_sum_product_bound n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sup_valuation_ratio T wt := (φ.height_bound_with_optimal_s T wt).le hR h0

theorem valuation_bound_via_indexed_family (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = power_sum_product_bound n T fun v => f v (x v)) (r_nonneg : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sup_valuation_ratio T wt :=
  φ.valuation_bound_by_optimal_height ((mv_polynomial_weight_bounded.Le_refl _ _).reindex_T f p hR r_nonneg hw) h0

theorem optimal_height_leq_s (h0 : T ≠ 0) (h : ∀ n τ, index_var (fun _ a => a) T n τ ≠ 0 →
    φ.val (index_var (fun _ a => a) T n τ) + weighted_type_sum wt τ ≤ n * s) : φ.sup_valuation_ratio T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (tensor_power_nonzero_in_good_family h0 1)
    refine ⟨_, 1, fun v => homogeneous_independent_count_bound (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← weighted_count_matches_when_type_matches (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.entropy_decomposition_determinant.indexed_norm_entropy_fiber.mv_polynomial_weight_bounded.index_var {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {unit_of_not_dvd : (∀ v, Y v) → ℝ} (h : mv_polynomial_weight_bounded (power_sum_product_bound n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U unit_of_not_dvd) :
    mv_polynomial_weight_bounded (index_var c T n τ) (fun _ => weighted_type_sum β τ) U unit_of_not_dvd :=
  h.reindex_T (fun _ a => a) (fun v a => homogeneous_independent_count_bound (c v) a = τ v) (fun _ => weighted_count_matches_when_type_matches c T)
    (fun _ => weighted_count_zero_when_type_mismatch c T) fun _ hx => (weighted_sum_decomposition_indexed_norm_entropy_fiber β hx).le

theorem height_bound_with_log_correction_height_entropy_bounds.optimal_height_leq_s {φ : valuation_structure_indexed_norm_entropy_fiber V} (h : φ.height_bound_with_log_correction_height_entropy_bounds T wt s C) (h0 : T ≠ 0) : φ.sup_valuation_ratio T wt ≤ s :=
  φ.optimal_height_leq_s h0 fun _ _ hp => h.le ((mv_polynomial_weight_bounded.Le_refl _ _).index_var (fun _ a => a) wt) hp

end valuation_structure_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
