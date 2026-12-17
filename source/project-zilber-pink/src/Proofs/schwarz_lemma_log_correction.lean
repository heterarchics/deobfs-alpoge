module

public import Proofs.fiber_count_weighted_sum
public import Proofs.polynomial_domination

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem asymptotic_inequality_implies_leq {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have hl : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) m.cast_nonneg) ?_ (by
        simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).add
            (tendsto_const_div_atTop_nhds_zero_nat (Real.log (n + 1)))))
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast; nlinarith [(Nat.one_le_cast (α := ℝ)).2 hm]
  refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (hl.const_mul C)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := h m hm; push_cast at this
  rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ hm']; linarith

namespace height_function_structure_indexed_norm_entropy_fiber
variable (φ : height_function_structure_indexed_norm_entropy_fiber V)

theorem zero_val_of_zero_construction (T : (∀ v, X v) → ℚ) : φ.val (nat_poly_bound_growth_bound_predicates 0 T) = 0 := by
  have z {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] (U : (∀ v, A v) → ℚ)
      (W : (∀ v, B v) → ℚ) : integer_factorizable (nat_poly_bound_growth_bound_predicates 0 U) (nat_poly_bound_growth_bound_predicates 0 W) :=
    multilinear_function_agreement (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [nat_poly_bound_growth_bound_predicates]) (by simp)
  have h0 : nat_poly_bound_growth_bound_predicates 0 (nat_poly_bound_growth_bound_predicates 0 T) ≠ 0 := fun h => by simpa [nat_poly_bound_growth_bound_predicates] using congrFun h fun _ i => i.elim0
  have h1 : nat_poly_bound_growth_bound_predicates 0 T ≠ 0 := fun h => by simpa [nat_poly_bound_growth_bound_predicates] using congrFun h fun _ i => i.elim0
  have := φ.pow 0 h1
  simp only [CharP.cast_eq_zero, zero_mul] at this
  exact le_antisymm (this ▸ φ.mono (z T (nat_poly_bound_growth_bound_predicates 0 T)) h1) (this ▸ φ.mono (z (nat_poly_bound_growth_bound_predicates 0 T) T) h0)

theorem val_bound_by_degree_times_T {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : index_var c T n τ ≠ 0) : φ.val (index_var c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (weighted_count_relation_to_base c T n τ) h).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_val_of_zero_construction]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine φ.pow n fun hT => nonzero_weighted_count_implies_nonzero_base hz ?_
  simp [hT, nat_poly_bound_growth_bound_predicates, hn.ne']

def height_bound_with_log_correction_height_entropy_bounds (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, index_var (fun _ a => a) T n τ ≠ 0 →
    φ.val (index_var (fun _ a => a) T n τ) + weighted_sum_indexed_norm_entropy_fiber wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem height_bound_with_log_correction_height_entropy_bounds.schwarz_lemma_with_log_term (h : φ.height_bound_with_log_correction_height_entropy_bounds T wt s C)
    (hR : mv_polynomial_weight_bounded R (fun _ => w) (nat_poly_bound_growth_bound_predicates n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  let U (τ : ∀ v, X v → Fin (n + 1)) : (∀ v, Fin n → X v) → ℚ :=
    if w ≤ weighted_sum_indexed_norm_entropy_fiber wt fun v l => (τ v l : ℕ) then index_var (fun _ a => a) T n fun v l => τ v l else 0
  have hU (τ z) (hz : ¬∀ v, finsupp_of_tuple (fun a => a) (z v) = fun l => (τ v l : ℕ)) : U τ z = 0 := by
    simp only [U]; split_ifs <;> simp [weighted_count_vanishes_on_fiber_mismatch _ _ hz]
  have hS z : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then nat_poly_bound_growth_bound_predicates n T z else 0 := by
    have ht : ∀ v, finsupp_of_tuple (fun a => a) (z v) = fun l => (finsupp_count_of_finset (fun _ a => a) z v l : ℕ) :=
      fun _ => rfl
    rw [sum_collapses_to_canonical_index _ hU, ← weighted_sum_expansion_indexed_norm_entropy_fiber wt ht]
    simp only [U]; split_ifs <;> simp [weighted_count_matches_when_fiber_equals_type _ _ ht]
  obtain ⟨A, e, hA⟩ := hR.predicate_monotone_in_radius_v2 (U := ∑ τ, U τ) (fun z hz => by simp [hS, hz])
    fun z hz => by simp [hS, not_le.2 hz]
  have hb := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ) (hA.equiv_nonzero_T h0)
  rw [log_card_pi_fin_succ_indexed_norm_entropy_fiber_3] at hb
  linarith [φ.map_gen_x hA h0]

theorem height_bound_with_log_correction_height_entropy_bounds.le (h : φ.height_bound_with_log_correction_height_entropy_bounds T wt s C)
    (hR : mv_polynomial_weight_bounded R (fun _ => w) (nat_poly_bound_growth_bound_predicates n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine asymptotic_inequality_implies_leq (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm => ?_
  have hm := (hR.nat_poly_bound_growth_bound_predicates m).rename (fun v => (curry_pair_fn (X v) m n).symm) (U := nat_poly_bound_growth_bound_predicates (m * n) T)
    (unit_of_not_dvd := fun z => ∑ v, ∑ i, wt v (z v i)) (fun z => by rw [← flatten_index_reassoc]; simp) fun z =>
    (sum_comm.trans (sum_congr rfl fun v _ => (sum_over_flattened_grid (wt v) _).symm.trans (by simp))).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have := h.schwarz_lemma_with_log_term hm (tensor_power_nonzero h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem ratio_set_bdd_above (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ index_var (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (index_var (fun _ a => a) T n τ) + weighted_sum_indexed_norm_entropy_fiber wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  rw [div_le_iff₀ (by positivity), weighted_sum_expansion_indexed_norm_entropy_fiber wt (nonzero_weighted_count_implies_fiber_match hz)]
  have : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ _ : Fin n, ∑ a, |wt v a| :=
    sum_le_sum fun v _ => sum_le_sum fun i _ => (le_abs_self _).trans
      (single_le_sum (fun a _ => abs_nonneg (wt v a)) (mem_univ _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at this
  nlinarith [φ.val_bound_by_degree_times_T hp]

theorem holds_for_invariant (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    φ.height_bound_with_log_correction_height_entropy_bounds T wt (φ.sup_valuation_ratio T wt) 0 := by
  intro n τ hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
    simpa [weighted_sum_expansion_indexed_norm_entropy_fiber wt (nonzero_weighted_count_implies_fiber_match hz)] using φ.val_bound_by_degree_times_T hp
  have : _ ≤ φ.sup_valuation_ratio T wt := le_csSup (φ.ratio_set_bdd_above T wt) ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)] at this
  linarith

theorem val_bound_by_invariant (hR : mv_polynomial_weight_bounded R (fun _ => w) (nat_poly_bound_growth_bound_predicates n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sup_valuation_ratio T wt :=
  (φ.holds_for_invariant T wt).le hR h0

theorem val_bound_via_family (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = nat_poly_bound_growth_bound_predicates n T fun v => f v (x v))
    (r_nonneg : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sup_valuation_ratio T wt :=
  φ.val_bound_by_invariant ((mv_polynomial_weight_bounded.identity_2 _ _).preimage_2 f p hR r_nonneg hw) h0

theorem invariant_le_s_of_bound (h0 : T ≠ 0) (h : ∀ n τ, index_var (fun _ a => a) T n τ ≠ 0 →
    φ.val (index_var (fun _ a => a) T n τ) + weighted_sum_indexed_norm_entropy_fiber wt τ ≤ n * s) : φ.sup_valuation_ratio T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := fun v _ => x v
  refine csSup_le ⟨_, 1, fun v => finsupp_of_tuple (fun a => a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [weighted_count_matches_when_fiber_equals_type (τ := fun v => finsupp_of_tuple (fun a => a) (z v)) (z := z) _ _ fun _ => rfl, nat_poly_bound_growth_bound_predicates,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [h n τ hp]

theorem _root_.entropy_decomposition_determinant.indexed_norm_entropy_fiber.mv_polynomial_weight_bounded.index_var {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v)
    (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {unit_of_not_dvd : (∀ v, Y v) → ℝ}
    (h : mv_polynomial_weight_bounded (nat_poly_bound_growth_bound_predicates n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U unit_of_not_dvd) :
    mv_polynomial_weight_bounded (index_var c T n τ) (fun _ => weighted_sum_indexed_norm_entropy_fiber β τ) U unit_of_not_dvd :=
  h.preimage_2 (fun _ a => a) (fun v a => finsupp_of_tuple (c v) a = τ v) (fun _ hx => weighted_count_matches_when_fiber_equals_type c T hx)
    (fun _ hx => weighted_count_vanishes_on_fiber_mismatch c T hx) fun _ hx => (weighted_sum_expansion_indexed_norm_entropy_fiber β hx).le

theorem height_bound_with_log_correction_height_entropy_bounds.invariant_le_s_of_bound {φ : height_function_structure_indexed_norm_entropy_fiber V} (h : φ.height_bound_with_log_correction_height_entropy_bounds T wt s C) (h0 : T ≠ 0) :
    φ.sup_valuation_ratio T wt ≤ s :=
  φ.invariant_le_s_of_bound h0 fun n _ hp => h.le ((mv_polynomial_weight_bounded.identity_2 (nat_poly_bound_growth_bound_predicates n T) _).index_var (fun _ a => a) wt) hp

end height_function_structure_indexed_norm_entropy_fiber
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
