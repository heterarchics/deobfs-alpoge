module

public import Proofs.resultant_weighted_sum

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.resultant_weighted_sum_bounds

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section power_lift_condition
theorem weight_expand_mul (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : global_weighted_sum (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * global_weighted_sum a N f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := one_point_sum_expand_mul (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g)
    simp only [expand_expand, ← mul_assoc, ← pow_succ', ih] at h
    exact h

theorem reduce_modulo_place_expand_invariant (f g : (ZMod p)[X]) (j : ℕ) :
    reduce_modulo_place (expand _ (p ^ j) f) (expand _ (p ^ j) g) = reduce_modulo_place f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← expand_expand, ← expand_expand, one_point_resultant_expand_invariant, ih]

theorem preserved_under_expand (ha : ∀ v, Even (a v)) (h : optimal_coprime_pair a N f g) (j : ℕ) :
    optimal_coprime_pair (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h := one_point_even_condition_expand (fun v => (ha v).mul_left (p ^ j)) ih
    simp only [expand_expand, ← mul_assoc, ← pow_succ'] at h
    exact h

theorem expand_mul_x (ha : ∀ v, Even (a v)) (j : ℕ) : sup_resultant_value (fun v => p ^ j * a v) N = p ^ j * sup_resultant_value a N := by
  obtain ⟨f, g, h, -⟩ := nonneg_invariant_for_even_multiplicity a ha N
  rw [sup_resultant_attained (preserved_under_expand ha h j), weight_expand_mul, sup_resultant_attained h]
end power_lift_condition

section scaled_metric_space
theorem q_pow_pos (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem rational_approx_bound_resultant_weighted_sum_bounds_2 {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have he := q_pow_pos (p := p) e
  have hj := q_pow_pos (p := p) j
  have hs : ∀ s t : ℝ, |s / p ^ (e + j) - t / p ^ e| = |s - p ^ j * t| / p ^ (e + j) := fun s t => by
    rw [← abs_of_pos (q_pow_pos (p := p) (e + j)), ← abs_div, abs_of_pos (q_pow_pos (p := p) (e + j)), pow_add]
    congr 1
    field_simp
  simp only [hs, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (q_pow_pos _).le
  exact_mod_cast h

theorem approx_bound_resultant_weighted_sum_bounds (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(sup_resultant_value a' N : ℝ) / p ^ (e + j) - sup_resultant_value a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine rational_approx_bound_resultant_weighted_sum_bounds_2 ?_
  rw [← expand_mul_x ha j]
  exact sup_resultant_lipschitz_in_exponents ha' fun v => (ha v).mul_left _

theorem expand_approx_bound (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(global_weighted_sum a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - global_weighted_sum a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine rational_approx_bound_resultant_weighted_sum_bounds_2 ?_
  rw [← weight_expand_mul]
  exact invariant_lipschitz_in_multiplicity _ _ N _ _
end scaled_metric_space

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem wt_is_even (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

theorem wt_le_card_weight_encoding_bounds (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [div_le_iff₀ (q_pow_pos e), wt]
  push_cast at h ⊢
  linarith

theorem wt_normalized_lower_bound_resultant_weighted_sum_bounds_2 (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  have h : (((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (q_pow_pos e), wt]
  push_cast at h ⊢
  linarith

theorem qparam_series_vanishing_coefficients_limit (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_2 (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) := by
  have h : Tendsto (fun e : ℕ => (ω v : ℝ) - 2 / p ^ e) atTop (𝓝 (ω v)) := by
    simpa using tendsto_const_nhds.sub (qparam_series_vanishing_coefficients_limit (p := p) 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun e => wt_normalized_lower_bound_resultant_weighted_sum_bounds_2 ω e v) fun e => wt_le_card_weight_encoding_bounds ω e v

omit [Fact p.Prime] in
theorem wt_scaled_weight_shift (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v
  simp only [wt, pow_succ, mul_assoc]

theorem add_const_tendsto_atTop (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem wt_normalized_abs_sum_convergence (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) := by
  refine tendsto_finsetSum _ fun v _ => Tendsto.abs (Tendsto.sub_const ?_ _)
  exact (wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_2 ω v).comp (add_const_tendsto_atTop e)

theorem wt_two_weight_abs_sum_convergence (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum _ fun v _ => ((wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_2 ω v).sub (wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_2 ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

theorem wt_normalized_has_limit (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (sup_resultant_value (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (sup_resultant_value (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0' (fun e => (N.card * 2 : ℝ) / p ^ e) (fun e m hm => ?_) (qparam_series_vanishing_coefficients_limit _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_comm, Real.dist_eq]
    refine (approx_bound_resultant_weighted_sum_bounds (wt_is_even ω e) (wt_is_even ω (e + j)) e j).trans ?_
    rw [mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_le.2 ?_
    have h2 : (2 : ℝ) / p ^ (e + j) ≤ 2 / p ^ e :=
      div_le_div_of_nonneg_left zero_le_two (q_pow_pos e)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hm)
    constructor <;> linarith [wt_le_card_weight_encoding_bounds ω e v, wt_normalized_lower_bound_resultant_weighted_sum_bounds_2 ω e v, wt_le_card_weight_encoding_bounds ω (e + j) v, wt_normalized_lower_bound_resultant_weighted_sum_bounds_2 ω (e + j) v]
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  have h0 : 0 ≤ δ := by
    refine ge_of_tendsto' hδ fun e => div_nonneg ?_ (q_pow_pos e).le
    obtain ⟨f, g, h, h0⟩ := nonneg_invariant_for_even_multiplicity _ (wt_is_even ω e) N
    rw [sup_resultant_attained h]
    exact_mod_cast h0
  exact ⟨⟨δ, h0⟩, hδ⟩

theorem wt_stable_resultants_eventually_equal (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < global_weighted_sum a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, optimal_coprime_pair (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, reduce_modulo_place (F m) (G m) = reduce_modulo_place f g := by
  obtain ⟨j₀, sieve_bound⟩ := eventually_atTop.1 ((wt_normalized_abs_sum_convergence ω _ e).eventually_lt_const hlt)
  refine eventually_atTop.2 ⟨e + j₀, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hm)
  have h1 := sieve_bound j (by omega)
  have h2 := (abs_le.1 (expand_approx_bound (N := N) a (wt p ω (e + j)) f g e j)).1
  have h3 : (0 : ℝ) < (global_weighted_sum (wt p ω (e + j)) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) := by
    linarith
  rw [← reduce_modulo_place_expand_invariant f g j]
  refine resultant_equality_under_positive_condition (wt_is_even ω _) (hFG _) (h.map (expand (ZMod p) (p ^ j)).toRingHom) ?_
  exact_mod_cast (div_pos_iff_of_pos_right (q_pow_pos _)).1 h3

theorem wt_resultant_limit_exists {δ : ℝ} (hδ : Tendsto (fun e => (sup_resultant_value (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, optimal_coprime_pair (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, reduce_modulo_place (F m) (G m) = φ := by
  have hz : Tendsto (fun e => ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using wt_normalized_abs_sum_convergence (N := N) ω (fun v => ω v) 0
  obtain ⟨e, he⟩ := (hz.eventually_lt hδ h0).exists
  obtain ⟨f, g, h, -⟩ := nonneg_invariant_for_even_multiplicity _ (wt_is_even ω e) N
  rw [sup_resultant_attained h] at he
  exact ⟨reduce_modulo_place f g, fun F G hFG => wt_stable_resultants_eventually_equal ω h.1 he hFG⟩

theorem exists_coprime_poly_pair (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, optimal_coprime_pair (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m => nonneg_invariant_for_even_multiplicity _ (wt_is_even ω m) N
  exact ⟨F, G, h⟩
end Limit

end entropy_decomposition_determinant.probabilistic_independence_bounds.resultant_weighted_sum_bounds
