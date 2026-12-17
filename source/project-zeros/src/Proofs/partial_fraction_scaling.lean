module
public import Proofs.coprime_weighted_sum_bounds

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.resultant_weighted_sum_bounds

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

private theorem partial_fraction_existence {k : Type} [Field k] (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], optimal_coprime_pair a N f g := by
  set S := {x | ∃ f g : k[X], IsCoprime f g ∧ global_weighted_sum a N f g = x}
  have kernel_nonzero_2 : S.Nonempty := ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : BddAbove S := ⟨_, by rintro _ ⟨f, g, -, rfl⟩; exact pairwise_weight_upper_bound a N f g⟩
  obtain ⟨f, g, hc, hfg⟩ := Int.csSup_mem kernel_nonzero_2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  exact ⟨f, g, hc, fun f' g' h' => hfg ▸ le_csSup homogeneous_poly_eval_bound_galois_valuation_analytic_structure ⟨f', g', h', rfl⟩⟩

section power_lift_condition
theorem expand_scaling (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : global_weighted_sum (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * global_weighted_sum a N f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', mul_assoc, expand_mul, expand_scales_modp_resultant_weighted_sum_bounds_4, ih]

theorem expand_invariant (f g : (ZMod p)[X]) (j : ℕ) :
    reduce_modulo_place (expand _ (p ^ j) f) (expand _ (p ^ j) g) = reduce_modulo_place f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', expand_mul, expand_preserves_modp_resultant_weighted_sum_bounds_2, ih]

theorem expand_scaled (ha : ∀ v, Even (a v)) (h : optimal_coprime_pair a N f g) (j : ℕ) :
    optimal_coprime_pair (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa [expand_one] using h
  | succ j ih => simpa [pow_succ', mul_assoc, expand_mul] using expand_preserves_modp_resultant_weighted_sum_bounds_4 (fun v => (ha v).mul_left _) ih

theorem scaling_identity_resultant_weighted_sum_bounds (ha : ∀ v, Even (a v)) (j : ℕ) : sup_resultant_value (fun v => p ^ j * a v) N = p ^ j * sup_resultant_value a N := by
  obtain ⟨f, g, h⟩ := partial_fraction_existence a N
  rw [weight_equals_global_weight (expand_scaled ha h j), weight_equals_global_weight h, expand_scaling]
end power_lift_condition

section scaled_metric_space
theorem prime_pow_nonneg (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e

theorem rational_approx_bound_resultant_weighted_sum_bounds_3 {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have hP := prime_pow_nonneg (p := p) (e + j)
  have key : ∀ u w : ℝ, u / p ^ (e + j) - w / p ^ e = (u - p ^ j * w) / p ^ (e + j) := fun u w => by
    rw [pow_add]; field_simp [(prime_pow_nonneg (p := p) e).ne', (prime_pow_nonneg (p := p) j).ne']
  simp_rw [key, abs_div, abs_of_pos hP, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le

theorem scaled_difference_bound_resultant_weighted_sum_bounds_2 (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(sup_resultant_value a' N : ℝ) / p ^ (e + j) - sup_resultant_value a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply rational_approx_bound_resultant_weighted_sum_bounds_3
  rw [← scaling_identity_resultant_weighted_sum_bounds ha j]
  exact global_weight_lipschitz ha' fun v => (ha v).mul_left _

theorem scaled_difference_bound_resultant_weighted_sum_bounds_3 (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(global_weighted_sum a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - global_weighted_sum a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply rational_approx_bound_resultant_weighted_sum_bounds_3
  rw [← expand_scaling]
  unfold global_weighted_sum approx_error
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  unfold local_contribution
  split_ifs
  · exact le_rfl
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm (_ : ℤ), max_self]
end scaled_metric_space

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem wt_is_even (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

omit [Fact p.Prime] in
private theorem wt_approximation_bounds (e : ℕ) (v : OnePoint (ZMod p)) :
    (wt p ω e v : ℝ) ≤ p ^ e * ω v ∧ (p : ℝ) ^ e * ω v < wt p ω e v + 2 := by
  have h1 := NNReal.coe_le_coe.mpr (Nat.floor_le (show (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2 from zero_le))
  have h2 := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  push_cast at h1 h2
  unfold wt; push_cast; constructor <;> linarith

theorem wt_le_card_weight_encoding_bounds (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  rw [div_le_iff₀ (prime_pow_nonneg e)]; linarith [(wt_approximation_bounds ω e v).1]

theorem wt_normalized_lower_bound_resultant_weighted_sum_bounds_3 (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  rw [le_div_iff₀ (prime_pow_nonneg e), sub_mul, div_mul_cancel₀ _ (prime_pow_nonneg e).ne']
  linarith [(wt_approximation_bounds ω e v).2]

theorem geometric_decay_to_zero (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_3 (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub (geometric_decay_to_zero (p := p) 2))
    tendsto_const_nhds (wt_normalized_lower_bound_resultant_weighted_sum_bounds_3 ω · v) (wt_le_card_weight_encoding_bounds ω · v)

omit [Fact p.Prime] in
theorem wt_scale_shift (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v; simp only [wt, pow_succ, mul_assoc]

theorem add_const_tendsto_atTop (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem wt_normalized_sum_tendsto (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) :=
  tendsto_finsetSum N fun v _ => (((wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_3 ω v).comp (add_const_tendsto_atTop e)).sub tendsto_const_nhds).abs

theorem wt_two_weight_sum_tendsto (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum N fun v _ => ((wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_3 ω v).sub (wt_normalized_tendsto_omega_resultant_weighted_sum_bounds_3 ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

private theorem dist_scaled_approx_sequence_bound (N : Finset (OnePoint (ZMod p))) {e m : ℕ} (hm : e ≤ m) :
    dist ((sup_resultant_value (wt p ω m) N : ℝ) / p ^ m) (sup_resultant_value (wt p ω e) N / p ^ e) ≤ N.card * (2 / p ^ e) := by
  rw [Real.dist_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (scaled_difference_bound_resultant_weighted_sum_bounds_2 (wt_is_even ω e) (wt_is_even ω _) e j).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ?_).trans_eq (nsmul_eq_mul _ _)
  have hle : 2 / (p : ℝ) ^ (e + j) ≤ 2 / p ^ e := by
    gcongr
    exacts [prime_pow_nonneg e, by exact_mod_cast (Fact.out : p.Prime).one_lt.le]
  constructor <;> linarith [wt_le_card_weight_encoding_bounds ω (e + j) v, wt_normalized_lower_bound_resultant_weighted_sum_bounds_3 ω (e + j) v, wt_le_card_weight_encoding_bounds ω e v, wt_normalized_lower_bound_resultant_weighted_sum_bounds_3 ω e v]

theorem scaled_approx_sequence_converges (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (sup_resultant_value (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (sup_resultant_value (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0 (fun e => 2 * (N.card * (2 / (p : ℝ) ^ e))) (fun n m e hn hm => ?_) ?_
    · rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (dist_scaled_approx_sequence_bound ω N hn) (dist_scaled_approx_sequence_bound ω N hm))
    · simpa using ((geometric_decay_to_zero (p := p) 2).const_mul (N.card : ℝ)).const_mul 2
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨δ, ge_of_tendsto' hδ fun e => div_nonneg ?_ (prime_pow_nonneg e).le⟩, hδ⟩
  obtain ⟨f, g, h⟩ := partial_fraction_existence (wt p ω e) N
  exact_mod_cast weight_equals_global_weight h ▸ nonneg_under_condition_resultant_weighted_sum_bounds_3 (wt_is_even ω e) h

theorem approximation_determines_resultant (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < global_weighted_sum a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, optimal_coprime_pair (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, reduce_modulo_place (F m) (G m) = reduce_modulo_place f g := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := eventually_atTop.1 ((wt_normalized_sum_tendsto ω (fun v => (a v : ℝ) / p ^ e) e).eventually
    (gt_mem_nhds hlt))
  refine eventually_atTop.2 ⟨e + J, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ m by omega)
  have hd := (abs_le.1 (scaled_difference_bound_resultant_weighted_sum_bounds_3 (N := N) a (wt p ω (e + j)) f g e j)).1
  have hpos := (div_pos_iff_of_pos_right (prime_pow_nonneg (e + j))).1 (by linarith [left_kernel_of_one_minus_eps j (by omega)])
  rw [coprime_pair_height_equality_positive_weight (wt_is_even ω _) (hFG _) (by simpa using h.map (expand (ZMod p) (p ^ j)).toRingHom)
    (by exact_mod_cast hpos), expand_invariant]

theorem positive_limit_implies_eventual_resultant_const {δ : ℝ} (hδ : Tendsto (fun e => (sup_resultant_value (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, optimal_coprime_pair (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, reduce_modulo_place (F m) (G m) = φ := by
  obtain ⟨e, he1, e2_intertwining⟩ := ((hδ.eventually (lt_mem_nhds (half_lt_self h0))).and
    ((geometric_decay_to_zero (p := p) (N.card * 2)).eventually (gt_mem_nhds (half_pos h0)))).exists
  obtain ⟨f, g, hb⟩ := partial_fraction_existence (wt p ω e) N
  refine ⟨reduce_modulo_place f g, fun F G hFG => approximation_determines_resultant (a := wt p ω e) (e := e) ω hb.1 ?_ hFG⟩
  rw [weight_equals_global_weight hb] at he1
  have : ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e| ≤ N.card * (2 / p ^ e) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ⟨?_, ?_⟩).trans_eq (nsmul_eq_mul _ _) <;>
      linarith [wt_le_card_weight_encoding_bounds ω e v, wt_normalized_lower_bound_resultant_weighted_sum_bounds_3 ω e v, div_pos two_pos (prime_pow_nonneg (p := p) e)]
  rw [mul_div_assoc] at e2_intertwining; linarith

theorem exists_coprime_poly_pair (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, optimal_coprime_pair (wt p ω m) N (F m) (G m) := by
  choose F G h using fun m => partial_fraction_existence (wt p ω m) N
  exact ⟨F, G, h⟩
end Limit

end entropy_decomposition_determinant.probabilistic_independence_bounds.resultant_weighted_sum_bounds
