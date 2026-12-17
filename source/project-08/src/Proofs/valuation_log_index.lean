module
public import Proofs.prime_height_bound_curve
public import Proofs.height_extension_invariance
public import Proofs.fiber_height_one_primes

@[expose] public section

namespace valuation_height_bounds_4.valuation_log_index_height

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module

section l_function_analytic

variable {K : Type} [Field K] [NumberField K]

theorem valuation_as_exp_of_negative_order (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-local_deficiency v x) := by
  rw [local_deficiency, neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr hx

theorem order_mul_additive_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency v (x * y) = local_deficiency v x + local_deficiency v y := by
  rw [local_deficiency, local_deficiency, local_deficiency, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hy)]
  ring

theorem valuation_of_inverse_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    local_deficiency v x⁻¹ = -local_deficiency v x := by
  rw [local_deficiency, local_deficiency, map_inv₀, WithZero.log_inv]

theorem quotient_subtraction (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency v (x / y) = local_deficiency v x - local_deficiency v y := by
  rw [div_eq_mul_inv, order_mul_additive_valuation_height_bounds_5 v hx (inv_ne_zero hy), valuation_of_inverse_valuation_height_bounds_5]
  ring

theorem order_pow_homogeneous_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    local_deficiency v (x ^ n) = n * local_deficiency v x := by
  induction n with
  | zero => simp [local_deficiency]
  | succ n ih =>
    rw [pow_succ, order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem valuation_one_iff_order_zero (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = 1 ↔ local_deficiency v x = 0 := by
  rw [valuation_as_exp_of_negative_order v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

theorem valuation_le_one_iff_val_nonneg (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x ≤ 1 ↔ 0 ≤ local_deficiency v x := by
  rw [valuation_as_exp_of_negative_order v hx, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

theorem valuation_gt_one_iff_val_neg (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    1 < v.valuation K x ↔ local_deficiency v x < 0 := by
  rw [valuation_as_exp_of_negative_order v hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos]

theorem order_nat_cast_nonneg (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ local_deficiency v (n : K) := by
  rw [← valuation_le_one_iff_val_nonneg v (Nat.cast_ne_zero.mpr hn)]
  have := v.valuation_le_one (K := K) (n : 𝓞 K)
  simpa using this

theorem val_sub_ge_min_val (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x - y ≠ 0) : min (local_deficiency v x) (local_deficiency v y) ≤ local_deficiency v (x - y) := by
  have h := Valuation.map_sub (v.valuation K) x y
  rw [valuation_as_exp_of_negative_order v hx, valuation_as_exp_of_negative_order v hy, valuation_as_exp_of_negative_order v hxy] at h
  rcases le_max_iff.mp h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega


theorem finite_place_mk_eq_absnorm_pow (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-local_deficiency v x) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', valuation_as_exp_of_negative_order v hx,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, zpow_neg]
  push_cast
  rfl

theorem log_absnorm_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem posLog_finite_place_mk (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    posLog (FinitePlace.mk v x) = max 0 (-(local_deficiency v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finite_place_mk_eq_absnorm_pow v hx, Real.posLog, Real.log_zpow,
    max_mul_of_nonneg _ _ (log_absnorm_pos v).le, zero_mul]
  push_cast
  rfl

theorem log_finite_place_mk_valuation_log_index_height (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    log (FinitePlace.mk v x) = -(local_deficiency v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finite_place_mk_eq_absnorm_pow v hx, Real.log_zpow]
  push_cast
  ring

theorem finite_place_mk_eq_one_of_val_eq_one (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0)
    (h : v.valuation K x = 1) : FinitePlace.mk v x = 1 := by
  rw [finite_place_mk_eq_absnorm_pow v hx, (valuation_one_iff_order_zero v hx).mp h, neg_zero, zpow_zero]

theorem finsum_finite_place_eq_finset_sum (f : ℝ → ℝ) (hf : f 1 = 0) {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ᶠ w : FinitePlace K, f (w x) = ∑ v ∈ T, f (FinitePlace.mk v x) := by
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_eq_sum_of_support_subset _ fun v boolean_component_weight => ?_
  by_contra h
  exact boolean_component_weight (by
    change f (FinitePlace.mk v x) = 0
    rw [finite_place_mk_eq_one_of_val_eq_one v hx (by by_contra h'; exact h (hT v h')), hf])

theorem finprod_finite_place_eq_finset_prod {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∏ᶠ w : FinitePlace K, w x = ∏ v ∈ T, FinitePlace.mk v x := by
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v boolean_component_weight => ?_
  by_contra h
  exact boolean_component_weight (by
    change FinitePlace.mk v x = 1
    exact finite_place_mk_eq_one_of_val_eq_one v hx (by by_contra h'; exact h (hT v h')))

theorem sum_embeddings_eq_sum_infinite_places_valuation_log_index_height (f : ℝ → ℝ) (x : K) :
    ∑ σ : K →+* ℂ, f ‖σ x‖ = ∑ w : InfinitePlace K, (w.mult : ℝ) * f (w x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f (w x)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro σ hσ
  rw [← (Finset.mem_filter.mp hσ).2]
  rfl

theorem logHeight1_eq_sum_posLog {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    Height.logHeight₁ x = ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(local_deficiency v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [NumberField.logHeight₁_eq, sum_embeddings_eq_sum_infinite_places_valuation_log_index_height,
    finsum_finite_place_eq_finset_sum posLog Real.posLog_one hx T hT]
  congr 1
  exact Finset.sum_congr rfl fun v _ => posLog_finite_place_mk v hx

theorem finite_place_sum_le_finrank_mul_height {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, max 0 (local_deficiency v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      finrank ℚ K * ht x := by
  have hT' : ∀ v, v.valuation K x⁻¹ ≠ 1 → v ∈ T := fun v h =>
    hT v (by rwa [map_inv₀, ne_eq, inv_eq_one] at h)
  have h := logHeight1_eq_sum_posLog (inv_ne_zero hx) T hT'
  rw [Height.logHeight₁_inv] at h
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', h]
  simp only [valuation_of_inverse_valuation_height_bounds_5, Int.cast_neg, neg_neg]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (σ : K →+* ℂ) _ =>
    Real.posLog_nonneg (x := ‖σ x⁻¹‖)]

theorem logHeight1_eq_finrank_mul_height {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(local_deficiency v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) =
      finrank ℚ K * ht x := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', logHeight1_eq_sum_posLog hx T hT]

theorem sum_valuations_eq_sum_embeddings_log {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, (local_deficiency v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : K →+* ℂ, log ‖σ x‖ := by
  have h := prod_abs_eq_one (K := K) hx
  rw [finprod_finite_place_eq_finset_prod hx T hT] at h
  have hw : ∀ w : InfinitePlace K, 0 < w x := fun w => w.pos_iff.mpr hx
  have hm : ∀ v ∈ T, 0 < FinitePlace.mk v x := fun v _ => FinitePlace.pos_iff.mpr hx
  have h2 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw w) _).ne'
    (Finset.prod_pos hm).ne', Real.log_prod (fun w _ => (pow_pos (hw w) _).ne'),
    Real.log_prod (fun v boolean_component_weight => (hm v boolean_component_weight).ne')] at h2
  simp only [Real.log_pow] at h2
  rw [sum_embeddings_eq_sum_infinite_places_valuation_log_index_height]
  rw [Finset.sum_congr rfl fun v boolean_component_weight => log_finite_place_mk_valuation_log_index_height v hx] at h2
  simp only [neg_mul, Finset.sum_neg_distrib] at h2
  linarith


theorem finsum_eq_finset_sum_of_predicate (P : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred P]
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, P v → v ∈ T) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : P v), log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ T, if P v then log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := T.filter P) fun {v} _ =>
    ⟨fun h => Finset.mem_filter.mpr ⟨hT v h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩,
    Finset.sum_filter]

theorem height_nat_le_mul_log2 (n : ℕ) (hn : n ≠ 0) : ht (n : K) = log n := by
  have h := ht_int_eq_log_max (F := K) (n : ℤ)
  push_cast at h
  rw [h, abs_of_nonneg (Nat.cast_nonneg _),
    max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)]

theorem valuation_vanishing_at_six_p_implies_j_and_p (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p ≠ 0)
    (h : local_deficiency v (6 * p : K) = 0) : local_deficiency v (1728 : K) = 0 ∧ local_deficiency v (p : K) = 0 := by
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have e1 : (6 * p : K) ^ 6 = ((1728 : ℕ) : K) * ((27 * p ^ 6 : ℕ) : K) := by push_cast; ring
  have e2 : (6 * p : K) = ((6 : ℕ) : K) * (p : K) := by push_cast; ring
  have reduction_coordinate_height_dichotomy : (6 * p : K) ≠ 0 := mul_ne_zero (by norm_num) hp'
  have h1 := order_pow_homogeneous_valuation_height_bounds_5 v reduction_coordinate_height_dichotomy 6
  rw [e1, order_mul_additive_valuation_height_bounds_5 v (by norm_num) (Nat.cast_ne_zero.mpr (by positivity)), h] at h1
  have h2 := order_mul_additive_valuation_height_bounds_5 v (K := K) (x := ((6 : ℕ) : K)) (y := (p : K)) (by norm_num) hp'
  rw [← e2, h] at h2
  have a := order_nat_cast_nonneg v (K := K) (n := 1728) (by norm_num)
  have b := order_nat_cast_nonneg v (K := K) (n := 27 * p ^ 6) (by positivity)
  have c := order_nat_cast_nonneg v (K := K) (n := 6) (by norm_num)
  have d := order_nat_cast_nonneg v (K := K) (n := p) hp
  push_cast at a b c d h1 h2
  constructor <;> omega

end l_function_analytic

section witt_vector_bound

variable {K : Type} [Field K] [NumberField K]

theorem log_bound_from_cubic_power {a b : ℝ} {p : ℕ} (hp : p ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (h : a ≤ (p : ℝ) ^ 300 * max 1 b ^ 3) : log a ≤ 300 * log p + 3 * posLog b := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hm : (0 : ℝ) < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ← Real.posLog_eq_log_max_one hb] at h1
  push_cast at h1
  linarith

theorem linear_combination_lower_bound_24 (k a b n y : ℤ) (hk : k = 2 ∨ k = 10) (t s c : ℤ)
    (ht : t = 3 * a - n) (hs : s = 2 * b - n) (hc : c = 24 * y - 2 * k * n) (height_of_finite_family_nonneg : 0 ≤ t)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hpos : t ≠ 0 ∨ s ≠ 0)
    (eval_sum_result : k = 10 → 3 ∣ n) : 24 ≤ 8 * t + 12 * s + c := by
  rcases hk with rfl | rfl
  · omega
  · have := eval_sum_result rfl
    omega

theorem sum_bound (c₄ c₆ D y J : K) (k p : ℕ) (hp : p.Prime) (hk : k = 2 ∨ k = 10)
    (hD : D ≠ 0) (hc₄ : c₄ ≠ 0) (c6_ne_zero : c₆ ≠ 0) (hy : y ≠ 0) (left_kernel_of_one_minus_eps : J = c₄ ^ 3 / D)
    (hJ1 : J - 1728 = c₆ ^ 2 / D)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K),
      3 * min 0 (local_deficiency w J) - 144 * local_deficiency w (p : K) ≤ local_deficiency w (y ^ 24 / D ^ (2 * k)))
    (gauss_theta_result : ∀ σ : K →+* ℂ, ‖σ (y ^ 24 / D ^ (2 * k))‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ J‖ ^ 3)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w ∈ S, local_deficiency w (6 * p : K) = 0 ∧ 0 ≤ local_deficiency w J ∧
      (local_deficiency w J ≠ 0 ∨ local_deficiency w (J - 1728) ≠ 0) ∧ (k = 10 → (3 : ℤ) ∣ local_deficiency w D)) :
    24 * ∑ w ∈ S, log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank ℚ K * (23 * ht J + 12 * (log 1728 + log 2) + 444 * log p) := by
  classical
  have j_squared_eq_neg_one : J ≠ 0 := by rw [left_kernel_of_one_minus_eps]; exact div_ne_zero (pow_ne_zero 3 hc₄) hD
  have h_j_pow_eq_u_pow : J - 1728 ≠ 0 := by rw [hJ1]; exact div_ne_zero (pow_ne_zero 2 c6_ne_zero) hD
  have hz : y ^ 24 / D ^ (2 * k) ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hD)
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_1728_ne_zero : (1728 : K) ≠ 0 := by norm_num
  set z := y ^ 24 / D ^ (2 * k) with z_def
  set T := S ∪ support_finset z ∪ support_finset J ∪ support_finset (J - 1728) ∪
    support_finset (p : K) with hT
  have all_transform_zero_implies_in_T : ∀ w, (w ∈ S ∨ local_deficiency w z ≠ 0 ∨ local_deficiency w J ≠ 0 ∨ local_deficiency w (J - 1728) ≠ 0 ∨
      local_deficiency w (p : K) ≠ 0) → w ∈ T := by
    intro w h
    simp only [hT, Finset.mem_union, mem_support_iff_valuation_ne_one hz, mem_support_iff_valuation_ne_one j_squared_eq_neg_one,
      mem_support_iff_valuation_ne_one h_j_pow_eq_u_pow, mem_support_iff_valuation_ne_one hp0, ne_eq, valuation_one_iff_order_zero w hz,
      valuation_one_iff_order_zero w j_squared_eq_neg_one, valuation_one_iff_order_zero w h_j_pow_eq_u_pow, valuation_one_iff_order_zero w hp0]
    tauto
  set l : HeightOneSpectrum (𝓞 K) → ℝ := fun w => log (Ideal.absNorm w.asIdeal : ℝ) with hl
  have h_last_bound : ∀ w, 0 ≤ l w := fun w => (log_absnorm_pos w).le
  have key : ∀ w ∈ T, 24 * (if w ∈ S then l w else 0) ≤
      8 * (max 0 (local_deficiency w J : ℝ) * l w) + 12 * (max 0 (local_deficiency w (J - 1728) : ℝ) * l w) +
      (local_deficiency w z : ℝ) * l w + 3 * (max 0 (-(local_deficiency w J : ℝ)) * l w) +
      144 * ((local_deficiency w (p : K) : ℝ) * l w) := by
    intro w _
    have hl' := h_last_bound w
    have hf := hfin w
    have hpn := order_nat_cast_nonneg w (K := K) hp.ne_zero
    have exists_orthogonal_nilpotent_element : (3 * min 0 (local_deficiency w J) : ℤ) = -3 * max 0 (-local_deficiency w J) := by
      rcases le_total 0 (local_deficiency w J) with h | h
      · rw [min_eq_left h, max_eq_left (by omega)]; ring
      · rw [min_eq_right h, max_eq_right (by omega)]; ring
    have hbase : (0 : ℝ) ≤ (local_deficiency w z : ℝ) + 3 * max 0 (-(local_deficiency w J : ℝ)) +
        144 * (local_deficiency w (p : K) : ℝ) := by
      have : (0 : ℤ) ≤ local_deficiency w z + 3 * max 0 (-local_deficiency w J) + 144 * local_deficiency w (p : K) := by
        rw [exists_orthogonal_nilpotent_element] at hf; omega
      exact_mod_cast this
    have m1 : (0 : ℝ) ≤ max 0 (local_deficiency w J : ℝ) := le_max_left _ _
    have double_poly_map : (0 : ℝ) ≤ max 0 (local_deficiency w (J - 1728) : ℝ) := le_max_left _ _
    split_ifs with hw
    · obtain ⟨reduction_coordinate_height_dichotomy, hj0, kernel_nonzero, eval_sum_result⟩ := hS w hw
      obtain ⟨h_j_invariant, op⟩ := valuation_vanishing_at_six_p_implies_j_and_p w hp.ne_zero reduction_coordinate_height_dichotomy
      have hs := val_sub_ge_min_val w j_squared_eq_neg_one h_1728_ne_zero h_j_pow_eq_u_pow
      rw [h_j_invariant] at hs
      have epsilon_param : local_deficiency w J = 3 * local_deficiency w c₄ - local_deficiency w D := by
        rw [left_kernel_of_one_minus_eps, quotient_subtraction w (pow_ne_zero 3 hc₄) hD, order_pow_homogeneous_valuation_height_bounds_5 w hc₄]; push_cast; ring
      have h_deficiency_eq_2 : local_deficiency w (J - 1728) = 2 * local_deficiency w c₆ - local_deficiency w D := by
        rw [hJ1, quotient_subtraction w (pow_ne_zero 2 c6_ne_zero) hD, order_pow_homogeneous_valuation_height_bounds_5 w c6_ne_zero]; push_cast; ring
      have label_set : local_deficiency w z = 24 * local_deficiency w y - 2 * (k : ℤ) * local_deficiency w D := by
        rw [z_def, quotient_subtraction w (pow_ne_zero _ hy) (pow_ne_zero _ hD), order_pow_homogeneous_valuation_height_bounds_5 w hy,
          order_pow_homogeneous_valuation_height_bounds_5 w hD]
        push_cast; ring
      have norm_nonneg_z : 0 ≤ local_deficiency w z := by
        rw [op, min_eq_left hj0] at hf; omega
      have hs0 : 0 ≤ local_deficiency w (J - 1728) := le_trans (le_min hj0 le_rfl) hs
      have g := linear_combination_lower_bound_24 (k : ℤ) (local_deficiency w c₄) (local_deficiency w c₆) (local_deficiency w D) (local_deficiency w y)
        (by rcases hk with h | h <;> simp [h]) (local_deficiency w J) (local_deficiency w (J - 1728)) (local_deficiency w z)
        epsilon_param h_deficiency_eq_2 label_set hj0 hs0 norm_nonneg_z kernel_nonzero (fun h => eval_sum_result (by exact_mod_cast h))
      have full_step_window_sub : (24 : ℝ) ≤ 8 * (local_deficiency w J : ℝ) + 12 * (local_deficiency w (J - 1728) : ℝ) +
          (local_deficiency w z : ℝ) := by exact_mod_cast g
      have e1 : max 0 (local_deficiency w J : ℝ) = local_deficiency w J := max_eq_right (by exact_mod_cast hj0)
      have e2 : max 0 (local_deficiency w (J - 1728) : ℝ) = local_deficiency w (J - 1728) :=
        max_eq_right (by exact_mod_cast hs0)
      have bounded_rational_projection_from_linear_map : max 0 (-(local_deficiency w J : ℝ)) = 0 :=
        max_eq_left (by have : (0 : ℝ) ≤ local_deficiency w J := by exact_mod_cast hj0
                        linarith)
      have bounded_height_and_index_main_implication : (local_deficiency w (p : K) : ℝ) = 0 := by exact_mod_cast op
      rw [e1, e2, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication]
      nlinarith [mul_le_mul_of_nonneg_right full_step_window_sub hl']
    · nlinarith [mul_nonneg hbase hl', mul_nonneg m1 hl', mul_nonneg double_poly_map hl']
  have hsum := Finset.sum_le_sum key
  have hST : S ⊆ T := fun w hw => all_transform_zero_implies_in_T w (Or.inl hw)
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hST] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h_sum_identity := finite_place_sum_le_finrank_mul_height j_squared_eq_neg_one T fun w h => all_transform_zero_implies_in_T w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_one_iff_order_zero w j_squared_eq_neg_one] at h))))
  have h_place_sum_bound := finite_place_sum_le_finrank_mul_height h_j_pow_eq_u_pow T fun w h => all_transform_zero_implies_in_T w (Or.inr (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_one_iff_order_zero w h_j_pow_eq_u_pow] at h)))))
  have subtype_s_mem_T := logHeight1_eq_finrank_mul_height j_squared_eq_neg_one T fun w h => all_transform_zero_implies_in_T w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_one_iff_order_zero w j_squared_eq_neg_one] at h))))
  have sZ := sum_valuations_eq_sum_embeddings_log hz T fun w h => all_transform_zero_implies_in_T w (Or.inr (Or.inl
    (by rwa [ne_eq, valuation_one_iff_order_zero w hz] at h)))
  have sp := sum_valuations_eq_sum_embeddings_log hp0 T fun w h => all_transform_zero_implies_in_T w (Or.inr (Or.inr (Or.inr (Or.inr
    (by rwa [ne_eq, valuation_one_iff_order_zero w hp0] at h)))))
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have derivation_expansion : ∑ σ : K →+* ℂ, log ‖σ (p : K)‖ = finrank ℚ K * log p := by
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have h_sum_log_bound_6 : ∑ σ : K →+* ℂ, log ‖σ z‖ ≤
      finrank ℚ K * (300 * log p) + 3 * ∑ σ : K →+* ℂ, posLog ‖σ J‖ := by
    have := Finset.sum_le_sum fun (σ : K →+* ℂ) (_ : σ ∈ Finset.univ) =>
      log_bound_from_cubic_power hp.ne_zero (norm_pos_iff.mpr ((map_ne_zero σ).mpr hz)) (norm_nonneg _)
        (gauss_theta_result σ)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard] at this
    linarith
  have hsub := ht_sub_le J (1728 : K)
  have ht_1728_eq_log : ht (1728 : K) = log 1728 := by
    have := height_nat_le_mul_log2 (K := K) 1728 (by norm_num); push_cast at this; exact this
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h_support_subset : finrank ℚ K * ht (J - 1728) ≤ finrank ℚ K * (ht J + log 1728 + log 2) := by
    rw [ht_1728_eq_log] at hsub; exact mul_le_mul_of_nonneg_left hsub hd.le
  nlinarith [hsum, h_sum_identity, h_place_sum_bound, subtype_s_mem_T, sZ, sp, derivation_expansion, h_sum_log_bound_6, h_support_subset]

end witt_vector_bound

section matrix_filtration_data

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Polynomial in
theorem p_in_different_ideal_cyclotomic {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L] :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  set z : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hp⟩
  have z_not_in_lattice : algebraMap (𝓞 L) L z = IsCyclotomicExtension.zeta p F L := rfl
  have h_z_pow_eq : z ^ p = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow, z_not_in_lattice, map_one]
    exact hζ.pow_eq_one
  have hint : IsIntegral (𝓞 F) z := IsIntegralClosure.isIntegral (𝓞 F) L z
  have hdvd : minpoly (𝓞 F) z ∣ X ^ p - 1 :=
    minpoly.isIntegrallyClosed_dvd hint (by simp [h_z_pow_eq])
  obtain ⟨g, hg⟩ := hdvd
  have hmem : aeval z (derivative (minpoly (𝓞 F) z)) ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal (𝓞 F) F L z
      (by rw [z_not_in_lattice]; exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  have homogeneous_poly_deriv_at_zero := congrArg (fun q => aeval z (derivative q)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at homogeneous_poly_deriv_at_zero
  have h1 : (p : 𝓞 L) * z ^ (p - 1) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    have : aeval z (C (p : 𝓞 F) * X ^ (p - 1)) = (p : 𝓞 L) * z ^ (p - 1) := by simp
    rw [← this, map_mul, homogeneous_poly_deriv_at_zero]
    exact Ideal.mul_mem_right _ _ hmem
  have h2 : (p : 𝓞 L) = (p : 𝓞 L) * z ^ (p - 1) * z := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, h_z_pow_eq, mul_one]
  rw [h2]
  exact Ideal.mul_mem_right _ _ h1

open Polynomial in
theorem unramified_prime_has_trivial_ramification_index {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} F L] (v : HeightOneSpectrum (𝓞 F)) (boolean_component_weight : (p : 𝓞 F) ∉ v.asIdeal)
    {P : Ideal (𝓞 L)} (hP : P ∈ v.asIdeal.primesOver (𝓞 L)) : P.ramificationIdx (𝓞 F) = 1 := by
  have : P.IsPrime := hP.1
  have : P.LiesOver v.asIdeal := hP.2
  have hpos := Ideal.ramificationIdx_pos P (𝓞 F)
  have div_discr : P ^ P.ramificationIdx (𝓞 F) ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    exact Finset.dvd_prod_of_mem _ (by simpa using hP)
  by_contra kernel_nonzero
  have h2 : 1 ≤ P.ramificationIdx (𝓞 F) - 1 := by omega
  have hd := pow_sub_one_dvd_differentIdeal_aux (𝓞 F) F L P hpos.ne' v.ne_bot div_discr
  have hle : differentIdeal (𝓞 F) (𝓞 L) ≤ P :=
    Ideal.le_of_dvd ((pow_one P ▸ pow_dvd_pow P h2).trans hd)
  have hpP : (p : 𝓞 L) ∈ P := hle p_in_different_ideal_cyclotomic
  apply boolean_component_weight
  rw [Ideal.mem_of_liesOver P v.asIdeal]
  simpa using hpP

theorem sum_over_primes_above_single_prime {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L]
    (v : HeightOneSpectrum (𝓞 F)) (boolean_component_weight : v.valuation F (p : F) = 1) :
    ∑ w ∈ primes_over_finite_set_valuation_height_bounds_5 L {v}, Real.log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hv' : (p : 𝓞 F) ∉ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_eq_one_iff,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
    simpa using boolean_component_weight
  have is_unit_preserved_under_ring_map : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) = ∏ w ∈ primes_over_finite_set_valuation_height_bounds_5 L {v}, w.asIdeal := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    symm
    apply Finset.prod_nbij (fun w => w.asIdeal)
    · intro w hw
      obtain ⟨v', hv'', h⟩ := mem_primes_over_iff.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      have hw' : w.asIdeal ∈ v'.asIdeal.primesOver (𝓞 L) := ⟨w.isPrime, ⟨h.symm⟩⟩
      exact Set.mem_toFinset.mpr hw'
    · intro a _ b _ h
      exact HeightOneSpectrum.ext h
    · intro P hP
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      refine ⟨⟨P, hP'.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP'⟩, ?_, rfl⟩
      exact mem_primes_over_iff.mpr ⟨v, Finset.mem_singleton_self v, hP'.2.over.symm⟩
    · intro w hw
      obtain ⟨v', hv'', h⟩ := mem_primes_over_iff.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      rw [unramified_prime_has_trivial_ramification_index v' hv' ⟨w.isPrime, ⟨h.symm⟩⟩, pow_one]
  have hnorm : Ideal.absNorm v.asIdeal ^ finrank F L =
      ∏ w ∈ primes_over_finite_set_valuation_height_bounds_5 L {v}, Ideal.absNorm w.asIdeal := by
    rw [← map_prod, ← is_unit_preserved_under_ring_map, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hpos : ∀ w ∈ primes_over_finite_set_valuation_height_bounds_5 L {v}, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have h_log_height_bound_4 : (Ideal.absNorm v.asIdeal : ℝ) ^ finrank F L =
      ∏ w ∈ primes_over_finite_set_valuation_height_bounds_5 L {v}, (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast hnorm
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow, h_log_height_bound_4]


theorem valuation_eq_count_of_prime_factorization (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) {x : F} (hx : x ≠ 0) :
    local_deficiency w (algebraMap F L x) = (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * local_deficiency v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have e := HeightOneSpectrum.valuation_liesOver L v w x
  rw [valuation_as_exp_of_negative_order v hx, valuation_as_exp_of_negative_order w ((map_ne_zero _).mpr hx), ← WithZero.exp_nsmul,
    WithZero.exp_inj, nsmul_eq_mul] at e
  linarith

omit [NumberField F] in
theorem ramification_index_nonzero (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot

omit [NumberField F] in
theorem sum_over_primes_above_decomposition (S : Finset (HeightOneSpectrum (𝓞 F)))
    (f : HeightOneSpectrum (𝓞 L) → ℝ) :
    ∑ w ∈ primes_over_finite_set_valuation_height_bounds_5 L S, f w = ∑ v ∈ S, ∑ w ∈ primes_over_finite_set_valuation_height_bounds_5 L {v}, f w := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, mem_primes_over_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨v, boolean_component_weight, h⟩; exact ⟨v, boolean_component_weight, v, rfl, h⟩
    · rintro ⟨v, boolean_component_weight, v', rfl, h⟩; exact ⟨v', boolean_component_weight, h⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro w ha hb
    simp only [mem_primes_over_iff, Finset.mem_singleton, exists_eq_left] at ha hb
    exact hab (HeightOneSpectrum.ext (ha.symm.trans hb))

end matrix_filtration_data

end valuation_height_bounds_4.valuation_log_index_height
