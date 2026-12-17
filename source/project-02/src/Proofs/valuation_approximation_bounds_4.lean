import Proofs.nonarch_valuation_classes

namespace bounded_height_framework.scheme_height_bounds.binary_tree.valuation_approximation_bounds

open Filter

variable {K : Type} [Field K]

def witt_coefficient_filter_condition (s : Finset K) (τ : valuation_data_valuation_norm_height_bounds K) : Prop := ∀ a ∈ s, τ.v (τ.φ a) ≤ 1

def MainHypothesis (s : Finset K) (D B : ℕ) (c : K) (τ : valuation_data_valuation_norm_height_bounds K) : Prop :=
  witt_coefficient_filter_condition s τ → τ.v ((D : τ.k) * τ.φ c) ≤ B ∧ (IsNonarchimedean τ.v → τ.v ((D : τ.k) * τ.φ c) ≤ 1)

def admissible_growth (s : Finset K) (c : K) : Prop := ∃ D B : ℕ, D ≠ 0 ∧ ∀ᶠ τ in gen K, MainHypothesis s D B c τ

theorem self_le_one_mul {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

theorem nonarchimedean_absval_nat_le_one {k : Type} [Field k] {v : AbsoluteValue k ℝ} (hna : IsNonarchimedean v) (n : ℕ) :
    v (n : k) ≤ 1 :=
  hna.apply_natCast_le_one (by simp) (by simp)

omit [Field K] in
theorem property_monotone_in_b {s : Finset K} {D B B' : ℕ} {c : K} {τ : valuation_data_valuation_norm_height_bounds K} (h : MainHypothesis s D B c τ) (hB : B ≤ B') :
    MainHypothesis s D B' c τ := fun hs =>
  ⟨(h hs).1.trans (by exact_mod_cast hB), (h hs).2⟩

omit [Field K] in
theorem approximation_scale {s : Finset K} {D B : ℕ} {c : K} {τ : valuation_data_valuation_norm_height_bounds K} (h : MainHypothesis s D B c τ) (E : ℕ) :
    MainHypothesis s (E * D) (E * B) c τ := by
  intro hs
  obtain ⟨h1, h2⟩ := h hs
  have e : ((E * D : ℕ) : τ.k) * τ.φ c = (E : τ.k) * ((D : τ.k) * τ.φ c) := by push_cast; ring
  rw [e, map_mul]
  refine ⟨?_, fun hna => self_le_one_mul (nonarchimedean_absval_nat_le_one hna E) (τ.v.nonneg _) (h2 hna)⟩
  push_cast
  exact mul_le_mul (τ.v.apply_nat_le_self E) h1 (τ.v.nonneg _) (Nat.cast_nonneg _)

theorem val_lt_one_add {s : Finset K} {D1 sl2_triple_module_conversion D2 etale_lifting : ℕ} {c1 c2 : K} {τ : valuation_data_valuation_norm_height_bounds K} (h1 : MainHypothesis s D1 sl2_triple_module_conversion c1 τ)
    (h2 : MainHypothesis s D2 etale_lifting c2 τ) (he : τ.φ (c1 + c2) = τ.φ c1 + τ.φ c2) :
    MainHypothesis s (D1 * D2) (D2 * sl2_triple_module_conversion + D1 * etale_lifting) (c1 + c2) τ := by
  intro hs
  obtain ⟨a1, exponential_size_bound⟩ := h1 hs
  obtain ⟨a2, product_le_exponential⟩ := h2 hs
  have e : ((D1 * D2 : ℕ) : τ.k) * τ.φ (c1 + c2) =
      (D2 : τ.k) * ((D1 : τ.k) * τ.φ c1) + (D1 : τ.k) * ((D2 : τ.k) * τ.φ c2) := by
    rw [he]; push_cast; ring
  rw [e]
  refine ⟨?_, fun hna => ?_⟩
  · calc _ ≤ τ.v ((D2 : τ.k) * ((D1 : τ.k) * τ.φ c1)) + τ.v ((D1 : τ.k) * ((D2 : τ.k) * τ.φ c2)) :=
          τ.v.add_le _ _
      _ ≤ (D2 : ℝ) * sl2_triple_module_conversion + D1 * etale_lifting := by
        rw [map_mul τ.v (D2 : τ.k) ((D1 : τ.k) * τ.φ c1), map_mul τ.v (D1 : τ.k) ((D2 : τ.k) * τ.φ c2)]
        exact add_le_add (mul_le_mul (τ.v.apply_nat_le_self _) a1 (τ.v.nonneg _) (Nat.cast_nonneg _))
          (mul_le_mul (τ.v.apply_nat_le_self _) a2 (τ.v.nonneg _) (Nat.cast_nonneg _))
      _ = _ := by push_cast; ring
  · refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact self_le_one_mul (nonarchimedean_absval_nat_le_one hna _) (τ.v.nonneg _) (exponential_size_bound hna)
    · exact self_le_one_mul (nonarchimedean_absval_nat_le_one hna _) (τ.v.nonneg _) (product_le_exponential hna)

theorem val_lt_one_mul_integral {s : Finset K} {D1 sl2_triple_module_conversion D2 etale_lifting : ℕ} {c1 c2 : K} {τ : valuation_data_valuation_norm_height_bounds K} (h1 : MainHypothesis s D1 sl2_triple_module_conversion c1 τ)
    (h2 : MainHypothesis s D2 etale_lifting c2 τ) (he : τ.φ (c1 * c2) = τ.φ c1 * τ.φ c2) :
    MainHypothesis s (D1 * D2) (sl2_triple_module_conversion * etale_lifting) (c1 * c2) τ := by
  intro hs
  obtain ⟨a1, exponential_size_bound⟩ := h1 hs
  obtain ⟨a2, product_le_exponential⟩ := h2 hs
  have e : ((D1 * D2 : ℕ) : τ.k) * τ.φ (c1 * c2) = ((D1 : τ.k) * τ.φ c1) * ((D2 : τ.k) * τ.φ c2) := by
    rw [he]; push_cast; ring
  rw [e, map_mul]
  refine ⟨?_, fun hna => self_le_one_mul (exponential_size_bound hna) (τ.v.nonneg _) (product_le_exponential hna)⟩
  push_cast
  exact mul_le_mul a1 a2 (τ.v.nonneg _) (Nat.cast_nonneg _)

theorem approximation_rational_element [CharZero K] (s : Finset K) (q : ℚ) :
    ∀ᶠ τ in gen K, MainHypothesis s q.den q.num.natAbs (algebraMap ℚ K q) τ := by
  have hq : ((q.den : ℕ) : K) * algebraMap ℚ K q = (q.num : K) := by
    have hd : ((q.den : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    rw [eq_ratCast, Rat.cast_def]
    field_simp
  have h := phi_converges_to_ring_hom (K := K)
  filter_upwards [h.mul ((q.den : ℕ) : K) (algebraMap ℚ K q), h.natCast q.den, h.map_intCast_2 q.num]
    with τ e1 e2 eval_one_neg_three_sum_twelve
  have e : ((q.den : ℕ) : τ.k) * τ.φ (algebraMap ℚ K q) = (q.num : τ.k) := by
    rw [← e2, ← e1, hq, eval_one_neg_three_sum_twelve]
  intro _
  rw [e]
  refine ⟨?_, fun hna => hna.apply_intCast_le_one (by simp) (by simp) fun a => map_neg_eq_map τ.v a⟩
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg q.num <;> rw [hm] <;> simp [τ.v.apply_nat_le_self]

theorem approximation_adjoin_element [CharZero K] (s : Finset K) {c : K} (hc : c ∈ Algebra.adjoin ℚ (s : Set K)) :
    admissible_growth s c := by
  have h := phi_converges_to_ring_hom (K := K)
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1, 1, one_ne_zero, .of_forall fun τ hs => ?_⟩
    have hx1 := hs x hx
    simp only [Nat.cast_one, one_mul]
    exact ⟨hx1, fun _ => hx1⟩
  | algebraMap q => exact ⟨q.den, q.num.natAbs, q.den_ne_zero, approximation_rational_element s q⟩
  | add x y _ _ hx hy =>
    obtain ⟨D1, sl2_triple_module_conversion, h1, e1⟩ := hx
    obtain ⟨D2, etale_lifting, h2, e2⟩ := hy
    refine ⟨D1 * D2, D2 * sl2_triple_module_conversion + D1 * etale_lifting, mul_ne_zero h1 h2, ?_⟩
    filter_upwards [e1, e2, h.add x y] with τ a b e
    exact val_lt_one_add a b e
  | mul x y _ _ hx hy =>
    obtain ⟨D1, sl2_triple_module_conversion, h1, e1⟩ := hx
    obtain ⟨D2, etale_lifting, h2, e2⟩ := hy
    refine ⟨D1 * D2, sl2_triple_module_conversion * etale_lifting, mul_ne_zero h1 h2, ?_⟩
    filter_upwards [e1, e2, h.mul x y] with τ a b e
    exact val_lt_one_mul_integral a b e

theorem approximation_finite_family (s : Finset K) (c : ℕ → K) (n : ℕ) (h : ∀ i < n, admissible_growth s (c i)) :
    ∃ D B : ℕ, D ≠ 0 ∧ ∀ᶠ τ in gen K, ∀ i < n, MainHypothesis s D B (c i) τ := by
  induction n with
  | zero => exact ⟨1, 0, one_ne_zero, .of_forall fun τ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨D1, sl2_triple_module_conversion, h1, e1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨D2, etale_lifting, h2, e2⟩ := h n (by omega)
    refine ⟨D2 * D1, D2 * sl2_triple_module_conversion + D1 * etale_lifting, mul_ne_zero h2 h1, ?_⟩
    filter_upwards [e1, e2] with τ a b i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact property_monotone_in_b (approximation_scale (a i hi) D2) (by omega)
    · have := approximation_scale b D1
      rw [mul_comm D1 D2] at this
      exact property_monotone_in_b this (by omega)

theorem nonarchimedean_sum_bound_valuation_approximation_bounds_4 {k : Type} [Field k] (v : AbsoluteValue k ℝ) (hna : IsNonarchimedean v) {ι : Type}
    (S : Finset ι) (f : ι → k) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ S, v (f i) ≤ M) :
    v (∑ i ∈ S, f i) ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hM
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (hna _ _).trans (max_le (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem valuation_rational_power_bound {k : Type} [Field k] (v : AbsoluteValue k ℝ) (n : ℕ) (b : ℕ → k) (w : k)
    (hw : ∑ i ∈ Finset.range n, b i * w ^ i + w ^ n = 0) (C : ℕ) (hb : ∀ i < n, v (b i) ≤ C) :
    v w ≤ ((max 1 (n * C) : ℕ) : ℝ) ∧ (IsNonarchimedean v → (∀ i < n, v (b i) ≤ 1) → v w ≤ 1) := by
  have key : v w ^ n = v (∑ i ∈ Finset.range n, b i * w ^ i) := by
    rw [← map_pow, eq_neg_of_add_eq_zero_right hw, map_neg_eq_map]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero => simp at hw
    | succ m => exact ⟨m, rfl⟩
  constructor
  · by_contra hlt
    replace hlt := not_le.mp hlt
    have h1 : 1 < v w := lt_of_le_of_lt (by exact_mod_cast le_max_left 1 ((m + 1) * C)) hlt
    have h2 : (((m + 1) * C : ℕ) : ℝ) < v w :=
      lt_of_le_of_lt (by exact_mod_cast le_max_right 1 ((m + 1) * C)) hlt
    have hs : v (∑ i ∈ Finset.range (m + 1), b i * w ^ i) ≤
        ∑ _i ∈ Finset.range (m + 1), (C : ℝ) * v w ^ m := by
      refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [map_mul, map_pow]
      exact mul_le_mul (hb i (Finset.mem_range.mp hi))
        (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (pow_nonneg (v.nonneg _) _) (Nat.cast_nonneg _)
    rw [← key, Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ] at hs
    have hp : 0 < v w ^ m := pow_pos (zero_lt_one.trans h1) m
    push_cast at h2 hs
    nlinarith
  · intro hna hb1
    by_contra hlt
    replace hlt := not_le.mp hlt
    have hs : v (∑ i ∈ Finset.range (m + 1), b i * w ^ i) ≤ v w ^ m :=
      nonarchimedean_sum_bound_valuation_approximation_bounds_4 v hna _ _ (pow_nonneg (v.nonneg _) _) fun i hi => by
        rw [map_mul, map_pow]
        calc v (b i) * v w ^ i ≤ 1 * v w ^ m :=
              mul_le_mul (hb1 i (Finset.mem_range.mp hi))
                (pow_le_pow_right₀ hlt.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
                (pow_nonneg (v.nonneg _) _) zero_le_one
          _ = _ := one_mul _
    rw [← key, pow_succ] at hs
    have hp : 0 < v w ^ m := pow_pos (zero_lt_one.trans hlt) m
    nlinarith

end bounded_height_framework.scheme_height_bounds.binary_tree.valuation_approximation_bounds

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter valuation_approximation_bounds

theorem opaque_theorem_statement_j : statement_j_alias := by
  intro K _ _ s y hy
  obtain ⟨p, hm, hp⟩ := hy
  let c : ℕ → K := fun i => (p.coeff i : K)
  have hrel : ∑ i ∈ Finset.range p.natDegree, c i * y ^ i + y ^ p.natDegree = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree] at hp
    simpa [c] using hp
  obtain ⟨n, hrel⟩ : ∃ n, ∑ i ∈ Finset.range n, c i * y ^ i + y ^ n = 0 := ⟨_, hrel⟩
  obtain ⟨D, B, hD, homogeneous_form_eval_diophantine_approximation_main_2⟩ := approximation_finite_family s c n fun i _ => approximation_adjoin_element s (p.coeff i).2
  refine ⟨D, max 1 (n * (D ^ n * B)), hD, ?_⟩
  have h := phi_converges_to_ring_hom (K := K)
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, h.map_finset_sum_mul (Finset.range n) c (fun i => y ^ i),
    (eventually_all_finset (Finset.range n)).mpr fun i _ => h.pow y i,
    h.add (∑ i ∈ Finset.range n, c i * y ^ i) (y ^ n), h.pow y n, h.zero_2] with τ aeval_homogeneous_scaling_span_integrality_transcendence e1 e2 eval_one_neg_three_sum_twelve eval_one_plus_three_sum_twelve eval_zero_neg_poly_eq_t_minus_three_sq hs
  have hk : ∑ i ∈ Finset.range n, τ.φ (c i) * τ.φ y ^ i + τ.φ y ^ n = 0 := by
    rw [← eval_zero_neg_poly_eq_t_minus_three_sq, ← hrel, eval_one_neg_three_sum_twelve, e1, eval_one_plus_three_sum_twelve]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [e2 i hi]
  have hw : ∑ i ∈ Finset.range n, ((D : τ.k) ^ (n - i) * τ.φ (c i)) * ((D : τ.k) * τ.φ y) ^ i +
      ((D : τ.k) * τ.φ y) ^ n = 0 := by
    have h0 : (D : τ.k) ^ n * (∑ i ∈ Finset.range n, τ.φ (c i) * τ.φ y ^ i + τ.φ y ^ n) = 0 := by
      rw [hk, mul_zero]
    rw [← h0, mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, ← pow_sub_mul_pow (D : τ.k) (Finset.mem_range.mp hi).le]
    ring
  have hb : ∀ i < n, τ.v ((D : τ.k) ^ (n - i) * τ.φ (c i)) ≤ ((D ^ n * B : ℕ) : ℝ) ∧
      (IsNonarchimedean τ.v → τ.v ((D : τ.k) ^ (n - i) * τ.φ (c i)) ≤ 1) := by
    intro i hi
    obtain ⟨a1, a2⟩ := aeval_homogeneous_scaling_span_integrality_transcendence i hi hs
    have e : (D : τ.k) ^ (n - i) * τ.φ (c i) = (D : τ.k) ^ (n - i - 1) * ((D : τ.k) * τ.φ (c i)) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n - i)]
    rw [e, map_mul, map_pow]
    constructor
    · calc _ ≤ (D : ℝ) ^ (n - i - 1) * B :=
            mul_le_mul (pow_le_pow_left₀ (τ.v.nonneg _) (τ.v.apply_nat_le_self D) _) a1 (τ.v.nonneg _)
              (pow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ (D : ℝ) ^ n * B := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hD) (by omega))
            (Nat.cast_nonneg _)
        _ = _ := by push_cast; ring
    · intro hna
      exact self_le_one_mul (pow_le_one₀ (τ.v.nonneg _) (nonarchimedean_absval_nat_le_one hna D)) (τ.v.nonneg _) (a2 hna)
  obtain ⟨r1, r2⟩ := valuation_rational_power_bound τ.v n _ _ hw (D ^ n * B) fun i hi => (hb i hi).1
  rw [← map_mul]
  exact ⟨r1, fun hna => r2 hna fun i hi => (hb i hi).2 hna⟩

end bounded_height_framework.scheme_height_bounds.binary_tree
