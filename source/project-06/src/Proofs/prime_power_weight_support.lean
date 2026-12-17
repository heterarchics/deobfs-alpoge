module
public import Proofs.recurrence_cost_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.valuation_weight_and_derivation_bounds
open Matrix bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

def prime_power_rational_value (n M : ℕ) (w : Option Nat.Primes) : ℚ :=
  w.elim (1 / (M : ℚ) ^ 2) fun q => if (q : ℕ) ≤ n then ((q : ℕ) : ℚ) ^ (Nat.log q (M ^ 2) + 2) else 1

theorem weight_nonzero_valuation_weight_and_derivation_bounds (n M : ℕ) (hM : 1 ≤ M) (w : Option Nat.Primes) : prime_power_rational_value n M w ≠ 0 := by
  rcases w with _ | q
  · have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp [prime_power_rational_value, this]
  · have : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp only [prime_power_rational_value, Option.elim]
    split_ifs <;> simp [this]

private def primes_up_to_n (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 1)).subtype Nat.Prime

private theorem mem_primes_up_to_n_iff {n : ℕ} {q : Nat.Primes} : q ∈ primes_up_to_n n ↔ (q : ℕ) ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

private def support_candidates (n : ℕ) : Finset (Option Nat.Primes) :=
  insert none ((primes_up_to_n n).map Function.Embedding.some)

private theorem mem_support_candidates_of_weight_ne_one {n M : ℕ} {w : Option Nat.Primes} (h : prime_power_rational_value n M w ≠ 1) :
    w ∈ support_candidates n := by
  rcases w with _ | q
  · simp [support_candidates]
  · have hq : (q : ℕ) ≤ n := by
      by_contra hq
      exact h (by simp [prime_power_rational_value, hq])
    simp [support_candidates, mem_primes_up_to_n_iff, hq]

theorem weight_minus_one_finite_support (n M : ℕ) : (Function.support fun w => prime_power_rational_value n M w - 1).Finite := by
  refine (support_candidates n).finite_toSet.subset fun w hw => mem_support_candidates_of_weight_ne_one (M := M) ?_
  intro h
  exact hw (by simp [h])

private theorem prime_indicator_one (w : Option Nat.Primes) : weighted_norm_adelic_transcendence_setup w 1 = 1 := by
  rcases w with _ | q <;> simp [weighted_norm_adelic_transcendence_setup]

private theorem padic_norm_prime_power_finite_place_padic_norm_formulas (q : ℕ) [Fact q.Prime] (k : ℕ) : padicNorm q ((q : ℚ) ^ k) = ((q : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

private theorem card_primes_up_to_n_bound (n : ℕ) : (primes_up_to_n n).card ≤ n + 1 :=
  calc (primes_up_to_n n).card = ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_subtype _ _
    _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

private theorem log_weight_lower_bound {n M : ℕ} (hM : 1 ≤ M) {q : Nat.Primes} (hq : (q : ℕ) ≤ n) :
    -(2 * Real.log M + 2 * Real.log (n + 1)) ≤ Real.log (weighted_norm_adelic_transcendence_setup (some q) (prime_power_rational_value n M (some q))) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  set m := Nat.log q (M ^ 2)
  have integral_valued_implies_bounded_denominator : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have complex_sign_to_zmod2 : Real.log (weighted_norm_adelic_transcendence_setup (some q) (prime_power_rational_value n M (some q))) = -((m + 2 : ℕ) * Real.log (q : ℕ)) := by
    simp only [weighted_norm_adelic_transcendence_setup, prime_power_rational_value, Option.elim, hq, ↓reduceIte, padic_norm_prime_power_finite_place_padic_norm_formulas]
    push_cast
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have house_pow_le_pow_house : ((q : ℕ) : ℝ) ^ m ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_log_le_self (q : ℕ) (pow_ne_zero 2 (by omega : M ≠ 0))
  have hm : (m : ℝ) * Real.log (q : ℕ) ≤ 2 * Real.log M := by
    have := Real.log_le_log (by positivity) house_pow_le_pow_house
    rwa [Real.log_pow, Real.log_pow] at this
  have hlq : Real.log (q : ℕ) ≤ Real.log (n + 1) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (show (q : ℕ) ≤ n + 1 by omega))
  rw [complex_sign_to_zmod2]
  push_cast
  linarith

theorem sum_log_weight_lower_bound (n M : ℕ) (hM : 1 ≤ M) :
    -((n + 2) * (2 * Real.log M + 2 * Real.log (n + 1))) ≤ ∑ᶠ w, Real.log (weighted_norm_adelic_transcendence_setup w (prime_power_rational_value n M w)) := by
  set T := 2 * Real.log M + 2 * Real.log (n + 1)
  have w_bound : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hln : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hsub : (Function.support fun w => Real.log (weighted_norm_adelic_transcendence_setup w (prime_power_rational_value n M w))) ⊆ ↑(support_candidates n) := by
    intro w hw
    refine mem_support_candidates_of_weight_ne_one (M := M) fun h => hw ?_
    simp [h, prime_indicator_one]
  rw [finsum_eq_sum_of_support_subset _ hsub, support_candidates, Finset.sum_insert (by simp), Finset.sum_map]
  have hnone : Real.log (weighted_norm_adelic_transcendence_setup none (prime_power_rational_value n M none)) = -(2 * Real.log M) := by
    simp only [weighted_norm_adelic_transcendence_setup, prime_power_rational_value, Option.elim]
    push_cast
    rw [abs_of_nonneg (by positivity), one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hsum : ((primes_up_to_n n).card : ℝ) * (-T) ≤
      ∑ q ∈ primes_up_to_n n, Real.log (weighted_norm_adelic_transcendence_setup (Function.Embedding.some q) (prime_power_rational_value n M (Function.Embedding.some q))) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun q hq => log_weight_lower_bound hM (mem_primes_up_to_n_iff.1 hq)
  have hcard : ((primes_up_to_n n).card : ℝ) * T ≤ (n + 1) * T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_primes_up_to_n_bound n) (by positivity)
  rw [hnone]
  nlinarith

private theorem prime_indicator_multiplicative (w : Option Nat.Primes) (s t : ℚ) : weighted_norm_adelic_transcendence_setup w (s * t) = weighted_norm_adelic_transcendence_setup w s * weighted_norm_adelic_transcendence_setup w t := by
  rcases w with _ | q
  · simp [weighted_norm_adelic_transcendence_setup, abs_mul]
  · simp [weighted_norm_adelic_transcendence_setup, padicNorm.mul]

section Prime
variable (q : Nat.Primes) [Fact (q : ℕ).Prime]

private theorem weight_of_prime_eq_inverse : weighted_norm_adelic_transcendence_setup (some q) (q : ℕ) = (((q : ℕ) : ℝ))⁻¹ := by
  simp [weighted_norm_adelic_transcendence_setup, padicNorm.padicNorm_p_of_prime]

omit [Fact (q : ℕ).Prime] in
private theorem weight_bounded_by_one_nonneg_val {t : ℚ} (h : 0 ≤ padicValRat q t) : weighted_norm_adelic_transcendence_setup (some q) t ≤ 1 := by
  by_cases ht : t = 0
  · simp [weighted_norm_adelic_transcendence_setup, ht]
  simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht]
  have hq : (1 : ℚ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
  exact_mod_cast zpow_le_one_of_nonpos₀ hq (neg_nonpos.2 h)

private theorem weight_eq_prime_power_of_valuation {t : ℚ} (ht : t ≠ 0) : weighted_norm_adelic_transcendence_setup (some q) t = weighted_norm_adelic_transcendence_setup (some q) (q : ℕ) ^ padicValRat q t := by
  rw [weight_of_prime_eq_inverse]
  simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht, _root_.inv_zpow']
  push_cast
  rfl

private theorem weight_lt_one_implies_nonneg_valuation {t : ℚ} (h : weighted_norm_adelic_transcendence_setup (some q) ((q : ℕ) * t) < 1) : 0 ≤ padicValRat q t := by
  by_cases ht : t = 0
  · simp [ht]
  have zero_character_bounded_denominator : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  rw [weight_eq_prime_power_of_valuation q (mul_ne_zero zero_character_bounded_denominator ht), weight_of_prime_eq_inverse, padicValRat.mul zero_character_bounded_denominator ht, padicValRat.self q.2.one_lt] at h
  have integral_valued_implies_bounded_denominator : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [_root_.inv_zpow'] at h
  have := (zpow_lt_one_iff_right₀ integral_valued_implies_bounded_denominator).1 h
  omega

omit [Fact (q : ℕ).Prime] in
private theorem weighted_norm_coeff_times_j_lower_bound {j : ℕ} (hj : j ≠ 0) : 1 ≤ weighted_norm_adelic_transcendence_setup (some q) j * (j : ℝ) := by
  have zero_character_bounded_denominator : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hle : ((q : ℕ) : ℚ) ^ padicValNat q j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd
  have key : (1 : ℚ) ≤ padicNorm q j * j := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hj), ← padicValRat_of_nat, _root_.zpow_neg, zpow_natCast,
      inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hle
  simp only [weighted_norm_adelic_transcendence_setup, Option.elim]
  exact_mod_cast key

end Prime

theorem germ_deriv_existence (hP : modular_forms_eisenstein_galois.product_formula_axiom) (hB : rational_smallness_equivalence) {𝒢 : Germ ℚ} {n M : ℕ} (hM : 1 ≤ M)
    {ι μ κ β : Type} [Fintype ι] [Fintype μ] [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (hξ : ∀ l, 𝒢.z.val (ξ l) ≠ 0)
    (hf : ∀ l, 𝒢.z.val (f l) ≠ 0) (h : 𝒢.schanuel_constants n M ξ f v u) (w : Option Nat.Primes) (y : β → ℚ)
    (hy : witt_coefficient_filter_condition w 1 (𝒢.z.val ∘ f) (y ᵥ* 𝒢.row_at_label u f)) :
    ∃ y' : κ → ℚ, witt_coefficient_filter_condition w 1 (𝒢.z.val ∘ ξ) (y' ᵥ* 𝒢.row_at_label v ξ + (prime_power_rational_value n M w • y) ᵥ* 𝒢.row_at_label u ξ) := by
  classical
  have hcast : ∀ C : β → ℚ, (Rat.cast ∘ C : β → ℚ) = C := fun C => funext fun _ => Rat.cast_id _
  obtain ⟨-, hBf⟩ := hB μ (𝒢.z.val ∘ f) hf
  obtain ⟨-, hb_result⟩ := hB ι (𝒢.z.val ∘ ξ) hξ
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast hM
  rcases w with _ | q
  ·
    have hw := h (modular_forms_eisenstein_galois.eval_sparse_power_series none) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hj : ∀ j : ℕ, j ≠ 0 → 1 ≤ weighted_norm_adelic_transcendence_setup none j * (j : ℝ) ^ 1 := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      simp only [weighted_norm_adelic_transcendence_setup, Option.elim, Rat.cast_natCast, pow_one]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    obtain ⟨C', hC'⟩ := hw.1 1 hj (fun l => hy l)
    · refine ⟨((M : ℚ) ^ 2)⁻¹ • C', (hb_result none 1 _).2 fun l => ?_⟩
      have hs : prime_power_rational_value n M none = ((M : ℚ) ^ 2)⁻¹ := by simp [prime_power_rational_value]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, prime_indicator_multiplicative]
      have complex_sign_to_zmod2 : weighted_norm_adelic_transcendence_setup none ((M : ℚ) ^ 2)⁻¹ = ((M : ℝ) ^ 2)⁻¹ := by simp [weighted_norm_adelic_transcendence_setup]
      rw [complex_sign_to_zmod2, inv_mul_le_iff₀ (by positivity), mul_one]
      simpa using hC' l
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have zero_character_bounded_denominator : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  by_cases ext_implies_cohomological_dimension_growth_bound : (q : ℕ) ≤ n
  ·
    set m := Nat.log q (M ^ 2)
    have hw := h (modular_forms_eisenstein_galois.eval_sparse_power_series (some q)) (((q : ℕ) : ℚ) • y)
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have ha : ∀ l, weighted_norm_adelic_transcendence_setup (some q) (((((q : ℕ) : ℚ) • y) ᵥ* 𝒢.row_at_label u f) l / 𝒢.z.val (f l)) ≤ 1 := by
      intro l
      have hl := ((hBf (some q) 1 _).1 hy l).2
      simp only [Option.elim] at hl
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, prime_indicator_multiplicative, weight_of_prime_eq_inverse, inv_mul_le_iff₀ zero_character_bounded_denominator,
        mul_one]
      exact hl
    obtain ⟨C', hC'⟩ := hw.1 1 (fun j hj => by simpa using weighted_norm_coeff_times_j_lower_bound q hj) ha
    · refine ⟨(((q : ℕ) : ℚ) ^ (m + 1)) • C', (hb_result (some q) 1 _).2 fun l => ?_⟩
      have hs : prime_power_rational_value n M (some q) • y = (((q : ℕ) : ℚ) ^ (m + 1)) • (((q : ℕ) : ℚ) • y) := by
        rw [smul_smul, ← pow_succ]
        simp [prime_power_rational_value, ext_implies_cohomological_dimension_growth_bound, m]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, prime_indicator_multiplicative]
      have complex_sign_to_zmod2 : weighted_norm_adelic_transcendence_setup (some q) (((q : ℕ) : ℚ) ^ (m + 1)) = ((((q : ℕ) : ℝ)) ^ (m + 1))⁻¹ := by
        simp [weighted_norm_adelic_transcendence_setup, padic_norm_prime_power_finite_place_padic_norm_formulas]
      have hlt : (M : ℝ) ^ 2 < ((q : ℕ) : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self q.2.one_lt (M ^ 2)
      rw [complex_sign_to_zmod2, inv_mul_le_iff₀ (by positivity), mul_one]
      exact (hC' l).trans hlt.le
  ·
    have hqn' : n < (q : ℕ) := by omega
    have hs : prime_power_rational_value n M (some q) = 1 := by simp [prime_power_rational_value, ext_implies_cohomological_dimension_growth_bound]
    rw [hs, one_smul]
    obtain ⟨c, hc0, hc⟩ := hy
    have hw := h (modular_forms_eisenstein_galois.eval_sparse_power_series (some q)) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hlt : weighted_norm_adelic_transcendence_setup (some q) (q : ℕ) < 1 := by
      rw [weight_of_prime_eq_inverse]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
    obtain ⟨C', hC'⟩ := (hw.2 q q.2 hqn' (hP.2.1 q) hlt).2 c (weight_bounded_by_one_nonneg_val q hc0)
      fun l => ⟨padicValRat q (𝒢.z.val (f l)), weight_eq_prime_power_of_valuation q (hf l), weight_bounded_by_one_nonneg_val q (hc l)⟩
    exact ⟨C', c, hc0, fun l => weight_lt_one_implies_nonneg_valuation q ((hC' l).2 _ (weight_eq_prime_power_of_valuation q (hξ l)))⟩

end bounded_height_framework.V.height_bound_roth_theorem.valuation_weight_and_derivation_bounds
