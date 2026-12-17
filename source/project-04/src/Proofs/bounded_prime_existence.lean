module
public import Proofs.prime_divisor_norm_existence
public import Proofs.prime_norm_maximal_ideal
public import Proofs.conductor_exponent_norm
public import Proofs.exponent_house_bound
public import Proofs.house_discriminant_bound

@[expose] public section

open scoped NumberField IntermediateField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def bound_base (d : ℕ) (S₀ B : ℝ) : ℕ := ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊

noncomputable def bound_exponential (d : ℕ) (S₀ B : ℝ) : ℕ := (3 * bound_base d S₀ B) ^ d

theorem prime_existence_bounded_height (θ : 𝓞 K) {B : ℝ} (h_prod_sq_in_b : house (θ : K) ≤ B)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    (exp_nilpotent_intertiner : ∀ l, l.Prime → l ∣ RingOfIntegers.exponent θ → l ∈ S) {S₀ : ℝ} (h_regulator_bound : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ l ≤ bound_exponential (finrank ℚ K) S₀ B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set N := bound_base d S₀ B with card_def_2
  have hceil : 1000 * (d : ℝ) * S₀ ^ 2 + 2 * B ≤ N := Nat.le_ceil _
  have hB0 : 0 ≤ B := (house_nonneg _).trans h_prod_sq_in_b
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
  have h_sum_in_span : (1 : ℝ) ≤ d * S₀ ^ 2 := by nlinarith
  have h1 : 2 * B ≤ (N : ℝ) := by nlinarith
  have h2 : 1000 * (d : ℝ) * S₀ ^ 2 ≤ N := by linarith
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by nlinarith
  obtain ⟨n, hn, l, hl, h_large_prime, hdvd⟩ := prime_divisor_of_norm_existence θ h_prod_sq_in_b hS h_regulator_bound hsum h1 h2
  have hb := norm_lower_upper_bound θ h_prod_sq_in_b h1 hn
  have habs : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) =
      |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hpos : 0 < (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs := by
    have : (0 : ℝ) < ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) := by
      rw [habs]
      exact lt_of_lt_of_le (by positivity) hb.1
    exact_mod_cast this
  have hle : (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs ≤ (3 * N) ^ d := by
    have : ((Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ d := by
      rw [habs]
      push_cast
      exact hb.2
    exact_mod_cast this
  obtain ⟨q, hq, hlq, hxq⟩ := prime_divides_norm_implies_maximal_ideal hl hdvd
  have h_psi_bound : ¬ l ∣ RingOfIntegers.exponent θ := fun h => h_large_prime (exp_nilpotent_intertiner l hl h)
  exact ⟨l, hl, h_large_prime, (Nat.le_of_dvd hpos hdvd).trans hle, q, hq, hlq,
    abs_norm_of_maximal_ideal θ hl hlq h_psi_bound hxq, n, hxq⟩

theorem prime_existence_nondividing_exponent (θ : 𝓞 K) (hθ : ℚ⟮(θ : K)⟯ = ⊤) {B : ℝ} (hB : 1 ≤ B)
    (h_prod_sq_in_b : house (θ : K) ≤ B) {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ} (h_regulator_bound : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
      l ≤ bound_exponential (finrank ℚ K) (S₀ + finrank ℚ K ^ 2 * Real.log (2 * B)) B ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
        ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  classical
  set d := finrank ℚ K with hd
  set m := RingOfIntegers.exponent θ with hm
  obtain ⟨hm0, h_log_norm_bound⟩ := exponent_bound_via_house θ hθ hB h_prod_sq_in_b
  set S' := S ∪ m.primeFactors with filtered_set
  have hS' : ∀ l ∈ S', l.Prime := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact hS l h
    · exact Nat.prime_of_mem_primeFactors h
  have exp_nilpotent_intertiner : ∀ l, l.Prime → l ∣ m → l ∈ S' := fun l hl h =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hl, h, hm0.ne'⟩)
  have hfac : ∑ p ∈ m.primeFactors, Real.log p ≤ Real.log m := by
    have H_product_rule : ∑ p ∈ m.primeFactors, Real.log p =
        Real.log ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [H_product_rule]
    have hpp : 0 < ∏ p ∈ m.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log (by exact_mod_cast hpp)
      (by exact_mod_cast Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m))
  have hsum' : ∑ l ∈ S', Real.log l ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have hui := Finset.sum_union_inter (s₁ := S) (s₂ := m.primeFactors)
      (f := fun l : ℕ => Real.log l)
    have h_encard_union_bound : 0 ≤ ∑ l ∈ S ∩ m.primeFactors, Real.log (l : ℝ) :=
      Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith
  have lower_bound_s0 : 1 ≤ S₀ + d ^ 2 * Real.log (2 * B) := by
    have : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) ≤ d ^ 2 * Real.log (2 * B) := by positivity
    linarith
  obtain ⟨l, hl, h_log_height_bound_2, hlb, h_prod_bound⟩ :=
    prime_existence_bounded_height θ h_prod_sq_in_b hS' exp_nilpotent_intertiner lower_bound_s0 hsum'
  refine ⟨l, hl, fun h => h_log_height_bound_2 (Finset.mem_union_left _ h), fun h => h_log_height_bound_2 (exp_nilpotent_intertiner l hl h), hlb, h_prod_bound⟩

theorem prime_existence_for_generated_element {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ}
    (h_regulator_bound : 1 ≤ S₀) (hsum : ∑ l ∈ S, Real.log l ≤ S₀) :
    ∃ θ : 𝓞 K, ℚ⟮(θ : K)⟯ = ⊤ ∧ house (θ : K) ≤ hermite_bound_sqrt (discr K).natAbs ∧
      ∃ l : ℕ, l.Prime ∧ l ∉ S ∧ ¬ l ∣ RingOfIntegers.exponent θ ∧
        l ≤ bound_exponential (finrank ℚ K)
          (S₀ + finrank ℚ K ^ 2 * Real.log (2 * hermite_bound_sqrt (discr K).natAbs))
          (hermite_bound_sqrt (discr K).natAbs) ∧
        ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l ∧
          ∃ n : ℤ, (n : 𝓞 K) - θ ∈ q := by
  obtain ⟨θ, hθ, h_prod_sq_in_b⟩ := exists_integral_generator_small_house (K := K)
  have hB : 1 ≤ hermite_bound_sqrt (discr K).natAbs := by
    rw [hermite_bound_sqrt, Real.one_le_sqrt]
    nlinarith [sq_nonneg (NumberField.hermiteTheorem.boundOfDiscBdd (discr K).natAbs : ℝ)]
  exact ⟨θ, hθ, h_prod_sq_in_b, prime_existence_nondividing_exponent θ hθ hB h_prod_sq_in_b hS h_regulator_bound hsum⟩
