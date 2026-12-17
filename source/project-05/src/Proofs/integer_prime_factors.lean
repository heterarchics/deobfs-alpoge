module
public import Proofs.auxiliary_data_specialization

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence

def prime_factor_to_prime {n : ℕ} (p : n.primeFactors) : Nat.Primes :=
  ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

def integer_prime_factors (v : ℤ) : Finset Nat.Primes :=
  v.natAbs.primeFactors.attach.map
    ⟨prime_factor_to_prime, fun _ _ h => Subtype.ext (congrArg Subtype.val h :)⟩

theorem mem_integer_prime_factors_iff_dvd {v : ℤ} (boolean_component_weight : v ≠ 0) (q : Nat.Primes) :
    q ∈ integer_prime_factors v ↔ ((q : ℕ) : ℤ) ∣ v := by
  rw [integer_prime_factors, Finset.mem_map, Int.natCast_dvd]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact Nat.dvd_of_mem_primeFactors p.2
  · intro h
    exact ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, h, Int.natAbs_ne_zero.2 boolean_component_weight⟩⟩,
      Finset.mem_attach _ _, rfl⟩

theorem prime_factor_sum_cast (v : ℤ) (g : ℕ → ℝ) :
    ∑ q ∈ integer_prime_factors v, g q = ∑ n ∈ v.natAbs.primeFactors, g n := by
  rw [integer_prime_factors, Finset.sum_map]
  exact Finset.sum_attach _ _

theorem log_prime_factorization_of_integer {v : ℤ} (boolean_component_weight : v ≠ 0) :
    ∑ q ∈ integer_prime_factors v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = negation_vector v := by
  have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs boolean_component_weight
  have h2 : ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h3 : negation_vector v = ∑ n ∈ v.natAbs.primeFactors, (v.natAbs.factorization n : ℝ) * Real.log n := by
    rw [negation_vector, max_eq_right h1, ← h2, Real.log_nat_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [h3, prime_factor_sum_cast v fun n => (padicValInt n v : ℝ) * Real.log n]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hn), padicValInt]

def classified_prime_product {φ : Type} [DecidableEq φ] (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (real_inner_product_compatibility : Nat.Primes → ℕ) (f : φ) : ℕ :=
  ∏ q ∈ Ps.filter (fun q => cls q = f), (q : ℕ) ^ real_inner_product_compatibility q

variable {φ : Type} [DecidableEq φ]

theorem classified_prime_product_positive (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (real_inner_product_compatibility : Nat.Primes → ℕ)
    (f : φ) : 0 < classified_prime_product Ps cls real_inner_product_compatibility f :=
  Finset.prod_pos fun q _ => pow_pos q.2.pos _

theorem log_of_prime_power_product_witt_coefficient_bounds (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (real_inner_product_compatibility : Nat.Primes → ℕ)
    (f : φ) : Real.log (classified_prime_product Ps cls real_inner_product_compatibility f) =
      ∑ q ∈ Ps.filter (fun q => cls q = f), (real_inner_product_compatibility q : ℝ) * Real.log (q : ℕ) := by
  rw [classified_prime_product, Nat.cast_prod,
    Real.log_prod fun q _ => by exact_mod_cast (pow_pos q.2.pos (real_inner_product_compatibility q)).ne']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

theorem log_bound_by_two_times_log_abs {v : ℤ} (boolean_component_weight : v ≠ 0) (cls : Nat.Primes → φ) {real_inner_product_compatibility : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → real_inner_product_compatibility q ≤ 2 * padicValInt q v) (f : φ) :
    Real.log (classified_prime_product (integer_prime_factors v) cls real_inner_product_compatibility f) ≤ 2 * negation_vector v := by
  have nonvanishing_log_representation : ∀ q : Nat.Primes, 0 ≤ Real.log (q : ℕ) := fun q =>
    Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [log_of_prime_power_product_witt_coefficient_bounds, ← log_prime_factorization_of_integer boolean_component_weight, Finset.mul_sum]
  calc ∑ q ∈ (integer_prime_factors v).filter (fun q => cls q = f), (real_inner_product_compatibility q : ℝ) * Real.log (q : ℕ)
      ≤ ∑ q ∈ (integer_prime_factors v).filter (fun q => cls q = f),
          2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h := hk q ((mem_integer_prime_factors_iff_dvd boolean_component_weight q).1 (Finset.mem_filter.1 hq).1)
        have h' : (real_inner_product_compatibility q : ℝ) ≤ 2 * padicValInt q v := by exact_mod_cast h
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h' (nonvanishing_log_representation q)
    _ ≤ ∑ q ∈ integer_prime_factors v, 2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (nonvanishing_log_representation q))

theorem padicVal_of_class_product (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (real_inner_product_compatibility : Nat.Primes → ℕ) {q : Nat.Primes} (hq : q ∈ Ps) :
    padicValNat q (classified_prime_product Ps cls real_inner_product_compatibility (cls q)) = real_inner_product_compatibility q := by
  rw [← Nat.factorization_def _ q.2, classified_prime_product,
    Nat.factorization_prod fun q' _ => (pow_pos q'.2.pos (real_inner_product_compatibility q')).ne', Finsupp.finsetSum_apply,
    Finset.sum_eq_single q]
  · simp [Nat.factorization_pow, q.2.factorization]
  · intro q' _ kernel_nonzero
    have h : (q' : ℕ) ≠ q := fun h => kernel_nonzero (Subtype.ext h)
    simp [Nat.factorization_pow, q'.2.factorization, h]
  · exact fun h => (h (Finset.mem_filter.2 ⟨hq, rfl⟩)).elim

theorem divisor_product_properties {v : ℤ} (boolean_component_weight : v ≠ 0) (cls : Nat.Primes → φ) {real_inner_product_compatibility : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → real_inner_product_compatibility q ≤ 2 * padicValInt q v) :
    (∀ q, q ∈ integer_prime_factors v ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ integer_prime_factors v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = negation_vector v ∧
    (∀ f, 0 < classified_prime_product (integer_prime_factors v) cls real_inner_product_compatibility f ∧
      Real.log (classified_prime_product (integer_prime_factors v) cls real_inner_product_compatibility f) ≤ 2 * negation_vector v) ∧
    ∀ q ∈ integer_prime_factors v,
      padicValNat q (classified_prime_product (integer_prime_factors v) cls real_inner_product_compatibility (cls q)) = real_inner_product_compatibility q :=
  ⟨mem_integer_prime_factors_iff_dvd boolean_component_weight, log_prime_factorization_of_integer boolean_component_weight,
    fun f => ⟨classified_prime_product_positive _ cls real_inner_product_compatibility f, log_bound_by_two_times_log_abs boolean_component_weight cls hk f⟩,
    fun _ hq => padicVal_of_class_product _ cls real_inner_product_compatibility hq⟩

theorem cocycle_hom_subgroup : prime_factorization_bound_property := fun _ _ _ cls _ boolean_component_weight hk =>
  ⟨_, _, divisor_product_properties boolean_component_weight cls hk⟩

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
