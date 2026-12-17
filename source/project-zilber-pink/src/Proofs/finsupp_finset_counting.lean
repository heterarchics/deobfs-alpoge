import Proofs.minkowski_aux_polynomials

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.finsupp_finset_subset_polynomials
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev fst_of_fin_prod (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def finsupp_count_of_finset (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (fst_of_fin_prod j) 1

def finset_of_finsupp (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem finsupp_count_at_index (J : Finset (Fin (r * k))) (i : Fin r) :
    finsupp_count_of_finset J i = (J.filter fun j => fst_of_fin_prod j = i).card := by
  simp [finsupp_count_of_finset, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem finsupp_degree_equals_card (J : Finset (Fin (r * k))) : (finsupp_count_of_finset J).degree = J.card := by
  simp [finsupp_count_of_finset, map_sum]

theorem finsupp_prod_equals_finset_prod {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (finsupp_count_of_finset J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (fst_of_fin_prod j) := by
  rw [finsupp_count_of_finset, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem roundtrip_finsupp_finset {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    finsupp_count_of_finset (finset_of_finsupp (k := k) μ) = μ := by
  ext i
  rw [finsupp_count_at_index]
  have : ((finset_of_finsupp (k := k) μ).filter fun j => fst_of_fin_prod j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [finset_of_finsupp, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

theorem mem_iff_degree_range {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ finsupp_antidiag_union_upto r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [finsupp_antidiag_union_upto, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem subset_degree_bound_membership {m : ℕ} (I : small_finset m (r * k)) : finsupp_count_of_finset I.1 ∈ finsupp_antidiag_union_upto r m := by
  rw [mem_iff_degree_range, finsupp_degree_equals_card]
  exact I.2

def all_coeffs_vanish_below_degree {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem all_coeffs_vanish_below_degree.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : all_coeffs_vanish_below_degree a p) (hq : all_coeffs_vanish_below_degree b q) : all_coeffs_vanish_below_degree (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem all_coeffs_vanish_below_zero {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : all_coeffs_vanish_below_degree 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem zero_constant_coeff_implies_vanish_below_one {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : all_coeffs_vanish_below_degree 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem all_coeffs_vanish_below_one_pow {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : all_coeffs_vanish_below_degree 1 p) (n : ℕ) : all_coeffs_vanish_below_degree n (p ^ n) := by
  induction n with
  | zero => exact all_coeffs_vanish_below_zero _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def eval_monomial_coeff_finsupp_finset_subset_polynomials {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem eval_monomial_vanish_below_degree {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    all_coeffs_vanish_below_degree ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact all_coeffs_vanish_below_zero _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (all_coeffs_vanish_below_one_pow (zero_constant_coeff_implies_vanish_below_one (hΦ i)) _).mul ih

theorem eval_monomial_coeff_vanishes_low_degree {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    eval_monomial_coeff_finsupp_finset_subset_polynomials Φ μ ν = 0 :=
  eval_monomial_vanish_below_degree hΦ ν μ h

theorem monomial_eq_C_mul_monomial_one {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem eval_monomial_coeff_linear_in_scalar {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * eval_monomial_coeff_finsupp_finset_subset_polynomials Φ μ ν := by
  rw [monomial_eq_C_mul_monomial_one, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, eval_monomial_coeff_finsupp_finset_subset_polynomials]

theorem eval_coeff_sum_formula {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ finsupp_antidiag_union_upto r m, T.coeff ν * eval_monomial_coeff_finsupp_finset_subset_polynomials Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [eval_monomial_coeff_linear_in_scalar]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [mem_iff_degree_range, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [eval_monomial_coeff_vanishes_low_degree hΦ (by omega), mul_zero]

section combinatorial_structure_probabilistic_independence_bounds_3
variable {F : Type} [Field F]

def renamed_derivative (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * subset_product_x (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def poly_from_subset_coefficients (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (finsupp_count_of_finset J) (c J)

theorem eval_monomial_subset_expansion (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    polynomial_evaluation_shift s (monomial (finsupp_count_of_finset J) a) =
      ∑ I ∈ J.powerset, monomial (finsupp_count_of_finset I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (fst_of_fin_prod j)) := by
  rw [polynomial_evaluation_shift, aeval_monomial, finsupp_prod_equals_finset_prod]
  have bound_add_diophantine_approximation_bounds_7 : ∀ j : Fin (r * k),
      (C (s (fst_of_fin_prod j)) + X (fst_of_fin_prod j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (fst_of_fin_prod j) + C (s (fst_of_fin_prod j)) := fun _ => add_comm _ _
  simp only [bound_add_diophantine_approximation_bounds_7]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (fst_of_fin_prod j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (finsupp_count_of_finset I) 1 := by
    rw [finsupp_count_of_finset, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem eval_poly_from_subset_coefficients (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    polynomial_evaluation_shift s (poly_from_subset_coefficients c) = ∑ I, monomial (finsupp_count_of_finset I) (renamed_derivative s c I) := by
  have h1 : polynomial_evaluation_shift s (poly_from_subset_coefficients c) = ∑ J, polynomial_evaluation_shift s (monomial (finsupp_count_of_finset J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [eval_monomial_subset_expansion, renamed_derivative, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have house_pow_le_pow_house : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [house_pow_le_pow_house, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold subset_product_x
  split_ifs
  · rfl
  · simp

theorem as_multivariate_aeval (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    tensor_table_evaluate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (poly_from_subset_coefficients c) := by
  rw [tensor_table_evaluate, poly_from_subset_coefficients, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, finsupp_prod_equals_finset_prod, subset_product_x, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem coeff_aeval_of_constant_free {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : tensor_table_evaluate (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (polynomial_evaluation_shift s (poly_from_subset_coefficients c))).coeff μ =
      ∑ I : small_finset m (r * k), eval_monomial_coeff_finsupp_finset_subset_polynomials Φ μ (finsupp_count_of_finset I.1) * renamed_derivative s c I.1 := by
  rw [eval_poly_from_subset_coefficients, map_sum, coeff_sum]
  simp_rw [eval_monomial_coeff_linear_in_scalar, mul_comm (renamed_derivative s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : renamed_derivative s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [eval_monomial_coeff_vanishes_low_degree hΦ (by rw [finsupp_degree_equals_card]; omega), zero_mul]

end combinatorial_structure_probabilistic_independence_bounds_3

end bounded_height_framework.algebraic_number_theory_minkowski.finsupp_finset_subset_polynomials
