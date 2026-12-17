module
public import Proofs.counting_bound_height
public import Proofs.multivariate_poly_constructions

public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
open NumberField Height Real Module Polynomial bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.diophantine_counting_height_bounds.multivariate_polynomial_constructions

namespace vanishing_weight_condition

variable {d n : ℕ}

def num_den_power (n : ℕ) (q : ℚ) (i : ℕ) : ℤ := q.num ^ i * (q.den : ℤ) ^ (n - i)

def bivariate_poly_from_coefficients (c : Fin d × Fin (n + 1) → variable_type_a d n) (z : ℚ × ℚ) : MvPolynomial (variable_type_a d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (num_den_power n z.2 p.1 * num_den_power n z.1 p.2) * MvPolynomial.X (c p)

def univariate_den_scaled_poly (z : ℚ × ℚ) : MvPolynomial (variable_type_a d n) ℤ :=
  ∑ q : Fin (n + 1), MvPolynomial.C ((z.2.den : ℤ) ^ n * num_den_power n z.1 q) *
    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl q)))

def variable_a_bivariate_poly_height_estimate (a : Fin 3) : MvPolynomial (variable_type_a d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def main_polynomial_bivariate_poly_height_estimate (z : ℚ × ℚ) : MvPolynomial (variable_type_a d n) ℤ :=
  bivariate_poly_from_coefficients (fun p => Sum.inr (Sum.inl p)) z ^ 2 * univariate_den_scaled_poly z -
    ∏ a : Fin 3, (bivariate_poly_from_coefficients Sum.inl z - variable_a_bivariate_poly_height_estimate a * univariate_den_scaled_poly z)

def polynomial_set (T : Finset (ℚ × ℚ)) (E : Finset ℚ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (variable_type_a d n) ℤ) :=
  {f | (∃ z ∈ T, z.1 ∉ E ∧ f = main_polynomial_bivariate_poly_height_estimate z) ∨ f = inverse i j l}

theorem num_den_power_cast {k : Type} [Field k] [CharZero k] (q : ℚ) {i : ℕ} (hi : i ≤ n) :
    (num_den_power n q i : k) = (q : k) ^ i * (q.den : k) ^ n := by
  have hden : (q.den : k) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hnum : (q.num : k) = (q : k) * q.den := by
    rw [Rat.cast_def]
    field_simp
  rw [num_den_power]
  push_cast
  rw [hnum, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]

theorem den_powers_nonzero {k : Type} [Field k] [CharZero k] (z : ℚ × ℚ) : (z.2.den : k) ^ n * (z.1.den : k) ^ n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 z.2.den_ne_zero)) (pow_ne_zero _ (Nat.cast_ne_zero.2 z.1.den_ne_zero))

theorem aeval_bivariate_poly_bivariate_poly_height_estimate {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : variable_type_a d n → k)
    (c : Fin d × Fin (n + 1) → variable_type_a d n) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (bivariate_poly_from_coefficients c z) =
      (z.2.den : k) ^ n * (z.1.den : k) ^ n * (bivariate_poly_from_matrix_multivariate_polynomial_constructions fun p => u (c p)).evalEval (z.1 : k) (z.2 : k) := by
  rw [bivariate_evalEval_eq_sum, Finset.mul_sum]
  simp only [bivariate_poly_from_coefficients, map_sum, map_mul, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [num_den_power_cast _ (by have := p.1.2; omega), num_den_power_cast _ (by have := p.2.2; omega)]
  ring

theorem aeval_univariate_den_scaled {k : Type} [Field k] [CharZero k] (u : variable_type_a d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (univariate_den_scaled_poly (d := d) z) = (z.2.den : k) ^ n * (z.1.den : k) ^ n *
      (univariate_poly_from_vector fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) := by
  rw [univariate_eval_eq_sum, Finset.mul_sum]
  simp only [univariate_den_scaled_poly, map_sum, map_mul, map_pow, map_natCast, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [num_den_power_cast _ (by have := q.2; omega)]
  ring

theorem aeval_polynomial_z_identity {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : variable_type_a d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (main_polynomial_bivariate_poly_height_estimate z) = ((z.2.den : k) ^ n * (z.1.den : k) ^ n) ^ 3 *
      ((bivariate_poly_from_matrix_multivariate_polynomial_constructions fun p => u (Sum.inr (Sum.inl p))).evalEval (z.1 : k) (z.2 : k) ^ 2 *
          (univariate_poly_from_vector fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) -
        ∏ a : Fin 3, ((bivariate_poly_from_matrix_multivariate_polynomial_constructions fun p => u (Sum.inl p)).evalEval (z.1 : k) (z.2 : k) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            (univariate_poly_from_vector fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k))) := by
  simp only [main_polynomial_bivariate_poly_height_estimate, map_sub, map_mul, map_pow, map_prod, aeval_bivariate_poly_bivariate_poly_height_estimate hdn, aeval_univariate_den_scaled, variable_a_bivariate_poly_height_estimate,
    MvPolynomial.aeval_X]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  ring

theorem factor_cubic_polynomial_identity {k : Type} [Field k] {x y y' : k} (hx : x ≠ 0) (e : Fin 3 → k) :
    y' ^ 2 * x - ∏ a : Fin 3, (y - e a * x) = x ^ 3 * ((y' / x) ^ 2 - ∏ a : Fin 3, (y / x - e a)) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  field_simp

theorem schwarz_extension_helper {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (ℚ × ℚ)} {E : Finset ℚ}
    {i : Fin d} {j l : Fin (n + 1)} (hdn : d ≤ n) (hE : E.card ≤ n) (u : variable_type_a d n → k)
    (hu : common_zero_of_integer_set (polynomial_set T E i j l) u) (h_regulator_bound : S 0) (hS : ∀ s, S (u s)) : square_factorization_property S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [eval_inverse_polynomial] at hinv
  have H_product_rule : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at H_product_rule
  obtain ⟨⟨hbl, hm⟩, ⟨height_zero_one_bound, h_height_bound_16⟩, h12⟩ := H_product_rule
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : univariate_poly_from_vector b ≠ 0 := fun h => hbl (by rw [← coeff_univariate_at_index b l, h, coeff_zero])
  have fraction_surj : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → bounded_degree_poly_pair S d (2 * n) (bivariate_poly_from_matrix_multivariate_polynomial_constructions c) (univariate_poly_from_vector b) :=
    fun c hc => ⟨bivariate_natDegree_lt hd c, fun i => (bivariate_coeff_natDegree_le c i).trans (by omega), hB,
      (univariate_natDegree_le b).trans (by omega),
      fun i j => (coeff_bivariate_zero_or_input c i j).elim (fun h => h ▸ h_regulator_bound) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (coeff_of_univariate_eq_zero_or_coeff b j).elim (fun h => h ▸ h_regulator_bound) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℚ := (T.image fun z => z.1).filter fun x => (univariate_poly_from_vector b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (univariate_poly_from_vector b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℚ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Rat.cast_injective h
      _ ≤ (univariate_poly_from_vector b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (univariate_poly_from_vector b).natDegree := card_roots' _
      _ ≤ n := univariate_natDegree_le b
  refine ⟨bivariate_poly_from_matrix_multivariate_polynomial_constructions a, bivariate_poly_from_matrix_multivariate_polynomial_constructions a', univariate_poly_from_vector b, e, E ∪ R, fraction_surj a fun p => hS _, fraction_surj a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [coeff_bivariate_at_index a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, coeff_univariate_at_index]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy height_zero_one_bound
      | exact absurd hxy.symm height_zero_one_bound
      | exact absurd hxy h_height_bound_16
      | exact absurd hxy.symm h_height_bound_16
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz h_z_bounded
    simp only [Finset.mem_union, not_or] at h_z_bounded
    have hB0 : (univariate_poly_from_vector b).eval (z.1 : k) ≠ 0 := fun h =>
      h_z_bounded.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, h_z_bounded.1, rfl⟩)
    rw [aeval_polynomial_z_identity hdn, factor_cubic_polynomial_identity hB0] at hr
    have hr' := (mul_eq_zero.1 ((mul_eq_zero.1 hr).resolve_left (pow_ne_zero _ (den_powers_nonzero z)))).resolve_left
      (pow_ne_zero _ hB0)
    exact sub_eq_zero.1 hr'

theorem schwarz_decomposition {k : Type} [Field k] [CharZero k] {S : k → Prop} {T : Finset (ℚ × ℚ)} (hdn : d ≤ n)
    (h : square_factorization_property S d n T) : ∃ E : Finset ℚ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : variable_type_a d n → k),
      common_zero_of_integer_set (polynomial_set T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  set l : Fin (n + 1) := ⟨B.natDegree, Nat.lt_succ_of_le hA.2.2.2.1⟩
  have hl : B.coeff l ≠ 0 := leadingCoeff_ne_zero.2 hA.2.2.1
  set m : Fin d → Fin (n + 1) → k := fun i j =>
    (A.coeff i).coeff j * B.coeff l - if (i : ℕ) = 0 then (A.coeff i).coeff l * B.coeff j else 0
  have hm : ∃ i j, m i j ≠ 0 := by
    by_contra hm
    simp only [not_exists, ne_eq, not_not] at hm
    apply hc ((A.coeff 0).coeff l / B.coeff l)
    ext i j
    rw [coeff_C]
    have hA1 := hA.1
    have hB1 := hA.2.2.2.1
    by_cases hij : i < d ∧ j < n + 1
    · have := hm ⟨i, hij.1⟩ ⟨j, hij.2⟩
      simp only [m] at this
      split_ifs at this ⊢ with hi
      · subst hi
        rw [coeff_C_mul]
        field_simp
        linear_combination this
      · rw [coeff_zero]
        rw [sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hl
    · rw [not_and_or, not_lt, not_lt] at hij
      have hz : (A.coeff i).coeff j = 0 := by
        by_cases hi : i < d
        · exact coeff_eq_zero_of_natDegree_lt (by have := hA.2.1 i; omega)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]
      rw [hz]
      split_ifs with hi
      · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (by omega), mul_zero]
      · rw [coeff_zero]
  obtain ⟨i, j, hij⟩ := hm
  have hΔ : (e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    exact ⟨⟨fun h => by simpa using he h, fun h => by simpa using he h⟩, fun h => by simpa using he h⟩
  refine ⟨E, hE, i, j, l, Sum.elim (fun p => (A.coeff p.1).coeff p.2) (Sum.elim (fun p => (A'.coeff p.1).coeff p.2)
    (Sum.elim (fun q => B.coeff q) (Sum.elim e fun _ => (B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) *
      (e 1 - e 2)))⁻¹))), ?_⟩
  rintro f (⟨z, hz, h_z_bounded, rfl⟩ | rfl)
  · rw [aeval_polynomial_z_identity hdn]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [bivariate_of_coeff_involves hA.1 hA.2.1, bivariate_of_coeff_involves hA'.1 hA'.2.1, univariate_of_coeff_involves hA.2.2.2.1]
    obtain ⟨hB0, boolean_component_weight⟩ := hT z hz h_z_bounded
    rw [factor_cubic_polynomial_identity hB0, boolean_component_weight, sub_self, mul_zero, mul_zero]
  · rw [eval_inverse_polynomial]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have kernel_nonzero : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at kernel_nonzero
    rw [inv_mul_cancel₀ kernel_nonzero, sub_self]

theorem logHeight_bound_num_den {q : ℚ} {J : ℝ} (h : logHeight₁ q ≤ J) : |(q.num : ℝ)| ≤ exp J ∧ (q.den : ℝ) ≤ exp J := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) := by exact_mod_cast lt_max_of_lt_right q.den_pos
  have hle := (Real.log_le_iff_le_exp hpos).1 h
  refine ⟨?_, (by exact_mod_cast le_max_right q.num.natAbs q.den : (q.den : ℝ) ≤ _).trans hle⟩
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact (by exact_mod_cast le_max_left q.num.natAbs q.den : (q.num.natAbs : ℝ) ≤ _).trans hle

theorem binomial_coefficient_power_bound_bivariate_poly_height_estimate {q : ℚ} {K : ℝ} (hnum : |(q.num : ℝ)| ≤ K) (hden : (q.den : ℝ) ≤ K) {i : ℕ}
    (hi : i ≤ n) : |((num_den_power n q i : ℤ) : ℝ)| ≤ K ^ n := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hnum
  rw [num_den_power]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  calc |(q.num : ℝ)| ^ i * (q.den : ℝ) ^ (n - i) ≤ K ^ i * K ^ (n - i) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hnum i) (pow_le_pow_left₀ (by positivity) hden _)
          (by positivity) (by positivity)
    _ = K ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi]

theorem bounded_pair_coefficient_estimate (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) (c : Fin d × Fin (n + 1) → variable_type_a d n) :
    choice_admissibility 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (bivariate_poly_from_coefficients c z) := by
  refine (norm_sum_const_x (M := K ^ (2 * n)) Finset.univ
    (fun p : Fin d × Fin (n + 1) => num_den_power n z.2 p.1 * num_den_power n z.1 p.2) c fun p _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, two_mul, pow_add]
    exact mul_le_mul (binomial_coefficient_power_bound_bivariate_poly_height_estimate hy.1 hy.2 (by have := p.1.2; omega))
      (binomial_coefficient_power_bound_bivariate_poly_height_estimate hx.1 hx.2 (by have := p.2.2; omega)) (abs_nonneg _)
      (pow_nonneg ((abs_nonneg _).trans hx.1) _)
  · have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      have : (d : ℝ) ≤ n := by exact_mod_cast hdn
      nlinarith
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg ((abs_nonneg _).trans hx.1) _)

theorem bounded_pair_partial_estimate {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K) (hy : (z.2.den : ℝ) ≤ K) :
    choice_admissibility 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (univariate_den_scaled_poly (d := d) (n := n) z) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hx.1
  refine (norm_sum_const_x (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => (z.2.den : ℤ) ^ n * num_den_power n z.1 q)
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : variable_type_a d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, abs_pow, Nat.abs_cast, two_mul, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hy n) (binomial_coefficient_power_bound_bivariate_poly_height_estimate hx.1 hx.2 (by have := q.2; omega))
      (abs_nonneg _) (pow_nonneg hK _)
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hK _)

theorem cubic_polynomial_height_bound (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) :
    choice_admissibility 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (main_polynomial_bivariate_poly_height_estimate (d := d) (n := n) z) := by
  have hA := bounded_pair_coefficient_estimate hdn hx hy Sum.inl
  have hA' := bounded_pair_coefficient_estimate hdn hx hy fun p => Sum.inr (Sum.inl p)
  have hB := bounded_pair_partial_estimate (d := d) (n := n) hx hy.2
  have h2 : ∀ a : Fin 3, choice_admissibility 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (bivariate_poly_from_coefficients Sum.inl z - variable_a_bivariate_poly_height_estimate a * univariate_den_scaled_poly z) :=
    fun a => (hA.mono (by norm_num) le_rfl).sub_2 ((X_s _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [main_polynomial_bivariate_poly_height_estimate, Fin.prod_univ_three, sq (bivariate_poly_from_coefficients (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).sub_2 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

end vanishing_weight_condition

open vanishing_weight_condition multivariate_polynomial_constructions in
theorem uniformly_bounded_implies_bounded_on_product : ∀ (G G' : ℕ → ℕ), bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → valuation_height_bounds_4.diophantine_counting_height_bounds.height_aeval_bounds G →
    valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer.vanishing_weight_condition G' := by
  intro G G' hG zero d n J T hdn left_kernel_of_one_minus_eps hT h_condition
  obtain ⟨E, hE, i, j, l, u₀, h_u0_le_u⟩ := schwarz_decomposition hdn h_condition
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have h_intro_var_25 : ∀ f ∈ polynomial_set T E i j l, basis_structure (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((cubic_polynomial_height_bound hdn (logHeight_bound_num_den (hT z hz).1) (logHeight_bound_num_den (hT z hz).2)).mono (by nlinarith)
        (by nlinarith [one_le_pow₀ (n := 3) hR])).height_implies (exp_growth_inequality_multivariate_polynomial_constructions n left_kernel_of_one_minus_eps)
    · exact ((norm_inverse_bound i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).height_implies
        (exp_growth_inequality_multivariate_polynomial_constructions n left_kernel_of_one_minus_eps)
  have hcard : Fintype.card (variable_type_a d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, main_upper_bound_expression, h_finite_place_log, u, hF, hu, h_approx_bound_10⟩ := zero _ _ (variable_type_a d n) _ hcard (by positivity) h_intro_var_25 ⟨u₀, h_u0_le_u⟩
  have h_gap_strict : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.sum_le_iterate_bound 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.thousand_le_double_iterate n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.entropy_subadditive h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.entropy_subadditive (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.c_plus_8_le_C h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.entropy_subadditive (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.entropy_subadditive (g.iterate_bound_apply_g hg) hc) (by norm_num)
  have h_in_vanishing_ideal : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast h_gap_strict
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, main_upper_bound_expression, h_finite_place_log, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_gap_strict), hF.2.trans h_in_vanishing_ideal⟩,
    schwarz_extension_helper _ hdn hE u hu ?_ fun s => (h_approx_bound_10 s).trans h_in_vanishing_ideal⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
