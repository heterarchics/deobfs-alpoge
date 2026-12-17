module
public import Proofs.diophantine_height_bounds
public import Proofs.poly_weight_subadditivity
public import Proofs.polynomial_height_bound_2

public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open NumberField Height Real Module Polynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.basis_structure

namespace multivariate_polynomial_constructions

abbrev variable_type_a (d n : ℕ) : Type :=
  (Fin d × Fin (n + 1)) ⊕ (Fin d × Fin (n + 1)) ⊕ Fin (n + 1) ⊕ Fin 3 ⊕ Unit

variable {d n : ℕ}

def digit_value (c : Fin d × Fin (n + 1) → variable_type_a d n) (z : Fin 2 → ℤ) : MvPolynomial (variable_type_a d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) * MvPolynomial.X (c p)

def power_variable (j : Fin (n + 1)) : MvPolynomial (variable_type_a d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))

def lower_bound_aeval (x : ℤ) : MvPolynomial (variable_type_a d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (x ^ (j : ℕ)) * power_variable j

def tensor_decomposition_full (a : Fin 3) : MvPolynomial (variable_type_a d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def corrected_polynomials (z : Fin 2 → ℤ) : MvPolynomial (variable_type_a d n) ℤ :=
  digit_value (fun p => Sum.inr (Sum.inl p)) z ^ 2 * lower_bound_aeval (z 0) - ∏ a : Fin 3, (digit_value Sum.inl z - tensor_decomposition_full a * lower_bound_aeval (z 0))

def cross_product_2x3 (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (variable_type_a d n) ℤ :=
  MvPolynomial.X (Sum.inl (i, j)) * power_variable l - if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * power_variable j else 0

def inverse (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (variable_type_a d n) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
    (power_variable l * cross_product_2x3 i j l * ((tensor_decomposition_full 0 - tensor_decomposition_full 1) * (tensor_decomposition_full 0 - tensor_decomposition_full 2) * (tensor_decomposition_full 1 - tensor_decomposition_full 2))) - 1

def polynomial_system_ideal (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (variable_type_a d n) ℤ) :=
  {f | (∃ z ∈ T, z 0 ∉ E ∧ f = corrected_polynomials z) ∨ f = inverse i j l}

theorem eval_linear_form_multivariate_polynomial_constructions {Ω : Type} [CommRing Ω] (u : variable_type_a d n → Ω) (c : Fin d × Fin (n + 1) → variable_type_a d n)
    (z : Fin 2 → ℤ) : MvPolynomial.aeval u (digit_value c z) =
      ∑ p : Fin d × Fin (n + 1), u (c p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ)) := by
  simp only [digit_value, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem eval_univariate_poly {Ω : Type} [CommRing Ω] (u : variable_type_a d n → Ω) (x : ℤ) : MvPolynomial.aeval u (lower_bound_aeval x) =
    ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (x : Ω) ^ (j : ℕ) := by
  simp only [lower_bound_aeval, power_variable, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem eval_main_polynomial {Ω : Type} [CommRing Ω] (u : variable_type_a d n → Ω) (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (corrected_polynomials z) =
      (∑ p : Fin d × Fin (n + 1), u (Sum.inr (Sum.inl p)) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) ^ 2 *
          (∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) -
        ∏ a : Fin 3, ((∑ p : Fin d × Fin (n + 1), u (Sum.inl p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) := by
  simp only [corrected_polynomials, map_sub, map_mul, map_pow, map_prod, eval_linear_form_multivariate_polynomial_constructions, eval_univariate_poly, tensor_decomposition_full, MvPolynomial.aeval_X]

theorem eval_inverse_polynomial {Ω : Type} [CommRing Ω] (u : variable_type_a d n → Ω) (i : Fin d) (j l : Fin (n + 1)) :
    MvPolynomial.aeval u (inverse i j l) = u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
      (u (Sum.inr (Sum.inr (Sum.inl l))) * (u (Sum.inl (i, j)) * u (Sum.inr (Sum.inr (Sum.inl l))) -
        if (i : ℕ) = 0 then u (Sum.inl (i, l)) * u (Sum.inr (Sum.inr (Sum.inl j))) else 0) *
        ((u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))))) - 1 := by
  by_cases hi : (i : ℕ) = 0 <;> simp [inverse, cross_product_2x3, power_variable, tensor_decomposition_full, hi]


section analytic_inequality_bounds
variable {k : Type} [Field k]

def bivariate_poly_from_matrix_multivariate_polynomial_constructions (a : Fin d × Fin (n + 1) → k) : k[X][X] :=
  ∑ p : Fin d × Fin (n + 1), C (C (a p) * X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)

def univariate_poly_from_vector (b : Fin (n + 1) → k) : k[X] := ∑ j : Fin (n + 1), C (b j) * X ^ (j : ℕ)

theorem coeff_bivariate_poly (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((bivariate_poly_from_matrix_multivariate_polynomial_constructions a).coeff i).coeff j = ∑ p : Fin d × Fin (n + 1), if (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j then a p else 0 := by
  rw [bivariate_poly_from_matrix_multivariate_polynomial_constructions, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h1 : i = (p.1 : ℕ)
  · rw [ite_eq_left h1, coeff_C_mul_X_pow]
    by_cases h2 : j = (p.2 : ℕ)
    · rw [ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.symm]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1.symm, coeff_zero]

theorem coeff_univariate_poly (b : Fin (n + 1) → k) (j : ℕ) :
    (univariate_poly_from_vector b).coeff j = ∑ q : Fin (n + 1), if (q : ℕ) = j then b q else 0 := by
  rw [univariate_poly_from_vector, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : j = (q : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

theorem coeff_bivariate_at_index (a : Fin d × Fin (n + 1) → k) (p : Fin d × Fin (n + 1)) :
    ((bivariate_poly_from_matrix_multivariate_polynomial_constructions a).coeff p.1).coeff p.2 = a p := by
  rw [coeff_bivariate_poly, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · simp

theorem coeff_univariate_at_index (b : Fin (n + 1) → k) (j : Fin (n + 1)) : (univariate_poly_from_vector b).coeff j = b j := by
  rw [coeff_univariate_poly, Finset.sum_eq_single j]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Fin.ext h)
  · simp

theorem coeff_bivariate_zero_or_input (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((bivariate_poly_from_matrix_multivariate_polynomial_constructions a).coeff i).coeff j = 0 ∨ ∃ p, ((bivariate_poly_from_matrix_multivariate_polynomial_constructions a).coeff i).coeff j = a p := by
  by_cases h : ∃ p : Fin d × Fin (n + 1), (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j
  · obtain ⟨p, rfl, rfl⟩ := h
    exact Or.inr ⟨p, coeff_bivariate_at_index a p⟩
  · refine Or.inl ?_
    rw [coeff_bivariate_poly]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => h ⟨q, hq⟩

theorem coeff_of_univariate_eq_zero_or_coeff (b : Fin (n + 1) → k) (j : ℕ) :
    (univariate_poly_from_vector b).coeff j = 0 ∨ ∃ q, (univariate_poly_from_vector b).coeff j = b q := by
  by_cases h : j < n + 1
  · exact Or.inr ⟨⟨j, h⟩, coeff_univariate_at_index b ⟨j, h⟩⟩
  · refine Or.inl ?_
    rw [coeff_univariate_poly]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q : ℕ) = j) => h (hq ▸ q.2)

theorem bivariate_natDegree_lt (hd : 0 < d) (a : Fin d × Fin (n + 1) → k) : (bivariate_poly_from_matrix_multivariate_polynomial_constructions a).natDegree < d := by
  have : (bivariate_poly_from_matrix_multivariate_polynomial_constructions a).natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    ext j
    rw [coeff_bivariate_poly, coeff_zero]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.1.2; omega
  omega

theorem bivariate_coeff_natDegree_le (a : Fin d × Fin (n + 1) → k) (i : ℕ) : ((bivariate_poly_from_matrix_multivariate_polynomial_constructions a).coeff i).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [coeff_bivariate_poly]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2.2; omega

theorem univariate_natDegree_le (b : Fin (n + 1) → k) : (univariate_poly_from_vector b).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [coeff_univariate_poly]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2; omega

theorem bivariate_evalEval_eq_sum (a : Fin d × Fin (n + 1) → k) (x y : k) :
    (bivariate_poly_from_matrix_multivariate_polynomial_constructions a).evalEval x y = ∑ p : Fin d × Fin (n + 1), a p * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  simp only [bivariate_poly_from_matrix_multivariate_polynomial_constructions, evalEval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem univariate_eval_eq_sum (b : Fin (n + 1) → k) (x : k) :
    (univariate_poly_from_vector b).eval x = ∑ j : Fin (n + 1), b j * x ^ (j : ℕ) := by
  simp [univariate_poly_from_vector, eval_finsetSum]

theorem bivariate_of_coeff_involves {A : k[X][X]} (hA : A.natDegree < d) (hA' : ∀ i, (A.coeff i).natDegree ≤ n) :
    bivariate_poly_from_matrix_multivariate_polynomial_constructions (fun p : Fin d × Fin (n + 1) => (A.coeff p.1).coeff p.2) = A := by
  ext i j
  by_cases h : i < d ∧ j < n + 1
  · exact coeff_bivariate_at_index _ (⟨i, h.1⟩, ⟨j, h.2⟩)
  · rw [coeff_bivariate_poly, Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q.1 : ℕ) = i ∧ (q.2 : ℕ) = j) =>
      h ⟨hq.1 ▸ q.1.2, hq.2 ▸ q.2.2⟩]
    by_cases hi : i < d
    · exact (coeff_eq_zero_of_natDegree_lt (by have := hA' i; omega)).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]

theorem univariate_of_coeff_involves {B : k[X]} (hB : B.natDegree ≤ n) :
    univariate_poly_from_vector (fun j : Fin (n + 1) => B.coeff j) = B := by
  ext j
  by_cases h : j < n + 1
  · exact coeff_univariate_at_index _ ⟨j, h⟩
  · rw [coeff_univariate_poly, coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_eq_zero fun (q : Fin (n + 1)) _ => ite_eq_right fun hq => h (by have := q.2; omega)

end analytic_inequality_bounds

theorem schwarz_extension_helper {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ}
    {i : Fin d} {j l : Fin (n + 1)} (hE : E.card ≤ n) (u : variable_type_a d n → k) (hu : common_zero_of_integer_set (polynomial_system_ideal T E i j l) u)
    (h_regulator_bound : S 0) (hS : ∀ s, S (u s)) : square_factorization_property S d (2 * n) T := by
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
  set R : Finset ℤ := (T.image fun z => z 0).filter fun x => (univariate_poly_from_vector b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (univariate_poly_from_vector b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℤ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Int.cast_injective h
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
    have hB0 : (univariate_poly_from_vector b).eval (z 0 : k) ≠ 0 := fun h =>
      h_z_bounded.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, h_z_bounded.1, rfl⟩)
    rw [eval_main_polynomial] at hr
    simp only [valuation_apply_x, bivariate_evalEval_eq_sum, univariate_eval_eq_sum] at hB0 ⊢
    rw [Fin.prod_univ_three] at hr ⊢
    rw [← sub_eq_zero]
    have p_adic_instances : (∑ q : Fin (n + 1), b q * (z 0 : k) ^ (q : ℕ)) ^ 3 ≠ 0 := pow_ne_zero _ hB0
    rw [← mul_eq_zero_iff_right p_adic_instances]
    rw [← hr]
    field_simp
    ring

theorem bivariate_evalEval_sum_field {k : Type} [Field k] {A : k[X][X]} (hA : A.natDegree < d)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ n) (x y : k) :
    A.evalEval x y = ∑ p : Fin d × Fin (n + 1), (A.coeff p.1).coeff p.2 * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  conv_lhs => rw [← bivariate_of_coeff_involves hA hA']
  exact bivariate_evalEval_eq_sum _ x y

theorem eval_as_double_sum {k : Type} [Field k] {B : k[X]} (hB : B.natDegree ≤ n) (x : k) :
    B.eval x = ∑ q : Fin (n + 1), B.coeff q * x ^ (q : ℕ) := by
  conv_lhs => rw [← univariate_of_coeff_involves hB]
  exact univariate_eval_eq_sum _ x

theorem schwarz_decomposition {k : Type} [Field k] {S : k → Prop} {T : Finset (Fin 2 → ℤ)} (h : square_factorization_property S d n T) :
    ∃ E : Finset ℤ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : variable_type_a d n → k),
      common_zero_of_integer_set (polynomial_system_ideal T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hA.1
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
  · rw [eval_main_polynomial]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← bivariate_evalEval_sum_field hA.1 hA.2.1, ← bivariate_evalEval_sum_field hA'.1 hA'.2.1, ← eval_as_double_sum hA.2.2.2.1]
    obtain ⟨hB0, boolean_component_weight⟩ := hT z hz h_z_bounded
    simp only [valuation_apply_x] at boolean_component_weight
    rw [Fin.prod_univ_three] at boolean_component_weight ⊢
    set x := B.eval (z 0 : k)
    set y := A.evalEval (z 0 : k) (z 1 : k)
    set y' := A'.evalEval (z 0 : k) (z 1 : k)
    have key : y' ^ 2 * x - (y - e 0 * x) * (y - e 1 * x) * (y - e 2 * x) =
        x ^ 3 * ((y' / x) ^ 2 - (y / x - e 0) * (y / x - e 1) * (y / x - e 2)) := by
      field_simp
    rw [key, boolean_component_weight, sub_self, mul_zero]
  · rw [eval_inverse_polynomial]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have kernel_nonzero : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at kernel_nonzero
    rw [inv_mul_cancel₀ kernel_nonzero, sub_self]

def choice_admissibility {σ : Type} (m : ℕ) (r : ℝ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ m ∧ (polynomial_coefficient_norm P : ℝ) ≤ r

section Small
variable {σ : Type} {m m' : ℕ} {r s : ℝ} {P Q : MvPolynomial σ ℤ}

theorem choice_admissibility.mono (h : choice_admissibility m r P) (hm : m ≤ m') (hr : r ≤ s) : choice_admissibility m' s P := ⟨h.1.trans hm, h.2.trans hr⟩

theorem choice_admissibility.add (hP : choice_admissibility m r P) (hQ : choice_admissibility m s Q) : choice_admissibility m (r + s) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hP.1 hQ.1),
    (Nat.cast_le.2 (multivariate_polynomial_weight_subadditivity P Q)).trans (by push_cast; linarith [hP.2, hQ.2])⟩

theorem choice_admissibility.sub_2 (hP : choice_admissibility m r P) (hQ : choice_admissibility m s Q) : choice_admissibility m (r + s) (P - Q) := by
  have hQ' : choice_admissibility m s (-Q) := ⟨by rw [MvPolynomial.totalDegree_neg]; exact hQ.1, by
    have : polynomial_coefficient_norm (-Q) = polynomial_coefficient_norm Q := by simp [polynomial_coefficient_norm]
    rw [this]; exact hQ.2⟩
  rw [sub_eq_add_neg]
  exact hP.add hQ'

theorem choice_admissibility.mul (hP : choice_admissibility m r P) (hQ : choice_admissibility m' s Q) : choice_admissibility (m + m') (r * s) (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (Nat.cast_le.2 (polynomial_height_multiplicativity_bound P Q)).trans (by
      push_cast
      exact mul_le_mul hP.2 hQ.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hP.2))⟩

theorem norm_const_x (c : ℤ) (v : σ) : choice_admissibility 1 |(c : ℝ)| (MvPolynomial.C c * MvPolynomial.X v) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]), ?_⟩
  rw [MvPolynomial.C_mul_X_eq_monomial]
  by_cases hc : c = 0
  · simp [polynomial_coefficient_norm, hc]
  · rw [polynomial_coefficient_norm, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

theorem X_s (v : σ) : choice_admissibility 1 1 (MvPolynomial.X v : MvPolynomial σ ℤ) := by
  simpa using norm_const_x 1 v

theorem choice_admissibility.finsum_x {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} {r : ι → ℝ}
    (h : ∀ x ∈ t, choice_admissibility m (r x) (f x)) : choice_admissibility m (∑ x ∈ t, r x) (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [choice_admissibility, polynomial_coefficient_norm]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x t)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem norm_sum_const_x {ι : Type} (t : Finset ι) (c : ι → ℤ) (v : ι → σ) {M : ℝ} (hc : ∀ x ∈ t, |(c x : ℝ)| ≤ M) :
    choice_admissibility 1 (t.card * M) (∑ x ∈ t, MvPolynomial.C (c x) * MvPolynomial.X (v x)) := by
  refine (choice_admissibility.finsum_x t fun x _ => norm_const_x (c x) (v x)).mono le_rfl ?_
  simpa using Finset.sum_le_card_nsmul t _ M hc

theorem choice_admissibility.height_implies (h : choice_admissibility m r P) {t : ℝ} (hr : r ≤ exp t) : basis_structure m t P := by
  refine ⟨h.1, le_trans (le_of_eq ?_) (h.2.trans hr)⟩
  simp [polynomial_coefficient_norm, Nat.cast_sum]

end Small

theorem abs_pow_mul_pow_bound {x y : ℤ} {K : ℝ} (hK : 1 ≤ K) (hx : |(x : ℝ)| ≤ K) (hy : |(y : ℝ)| ≤ K) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) : |((x ^ i * y ^ j : ℤ) : ℝ)| ≤ K ^ (2 * n) := by
  push_cast
  rw [abs_mul, abs_pow, abs_pow]
  calc |(x : ℝ)| ^ i * |(y : ℝ)| ^ j ≤ K ^ n * K ^ n :=
        mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans (pow_le_pow_right₀ hK hi))
          ((pow_le_pow_left₀ (abs_nonneg _) hy j).trans (pow_le_pow_right₀ hK hj)) (by positivity) (by positivity)
    _ = K ^ (2 * n) := by ring

theorem norm_bound_multivariate_polynomial_constructions_2 (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K)
    (c : Fin d × Fin (n + 1) → variable_type_a d n) : choice_admissibility 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (digit_value c z) := by
  refine (norm_sum_const_x Finset.univ (fun p : Fin d × Fin (n + 1) => z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) c
    fun p _ => abs_pow_mul_pow_bound (n := n) hK (hz 1) (hz 0) (by have := p.1.2; omega) (by have := p.2.2; omega)).mono le_rfl ?_
  have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have : (d : ℝ) ≤ n := by exact_mod_cast hdn
    nlinarith
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem norm_bound_multivariate_polynomial_constructions_3 {K : ℝ} (hK : 1 ≤ K) {x : ℤ} (hx : |(x : ℝ)| ≤ K) :
    choice_admissibility 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (lower_bound_aeval (d := d) (n := n) x) := by
  refine (norm_sum_const_x (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => x ^ (q : ℕ))
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : variable_type_a d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hK (by have := q.2; omega))
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem norm_bound_multivariate_polynomial_constructions_4 (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K) :
    choice_admissibility 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (corrected_polynomials (d := d) (n := n) z) := by
  have hA := norm_bound_multivariate_polynomial_constructions_2 hdn hK hz Sum.inl
  have hA' := norm_bound_multivariate_polynomial_constructions_2 hdn hK hz fun p => Sum.inr (Sum.inl p)
  have hB := norm_bound_multivariate_polynomial_constructions_3 (d := d) (n := n) hK (hz 0)
  have h2 : ∀ a : Fin 3, choice_admissibility 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (digit_value Sum.inl z - tensor_decomposition_full a * lower_bound_aeval (z 0)) :=
    fun a => (hA.mono (by norm_num) le_rfl).sub_2 ((X_s _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [corrected_polynomials, Fin.prod_univ_three, sq (digit_value (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).sub_2 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

theorem norm_inverse_bound (i : Fin d) (j l : Fin (n + 1)) : choice_admissibility 7 17 (inverse i j l) := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : choice_admissibility 2 1 (0 : MvPolynomial (variable_type_a d n) ℤ) := ⟨by simp, by simp [polynomial_coefficient_norm]⟩
  have h_weierstrass_eval : choice_admissibility 2 1 (if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * power_variable j else 0 :
      MvPolynomial (variable_type_a d n) ℤ) := by
    split_ifs
    · exact ((X_s _).mul (X_s _)).mono le_rfl (by norm_num)
    · exact house_zero_eq_zero_house_function_and_theta_polynomials
  have hm : choice_admissibility 2 (1 * 1 + 1) (cross_product_2x3 i j l) := ((X_s _).mul (X_s _)).sub_2 h_weierstrass_eval
  have sieve_nonzero_cond : ∀ a b : Fin 3, choice_admissibility 1 (1 + 1) (tensor_decomposition_full (d := d) (n := n) a - tensor_decomposition_full b) :=
    fun a b => (X_s _).sub_2 (X_s _)
  have house_one_le_one_house_function_and_theta_polynomials : choice_admissibility 7 1 (1 : MvPolynomial (variable_type_a d n) ℤ) := ⟨by simp, by simp [polynomial_coefficient_norm]⟩
  have hb : choice_admissibility 1 1 (power_variable (d := d) l) := X_s _
  have h := (X_s (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).mul
    ((hb.mul hm).mul (((sieve_nonzero_cond 0 1).mul (sieve_nonzero_cond 0 2)).mul (sieve_nonzero_cond 1 2)))
  exact ((h.mono (by norm_num) le_rfl).sub_2 house_one_le_one_house_function_and_theta_polynomials).mono le_rfl (by norm_num)

theorem exp_growth_inequality_multivariate_polynomial_constructions (n : ℕ) {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) :
    17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp (12 * ((n : ℝ) + 1) * J) := by
  have h1 : (n : ℝ) + 1 ≤ exp n := by linarith [add_one_le_exp (n : ℝ)]
  have h2 : exp J ^ (2 * n) = exp (2 * n * J) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have reduction_coordinate_height_dichotomy : (17 : ℝ) ≤ exp 6 := by
    have := add_one_le_exp (2 : ℝ)
    have h : exp 6 = exp 2 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := pow_le_pow_left₀ (by norm_num) this 3
    norm_num at this
    linarith
  have e1 : exp (n : ℝ) ^ 2 * exp (2 * n * J) = exp (2 * n + 2 * n * J) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have e2 : exp (2 * n + 2 * n * J) ^ 3 = exp (3 * (2 * n + 2 * n * J)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc 17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp 6 * (exp (n : ℝ) ^ 2 * exp (2 * n * J)) ^ 3 := by
        rw [h2]
        gcongr
    _ = exp (6 + 3 * (2 * n + 2 * n * J)) := by rw [e1, e2, ← exp_add]
    _ ≤ exp (12 * ((n : ℝ) + 1) * J) := by
        apply exp_le_exp.2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

end multivariate_polynomial_constructions

open multivariate_polynomial_constructions in
theorem lift_preserves_property_diophantine_counting_height_bounds_3 : ∀ (G G' : ℕ → ℕ), bounded_height_framework.V.algebraic_independence_bounding.Lift G G' → height_aeval_bounds G → vanishing_weight_condition G' square_factorization_property := by
  intro G G' hG zero d n J T hdn left_kernel_of_one_minus_eps hT h_condition
  obtain ⟨E, hE, i, j, l, u₀, h_u0_le_u⟩ := schwarz_decomposition h_condition
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have h_intro_var_25 : ∀ f ∈ polynomial_system_ideal T E i j l, basis_structure (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((norm_bound_multivariate_polynomial_constructions_4 hdn hK (hT z hz)).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).height_implies
        (exp_growth_inequality_multivariate_polynomial_constructions n left_kernel_of_one_minus_eps)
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
    schwarz_extension_helper _ hE u hu ?_ fun s => (h_approx_bound_10 s).trans h_in_vanishing_ideal⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end valuation_height_bounds_4.diophantine_counting_height_bounds
