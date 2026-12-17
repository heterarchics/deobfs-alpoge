module

public import Proofs.sparse_poly_ops

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

namespace sparse_poly_ops

private def list_to_finsupp (n : ℕ) (e : List ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e.getD i 0

private lemma list_to_finsupp_apply (n : ℕ) (e : List ℕ) (i : Fin n) : list_to_finsupp n e i = e.getD i 0 := rfl

private lemma prod_pow_eq_monomial (n : ℕ) (t : List ℕ × ℤ) :
    C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 = monomial (list_to_finsupp n t.1) t.2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  rfl

private lemma eval_list_nil_is_zero (n : ℕ) : mv_to_poly_equiv n [] = 0 := by simp [mv_to_poly_equiv]

private lemma eval_list_cons_expanded (n : ℕ) (t : List ℕ × ℤ) (c : sparse_poly_ops) :
    mv_to_poly_equiv n (t :: c) = C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0 + mv_to_poly_equiv n c := by
  simp only [mv_to_poly_equiv, List.map_cons, List.sum_cons]

private lemma eval_list_cons_monomial (n : ℕ) (t : List ℕ × ℤ) (c : sparse_poly_ops) :
    mv_to_poly_equiv n (t :: c) = monomial (list_to_finsupp n t.1) t.2 + mv_to_poly_equiv n c := by
  rw [eval_list_cons_expanded, prod_pow_eq_monomial]

private lemma eval_list_append (n : ℕ) (p q : sparse_poly_ops) :
    mv_to_poly_equiv n (p ++ q) = mv_to_poly_equiv n p + mv_to_poly_equiv n q := by
  simp [mv_to_poly_equiv]

private lemma range_map_getD (m i : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).getD i 0 = if i < m then f i else 0 := by
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

private lemma replicate_append_singleton_getD (i j : ℕ) :
    (List.replicate i 0 ++ [1]).getD j 0 = if j = i then 1 else 0 := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_replicate (x := 0) h]
    simp [h.ne]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    simp [h.ne']

private lemma take_getD (e : List ℕ) (n j : ℕ) :
    (e.take n).getD j 0 = if j < n then e.getD j 0 else 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs <;> simp

private lemma elemwise_add_getD (e f : List ℕ) (i : ℕ) :
    (sparse_poly_add_exponents e f).getD i 0 = e.getD i 0 + f.getD i 0 := by
  unfold sparse_poly_add_exponents
  rw [range_map_getD]
  split_ifs with h
  · rfl
  · simp only [lt_max_iff, not_or, not_lt] at h
    rw [List.getD_eq_default _ _ h.1, List.getD_eq_default _ _ h.2]

private lemma toFinsupp_add_2 (n : ℕ) (e f : List ℕ) :
    list_to_finsupp n (sparse_poly_add_exponents e f) = list_to_finsupp n e + list_to_finsupp n f := by
  ext i
  rw [Finsupp.add_apply, list_to_finsupp_apply, list_to_finsupp_apply, list_to_finsupp_apply, elemwise_add_getD]

private lemma toFinsupp_single_x (n i : ℕ) (hi : i < n) :
    list_to_finsupp n (List.replicate i 0 ++ [1]) = Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [list_to_finsupp_apply, replicate_append_singleton_getD, Finsupp.single_apply]
  simp [Fin.ext_iff, eq_comm]

private lemma eval_additivity (n : ℕ) (p q : sparse_poly_ops) :
    (add p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n + q.mv_to_poly_equiv n :=
  eval_list_append n p q

private lemma eval_neg_sparse_poly_ops (n : ℕ) (p : sparse_poly_ops) : (int_neg_primrec p).mv_to_poly_equiv n = -p.mv_to_poly_equiv n := by
  induction p with
  | nil => simp [int_neg_primrec, eval_list_nil_is_zero]
  | cons t p ih =>
    have : int_neg_primrec (t :: p) = (t.1, -t.2) :: int_neg_primrec p := rfl
    rw [this, eval_list_cons_monomial, ih, eval_list_cons_monomial, neg_add, map_neg]

private lemma eval_subtraction (n : ℕ) (p q : sparse_poly_ops) :
    (sub_2 p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n - q.mv_to_poly_equiv n := by
  rw [sub_2, eval_additivity, eval_neg_sparse_poly_ops, sub_eq_add_neg]

private lemma eval_map_monomial_mul (n : ℕ) (s : List ℕ × ℤ) (q : sparse_poly_ops) :
    mv_to_poly_equiv n (q.map fun t => (sparse_poly_add_exponents s.1 t.1, s.2 * t.2)) =
      monomial (list_to_finsupp n s.1) s.2 * mv_to_poly_equiv n q := by
  induction q with
  | nil => simp [eval_list_nil_is_zero]
  | cons t q ih =>
    rw [List.map_cons, eval_list_cons_monomial, eval_list_cons_monomial, ih, mul_add, monomial_mul_monomial, toFinsupp_add_2]

private lemma eval_multiplicativity (n : ℕ) (p q : sparse_poly_ops) :
    (mul p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n * q.mv_to_poly_equiv n := by
  induction p with
  | nil => simp [mul, eval_list_nil_is_zero]
  | cons s p ih =>
    rw [mul, List.flatMap_cons, eval_list_append, ← mul, ih, eval_map_monomial_mul, eval_list_cons_monomial, add_mul]

private lemma eval_const_2 (n : ℕ) (a : ℤ) : (const a).mv_to_poly_equiv n = C a := by
  simp [const, mv_to_poly_equiv]

private lemma eval_power (n : ℕ) (p : sparse_poly_ops) (k : ℕ) : (pow p k).mv_to_poly_equiv n = p.mv_to_poly_equiv n ^ k := by
  induction k with
  | zero => simp [pow, eval_const_2]
  | succ k ih => rw [pow, eval_multiplicativity, ih, pow_succ']

private lemma eval_variable (n i : ℕ) (hi : i < n) : (G_base_variable i).mv_to_poly_equiv n = X ⟨i, hi⟩ := by
  rw [G_base_variable, eval_list_cons_monomial, eval_list_nil_is_zero, add_zero, toFinsupp_single_x n i hi]
  rfl


private lemma toFinsupp_decrement (n i : ℕ) (hi : i < n) (e : List ℕ) :
    list_to_finsupp n ((List.range (max e.length (i + 1))).map
      (fun j => if j = i then e.getD j 0 - 1 else e.getD j 0)) =
      list_to_finsupp n e - Finsupp.single ⟨i, hi⟩ 1 := by
  ext j
  rw [list_to_finsupp_apply, range_map_getD, Finsupp.tsub_apply, list_to_finsupp_apply, Finsupp.single_apply]
  have key : (⟨i, hi⟩ : Fin n) = j ↔ (j : ℕ) = i := by rw [Fin.ext_iff, eq_comm]
  simp only [key]
  by_cases hj : (j : ℕ) = i
  · simp [hj]
  · split_ifs with hl
    · simp
    · simp only [lt_max_iff, not_or, not_lt] at hl
      rw [List.getD_eq_default _ _ hl.1]
      simp

private lemma eval_pderiv (n i : ℕ) (hi : i < n) (p : sparse_poly_ops) :
    (sparse_poly_ops.sparse_poly_formal_derivative i p).mv_to_poly_equiv n = MvPolynomial.pderiv ⟨i, hi⟩ (p.mv_to_poly_equiv n) := by
  induction p with
  | nil => simp [sparse_poly_ops.sparse_poly_formal_derivative, eval_list_nil_is_zero]
  | cons t p ih =>
    rw [sparse_poly_ops.sparse_poly_formal_derivative, List.map_cons, ← sparse_poly_ops.sparse_poly_formal_derivative, eval_list_cons_monomial, eval_list_cons_monomial, map_add, ih,
      MvPolynomial.pderiv_monomial, toFinsupp_decrement n i hi]
    rfl

private lemma eval_trunc (n : ℕ) (p : sparse_poly_ops) :
    (trunc n p).mv_to_poly_equiv (n + 1) = rename Fin.castSucc (p.mv_to_poly_equiv n) := by
  induction p with
  | nil => simp [trunc, eval_list_nil_is_zero]
  | cons t p ih =>
    rw [trunc, List.map_cons, ← trunc, eval_list_cons_expanded, eval_list_cons_expanded, ih, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [take_getD, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl,
      ite_false, pow_zero, mul_one, map_mul, rename_C, map_prod, map_pow, rename_X]

private lemma eval_monomial_product_sparse_poly_ops (n i : ℕ) (hi : i < n) (a : ℤ) :
    C a * ∏ j : Fin n, X j ^ (List.replicate i 0 ++ [1]).getD j 0 = C a * X ⟨i, hi⟩ := by
  have h := prod_pow_eq_monomial n (List.replicate i 0 ++ [1], a)
  simp only at h
  rw [h, toFinsupp_single_x n i hi, C_mul_X_eq_monomial]

private lemma eval_linear_form_sparse_poly_ops (n : ℕ) (lam : List ℤ) (h : lam.length = n) :
    (unit_vector_list lam).mv_to_poly_equiv n = ∑ l : Fin n, C (lam.getD l 0) * X l := by
  subst h
  rw [unit_vector_list, ← List.map_coe_finRange_eq_range, List.map_map, Fin.sum_univ_def]
  unfold mv_to_poly_equiv
  rw [List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro l _
  exact eval_monomial_product_sparse_poly_ops _ _ l.2 _

private lemma eval_lambda_construction (n : ℕ) (lam : List ℤ) (p : sparse_poly_ops) (h : lam.length = n) :
    (expand_truncated n lam p).mv_to_poly_equiv n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.mv_to_poly_equiv (n + 1)) := by
  induction p with
  | nil => simp [expand_truncated, eval_list_nil_is_zero]
  | cons t p ih =>
    rw [expand_truncated, List.flatMap_cons, eval_list_append, ← expand_truncated, ih, eval_multiplicativity, eval_power,
      eval_linear_form_sparse_poly_ops n lam h, eval_list_cons_expanded, eval_list_nil_is_zero, add_zero, eval_list_cons_expanded, map_add]
    congr 1
    rw [Fin.prod_univ_castSucc]
    simp only [take_getD, Fin.is_lt, ite_true, Fin.val_castSucc, Fin.val_last, map_mul, aeval_C,
      map_prod, map_pow, aeval_X, Fin.lastCases_castSucc, Fin.lastCases_last, algebraMap_eq]
    rw [mul_assoc]

private lemma eval_list_sum (n : ℕ) (l : List (sparse_poly_ops × sparse_poly_ops)) :
    (sparse_poly_sum_products l).mv_to_poly_equiv n = (l.map fun x => x.1.mv_to_poly_equiv n * x.2.mv_to_poly_equiv n).sum := by
  induction l with
  | nil => simp [sparse_poly_sum_products, eval_list_nil_is_zero]
  | cons x l ih =>
    have : sparse_poly_sum_products (x :: l) = add (mul x.1 x.2) (sparse_poly_sum_products l) := rfl
    rw [this, eval_additivity, eval_multiplicativity, ih, List.map_cons, List.sum_cons]


private lemma coeff_cons_term (n : ℕ) (t : List ℕ × ℤ) (c : sparse_poly_ops) (m : Fin n →₀ ℕ) :
    (mv_to_poly_equiv n (t :: c)).coeff m = (if list_to_finsupp n t.1 = m then t.2 else 0) + (mv_to_poly_equiv n c).coeff m := by
  rw [eval_list_cons_monomial]
  simp [coeff_monomial]

private lemma list_eq_iff_multiset_eq (n : ℕ) (e f : List ℕ) :
    ((List.range n).all fun i => e.getD i 0 == f.getD i 0) = true ↔
      list_to_finsupp n e = list_to_finsupp n f := by
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, Finsupp.ext_iff, list_to_finsupp_apply]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩

private lemma lookup_coeff_at_monomial (n : ℕ) (c : sparse_poly_ops) (e : List ℕ) :
    evaluate_at n c e = (mv_to_poly_equiv n c).coeff (list_to_finsupp n e) := by
  induction c with
  | nil => simp [evaluate_at, eval_list_nil_is_zero]
  | cons t c ih =>
    rw [coeff_cons_term, ← ih]
    unfold evaluate_at
    rw [List.filter_cons]
    by_cases h : list_to_finsupp n t.1 = list_to_finsupp n e
    · simp only [list_eq_iff_multiset_eq, h, ↓reduceIte, List.map_cons, List.sum_cons]
    · simp only [list_eq_iff_multiset_eq, h, ↓reduceIte, zero_add]

private lemma coeff_nonzero_of_sum_monomials (n : ℕ) (c : sparse_poly_ops) (m : Fin n →₀ ℕ)
    (h : (mv_to_poly_equiv n c).coeff m ≠ 0) : ∃ t ∈ c, list_to_finsupp n t.1 = m := by
  induction c with
  | nil => simp [eval_list_nil_is_zero] at h
  | cons t c ih =>
    rw [coeff_cons_term] at h
    by_cases ht : list_to_finsupp n t.1 = m
    · exact ⟨t, List.mem_cons_self, ht⟩
    · simp only [ht, ↓reduceIte, zero_add] at h
      obtain ⟨s, hs, e⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, e⟩

private lemma poly_eq_iff_eval_eq (n : ℕ) (p q : sparse_poly_ops) : equal_on_prefix n p q = true ↔ p.mv_to_poly_equiv n = q.mv_to_poly_equiv n := by
  unfold equal_on_prefix
  rw [List.all_eq_true]
  simp only [beq_iff_eq, lookup_coeff_at_monomial]
  constructor
  · intro h
    ext m
    by_contra kernel_nonzero
    have coeff_in_B_if_eval_in_B : (mv_to_poly_equiv n p).coeff m ≠ 0 ∨ (mv_to_poly_equiv n q).coeff m ≠ 0 := by
      by_contra h'
      push Not at h'
      exact kernel_nonzero (h'.1.trans h'.2.symm)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ p ++ q, list_to_finsupp n t.1 = m := by
      rcases coeff_in_B_if_eval_in_B with h1 | h1
      · obtain ⟨t, ht, e⟩ := coeff_nonzero_of_sum_monomials n p m h1
        exact ⟨t, List.mem_append_left _ ht, e⟩
      · obtain ⟨t, ht, e⟩ := coeff_nonzero_of_sum_monomials n q m h1
        exact ⟨t, List.mem_append_right _ ht, e⟩
    exact kernel_nonzero (h t ht)
  · intro h t _
    rw [h]

private lemma variable_check_implies_ok (n : ℕ) (ok : ℕ → Bool) (p : sparse_poly_ops) (h : supported_on n ok p = true) :
    ∀ v ∈ (p.mv_to_poly_equiv n).vars, ok v = true := by
  intro v ratio_le_sum_cross
  rw [mem_vars_iff_mem_support] at ratio_le_sum_cross
  obtain ⟨d, hd, h_val_lt_one_9⟩ := ratio_le_sum_cross
  obtain ⟨t, ht, rfl⟩ := coeff_nonzero_of_sum_monomials n p d (mem_support_iff.1 hd)
  unfold supported_on at h
  rw [List.all_eq_true] at h
  have h1 := h t ht
  rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_range.2 v.2)
  rw [Finsupp.mem_support_iff, list_to_finsupp_apply] at h_val_lt_one_9
  rw [Bool.or_eq_true, beq_iff_eq] at h2
  exact h2.resolve_right h_val_lt_one_9

private lemma degree_of_bounded_by_exponent_bound (n : ℕ) (i : Fin n) (d : ℕ) (p : sparse_poly_ops) (hd : 0 < d)
    (h : ∀ t ∈ p, t.1.getD i 0 < d) : (p.mv_to_poly_equiv n).degreeOf i < d := by
  rw [degreeOf_lt_iff hd]
  intro m hm
  obtain ⟨t, ht, rfl⟩ := coeff_nonzero_of_sum_monomials n p m (mem_support_iff.1 hm)
  exact h t ht

private lemma take_sum_eq_fin_sum (e : List ℕ) (n : ℕ) : (e.take n).sum = ∑ i : Fin n, e.getD i 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, List.getD_eq_getElem?_getD]
    cases e[n]? <;> simp

private lemma total_degree_le_size (n : ℕ) (p : sparse_poly_ops) :
    (p.mv_to_poly_equiv n).totalDegree ≤ size n p := by
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  obtain ⟨t, ht, rfl⟩ := coeff_nonzero_of_sum_monomials n p m (mem_support_iff.1 hm)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [list_to_finsupp_apply]
  rw [← take_sum_eq_fin_sum]
  unfold size
  exact le_trans (Nat.le_add_right _ _) (List.le_sum_of_mem (List.mem_map_of_mem ht))

private lemma coeff_abs_le_size (n : ℕ) (p : sparse_poly_ops) (a : Fin n →₀ ℕ) :
    |(p.mv_to_poly_equiv n).coeff a| ≤ size n p := by
  induction p with
  | nil => simp [eval_list_nil_is_zero, size]
  | cons t p ih =>
    have hs : size n (t :: p) = (t.1.take n).sum + t.2.natAbs + size n p := by
      simp only [size, List.map_cons, List.sum_cons]
    rw [coeff_cons_term, hs, Nat.cast_add, Nat.cast_add]
    have h1 : |(if list_to_finsupp n t.1 = a then t.2 else 0)| ≤ (t.2.natAbs : ℤ) := by
      split_ifs
      · exact (Int.abs_eq_natAbs _).le
      · simp
    have h2 : (0 : ℤ) ≤ ((t.1.take n).sum : ℕ) := Nat.cast_nonneg _
    have h3 := abs_add_le (if list_to_finsupp n t.1 = a then t.2 else 0) ((mv_to_poly_equiv n p).coeff a)
    linarith

end sparse_poly_ops

open sparse_poly_ops in
theorem evaluation_homomorphism_property_holds : mv_poly_eval_ring_hom_properties :=
  ⟨eval_additivity, eval_subtraction, eval_multiplicativity, eval_power, eval_const_2, eval_variable, eval_pderiv,
    fun n lam p h => eval_lambda_construction n lam p h, eval_trunc, eval_list_sum, poly_eq_iff_eval_eq,
    variable_check_implies_ok, fun n p => ⟨total_degree_le_size n p, coeff_abs_le_size n p⟩,
    fun n i d p hd h => degree_of_bounded_by_exponent_bound n i d p hd h⟩

end bounded_height_framework_2.gaussian_theta_transformations
