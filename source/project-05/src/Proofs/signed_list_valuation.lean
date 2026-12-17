module

public import Proofs.signed_nat_list_polynomials

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial

namespace signed_nat_list

private lemma val_cons_decomposition_poly_valuation_coefficient_bounds {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : signed_nat_list) :
    val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + val x p := by
  simp [val]

private lemma val_append {R : Type} [CommRing R] (x : ℕ → R) (p q : signed_nat_list) :
    val x (p ++ q) = val x p + val x q := by
  simp [val]

private lemma val_neg_on_A {R : Type} [CommRing R] (x : ℕ → R) (q : signed_nat_list) :
    val x (q.map fun m => (!m.1, m.2)) = -val x q := by
  induction q with
  | nil => simp [val]
  | cons m q ih =>
    rw [List.map_cons, val_cons_decomposition_poly_valuation_coefficient_bounds, val_cons_decomposition_poly_valuation_coefficient_bounds, ih]
    cases m.1 <;> simp <;> ring

private lemma poly_val_sub {R : Type} [CommRing R] (x : ℕ → R) (p q : signed_nat_list) :
    val x (p.sub_2 q) = val x p - val x q := by
  rw [sub_2, val_append, val_neg_on_A, sub_eq_add_neg]

private lemma val_map_xor_append {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ)
    (q : signed_nat_list) :
    val x (q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)) =
      (if m.1 then -1 else 1) * (m.2.map x).prod * val x q := by
  induction q with
  | nil => simp [val]
  | cons m' q ih =>
    rw [List.map_cons, val_cons_decomposition_poly_valuation_coefficient_bounds, val_cons_decomposition_poly_valuation_coefficient_bounds, ih, List.map_append, List.prod_append]
    cases m.1 <;> cases m'.1 <;> simp <;> ring

private lemma valuation_preserves_multiplication_algebraic_independence_derivations_2 {R : Type} [CommRing R] (x : ℕ → R) (p q : signed_nat_list) :
    val x (p.mul q) = val x p * val x q := by
  induction p with
  | nil => simp [mul, val]
  | cons m p ih =>
    have h : mul (m :: p) q = (q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)) ++ mul p q := by
      simp [mul]
    rw [h, val_append, val_map_xor_append, ih, val_cons_decomposition_poly_valuation_coefficient_bounds]
    ring

private lemma poly_val_eq_aeval {R : Type} [CommRing R] (x : ℕ → R) (p : signed_nat_list) :
    val x p = aeval x (val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  induction p with
  | nil => simp [val]
  | cons m p ih =>
    rw [val_cons_decomposition_poly_valuation_coefficient_bounds, val_cons_decomposition_poly_valuation_coefficient_bounds, ih, map_add, map_mul, map_list_prod, List.map_map]
    congr 2
    · cases m.1 <;> simp
    · simp [Function.comp_def]

private lemma pderiv_prod_map_X (l : ℕ) (t : List ℕ) :
    pderiv l (t.map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
      (t.count l : MvPolynomial ℕ ℤ) * ((t.erase l).map X).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
    by_cases h : a = l
    · subst h
      rw [List.count_cons_self, List.erase_cons_head, pderiv_X_self]
      by_cases hm : a ∈ t
      · have he : X a * ((t.erase a).map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
            (t.map (X : ℕ → MvPolynomial ℕ ℤ)).prod := by
          rw [((List.perm_cons_erase hm).map X).prod_eq, List.map_cons, List.prod_cons]
        push_cast
        linear_combination (t.count a : MvPolynomial ℕ ℤ) * he
      · rw [List.count_eq_zero.2 hm]
        simp
    · rw [List.count_cons_of_ne h, List.erase_cons_tail (by simpa using h), pderiv_X_of_ne h,
        List.map_cons, List.prod_cons]
      ring


private lemma val_X_pderiv (l : ℕ) (p : signed_nat_list) :
    val (X : ℕ → MvPolynomial ℕ ℤ) (p.expand_by_count l) = pderiv l (val X p) := by
  induction p with
  | nil => simp [expand_by_count, val]
  | cons m p ih =>
    have h : expand_by_count l (m :: p) = List.replicate (m.2.count l) (m.1, m.2.erase l) ++ expand_by_count l p := by
      simp [expand_by_count]
    rw [h, val_append, ih, val_cons_decomposition_poly_valuation_coefficient_bounds, map_add]
    congr 1
    simp only [val, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    cases m.1 <;> simp [pderiv_prod_map_X]

private lemma prod_map_X_eq_monomial (l : List ℕ) :
    (l.map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
      monomial (Multiset.toFinsupp (l : Multiset ℕ)) 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]

private lemma coeff_val_X (s : ℕ →₀ ℕ) (p : signed_nat_list) :
    (val (X : ℕ → MvPolynomial ℕ ℤ) p).coeff s =
      (p.countP fun m => !m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) : ℤ) -
        (p.countP fun m => m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) : ℤ) := by
  induction p with
  | nil => simp [val]
  | cons m p ih =>
    rw [val_cons_decomposition_poly_valuation_coefficient_bounds, prod_map_X_eq_monomial, List.countP_cons, List.countP_cons]
    by_cases hs : Multiset.toFinsupp (m.2 : Multiset ℕ) = s
    · cases m.1 <;> simp [hs, ih] <;> ring
    · cases m.1 <;> simp [hs, ih]

private lemma isPerm_eq_finsupp_decide (a b : List ℕ) :
    a.isPerm b =
      decide (Multiset.toFinsupp (a : Multiset ℕ) = Multiset.toFinsupp (b : Multiset ℕ)) := by
  rw [Bool.eq_iff_iff, List.isPerm_iff, decide_eq_true_iff, EmbeddingLike.apply_eq_iff_eq,
    Multiset.coe_eq_coe]

private lemma eq_zero_iff_2 (p : signed_nat_list) :
    p.is_valid_partition = true ↔ val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := by
  simp only [is_valid_partition, List.all_eq_true, beq_iff_eq, isPerm_eq_finsupp_decide]
  constructor
  · intro H
    refine MvPolynomial.ext _ _ fun s => ?_
    suffices h : (p.countP fun m => !m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s)) =
        p.countP fun m => m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) by
      rw [coeff_val_X, h, sub_self]
      simp
    by_cases hs : ∃ m ∈ p, Multiset.toFinsupp (m.2 : Multiset ℕ) = s
    · obtain ⟨m, hm, rfl⟩ := hs
      exact (H m hm).symm
    · push Not at hs
      rw [List.countP_eq_zero.2, List.countP_eq_zero.2]
      · intro a ha
        simp [hs a ha]
      · intro a ha
        simp [hs a ha]
  · intro H m _
    have h := coeff_val_X (Multiset.toFinsupp (m.2 : Multiset ℕ)) p
    rw [H] at h
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    omega

private lemma val_flatMap {α : Type} (g : α → signed_nat_list) (l : List α) :
    val (X : ℕ → MvPolynomial ℕ ℤ) (l.flatMap g) = (l.map fun a => val X (g a)).sum := by
  induction l with
  | nil => simp [val]
  | cons a l ih => rw [List.flatMap_cons, val_append, ih, List.map_cons, List.sum_cons]

private lemma injective_encoding_into_fintype (f : MvPolynomial ℕ ℤ) :
    ∃ r : signed_nat_list, val X r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support := by
  refine ⟨f.support.toList.flatMap fun s =>
    List.replicate (f.coeff s).natAbs (decide (f.coeff s < 0), (Finsupp.toMultiset s).toList),
    ?_, ?_, ?_⟩
  · rw [val_flatMap, Finset.sum_map_toList]
    conv_rhs => rw [← support_sum_monomial_coeff f]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [val, List.map_replicate, List.sum_replicate, nsmul_eq_mul, prod_map_X_eq_monomial,
      Multiset.coe_toList]
    have hc : ((f.coeff s).natAbs : ℤ) * (if f.coeff s < 0 then -1 else 1) = f.coeff s := by
      split_ifs <;> omega
    conv_rhs => rw [← hc, ← mul_one (_ * _), ← C_mul_monomial]
    by_cases h : f.coeff s < 0 <;> simp [h]
  · simp [List.length_flatMap, Finset.sum_map_toList]
  · intro m hm
    simp only [List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hm
    obtain ⟨s, hs, _, rfl⟩ := hm
    simpa using hs

end signed_nat_list

theorem main_theorem_eval_ring_homomorphism : eval_ring_homomorphism_properties := by
  intro p q
  exact ⟨signed_nat_list.val_append X p q, signed_nat_list.poly_val_sub X p q, signed_nat_list.valuation_preserves_multiplication_algebraic_independence_derivations_2 X p q,
    fun l => signed_nat_list.val_X_pderiv l p, signed_nat_list.eq_zero_iff_2 p, fun R _ x => signed_nat_list.poly_val_eq_aeval x p,
    signed_nat_list.injective_encoding_into_fintype⟩

end bounded_height_framework.V.extended_scheme_height_properties
