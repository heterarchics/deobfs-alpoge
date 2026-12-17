module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace bounded_height_framework.nonarchimedean_valuation_structures

variable {R : Type*} [CommRing R]

structure non_archimedean_valuation (ν : R → ℕ) : Prop where
  zero : ν 0 = 0
  one_le : ν 1 ≤ 1
  add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  mul_le : ∀ x y, ν (x * y) ≤ ν x * ν y
  neg : ∀ x, ν (-x) = ν x

structure non_archimedean_seminorm (δ : R → ℕ) : Prop where
  zero : δ 0 = 0
  one : δ 1 = 0
  add_le : ∀ x y, δ (x + y) ≤ max (δ x) (δ y)
  mul_le : ∀ x y, δ (x * y) ≤ δ x + δ y
  neg : ∀ x, δ (-x) = δ x

namespace non_archimedean_valuation
variable {ν : R → ℕ}

theorem norm_sub_le_of_le_padic_norm_bounds_and_embeddings (h : non_archimedean_valuation ν) (x y : R) : ν (x - y) ≤ ν x + ν y := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings (h : non_archimedean_valuation ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν h.zero.le h.add_le s f

theorem valuation_prod_le_prod (h : non_archimedean_valuation ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h.mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem two_pow_q_le_C (h : non_archimedean_valuation ν) (x : R) (k : ℕ) : ν (x ^ k) ≤ ν x ^ k := by
  induction k with
  | zero => simpa using h.one_le
  | succ k ih => rw [pow_succ, pow_succ]; exact (h.mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem aeval_mvpolynomial_bound_by_coeff_sum (h : non_archimedean_valuation ν) {τ : Type*} (f : τ → R) (hf : ∀ i, ν (f i) ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (P : MvPolynomial τ ℤ) :
    ν (MvPolynomial.aeval f P) ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (h.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have hp : ν (∏ i ∈ d.support, f i ^ d i) ≤ 1 :=
    (h.valuation_prod_le_prod _ _).trans (Finset.prod_le_one
      fun i _ => (h.two_pow_q_le_C _ _).trans (pow_le_one₀ (Nat.zero_le _) (hf i)))
  calc ν (algebraMap ℤ R (P.coeff d) * ∏ i ∈ d.support, f i ^ d i)
      ≤ ν (algebraMap ℤ R (P.coeff d)) * ν (∏ i ∈ d.support, f i ^ d i) := h.mul_le _ _
    _ ≤ (P.coeff d).natAbs * 1 := Nat.mul_le_mul (hc _) hp
    _ = (P.coeff d).natAbs := mul_one _

theorem aeval_polynomial_bound_by_coeff_sum (h : non_archimedean_valuation ν) (x : R) (hx : ν x ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (Φ : Polynomial ℤ) :
    ν (Polynomial.aeval x Φ) ≤ ∑ i ∈ Finset.range (Φ.natDegree + 1), (Φ.coeff i).natAbs := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (h.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Algebra.smul_def]
  calc ν (algebraMap ℤ R (Φ.coeff i) * x ^ i) ≤ ν (algebraMap ℤ R (Φ.coeff i)) * ν (x ^ i) :=
      h.mul_le _ _
    _ ≤ (Φ.coeff i).natAbs * 1 := Nat.mul_le_mul (hc _) ((h.two_pow_q_le_C _ _).trans (pow_le_one₀
        (Nat.zero_le _) hx))
    _ = (Φ.coeff i).natAbs := mul_one _

end non_archimedean_valuation

namespace non_archimedean_seminorm
variable {δ : R → ℕ}

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings (h : non_archimedean_seminorm δ) {ι : Type*} (s : Finset ι) (f : ι → R) {c : ℕ} (hf : ∀ i ∈ s,
    δ (f i) ≤ c) :
    δ (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h.add_le _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem valuation_prod_le_prod (h : non_archimedean_seminorm δ) {ι : Type*} (s : Finset ι) (f : ι → R) :
    δ (∏ i ∈ s, f i) ≤ ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h.mul_le _ _).trans (Nat.add_le_add_left ih _)

theorem two_pow_q_le_C (h : non_archimedean_seminorm δ) (x : R) (k : ℕ) : δ (x ^ k) ≤ k * δ x := by
  induction k with
  | zero => simp [h.one]
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact (h.mul_le _ _).trans (Nat.add_le_add_right ih _)

theorem aeval_mvpolynomial_bound_by_coeff_sum (h : non_archimedean_seminorm δ) {τ : Type*} (f : τ → R) (hf : ∀ i, δ (f i) ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (P : MvPolynomial τ ℤ) :
    δ (MvPolynomial.aeval f P) ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine h.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _ fun d hd => (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  refine (h.valuation_prod_le_prod _ _).trans ((Finset.sum_le_sum fun i _ => (h.two_pow_q_le_C _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hd

theorem aeval_polynomial_bound_by_coeff_sum (h : non_archimedean_seminorm δ) (x : R) (hx : δ x ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (Φ : Polynomial ℤ) :
    δ (Polynomial.aeval x Φ) ≤ Φ.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine h.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _ fun i hi => ?_
  rw [Algebra.smul_def]
  refine (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  exact (h.two_pow_q_le_C _ _).trans ((Nat.mul_le_mul_left _ hx).trans (by simp at hi; omega))

end non_archimedean_seminorm

theorem int_natAbs_is_valuation : non_archimedean_valuation Int.natAbs :=
  ⟨rfl, by simp, Int.natAbs_add_le, fun x y => (Int.natAbs_mul x y).le, Int.natAbs_neg⟩

theorem totalDegree_is_valuation {σ : Type*} : non_archimedean_seminorm (MvPolynomial.totalDegree : MvPolynomial σ R → ℕ) :=
  ⟨MvPolynomial.totalDegree_zero, MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_add,
    MvPolynomial.totalDegree_mul, MvPolynomial.totalDegree_neg⟩

section Lift
variable {σ : Type*} {ν δ : R → ℕ}

def mv_coeff_sum (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ := ∑ m ∈ p.support, ν (p.coeff m)

def mv_coeff_sup (δ : R → ℕ) (p : MvPolynomial σ R) : ℕ := p.support.sup fun m => δ (p.coeff m)

def poly_coeff_sum_nonarchimedean_valuation_structures (ν : R → ℕ) (p : Polynomial R) : ℕ := ∑ i ∈ p.support, ν (p.coeff i)

def poly_coeff_sup (δ : R → ℕ) (p : Polynomial R) : ℕ := p.support.sup fun i => δ (p.coeff i)

theorem mv_coeff_sum_extend_support (h0 : ν 0 = 0) {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (hs : p.support ⊆ s) : mv_coeff_sum ν p = ∑ m ∈ s, ν (p.coeff m) :=
  Finset.sum_subset hs fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm, h0]

theorem poly_coeff_sum_extend_support (h0 : ν 0 = 0) {p : Polynomial R} {s : Finset ℕ} (hs : p.support ⊆ s)
    :
    poly_coeff_sum_nonarchimedean_valuation_structures ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [Polynomial.notMem_support_iff.1 hi, h0]

theorem coeff_le_coeff_sum_nonarchimedean_valuation_structures (h0 : ν 0 = 0) (p : MvPolynomial σ R) (m : σ →₀ ℕ) : ν (p.coeff m) ≤ mv_coeff_sum ν p
    := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem coeff_val_le_degree (h0 : ν 0 = 0) (p : Polynomial R) (i : ℕ) : ν (p.coeff i) ≤ poly_coeff_sum_nonarchimedean_valuation_structures ν p := by
  by_cases hi : i ∈ p.support
  · exact Finset.single_le_sum (f := fun i => ν (p.coeff i)) (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem support_card_le_total_degree (hpos : ∀ x : R, x ≠ 0 → 1 ≤ ν x) (p : MvPolynomial σ R) :
    p.support.card ≤ mv_coeff_sum ν p := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => hpos _ (MvPolynomial.mem_support_iff.1 hm)

theorem mv_monomial_total_degree_le_coeff (h0 : ν 0 = 0) (m : σ →₀ ℕ) (c : R) : mv_coeff_sum ν (MvPolynomial.monomial m
    c) ≤ ν c := by
  classical
  rw [mv_coeff_sum_extend_support h0 MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

theorem poly_monomial_degree_le_coeff (h0 : ν 0 = 0) (i : ℕ) (c : R) : poly_coeff_sum_nonarchimedean_valuation_structures ν (Polynomial.monomial i c)
    ≤ ν c := by
  classical
  rw [poly_coeff_sum_extend_support h0 (Polynomial.support_monomial_subset i c), Finset.sum_singleton,
    Polynomial.coeff_monomial]
  simp

theorem mv_total_degree_add_le (h : non_archimedean_valuation ν) (p q : MvPolynomial σ R) : mv_coeff_sum ν (p + q) ≤ mv_coeff_sum ν p +
    mv_coeff_sum ν q := by
  classical
  rw [mv_coeff_sum_extend_support h.zero MvPolynomial.support_add,
    mv_coeff_sum_extend_support (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    mv_coeff_sum_extend_support (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using h.add_le (p.coeff m) (q.coeff m)

theorem poly_degree_add_le (h : non_archimedean_valuation ν) (p q : Polynomial R) : poly_coeff_sum_nonarchimedean_valuation_structures ν (p + q) ≤ poly_coeff_sum_nonarchimedean_valuation_structures ν p +
    poly_coeff_sum_nonarchimedean_valuation_structures ν q := by
  classical
  rw [poly_coeff_sum_extend_support h.zero Polynomial.support_add,
    poly_coeff_sum_extend_support (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    poly_coeff_sum_extend_support (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using h.add_le (p.coeff i) (q.coeff i)

theorem non_archimedean_valuation.map_scalar_mult (h : non_archimedean_valuation ν) : non_archimedean_valuation (mv_coeff_sum ν : MvPolynomial σ R → ℕ) where
  zero := by simp [mv_coeff_sum]
  one_le := by
    have := mv_monomial_total_degree_le_coeff (σ := σ) h.zero 0 (1 : R)
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1] at this
    exact this.trans h.one_le
  add_le := mv_total_degree_add_le h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
      rw [Finset.sum_mul_sum]
      simp only [MvPolynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := σ →₀ ℕ) (mv_coeff_sum ν : MvPolynomial σ R → ℕ) (by
        simp [mv_coeff_sum]) (mv_total_degree_add_le h)
    rw [e]
    calc mv_coeff_sum ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (mv_monomial_total_degree_le_coeff h.zero _ _).trans (h.mul_le _ _)))
      _ = mv_coeff_sum ν p * mv_coeff_sum ν q := by rw [mv_coeff_sum, mv_coeff_sum, Finset.sum_mul_sum]
  neg p := by simp [mv_coeff_sum, h.neg]

theorem non_archimedean_valuation.poly_height_instance (h : non_archimedean_valuation ν) : non_archimedean_valuation (poly_coeff_sum_nonarchimedean_valuation_structures ν : Polynomial R → ℕ) where
  zero := by simp [poly_coeff_sum_nonarchimedean_valuation_structures]
  one_le := by
    have := poly_monomial_degree_le_coeff h.zero 0 (1 : R)
    rw [Polynomial.monomial_zero_left, Polynomial.C_1] at this
    exact this.trans h.one_le
  add_le := poly_degree_add_le h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [Polynomial.as_sum_support p, Polynomial.as_sum_support q]
      rw [Finset.sum_mul_sum]
      simp only [Polynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := ℕ) (poly_coeff_sum_nonarchimedean_valuation_structures ν : Polynomial R → ℕ) (by simp
        [poly_coeff_sum_nonarchimedean_valuation_structures])
      (poly_degree_add_le h)
    rw [e]
    calc poly_coeff_sum_nonarchimedean_valuation_structures ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (poly_monomial_degree_le_coeff h.zero _ _).trans (h.mul_le _ _)))
      _ = poly_coeff_sum_nonarchimedean_valuation_structures ν p * poly_coeff_sum_nonarchimedean_valuation_structures ν q := by rw [poly_coeff_sum_nonarchimedean_valuation_structures, poly_coeff_sum_nonarchimedean_valuation_structures, Finset.sum_mul_sum]
  neg p := by simp [poly_coeff_sum_nonarchimedean_valuation_structures, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem mv_max_coeff_le_iff (h0 : δ 0 = 0) {p : MvPolynomial σ R} {c : ℕ} : mv_coeff_sup δ p ≤ c ↔ ∀ m,
    δ (p.coeff m) ≤ c := by
  refine ⟨fun hp m => ?_, fun hp => Finset.sup_le fun m _ => hp m⟩
  by_cases hm : m ∈ p.support
  · exact (Finset.le_sup (f := fun m => δ (p.coeff m)) hm).trans hp
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem poly_max_coeff_le_iff (h0 : δ 0 = 0) {p : Polynomial R} {c : ℕ} : poly_coeff_sup δ p ≤ c ↔ ∀ i,
    δ (p.coeff i) ≤ c := by
  refine ⟨fun hp i => ?_, fun hp => Finset.sup_le fun i _ => hp i⟩
  by_cases hi : i ∈ p.support
  · exact (Finset.le_sup (f := fun i => δ (p.coeff i)) hi).trans hp
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem non_archimedean_seminorm.map_scalar_mult (h : non_archimedean_seminorm δ) : non_archimedean_seminorm (mv_coeff_sup δ : MvPolynomial σ R → ℕ) where
  zero := by simp [mv_coeff_sup]
  one := by
    classical
    refine Nat.le_zero.1 ((mv_max_coeff_le_iff h.zero).2 fun m => ?_)
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (mv_max_coeff_le_iff h.zero).2 fun m => by
    have e : (p + q).coeff m = p.coeff m + q.coeff m := by simp
    rw [e]
    exact (h.add_le (p.coeff m) (q.coeff m)).trans (max_le_max ((mv_max_coeff_le_iff h.zero).1 le_rfl m)
        ((mv_max_coeff_le_iff h.zero).1 le_rfl m))
  mul_le p q := (mv_max_coeff_le_iff h.zero).2 fun m => by
    classical
    rw [MvPolynomial.coeff_mul]
    exact h.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((mv_max_coeff_le_iff h.zero).1 le_rfl _) ((mv_max_coeff_le_iff h.zero).1 le_rfl _))
  neg p := by simp [mv_coeff_sup, h.neg]

theorem non_archimedean_seminorm.poly_height_instance (h : non_archimedean_seminorm δ) : non_archimedean_seminorm (poly_coeff_sup δ : Polynomial R → ℕ) where
  zero := by simp [poly_coeff_sup]
  one := by
    refine Nat.le_zero.1 ((poly_max_coeff_le_iff h.zero).2 fun i => ?_)
    rw [Polynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (poly_max_coeff_le_iff h.zero).2 fun i => by
    rw [Polynomial.coeff_add]
    exact (h.add_le _ _).trans (max_le_max ((poly_max_coeff_le_iff h.zero).1 le_rfl i) ((poly_max_coeff_le_iff
        h.zero).1 le_rfl i))
  mul_le p q := (poly_max_coeff_le_iff h.zero).2 fun i => by
    rw [Polynomial.coeff_mul]
    exact h.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((poly_max_coeff_le_iff h.zero).1 le_rfl _) ((poly_max_coeff_le_iff h.zero).1 le_rfl _))
  neg p := by simp [poly_coeff_sup, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem mv_monomial_max_coeff_le_coeff (h0 : δ 0 = 0) (m : σ →₀ ℕ) (c : R) : mv_coeff_sup δ (MvPolynomial.monomial m c)
    ≤ δ c := by
  classical
  refine (mv_max_coeff_le_iff h0).2 fun m' => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem poly_monomial_max_coeff_le_coeff (h0 : δ 0 = 0) (i : ℕ) (c : R) : poly_coeff_sup δ (Polynomial.monomial i c) ≤
    δ c := by
  classical
  refine (poly_max_coeff_le_iff h0).2 fun i' => ?_
  rw [Polynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem mv_const_total_degree_le_coeff (h0 : ν 0 = 0) (c : R) : mv_coeff_sum ν (MvPolynomial.C c : MvPolynomial σ R) ≤ ν c
    := by
  rw [MvPolynomial.C_apply]; exact mv_monomial_total_degree_le_coeff h0 0 c

theorem mv_variable_total_degree_le_one (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) (i : σ) : mv_coeff_sum ν (MvPolynomial.X i :
    MvPolynomial σ R) ≤ 1 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  exact (mv_monomial_total_degree_le_coeff h0 _ 1).trans h1

theorem valuation_le_const (h0 : ν 0 = 0) (c : R) : poly_coeff_sum_nonarchimedean_valuation_structures ν (Polynomial.C c) ≤ ν c := by
  rw [← Polynomial.monomial_zero_left]; exact poly_monomial_degree_le_coeff h0 0 c

theorem valuation_le_X_nonarchimedean_valuation_structures (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) : poly_coeff_sum_nonarchimedean_valuation_structures ν (Polynomial.X : Polynomial R) ≤ 1
    := by
  rw [← Polynomial.monomial_one_one_eq_X]; exact (poly_monomial_degree_le_coeff h0 1 1).trans h1

theorem mv_valuation_le_const (h0 : δ 0 = 0) (c : R) : mv_coeff_sup δ (MvPolynomial.C c : MvPolynomial σ R) ≤ δ c :=
    by
  rw [MvPolynomial.C_apply]; exact mv_monomial_max_coeff_le_coeff h0 0 c

theorem mv_valuation_le_X (h0 : δ 0 = 0) (h1 : δ 1 = 0) (i : σ) : mv_coeff_sup δ (MvPolynomial.X i : MvPolynomial
    σ R) ≤ 0 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial, ← h1]
  exact mv_monomial_max_coeff_le_coeff h0 _ 1

theorem degree_valuation_le_const (h0 : δ 0 = 0) (c : R) : poly_coeff_sup δ (Polynomial.C c) ≤ δ c := by
  rw [← Polynomial.monomial_zero_left]; exact poly_monomial_max_coeff_le_coeff h0 0 c

theorem degree_valuation_le_X (h0 : δ 0 = 0) (h1 : δ 1 = 0) : poly_coeff_sup δ (Polynomial.X : Polynomial R) ≤ 0 :=
    by
  rw [← Polynomial.monomial_one_one_eq_X, ← h1]; exact poly_monomial_max_coeff_le_coeff h0 1 1

theorem non_archimedean_seminorm.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (h : non_archimedean_seminorm δ) (x y : R) : δ (x - y) ≤ max (δ x) (δ y) := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

end Lift

end bounded_height_framework.nonarchimedean_valuation_structures
