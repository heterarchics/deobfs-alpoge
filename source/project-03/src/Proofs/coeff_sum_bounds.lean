module
public import Proofs.sum_abs_coefficients

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Polynomial

section section_ctx_4

variable {σ : Type*}

def coeff_sum_2 (P : (MvPolynomial σ ℤ)[X]) : ℕ := ∑ n ∈ P.support, sum_abs_coefficients_gaussian_theta_transformations (P.coeff n)

def bounded_degree_coeff_height (D B : ℕ) (P : (MvPolynomial σ ℤ)[X]) : Prop :=
  P.natDegree ≤ D ∧ (∀ n, (P.coeff n).totalDegree ≤ D) ∧ coeff_sum_2 P ≤ B

private theorem coeff_sum_extend_finset {P : (MvPolynomial σ ℤ)[X]} {s : Finset ℕ}
    (h : P.support ⊆ s) : coeff_sum_2 P = ∑ n ∈ s, sum_abs_coefficients_gaussian_theta_transformations (P.coeff n) := by
  unfold coeff_sum_2
  refine Finset.sum_subset h fun n _ hn => ?_
  rw [notMem_support_iff.mp hn, sum_abs_coefficients_zero]

theorem coeff_le_coeff_sum_gaussian_theta_transformations (P : (MvPolynomial σ ℤ)[X]) (n : ℕ) :
    sum_abs_coefficients_gaussian_theta_transformations (P.coeff n) ≤ coeff_sum_2 P := by
  by_cases hn : n ∈ P.support
  · exact Finset.single_le_sum (f := fun n => sum_abs_coefficients_gaussian_theta_transformations (P.coeff n)) (fun _ _ => Nat.zero_le _) hn
  · rw [notMem_support_iff.mp hn, sum_abs_coefficients_zero]
    exact Nat.zero_le _

theorem coeff_sum_add_le_gaussian_theta_transformations (P Q : (MvPolynomial σ ℤ)[X]) :
    coeff_sum_2 (P + Q) ≤ coeff_sum_2 P + coeff_sum_2 Q := by
  classical
  rw [coeff_sum_extend_finset (s := P.support ∪ Q.support) support_add,
    coeff_sum_extend_finset (s := P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_extend_finset (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact sum_abs_coefficients_add_le_gaussian_theta_transformations _ _

@[simp] theorem coeff_sum_neg_gaussian_theta_transformations (P : (MvPolynomial σ ℤ)[X]) : coeff_sum_2 (-P) = coeff_sum_2 P := by
  simp [coeff_sum_2, support_neg]

theorem coeff_sum_finset_sum_le_gaussian_theta_transformations {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) :
    coeff_sum_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeff_sum_2 (f i) := by
  classical
  refine Finset.induction_on s (by simp [coeff_sum_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_sum_add_le_gaussian_theta_transformations _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_sum_C_mul_X_pow (p : MvPolynomial σ ℤ) (n : ℕ) :
    coeff_sum_2 (C p * X ^ n) = sum_abs_coefficients_gaussian_theta_transformations p := by
  rw [coeff_sum_extend_finset (support_C_mul_X_pow_subset n p), Finset.sum_singleton,
    coeff_C_mul_X_pow]
  simp

theorem weight_submultiplicative_mul (P Q : (MvPolynomial σ ℤ)[X]) :
    coeff_sum_2 (P * Q) ≤ coeff_sum_2 P * coeff_sum_2 Q := by
  classical
  have hP := P.as_sum_support_C_mul_X_pow
  have hQ := Q.as_sum_support_C_mul_X_pow
  calc coeff_sum_2 (P * Q)
      = coeff_sum_2 ((∑ i ∈ P.support, C (P.coeff i) * X ^ i) *
          ∑ j ∈ Q.support, C (Q.coeff j) * X ^ j) := by rw [← hP, ← hQ]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support,
          coeff_sum_2 (C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j)) := by
        rw [Finset.sum_mul_sum]
        exact (coeff_sum_finset_sum_le_gaussian_theta_transformations _ _).trans (Finset.sum_le_sum fun i _ => coeff_sum_finset_sum_le_gaussian_theta_transformations _ _)
    _ = ∑ i ∈ P.support, ∑ j ∈ Q.support, sum_abs_coefficients_gaussian_theta_transformations (P.coeff i * Q.coeff j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show C (P.coeff i) * X ^ i * (C (Q.coeff j) * X ^ j) =
          C (P.coeff i * Q.coeff j) * X ^ (i + j) by rw [C_mul, pow_add]; ring,
          coeff_sum_C_mul_X_pow]
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, sum_abs_coefficients_gaussian_theta_transformations (P.coeff i) * sum_abs_coefficients_gaussian_theta_transformations (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sum_abs_coefficients_mul_le _ _
    _ = coeff_sum_2 P * coeff_sum_2 Q := by rw [coeff_sum_2, coeff_sum_2, Finset.sum_mul_sum]

end section_ctx_4

namespace bounded_degree_coeff_height

variable {σ : Type*} {D D' B B' : ℕ} {P Q : (MvPolynomial σ ℤ)[X]}

theorem mono (h : bounded_degree_coeff_height D B P) (hD : D ≤ D') (hB : B ≤ B') : bounded_degree_coeff_height D' B' P :=
  ⟨h.1.trans hD, fun n => (h.2.1 n).trans hD, h.2.2.trans hB⟩

theorem coeff (h : bounded_degree_coeff_height D B P) (n : ℕ) : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B (P.coeff n) := by
  exact ⟨h.2.1 n, (coeff_le_coeff_sum_gaussian_theta_transformations P n).trans h.2.2⟩

private theorem bounded_degree_coeff_C_X_pow_private {p : MvPolynomial σ ℤ} (h : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) (n : ℕ) :
    bounded_degree_coeff_height (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  refine ⟨(natDegree_C_mul_X_pow_le p n).trans (le_max_right _ _), fun m => ?_, ?_⟩
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact h.1.trans (le_max_left _ _)
    · simp
  · rw [coeff_sum_C_mul_X_pow]
    exact h.2

theorem zero_2 (D B : ℕ) : bounded_degree_coeff_height D B (0 : (MvPolynomial σ ℤ)[X]) := by
  exact ⟨by simp, fun n => by simp, by simp [coeff_sum_2]⟩

theorem one_2 (D : ℕ) : bounded_degree_coeff_height D 1 (1 : (MvPolynomial σ ℤ)[X]) := by
  simpa using bounded_degree_coeff_C_X_pow_private (bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.one_2 (σ := σ) D) 0

theorem C {p : MvPolynomial σ ℤ} (h : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) : bounded_degree_coeff_height D B (Polynomial.C p) := by
  simpa using bounded_degree_coeff_C_X_pow_private h 0

theorem valuation_int_cast (D : ℕ) (c : ℤ) : bounded_degree_coeff_height D c.natAbs (c : (MvPolynomial σ ℤ)[X]) := by
  rw [← map_intCast (Polynomial.C (R := MvPolynomial σ ℤ)) c]
  simpa using bounded_degree_coeff_C_X_pow_private (bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.valuation_int_cast (σ := σ) D c) 0

theorem X : bounded_degree_coeff_height 1 1 (Polynomial.X : (MvPolynomial σ ℤ)[X]) := by
  simpa using bounded_degree_coeff_C_X_pow_private (bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.one_2 (σ := σ) 1) 1

theorem bounded_degree_coeff_C_X_pow {p : MvPolynomial σ ℤ} (h : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) (n : ℕ) :
    bounded_degree_coeff_height (max D n) B (Polynomial.C p * Polynomial.X ^ n) := by
  exact bounded_degree_coeff_C_X_pow_private h n

theorem add (hP : bounded_degree_coeff_height D B P) (hQ : bounded_degree_coeff_height D' B' Q) :
    bounded_degree_coeff_height (max D D') (B + B') (P + Q) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le_max hP.1 hQ.1), fun n => ?_,
    (coeff_sum_add_le_gaussian_theta_transformations _ _).trans (Nat.add_le_add hP.2.2 hQ.2.2)⟩
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hP.2.1 n) (hQ.2.1 n))

theorem int_neg_primrec (hP : bounded_degree_coeff_height D B P) : bounded_degree_coeff_height D B (-P) := by
  refine ⟨by rw [natDegree_neg]; exact hP.1, fun n => ?_, by rw [coeff_sum_neg_gaussian_theta_transformations]; exact hP.2.2⟩
  rw [coeff_neg, MvPolynomial.totalDegree_neg]
  exact hP.2.1 n

theorem sub_2 (hP : bounded_degree_coeff_height D B P) (hQ : bounded_degree_coeff_height D' B' Q) :
    bounded_degree_coeff_height (max D D') (B + B') (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.int_neg_primrec

theorem mul (hP : bounded_degree_coeff_height D B P) (hQ : bounded_degree_coeff_height D' B' Q) :
    bounded_degree_coeff_height (D + D') (B * B') (P * Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun n => ?_,
    (weight_submultiplicative_mul _ _).trans (Nat.mul_le_mul hP.2.2 hQ.2.2)⟩
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hP.2.1 _) (hQ.2.1 _))

theorem pow (hP : bounded_degree_coeff_height D B P) (n : ℕ) : bounded_degree_coeff_height (n * D) (B ^ n) (P ^ n) := by
  induction n with
  | zero => simpa using one_2 (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hP

theorem finsum_x {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, bounded_degree_coeff_height D B (f i)) : bounded_degree_coeff_height D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_2 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem finset_prod_x {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (h : ∀ i ∈ s, bounded_degree_coeff_height D B (f i)) :
    bounded_degree_coeff_height (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_2 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

private theorem height_bound_sum_bounded_degree_coeff_height {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X]) (b : ι → ℕ)
    (h : ∀ i ∈ s, bounded_degree_coeff_height D (b i) (f i)) : bounded_degree_coeff_height D (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_2 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).mono (by simp) le_rfl

private theorem height_bound_product_general {ι : Type*} (s : Finset ι) (f : ι → (MvPolynomial σ ℤ)[X])
    (d b : ι → ℕ) (h : ∀ i ∈ s, bounded_degree_coeff_height (d i) (b i) (f i)) :
    bounded_degree_coeff_height (∑ i ∈ s, d i) (∏ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_2 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem coeff_height_bound_bounded_degree_coeff_height (hP : bounded_degree_coeff_height D B P) (n : ℕ) :
    bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D (sum_abs_coefficients_gaussian_theta_transformations (P.coeff n)) (P.coeff n) :=
  ⟨hP.2.1 n, le_rfl⟩

theorem bounded_poly_derivative (hP : bounded_degree_coeff_height D B P) : bounded_degree_coeff_height D (D * B) (Polynomial.derivative P) := by
  have log_height_bound_2 : ∀ n ∈ P.support, bounded_degree_coeff_height D (D * sum_abs_coefficients_gaussian_theta_transformations (P.coeff n))
      (Polynomial.C (P.coeff n * (n : MvPolynomial σ ℤ)) * Polynomial.X ^ (n - 1)) := by
    intro n hn
    have h_n_le_d : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    have hcast : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 0 n ((n : ℤ) : MvPolynomial σ ℤ) := by
      simpa using bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.valuation_int_cast (σ := σ) 0 (n : ℤ)
    have hm : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D (sum_abs_coefficients_gaussian_theta_transformations (P.coeff n) * n) (P.coeff n * (n : MvPolynomial σ ℤ)) := by
      have := (coeff_height_bound_bounded_degree_coeff_height hP n).mul hcast
      simpa using this
    refine (bounded_degree_coeff_C_X_pow hm (n - 1)).mono (by omega) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ h_n_le_d
  have hs := height_bound_sum_bounded_degree_coeff_height _ _ _ log_height_bound_2
  rw [Polynomial.derivative_apply, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ hP.2.2

theorem comp (hP : bounded_degree_coeff_height D B P) (hQ : bounded_degree_coeff_height D' B' Q) :
    bounded_degree_coeff_height (D + D * D') (B * (B' + 1) ^ D) (P.comp Q) := by
  have log_height_bound_2 : ∀ e ∈ P.support, bounded_degree_coeff_height (D + D * D') (sum_abs_coefficients_gaussian_theta_transformations (P.coeff e) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff e) * Q ^ e) := by
    intro e he
    have h_le_degree : e ≤ D := (le_natDegree_of_mem_supp e he).trans hP.1
    refine ((C (coeff_height_bound_bounded_degree_coeff_height hP e)).mul (hQ.pow e)).mono ?_ ?_
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h_le_degree) _
    · exact Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (Nat.le_succ B') e).trans
          (Nat.pow_le_pow_right (Nat.succ_pos B') h_le_degree))
  have hs := height_bound_sum_bounded_degree_coeff_height _ _ _ log_height_bound_2
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

private theorem mod_monic_low_degree {c q : (MvPolynomial σ ℤ)[X]} (hc : c.Monic)
    (hq : q.natDegree ≤ c.natDegree) :
    q %ₘ c = q - Polynomial.C (q.coeff c.natDegree) * c := by
  refine (Polynomial.div_modByMonic_unique (Polynomial.C (q.coeff c.natDegree)) _ hc
    ⟨by ring, ?_⟩).2
  rw [Polynomial.degree_eq_natDegree hc.ne_zero, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases hm.eq_or_lt with h | h
  · subst h; rw [hc.coeff_natDegree, mul_one, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),
      Polynomial.coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]

private theorem pow_mod_monic_bounds {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hc1 : c ≠ 1)
    (hcs : bounded_degree_coeff_height D' B' c) (n : ℕ) :
    (Polynomial.X ^ n %ₘ c).natDegree ≤ D' ∧
      (∀ k, ((Polynomial.X ^ n %ₘ c).coeff k).totalDegree ≤ n * D') ∧
      coeff_sum_2 (Polynomial.X ^ n %ₘ c) ≤ (B' + 1) ^ n := by
  have total_coeff_degree : ∀ p : (MvPolynomial σ ℤ)[X], (p %ₘ c).natDegree ≤ D' :=
    fun p => (Polynomial.natDegree_modByMonic_le p hc).trans hcs.1
  induction n with
  | zero =>
    have hpos : 0 < c.natDegree := by
      rcases Nat.eq_zero_or_pos c.natDegree with h | h
      · exact absurd (Polynomial.eq_one_of_monic_natDegree_zero hc h) hc1
      · exact h
    have h1 : (1 : (MvPolynomial σ ℤ)[X]) %ₘ c = 1 := by
      rw [Polynomial.modByMonic_eq_self_iff hc, Polynomial.degree_one,
        Polynomial.degree_eq_natDegree hc.ne_zero]
      exact_mod_cast hpos
    rw [pow_zero, h1]
    refine ⟨by simp, fun k => ?_, by simpa using (one_2 (σ := σ) 0).2.2⟩
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    obtain ⟨_, h_inductive_step, h_ih⟩ := ih
    set r := Polynomial.X ^ n %ₘ c with hr
    have hlt : r.natDegree < c.natDegree := Polynomial.natDegree_modByMonic_lt _ hc hc1
    have hxr : (Polynomial.X * r).natDegree ≤ c.natDegree := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.X : (MvPolynomial σ ℤ)[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    have reduce_polynomial_identity_to_S : Polynomial.X ^ (n + 1) %ₘ c = (Polynomial.X * r) %ₘ c := by
      have log_height_division_bound := Polynomial.modByMonic_add_div (Polynomial.X ^ n) c
      rw [← hr] at log_height_division_bound
      have hx : Polynomial.X ^ (n + 1) =
          Polynomial.X * r + c * (Polynomial.X * (Polynomial.X ^ n /ₘ c)) := by
        linear_combination (-Polynomial.X : (MvPolynomial σ ℤ)[X]) * log_height_division_bound
      rw [hx, Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hc).2 (dvd_mul_right _ _), add_zero]
    have hxc : ∀ k, ((Polynomial.X * r).coeff k).totalDegree ≤ n * D' := by
      intro k
      rcases k with _ | k
      · simp
      · rw [Polynomial.coeff_X_mul]; exact h_inductive_step k
    have hxs : coeff_sum_2 (Polynomial.X * r) ≤ (B' + 1) ^ n := by
      refine (weight_submultiplicative_mul _ _).trans ?_
      have := (X (σ := σ)).2.2
      calc coeff_sum_2 Polynomial.X * coeff_sum_2 r ≤ 1 * coeff_sum_2 r := Nat.mul_le_mul_right _ this
        _ ≤ (B' + 1) ^ n := by rw [one_mul]; exact h_ih
    have hq := mod_monic_low_degree hc hxr
    set q := Polynomial.X * r
    set a := q.coeff c.natDegree
    have ha : sum_abs_coefficients_gaussian_theta_transformations a ≤ (B' + 1) ^ n := (coeff_le_coeff_sum_gaussian_theta_transformations q _).trans hxs
    refine ⟨total_coeff_degree _, fun k => ?_, ?_⟩
    · rw [reduce_polynomial_identity_to_S, hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (hxc k).trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := hcs.2.1 k
        have h2 : a.totalDegree ≤ n * D' := hxc _
        rw [Nat.succ_mul]; omega
    · rw [reduce_polynomial_identity_to_S, hq]
      refine (coeff_sum_add_le_gaussian_theta_transformations _ _).trans ?_
      rw [sub_eq_add_neg] at *
      rw [coeff_sum_neg_gaussian_theta_transformations]
      have degree_upper_bound : coeff_sum_2 (Polynomial.C a) ≤ sum_abs_coefficients_gaussian_theta_transformations a :=
        (C (σ := σ) (D := a.totalDegree) ⟨le_rfl, le_rfl⟩).2.2
      have hmul := (weight_submultiplicative_mul (Polynomial.C a) c).trans
        (Nat.mul_le_mul (degree_upper_bound.trans ha) hcs.2.2)
      calc coeff_sum_2 q + coeff_sum_2 (Polynomial.C a * c)
          ≤ (B' + 1) ^ n + (B' + 1) ^ n * B' := Nat.add_le_add hxs hmul
        _ = (B' + 1) ^ (n + 1) := by ring

theorem modby_mono {c : (MvPolynomial σ ℤ)[X]} (hc : c.Monic) (hcs : bounded_degree_coeff_height D' B' c)
    (hP : bounded_degree_coeff_height D B P) :
    bounded_degree_coeff_height ((D + 1) * (D' + 1)) (B * (B' + 1) ^ D) (P %ₘ c) := by
  by_cases hc1 : c = 1
  · subst hc1; rw [Polynomial.modByMonic_one]; exact zero_2 _ _
  have log_height_bound_2 : ∀ n ∈ P.support, bounded_degree_coeff_height ((D + 1) * (D' + 1))
      (sum_abs_coefficients_gaussian_theta_transformations (P.coeff n) * (B' + 1) ^ D)
      (Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c)) := by
    intro n hn
    have h_n_le_d : n ≤ D := (le_natDegree_of_mem_supp n hn).trans hP.1
    obtain ⟨h1, h2, h3⟩ := pow_mod_monic_bounds hc hc1 hcs n
    have hr : bounded_degree_coeff_height (max D' (n * D')) ((B' + 1) ^ n) (Polynomial.X ^ n %ₘ c) :=
      ⟨h1.trans (le_max_left _ _), fun k => (h2 k).trans (le_max_right _ _), h3⟩
    refine ((C (coeff_height_bound_bounded_degree_coeff_height hP n)).mul hr).mono ?_ ?_
    · have : n * D' ≤ D * D' := Nat.mul_le_mul_right _ h_n_le_d
      have : max D' (n * D') ≤ D * D' + D' := max_le (by omega) (by omega)
      nlinarith
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos B') h_n_le_d)
  have hs := height_bound_sum_bounded_degree_coeff_height _ _ _ log_height_bound_2
  have hsum : P %ₘ c = ∑ n ∈ P.support, Polynomial.C (P.coeff n) * (Polynomial.X ^ n %ₘ c) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    induction P.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih,
        Polynomial.C_mul', Polynomial.C_mul', Polynomial.smul_modByMonic]
  rw [hsum]
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hP.2.2

theorem aeval {τ : Type*} [Finite τ] (G : MvPolynomial τ ℤ) (x : τ → (MvPolynomial σ ℤ)[X])
    (hx : ∀ v, bounded_degree_coeff_height D B (x v)) :
    bounded_degree_coeff_height (G.totalDegree * D) (sum_abs_coefficients_gaussian_theta_transformations G * (B + 1) ^ G.totalDegree)
      (MvPolynomial.aeval x G) := by
  classical
  have := Fintype.ofFinite τ
  have log_height_bound_2 : ∀ m ∈ G.support, bounded_degree_coeff_height (G.totalDegree * D)
      ((G.coeff m).natAbs * (B + 1) ^ G.totalDegree)
      (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m) * ∏ v, x v ^ m v) := by
    intro m hm
    have total_coeff_degree : (∑ v, m v) ≤ G.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (by simp)] at this
    have H_product_rule := height_bound_product_general Finset.univ (fun v => x v ^ m v) (fun v => m v * D)
      (fun v => B ^ m v) (fun v _ => (hx v).pow (m v))
    rw [← Finset.sum_mul, Finset.prod_pow_eq_pow_sum] at H_product_rule
    have hc : bounded_degree_coeff_height 0 (G.coeff m).natAbs
        (algebraMap ℤ (MvPolynomial σ ℤ)[X] (G.coeff m)) := by
      rw [eq_intCast]; exact valuation_int_cast 0 _
    refine (hc.mul H_product_rule).mono ?_ ?_
    · simpa using Nat.mul_le_mul_right D total_coeff_degree
    · exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ B) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos B) total_coeff_degree))
  have hs := height_bound_sum_bounded_degree_coeff_height _ _ _ log_height_bound_2
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine hs.mono le_rfl ?_
  rw [← Finset.sum_mul]
  exact le_rfl

end bounded_degree_coeff_height

end bounded_height_framework.gaussian_theta_transformations
