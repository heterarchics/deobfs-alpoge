module
public import Auxiliary.weight_bounded_filtration

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}

namespace weighted_grading_homomorphism
theorem weight_single_eq {M : Type*} [AddCommMonoid M] (u : σ → M) (v : σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_single]
theorem constant_polynomial_support_is_zero {c : R} {a : σ →₀ ℕ} (ha : a ∈ (C c : MvPolynomial σ R).support) :
    a = 0 := by
  rw [C_apply] at ha; exact Finset.mem_singleton.mp (support_monomial_subset ha)
theorem variable_polynomial_support_is_single {v : σ} {a : σ →₀ ℕ} (ha : a ∈ (X v : MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  exact Finset.mem_singleton.mp (support_monomial_subset ha)
end weighted_grading_homomorphism

open weighted_grading_homomorphism

theorem mv_polynomial_weight_bounded.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : mv_polynomial_weight_bounded w N P) (hN : N ≤ N') : mv_polynomial_weight_bounded w N' P :=
  fun a ha => (h a ha).trans hN
theorem mv_polynomial_weight_lower_bound.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : mv_polynomial_weight_lower_bound w s P) (hs : s' ≤ s) : mv_polynomial_weight_lower_bound w s' P :=
  fun a ha => hs.trans (h a ha)
theorem mv_polynomial_weight_bounded.integrable_zero_2 (N : ℕ) : mv_polynomial_weight_bounded w N (0 : MvPolynomial σ R) := by
  simp [mv_polynomial_weight_bounded]
theorem mv_polynomial_weight_lower_bound.integrable_zero_2 (s : ℕ) : mv_polynomial_weight_lower_bound w s (0 : MvPolynomial σ R) := by
  simp [mv_polynomial_weight_lower_bound]
theorem mv_polynomial_weight_lower_bound.bot_2 (P : MvPolynomial σ R) : mv_polynomial_weight_lower_bound w 0 P := fun _ _ => Nat.zero_le _
theorem mv_polynomial_weight_bounded.C (N : ℕ) (c : R) : mv_polynomial_weight_bounded w N (C c : MvPolynomial σ R) :=
  fun a ha => by simp [constant_polynomial_support_is_zero ha]
theorem mv_polynomial_weight_bounded.add {N : ℕ} {P Q : MvPolynomial σ R} (h : mv_polynomial_weight_bounded w N P) (h' : mv_polynomial_weight_bounded w N Q) :
    mv_polynomial_weight_bounded w N (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem mv_polynomial_weight_lower_bound.add {s : ℕ} {P Q : MvPolynomial σ R} (h : mv_polynomial_weight_lower_bound w s P) (h' : mv_polynomial_weight_lower_bound w s Q) :
    mv_polynomial_weight_lower_bound w s (P + Q) := by
  classical
  exact fun a ha => (Finset.mem_union.mp (support_add ha)).elim (h a) (h' a)
theorem mv_polynomial_weight_bounded.neg_2 {N : ℕ} {P : MvPolynomial σ R} (h : mv_polynomial_weight_bounded w N P) : mv_polynomial_weight_bounded w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem mv_polynomial_weight_lower_bound.neg_2 {s : ℕ} {P : MvPolynomial σ R} (h : mv_polynomial_weight_lower_bound w s P) : mv_polynomial_weight_lower_bound w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem mv_polynomial_weight_bounded.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : mv_polynomial_weight_bounded w N P) : mv_polynomial_weight_bounded w N (c • P) :=
  fun a ha => h a (support_smul ha)
theorem mv_polynomial_weight_lower_bound.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : mv_polynomial_weight_lower_bound w s P) : mv_polynomial_weight_lower_bound w s (c • P) :=
  fun a ha => h a (support_smul ha)
theorem mv_polynomial_weight_bounded.height_sum_le_bounded_arithmetic_instances_3 {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, mv_polynomial_weight_bounded w N (P i)) : mv_polynomial_weight_bounded w N (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => mv_polynomial_weight_bounded.add) (mv_polynomial_weight_bounded.integrable_zero_2 N) h
theorem mv_polynomial_weight_lower_bound.height_sum_le_bounded_arithmetic_instances_3 {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, mv_polynomial_weight_lower_bound w s (P i)) : mv_polynomial_weight_lower_bound w s (∑ i ∈ t, P i) :=
  Finset.sum_induction _ _ (fun _ _ => mv_polynomial_weight_lower_bound.add) (mv_polynomial_weight_lower_bound.integrable_zero_2 s) h
theorem mv_polynomial_weight_bounded.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : mv_polynomial_weight_bounded w N P) (h' : mv_polynomial_weight_bounded w N' Q) :
    mv_polynomial_weight_bounded w (N + N') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem mv_polynomial_weight_lower_bound.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : mv_polynomial_weight_lower_bound w s P) (h' : mv_polynomial_weight_lower_bound w s' Q) :
    mv_polynomial_weight_lower_bound w (s + s') (P * Q) := by
  classical
  intro c hc
  obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul P Q hc)
  rw [map_add]; exact add_le_add (h d hd) (h' e he)
theorem mv_polynomial_weight_bounded.height_prod_le {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, mv_polynomial_weight_bounded w (N i) (P i)) : mv_polynomial_weight_bounded w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using mv_polynomial_weight_bounded.C (w := w) 0 (1 : R)
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem mv_polynomial_weight_lower_bound.height_prod_le {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, mv_polynomial_weight_lower_bound w (s i) (P i)) : mv_polynomial_weight_lower_bound w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact mv_polynomial_weight_lower_bound.bot_2 _
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem weighted_degree_le_iff (N : ℕ) (P : MvPolynomial σ R) : mv_polynomial_weight_bounded w N P ↔ weightedTotalDegree w P ≤ N :=
  Finset.sup_le_iff.symm
namespace weighted_grading_homomorphism
variable (w) in
def integer_bounded_by_99 : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem weighted_dehom_monomial (a : σ →₀ ℕ) (c : R) :
    integer_bounded_by_99 w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  rw [integer_bounded_by_99, aeval_monomial, monomial_eq, Finsupp.weight_apply, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, map_mul, map_prod, map_pow, mul_pow, ← pow_mul', Finset.prod_mul_distrib,
    smul_eq_mul, Polynomial.algebraMap_apply, algebraMap_eq, mul_assoc]
theorem weighted_dehom_coeff_eq_homogeneous_component (P : MvPolynomial σ R) (j : ℕ) :
    (integer_bounded_by_99 w P).coeff j = weightedHomogeneousComponent w j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [weighted_dehom_monomial, Polynomial.coeff_C_mul_X_pow]
    have hm := isWeightedHomogeneous_monomial w a c rfl
    split_ifs with e
    · subst e; exact hm.weightedHomogeneousComponent_same.symm
    · exact (hm.weightedHomogeneousComponent_ne _ e).symm
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
theorem weighted_dehom_injective {P : MvPolynomial σ R} (h : integer_bounded_by_99 w P = 0) : P = 0 := by
  ext d
  simpa [coeff_weightedHomogeneousComponent, h] using
    (congr_arg (·.coeff d) (weighted_dehom_coeff_eq_homogeneous_component (w := w) P (Finsupp.weight w d))).symm
theorem weighted_dehom_natDegree_eq_weightedTotalDegree {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (integer_bounded_by_99 w P).natDegree = weightedTotalDegree w P := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
    (Finset.sup_le fun d hd => Polynomial.le_natDegree_of_ne_zero ?_) <;> rw [weighted_dehom_coeff_eq_homogeneous_component]
  · exact weightedHomogeneousComponent_eq_zero (h := hj)
  · exact fun e => mem_support_iff.1 hd
      (by simpa [coeff_weightedHomogeneousComponent] using congr_arg (·.coeff d) e)
theorem weighted_divisibility_iff_X_pow_dvd_dehom (s : ℕ) (P : MvPolynomial σ R) :
    mv_polynomial_weight_lower_bound w s P ↔ Polynomial.X ^ s ∣ integer_bounded_by_99 w P := by
  rw [Polynomial.X_pow_dvd_iff]
  refine ⟨fun h d hd => ?_, fun h a ha => not_lt.1 fun hl => mem_support_iff.1 ha ?_⟩
  · rw [weighted_dehom_coeff_eq_homogeneous_component]
    exact weightedHomogeneousComponent_eq_zero' (h := fun a ha e => Nat.not_lt.2 (h a ha) (e ▸ hd))
  · simpa [coeff_weightedHomogeneousComponent] using
      congr_arg (·.coeff a) ((weighted_dehom_coeff_eq_homogeneous_component P _).symm.trans (h _ hl))
open Classical in
theorem supported_iff_weighted_degree_zero (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ mv_polynomial_weight_bounded (fun v => if v ∈ t then 0 else 1) 0 P := by
  simp [mem_supported, mv_polynomial_weight_bounded, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff,
    Set.subset_def, mem_vars_iff_mem_support]
  grind
end weighted_grading_homomorphism

theorem weighted_total_degree_mul_valuation_weight_filtration_3 [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  have h0 : ∀ {Q : MvPolynomial σ R}, Q ≠ 0 → integer_bounded_by_99 w Q ≠ 0 := fun h e => h (weighted_dehom_injective e)
  rw [← weighted_dehom_natDegree_eq_weightedTotalDegree hP, ← weighted_dehom_natDegree_eq_weightedTotalDegree hQ, ← weighted_dehom_natDegree_eq_weightedTotalDegree (mul_ne_zero hP hQ), map_mul,
    Polynomial.natDegree_mul (h0 hP) (h0 hQ)]
theorem mv_polynomial_weight_bounded.congruent_mod_divisor [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : mv_polynomial_weight_bounded w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : mv_polynomial_weight_bounded w N Q := by
  obtain ⟨U, rfl⟩ := hd
  rw [weighted_degree_le_iff] at h ⊢
  rw [weighted_total_degree_mul_valuation_weight_filtration_3 (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)] at h
  omega
theorem mv_polynomial_weight_lower_bound.approx_le_of_scaled [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : mv_polynomial_weight_lower_bound w s (U * P))
    (hU : constantCoeff U ≠ 0) : mv_polynomial_weight_lower_bound w s P := by
  rw [weighted_divisibility_iff_X_pow_dvd_dehom, map_mul] at h
  rw [weighted_divisibility_iff_X_pow_dvd_dehom]
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left s ?_ h
  rw [Polynomial.X_dvd_iff, weighted_dehom_coeff_eq_homogeneous_component]
  exact fun e => hU (by
    simpa [coeff_weightedHomogeneousComponent, constantCoeff_eq] using congr_arg (·.coeff 0) e)
theorem supported_of_dvd [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [supported_iff_weighted_degree_zero] at h ⊢; exact h.congruent_mod_divisor hP hd
def weight_filtration_valuation_weight_filtration (R : Type*) [CommRing R] (u : σ → ℤ) : step_function_structure_entropy_decomposition_determinant (MvPolynomial σ R) where
  F x := { carrier := {P | ∀ a ∈ P.support, Finsupp.weight u a ≤ x}
           zero_mem' := fun a ha => by simp at ha
           add_mem' := fun {P Q} hP hQ a ha => by
             classical
             rcases Finset.mem_union.mp (support_add ha) with h | h
             exacts [hP a h, hQ a h]
           neg_mem' := fun {P} hP a ha => hP a (by simpa using ha) }
  one := by
    show ∀ a ∈ (1 : MvPolynomial σ R).support, Finsupp.weight u a ≤ 0
    intro a ha
    rw [← C_1] at ha
    rw [constant_polynomial_support_is_zero ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a * b).support, Finsupp.weight u c ≤ x + y
    classical
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)
theorem weight_filtration_mem_iff {u : σ → ℤ} {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ (weight_filtration_valuation_weight_filtration R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl
theorem weighted_flag_monotone (u : σ → ℤ) : Monotone (weight_filtration_valuation_weight_filtration R u).F :=
  fun _ _ hxy _ hP => weight_filtration_mem_iff.2 fun a ha => (weight_filtration_mem_iff.1 hP a ha).trans hxy
theorem constant_in_flag_zero (u : σ → ℤ) (c : R) : C c ∈ (weight_filtration_valuation_weight_filtration R u).F 0 :=
  weight_filtration_mem_iff.2 fun a ha => by simp [constant_polynomial_support_is_zero ha]
theorem monomial_in_finite_support_set (u : σ → ℤ) (v : σ) : X v ∈ (weight_filtration_valuation_weight_filtration R u).F (u v) :=
  weight_filtration_mem_iff.2 fun a ha => by rw [variable_polynomial_support_is_single ha, weight_single_eq]
theorem finsupp_weight_coe_int_valuation_weight_filtration (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v : ℤ)) a = (Finsupp.weight w a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum]
theorem mem_filter_iff_nat_val {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weight_filtration_valuation_weight_filtration R fun v => (w v : ℤ)).F N ↔ mv_polynomial_weight_bounded w N P := by
  simp [weight_filtration_mem_iff, mv_polynomial_weight_bounded, finsupp_weight_coe_int_valuation_weight_filtration]
theorem mem_filter_iff_neg_val {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weight_filtration_valuation_weight_filtration R fun v => -(w v : ℤ)).F (-s) ↔ mv_polynomial_weight_lower_bound w s P := by
  have e (a : σ →₀ ℕ) :
      Finsupp.weight (fun v => -(w v : ℤ)) a = -Finsupp.weight (fun v => (w v : ℤ)) a := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp [weight_filtration_mem_iff, mv_polynomial_weight_lower_bound, e, finsupp_weight_coe_int_valuation_weight_filtration]
theorem step_function_structure_entropy_decomposition_determinant.pow {S : Type*} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) {x : ℤ} {a : S} (h : a ∈ Φ.F x) (r : ℕ) :
    a ^ r ∈ Φ.F (r * x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact Φ.mul ih h
theorem step_function_structure_entropy_decomposition_determinant.height_prod_le {S ι : Type*} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) {t : Finset ι} {x : ι → ℤ} {a : ι → S}
    (h : ∀ i ∈ t, a i ∈ Φ.F (x i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem step_function_structure_entropy_decomposition_determinant.val_int_int_cast {S : Type*} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) (c : ℤ) : (c : S) ∈ Φ.F 0 := by
  simpa using zsmul_mem Φ.one c
namespace weighted_grading_homomorphism
theorem step_function_structure_entropy_decomposition_determinant.term {S : Type*} [CommRing S] [Algebra R S] (Φ : step_function_structure_entropy_decomposition_determinant S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a : σ →₀ ℕ) (ha : a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i ^ a i ∈
      Φ.F (Finsupp.weight u a) := by
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) (Φ.height_prod_le fun i hi =>
    Φ.pow (hg i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i))
  simpa [Finsupp.weight_apply, Finsupp.sum] using this
end weighted_grading_homomorphism

theorem step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_exact {S : Type*} [CommRing S] [Algebra R S] (Φ : step_function_structure_entropy_decomposition_determinant S)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ)
    (P : MvPolynomial σ R) (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => by rw [← hP a ha]; exact step_function_structure_entropy_decomposition_determinant.term Φ hR u g P hg a ha
theorem step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_le {S : Type*} [CommRing S] [Algebra R S] (Φ : step_function_structure_entropy_decomposition_determinant S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun a ha => hm (hP a ha) (step_function_structure_entropy_decomposition_determinant.term Φ hR u g P hg a ha)
end valuation_weight_filtration
