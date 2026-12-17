module
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.primcodable_structure
open MvPolynomial

namespace polynomial_l1_norm_height

variable {σ τ : Type}

def mv_polynomial_coefficient_sum_abs (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem mv_polynomial_l1_norm_support_subset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    mv_polynomial_coefficient_sum_abs P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold mv_polynomial_coefficient_sum_abs
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem mv_polynomial_l1_norm_zero : mv_polynomial_coefficient_sum_abs (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mv_polynomial_coefficient_sum_abs]

theorem mv_polynomial_l1_norm_neg (P : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (-P) = mv_polynomial_coefficient_sum_abs P := by
  simp [mv_polynomial_coefficient_sum_abs, support_neg, Int.natAbs_neg]

theorem mv_polynomial_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (P + Q) ≤ mv_polynomial_coefficient_sum_abs P + mv_polynomial_coefficient_sum_abs Q := by
  classical
  rw [mv_polynomial_l1_norm_support_subset (P + Q) (P.support ∪ Q.support) support_add,
    mv_polynomial_l1_norm_support_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    mv_polynomial_l1_norm_support_subset Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem mv_polynomial_l1_norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mv_polynomial_coefficient_sum_abs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mv_polynomial_l1_norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mv_polynomial_l1_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem mv_polynomial_l1_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : mv_polynomial_coefficient_sum_abs (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mv_polynomial_l1_norm_zero]
  · simp [mv_polynomial_coefficient_sum_abs, support_monomial, hc]

theorem mv_polynomial_l1_norm_mul_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (P * Q) ≤ mv_polynomial_coefficient_sum_abs P * mv_polynomial_coefficient_sum_abs Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
  unfold mv_polynomial_coefficient_sum_abs
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_mul]

theorem max_coeff_one_polynomial_l1_norm_height : mv_polynomial_coefficient_sum_abs (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', mv_polynomial_l1_norm_monomial]
  rfl

theorem max_coeff_prod_le_prod_polynomial_l1_norm_height {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mv_polynomial_coefficient_sum_abs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [max_coeff_one_polynomial_l1_norm_height]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem max_coeff_pow_le_pow_polynomial_l1_norm_height (P : MvPolynomial σ ℤ) (n : ℕ) : mv_polynomial_coefficient_sum_abs (P ^ n) ≤ mv_polynomial_coefficient_sum_abs P ^ n := by
  simpa using max_coeff_prod_le_prod_polynomial_l1_norm_height (Finset.range n) fun _ => P

theorem weight_rename_le (f : σ → τ) (P : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (rename f P) ≤ mv_polynomial_coefficient_sum_abs P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, mv_polynomial_l1_norm_monomial]

theorem support_exponent_le_total_degree_polynomial_l1_norm_height (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem total_degree_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem max_coeff_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) :
    mv_polynomial_coefficient_sum_abs (pderiv i P) ≤ P.totalDegree * mv_polynomial_coefficient_sum_abs P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (support_exponent_le_total_degree_polynomial_l1_norm_height P ha i)

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {d L : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d ∧ mv_polynomial_coefficient_sum_abs (f i) ≤ L) :
    (∑ i ∈ s, f i).totalDegree ≤ d ∧ mv_polynomial_coefficient_sum_abs (∑ i ∈ s, f i) ≤ s.card * L := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1), ?_⟩
  calc mv_polynomial_coefficient_sum_abs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mv_polynomial_coefficient_sum_abs (f i) := mv_polynomial_l1_norm_finset_sum_le _ _
    _ ≤ ∑ _i ∈ s, L := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * L := by rw [Finset.sum_const, smul_eq_mul]

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  change mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, mv_polynomial_l1_norm_monomial]
  norm_num

theorem height_C_polynomial_l1_norm_height {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change mv_polynomial_coefficient_sum_abs (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rwa [C_apply, mv_polynomial_l1_norm_monomial]

theorem degree_neg_height_degree_bounds_2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (mv_polynomial_l1_norm_neg P).le.trans hP.2⟩

theorem degree_add_height_degree_bounds_2 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g Q) :
    bounded_height_number_field_conditions (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans ((max_le hP.1 hQ.1).trans (Nat.le_succ _)), ?_⟩
  calc mv_polynomial_coefficient_sum_abs (P + Q) ≤ mv_polynomial_coefficient_sum_abs P + mv_polynomial_coefficient_sum_abs Q := mv_polynomial_l1_norm_add_le _ _
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by ring

theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) :
    bounded_height_number_field_conditions (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (mv_polynomial_l1_norm_mul_le _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem pow_ball_containment_algebraic_dependence {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (k : ℕ) : bounded_height_number_field_conditions (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1), ?_⟩
  calc mv_polynomial_coefficient_sum_abs (P ^ k) ≤ mv_polynomial_coefficient_sum_abs P ^ k := max_coeff_pow_le_pow_polynomial_l1_norm_height _ _
    _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left hP.2 _
    _ = 2 ^ (k * g) := by rw [← pow_mul, mul_comm]

theorem degree_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (i : σ) :
    bounded_height_number_field_conditions (2 * g) (pderiv i P) := by
  refine ⟨(total_degree_pderiv_le P i).trans (hP.1.trans (by omega)), ?_⟩
  calc mv_polynomial_coefficient_sum_abs (pderiv i P) ≤ P.totalDegree * mv_polynomial_coefficient_sum_abs P := max_coeff_pderiv_le P i
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2
    _ = 2 ^ (2 * g) := by ring

theorem height_rename_height_degree_bounds_2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (f : σ → τ) :
    bounded_height_number_field_conditions g (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (weight_rename_le f P).trans hP.2⟩

theorem multivariate_polynomial_support_card_bound {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) : P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha)

theorem order_bound_sum {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := norm_finset_sum_le_padic_norm_bounds_and_embeddings s f h
  refine ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  calc s.card * 2 ^ g ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by ring

theorem gheight_finset_prod {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact coeff_bound_mul_coefficient_bound_shift (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem coeff_smul_monomial_norm_bound {a b : ℕ} (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, bounded_height_number_field_conditions b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      mv_polynomial_coefficient_sum_abs (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc mv_polynomial_coefficient_sum_abs (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ mv_polynomial_coefficient_sum_abs (C (P.coeff d)) * mv_polynomial_coefficient_sum_abs (∏ i ∈ d.support, Q i ^ d i) := mv_polynomial_l1_norm_mul_le _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, 2 ^ (b * d i) := by
        rw [C_apply, mv_polynomial_l1_norm_monomial]
        refine Nat.mul_le_mul_left _ ((max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * 2 ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hsum))

theorem height_aeval {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, bounded_height_number_field_conditions g' (Q i)) : bounded_height_number_field_conditions (g + g * g') (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (coeff_smul_monomial_norm_bound P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc mv_polynomial_coefficient_sum_abs (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * 2 ^ (g * g') :=
          (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun d hd => (coeff_smul_monomial_norm_bound P hP.1 Q hQ hd).2)
      _ = mv_polynomial_coefficient_sum_abs P * 2 ^ (g * g') := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm

theorem gheight_smul_unit {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (u : ℤˣ) : bounded_height_number_field_conditions g (u • P) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hP
  · simpa using degree_neg_height_degree_bounds_2 hP

theorem height_matrix_det_bound {g : ℕ} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, bounded_height_number_field_conditions g (M i j)) : bounded_height_number_field_conditions (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have log_height_bound_2 : ∀ p : Equiv.Perm τ, bounded_height_number_field_conditions (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := fun p =>
    gheight_smul_unit (gheight_finset_prod Finset.univ _ fun i _ => hM (p i) i) _
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := norm_finset_sum_le_padic_norm_bounds_and_embeddings Finset.univ _ fun p (_ : p ∈ Finset.univ) => log_height_bound_2 p
  refine ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  have h_log_factorial_bound : n.factorial ≤ 2 ^ (n * n) := calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (n * n) := (pow_mul _ _ _).symm
  rw [Finset.card_univ, Fintype.card_perm]
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := Nat.mul_le_mul_right _ h_log_factorial_bound
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add]; ring_nf

theorem gheight_injective_reindex {ρ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {Q : MvPolynomial ρ ℤ}
    (φ : (ρ →₀ ℕ) → (σ →₀ ℕ)) (hφ : Function.Injective φ) (hc : ∀ b, Q.coeff b = P.coeff (φ b))
    (hd : ∀ b, b.degree ≤ (φ b).degree) (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g Q := by
  classical
  have hmem : ∀ b ∈ Q.support, φ b ∈ P.support := fun b hb => by
    rw [mem_support_iff, ← hc]; exact mem_support_iff.mp hb
  refine ⟨Finset.sup_le fun b hb => (hd b).trans ((le_totalDegree (hmem b hb)).trans hP.1), ?_⟩
  refine le_trans ?_ hP.2
  calc ∑ b ∈ Q.support, (Q.coeff b).natAbs = ∑ b ∈ Q.support, (P.coeff (φ b)).natAbs :=
        Finset.sum_congr rfl fun b _ => by rw [hc]
    _ = ∑ x ∈ Q.support.image φ, (P.coeff x).natAbs := (Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun _ _ _ _ h => hφ h).symm
    _ ≤ ∑ x ∈ P.support, (P.coeff x).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)

theorem sumAlgEquiv_monomial_polynomial_l1_norm_height (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) = monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
      (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 c) := by
  simp [sumAlgEquiv, monomial]

theorem sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (Finsupp.sumElim a b) := by
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    classical
    have key : m = Finsupp.sumElim a b ↔ Finsupp.sumFinsuppAddEquivProdFinsupp m = (a, b) := by
      rw [← AddEquiv.eq_symm_apply]
      rfl
    rw [sumAlgEquiv_monomial_polynomial_l1_norm_height, coeff_monomial, coeff_monomial]
    simp only [key]
    generalize Finsupp.sumFinsuppAddEquivProdFinsupp m = x
    obtain ⟨p, q⟩ := x
    by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp [h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

theorem sumAlgEquiv_coeff {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : bounded_height_number_field_conditions g R) (a : σ →₀ ℕ) :
    bounded_height_number_field_conditions g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  refine gheight_injective_reindex (Finsupp.sumElim a) (fun b b' h => ?_) (sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height R a) (fun b => ?_) hR
  · ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)
  · have hb : b = (Finsupp.sumElim a b).comapDomain Sum.inr Sum.inr_injective.injOn := by
      ext i; simp
    conv_lhs => rw [hb]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _

theorem implies_optionEquivLeft {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : bounded_height_number_field_conditions g R) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  refine ⟨(natDegree_optionEquivLeft ℤ R).le.trans ((degreeOf_le_totalDegree R none).trans hR.1), fun k => ?_⟩
  refine gheight_injective_reindex (fun d => d.optionElim k) (fun d d' h => ?_)
    (fun d => optionEquivLeft_coeff_coeff ℤ R k d) (fun d => ?_) hR
  · simpa using congrArg Finsupp.some h
  · have hd : d = (d.optionElim k).some := (Finsupp.some_optionElim k d).symm
    conv_lhs => rw [hd]
    exact Finsupp.degree_comapDomain_le_of_canonicallyOrderedAdd _

theorem optionEquivLeft_expand_polynomial_l1_norm_height (R : MvPolynomial (Option σ) ℤ) :
    R = ∑ k ∈ Finset.range ((optionEquivLeft ℤ σ R).natDegree + 1),
      rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  conv_lhs => rw [← (optionEquivLeft ℤ σ).symm_apply_apply R]
  rw [optionEquivLeft_symm_apply, Polynomial.aevalTower, Polynomial.eval₂AlgHom_apply,
    Polynomial.eval₂_eq_sum_range]
  rfl

theorem gheight_option_bound {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R)) : bounded_height_number_field_conditions (2 * g + 1) R := by
  set q := optionEquivLeft ℤ σ R
  rw [optionEquivLeft_expand_polynomial_l1_norm_height R]
  have log_height_bound_2 : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        mv_polynomial_coefficient_sum_abs (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := height_rename_height_degree_bounds_2 (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (mv_polynomial_l1_norm_mul_le _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := norm_finset_sum_le_padic_norm_bounds_and_embeddings _ _ log_height_bound_2
  refine ⟨h1.trans (Nat.le_succ _), h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ (g + 1) * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

end polynomial_l1_norm_height

open polynomial_l1_norm_height in
theorem bounded_polynomial_closure_properties : polynomial_l1_norm_height := by
  intro σ τ g g' P Q
  refine ⟨poly_degree_monotone_algebraic_independence_bounding, coeff_bound_zero_coefficient_bound_shift g, coeff_bound_variable_coefficient_bound_shift, fun m hm => height_C_polynomial_l1_norm_height hm, degree_neg_height_degree_bounds_2, degree_add_height_degree_bounds_2,
    coeff_bound_mul_coefficient_bound_shift, pow_ball_containment_algebraic_dependence, degree_pderiv, height_rename_height_degree_bounds_2, multivariate_polynomial_support_card_bound,
    fun hP f hf => height_aeval hP f hf, fun s f hf => ⟨order_bound_sum s f hf, gheight_finset_prod s f hf⟩,
    fun M hM => height_matrix_det_bound M hM, fun R hR a => sumAlgEquiv_coeff hR a,
    fun R hR => implies_optionEquivLeft hR, fun R hR => gheight_option_bound hR⟩

end bounded_height_framework_2.V.primcodable_structure
