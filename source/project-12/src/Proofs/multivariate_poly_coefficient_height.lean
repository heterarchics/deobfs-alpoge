module
public import Proofs.algebraic_element_closure
public import Proofs.abs_coeff_sum_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
open MvPolynomial bounded_height_framework.height_bound_implications.equal_sums_powers_main

private def polynomial_coefficient_norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_neg_eq {σ : Type} (P : MvPolynomial σ ℤ) : polynomial_coefficient_norm (-P) = polynomial_coefficient_norm P := by
  simp [polynomial_coefficient_norm, support_neg]

private theorem height_unit_scalar_invariant {σ : Type} (u : ℤˣ) (P : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (u • P) = polynomial_coefficient_norm P := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, coeff_sum_neg_eq]

private theorem height_product_bound_bounded_complexity_framework {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (B : ℕ)
    (h : ∀ i ∈ s, polynomial_coefficient_norm (f i) ≤ B) : polynomial_coefficient_norm (∏ i ∈ s, f i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_coefficient_norm]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact (multinom_submultiplicativity_holds σ _ _).trans (Nat.mul_le_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem height_rename_invariant {τ : Type} (P : MvPolynomial τ ℤ) :
    polynomial_coefficient_norm (rename (Option.some : τ → Option τ) P) = polynomial_coefficient_norm P := by
  classical
  unfold polynomial_coefficient_norm
  rw [support_rename_of_injective (Option.some_injective τ),
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective (Option.some_injective τ) hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ (Option.some_injective τ)]

private theorem option_equiv_symm_C_eq_rename_bounded_complexity_framework {τ : Type} (P : MvPolynomial τ ℤ) :
    (optionEquivLeft ℤ τ).symm (Polynomial.C P) = rename Option.some P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem coeff_height_bound_bounded_complexity_framework {τ : Type} (P : MvPolynomial (Option τ) ℤ) (k : ℕ) :
    polynomial_coefficient_norm ((optionEquivLeft ℤ τ P).coeff k) ≤ polynomial_coefficient_norm P := by
  classical
  unfold polynomial_coefficient_norm
  simp_rw [optionEquivLeft_coeff_coeff]
  have hinj : Set.InjOn (fun d : τ →₀ ℕ => d.optionElim k)
      ((optionEquivLeft ℤ τ P).coeff k).support := fun a _ b _ hab => by
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some hab
  rw [← Finset.sum_image (f := fun a => (P.coeff a).natAbs) hinj]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
  exact mem_support_iff.mpr hd

private theorem total_degree_height_bound {τ : Type} (s : ℕ) (c : Prop) [Decidable c] (P : MvPolynomial τ ℤ)
    (hP : main_estimates_and_descent s P) :
    ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ).totalDegree ≤ s + 1 ∧
      polynomial_coefficient_norm ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ) ≤ 2 ^ (s + 1) := by
  have house_one_le_one_house_function_and_theta_polynomials : polynomial_coefficient_norm (if c then X none else 0 : MvPolynomial (Option τ) ℤ) ≤ 1 := by
    split_ifs
    · exact (monomial_support_coeff_natAbs_sum (Finsupp.single none 1) 1).le
    · simp [polynomial_coefficient_norm]
  have total_coeff_degree : (if c then X none else 0 : MvPolynomial (Option τ) ℤ).totalDegree ≤ 1 := by
    split_ifs <;> simp
  refine ⟨(totalDegree_sub _ _).trans (max_le (total_coeff_degree.trans (by omega)) ?_), ?_⟩
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (by omega))
  · rw [sub_eq_add_neg]
    refine (sum_nat_abs_coeff_subadditive _ _).trans ?_
    change polynomial_coefficient_norm _ + polynomial_coefficient_norm _ ≤ _
    rw [coeff_sum_neg_eq, height_rename_invariant, pow_succ]
    have h2 : polynomial_coefficient_norm P ≤ 2 ^ s := hP.2
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega

private theorem det_degree_height_bound {σ ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (MvPolynomial σ ℤ))
    (g B : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ g ∧ polynomial_coefficient_norm (A i j) ≤ B) :
    A.det.totalDegree ≤ Fintype.card ι * g ∧
      polynomial_coefficient_norm A.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    calc ∑ i, (A (σ i) i).totalDegree ≤ ∑ _i : ι, g := Finset.sum_le_sum fun i _ => (hA _ _).1
      _ = Fintype.card ι * g := by simp
  · refine (sum_nat_abs_coeff_finite_sum_subadditive _ _).trans ?_
    calc ∑ σ : Equiv.Perm ι, polynomial_coefficient_norm (Equiv.Perm.sign σ • ∏ i, A (σ i) i)
        ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => by
          rw [height_unit_scalar_invariant]
          exact height_product_bound_bounded_complexity_framework _ _ _ fun i _ => (hA _ _).2
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by simp [Fintype.card_perm]

private theorem factorial_pow_two_inequality (N s : ℕ) :
    N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ ((N + s + 1) ^ 2) := by
  have h1 : N.factorial ≤ 2 ^ (N * N) := by
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  calc N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ (N * N) * 2 ^ ((s + 1) * N) := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ h1
    _ = 2 ^ (N * N + (s + 1) * N) := by rw [pow_add]
    _ ≤ 2 ^ ((N + s + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem charpoly_degree_bound_main : charpoly_degree_bound_bounded_complexity_framework := by
  intro τ ι _ _ M s hM
  set N := Fintype.card ι
  let A : Matrix ι ι (MvPolynomial (Option τ) ℤ) := fun i j => (optionEquivLeft ℤ τ).symm (Matrix.charmatrix M i j)
  have hA : M.charpoly = optionEquivLeft ℤ τ A.det := by
    have h : ((optionEquivLeft ℤ τ : MvPolynomial (Option τ) ℤ →+* Polynomial (MvPolynomial τ ℤ))).mapMatrix A =
        Matrix.charmatrix M := by
      ext i j : 1
      exact (optionEquivLeft ℤ τ).apply_symm_apply (Matrix.charmatrix M i j)
    rw [Matrix.charpoly, ← h, ← RingHom.map_det]
    rfl
  have hentry : ∀ i j, (A i j).totalDegree ≤ s + 1 ∧ polynomial_coefficient_norm (A i j) ≤ 2 ^ (s + 1) := by
    intro i j
    have h : A i j = (if i = j then X none else 0) - rename Option.some (M i j) := by
      simp only [A, Matrix.charmatrix_apply, Matrix.diagonal_apply, map_sub, option_equiv_symm_C_eq_rename_bounded_complexity_framework]
      split_ifs <;> simp
    rw [h]
    exact total_degree_height_bound s (i = j) (M i j) (hM i j)
  obtain ⟨total_coeff_degree, hnorm⟩ := det_degree_height_bound A (s + 1) (2 ^ (s + 1)) hentry
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [Matrix.charpoly_natDegree_eq_dim]
    exact (show N ≤ N + s + 1 by omega).trans (Nat.le_self_pow (by norm_num) _)
  · rw [hA]
    exact (totalDegree_coeff_optionEquivLeft_le ℤ τ _ _).trans (total_coeff_degree.trans (by nlinarith))
  · rw [hA]
    exact (coeff_height_bound_bounded_complexity_framework _ _).trans (hnorm.trans (factorial_pow_two_inequality N s))

end bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
