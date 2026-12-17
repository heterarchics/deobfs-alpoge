module
public import Proofs.rational_function_persistence
public import Proofs.power_shift_cancellation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.matrix_word_data bounded_height_framework_2.V.abelian_variety_data bounded_height_framework_2.V.abelian_variety_data.polynomial_unit_cancellation
open Fintype (card)

section Size
variable {ι : Type}

private def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem support_sum_of_nat_abs_coefficients {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial ι ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [support_sum_of_nat_abs_coefficients support_add,
    support_sum_of_nat_abs_coefficients (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    support_sum_of_nat_abs_coefficients (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeff_norm_finset_sum_le {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (by omega)

private theorem norm_monomial_le (a : ι →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial a c) ≤ c.natAbs := by
  classical
  rw [support_sum_of_nat_abs_coefficients support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem norm_mul_le_gaussian_theta_transformations (P Q : MvPolynomial ι ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (coeff_norm_finset_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (coeff_norm_finset_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ => (norm_monomial_le _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [sum_abs_coeffs_bounded_complexity_framework, sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul_sum]

private theorem poly_degree_monotone_algebraic_independence_bounding {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions a P) (h : a ≤ b) :
    bounded_height_number_field_conditions b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem coeff_bound_zero_coefficient_bound_shift (a : ℕ) : bounded_height_number_field_conditions a (0 : MvPolynomial ι ℤ) := by
  simp [bounded_height_number_field_conditions]

private theorem height_C_polynomial_l1_norm_height {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    bounded_height_number_field_conditions a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (norm_monomial_le (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this

private theorem one_has_property : bounded_height_number_field_conditions 0 (1 : MvPolynomial ι ℤ) := by
  simpa using height_C_polynomial_l1_norm_height (ι := ι) (a := 0) (n := 1) (by norm_num)

private theorem coeff_bound_variable_coefficient_bound_shift (i : ι) : bounded_height_number_field_conditions 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := norm_monomial_le (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)

private theorem degree_neg_height_degree_bounds_2 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions a P) : bounded_height_number_field_conditions a (-P) := by
  simpa [bounded_height_number_field_conditions, support_neg, totalDegree_neg] using hP

private theorem coeff_bound_mul_coefficient_bound_shift {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions a P)
    (hQ : bounded_height_number_field_conditions b Q) : bounded_height_number_field_conditions (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (norm_mul_le_gaussian_theta_transformations P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem pow_ball_containment_algebraic_dependence {a : ℕ} {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions a P) (k : ℕ) :
    bounded_height_number_field_conditions (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using one_has_property
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact coeff_bound_mul_coefficient_bound_shift ih hP

private theorem gheight_finset_prod {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, bounded_height_number_field_conditions (b i) (f i)) : bounded_height_number_field_conditions (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_has_property
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact coeff_bound_mul_coefficient_bound_shift (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem order_bound_sum {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, bounded_height_number_field_conditions a (f i)) (hs : s.card ≤ 2 ^ c) : bounded_height_number_field_conditions (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) := coeff_norm_finset_sum_le _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs

private theorem height_rename_height_degree_bounds_2 {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : bounded_height_number_field_conditions a P) : bounded_height_number_field_conditions a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem multivariate_polynomial_support_card_bound {a : ℕ} {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)

private theorem coeff_natAbs_bounded {a : ℕ} {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2

end Size

section section_main_3
variable {ι : Type}

private theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : bounded_univariate_poly_of_mv a q) (h : a ≤ b) : bounded_univariate_poly_of_mv b q :=
  ⟨hq.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding (hq.2 k) h⟩

private theorem height_bound_constant_mv_poly {a : ℕ} {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions a P) :
    bounded_univariate_poly_of_mv a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, coeff_bound_zero_coefficient_bound_shift _]

private theorem height_bound_polynomial_X {a : ℕ} (h : 1 ≤ a) :
    bounded_univariate_poly_of_mv a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [poly_degree_monotone_algebraic_independence_bounding one_has_property (Nat.zero_le _), coeff_bound_zero_coefficient_bound_shift _]

private theorem height_bound_hasse_derivative {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : bounded_univariate_poly_of_mv a q) (j : ℕ) : bounded_univariate_poly_of_mv (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine coeff_bound_mul_coefficient_bound_shift (height_C_polynomial_l1_norm_height ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact coeff_bound_zero_coefficient_bound_shift _

private theorem aeval_coeff_formula_number_field_approximation_and_witt_vectors {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]

private theorem support_degree_le_total_degree_number_field_approximation_and_witt_vectors {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs

private theorem aeval_natDegree_le_totalDegree_number_field_approximation_and_witt_vectors {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [aeval_coeff_formula_number_field_approximation_and_witt_vectors]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := support_degree_le_total_degree_number_field_approximation_and_witt_vectors hs.1
  omega

private theorem height_bound_homogeneous_reconstruction {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : bounded_height_number_field_conditions g τ)
    (hc : ∀ j, bounded_height_number_field_conditions b (c j)) (hw : bounded_height_number_field_conditions e w) :
    bounded_height_number_field_conditions (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (aeval_natDegree_le_totalDegree_number_field_approximation_and_witt_vectors τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact aeval_coeff_formula_number_field_approximation_and_witt_vectors τ c k
  refine order_bound_sum _ (fun k _ => coeff_bound_mul_coefficient_bound_shift ?_ (poly_degree_monotone_algebraic_independence_bounding (pow_ball_containment_algebraic_dependence hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine order_bound_sum _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (multivariate_polynomial_support_card_bound hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine coeff_bound_mul_coefficient_bound_shift (height_C_polynomial_l1_norm_height (coeff_natAbs_bounded hτ hs')) (poly_degree_monotone_algebraic_independence_bounding
    (gheight_finset_prod _ fun j _ => pow_ball_containment_algebraic_dependence (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((support_degree_le_total_degree_number_field_approximation_and_witt_vectors hs').trans hτ.1)

end section_main_3

section Cover
variable {γ σ ν ζ φ : Type}

private theorem sum_map_injective_option :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))

private theorem height_preserved_under_variable_split {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : bounded_height_number_field_conditions a P) :
    bounded_height_number_field_conditions a (hom_to_matroid γ σ ν P) :=
  height_rename_height_degree_bounds_2 sum_map_injective_option hP

private theorem height_bound_polynomial_map {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : bounded_univariate_poly_of_mv a q) : bounded_height_number_field_conditions (3 * a) (polynomial_specialization_2 q) := by
  rw [polynomial_specialization_2, q.as_sum_range' (a + 1) (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine poly_degree_monotone_algebraic_independence_bounding (order_bound_sum _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (height_preserved_under_variable_split (hq.2 k)) (pow_ball_containment_algebraic_dependence (coeff_bound_variable_coefficient_bound_shift _) k)) (by omega)

variable [Fintype φ]

private theorem height_bound_main_construction (𝒜 : abelian_variety_data γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : is_good_parameter g 𝒜) (hτ : bounded_height_number_field_conditions g τ) : is_good_parameter (40 * (g + 1) ^ 3) (lift_to_extended_index 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), bounded_univariate_poly_of_mv g q →
      ∀ j, bounded_height_number_field_conditions (6 * g) (polynomial_specialization_2 (Polynomial.hasseDeriv j q)) :=
    fun q hq j => poly_degree_monotone_algebraic_independence_bounding (height_bound_polynomial_map (height_bound_hasse_derivative hq j)) (by omega)
  have hd : bounded_height_number_field_conditions (6 * g) (renamed_derivative 𝒜) := by
    rw [renamed_derivative, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have aeval_sum_elim_eq_2 : bounded_height_number_field_conditions (6 * g) (polynomial_specialization_2 𝒜.W) := poly_degree_monotone_algebraic_independence_bounding (height_bound_polynomial_map hW) (by omega)
  have house_pow_le_pow_house : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, bounded_height_number_field_conditions (6 * g) P → k ≤ g →
      bounded_height_number_field_conditions (6 * g * g) (P ^ k) := fun hP hk =>
    poly_degree_monotone_algebraic_independence_bounding (pow_ball_containment_algebraic_dependence hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, bounded_height_number_field_conditions (6 * g + 6 * g * g) (hasse_coefficient 𝒜 j) := fun j => by
    have h1 : bounded_height_number_field_conditions 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      poly_degree_monotone_algebraic_independence_bounding (pow_ball_containment_algebraic_dependence (degree_neg_height_degree_bounds_2 one_has_property) _) (by simp)
    unfold hasse_coefficient
    exact poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift h1 (hH _ hW _)) (house_pow_le_pow_house aeval_sum_elim_eq_2 (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      bounded_height_number_field_conditions (12 * g * (g + 1)) (hasse_coefficient 𝒜 j * renamed_derivative 𝒜 ^ (j : ℕ)) := fun j =>
    poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (hnum j) (house_pow_le_pow_house hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : bounded_height_number_field_conditions (6 * g * g) (renamed_derivative 𝒜 ^ 𝒜.W.natDegree) := house_pow_le_pow_house hd hN
  have h_measure_bound_2 : bounded_height_number_field_conditions (18 * (g + 1) ^ 3) (homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ) := by
    rw [homogenized_polynomial_polynomial_unit_cancellation]
    exact poly_degree_monotone_algebraic_independence_bounding (height_bound_homogeneous_reconstruction rfl hτ hc hw) (by nlinarith)
  have hm : (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree ≤ g :=
    (aeval_natDegree_le_totalDegree_number_field_approximation_and_witt_vectors τ fun j => hasse_coefficient 𝒜 j * renamed_derivative 𝒜 ^ (j : ℕ)).trans hτ.1
  have H_product_rule : ∀ s : Finset φ, bounded_height_number_field_conditions (6 * g * g) (∏ f ∈ s, polynomial_specialization_2 (𝒜.β f)) := fun s => by
    refine poly_degree_monotone_algebraic_independence_bounding (gheight_finset_prod s fun f _ => height_bound_polynomial_map (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have h_product_rule : bounded_height_number_field_conditions (6 * g * g) (product_of_beta 𝒜) := H_product_rule _
  have hK : finsupp_of_fin_function 𝒜 M ≤ 2 * g + 1 := by unfold finsupp_of_fin_function; omega
  have h_log_le_linear : ∀ k ≤ finsupp_of_fin_function 𝒜 M, bounded_height_number_field_conditions (6 * g * (2 * g + 1)) (renamed_derivative 𝒜 ^ k) := fun k hk =>
    poly_degree_monotone_algebraic_independence_bounding (pow_ball_containment_algebraic_dependence hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have d_is_integral : bounded_height_number_field_conditions g (hom_to_matroid γ σ ν 𝒜.D) := height_preserved_under_variable_split hD
  refine ⟨?_, height_bound_polynomial_X (by nlinarith), fun f w => height_bound_constant_mv_poly ?_, fun f => height_bound_constant_mv_poly ?_⟩
  · exact poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift d_is_integral (h_log_le_linear _ le_rfl)) h_product_rule) h_measure_bound_2)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [le_of_le_default]
    · exact poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift d_is_integral
        (h_log_le_linear _ (Nat.sub_le _ _))) h_product_rule) h_measure_bound_2) (hnum j)) (by nlinarith)
    · exact poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift d_is_integral
        (h_log_le_linear _ (Nat.sub_le _ _))) (H_product_rule _)) h_measure_bound_2) (hH _ (hβ f) j))
        (house_pow_le_pow_house (degree_neg_height_degree_bounds_2 aeval_sum_elim_eq_2) (by have := j.isLt; omega))) (by nlinarith)
    · exact poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift
        (h_log_le_linear _ (Nat.sub_le _ _)) h_product_rule) h_measure_bound_2) (hH _ (hz f i) j))
        (house_pow_le_pow_house (degree_neg_height_degree_bounds_2 aeval_sum_elim_eq_2) (by have := j.isLt; omega))) (by nlinarith)
    · exact poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift d_is_integral (h_log_le_linear _ le_rfl)) h_product_rule)
        (pow_ball_containment_algebraic_dependence hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact poly_degree_monotone_algebraic_independence_bounding (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (h_log_le_linear _ le_rfl) h_product_rule) h_measure_bound_2)
      (height_bound_polynomial_map (hβ f))) (by nlinarith)

end Cover

private theorem growth_function_lower_bound_number_field_approximation_and_witt_vectors_3 {a : ℕ} {G G' : ℕ → ℕ} (h : matrix_reduction_relation a G G') (g : ℕ) :
    40 * (g + 1) ^ 3 ≤ G' g := by
  have fiber_product_construction : id ≤ G := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h.1.2 b
  have h_sub_ne_zero : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le fiber_product_construction 8 (G g)
  have hk : 9 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (show 3 ≤ a + 10 by omega) 2).trans' le_rfl
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 6 * (g + 2) ^ 3 := by gcongr <;> omega
    _ ≤ (g + 2) ^ 6 * (g + 2) ^ 3 := by gcongr; omega
    _ = (g + 2) ^ 9 := by ring
    _ ≤ (a + g + 2) ^ 9 := by gcongr; omega
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hk
    _ ≤ G g := h.1.2 g
    _ ≤ G^[9] g := h_sub_ne_zero
    _ ≤ G' g := h.2 g

theorem hypothesis_bundle_number_field_approximation_and_witt_vectors.opaque_base_theorem : skew_product_data algebra_extension_with_polynomial := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  obtain ⟨hD, hW, hz, hβ⟩ := height_bound_main_construction 𝒜 M τ (by omega) h𝒜 hτ
  have hE := growth_function_lower_bound_number_field_approximation_and_witt_vectors_3 hG g
  exact ⟨polynomial_unit_cancellation.lift_to_extended_index 𝒜 M τ, ⟨poly_degree_monotone_algebraic_independence_bounding hD hE, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 hW hE,
    fun f i => poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (hz f i) hE, fun f => poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (hβ f) hE⟩,
    polynomial_unit_cancellation.weierstrass_preparation_trivial 𝒜 M τ⟩

end bounded_height_framework_2.V.four_distinct_indices
