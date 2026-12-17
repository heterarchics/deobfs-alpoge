module
public import Proofs.teichmuller_lift_construction
public import Proofs.power_shift_cancellation
public import Proofs.fast_growing_iterate_bounds
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant bounded_height_framework.V bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.polynomial_unit_cancellation MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_coefficient_sum_abs mv_polynomial_l1_norm_mul_le max_coeff_pow_le_pow_polynomial_l1_norm_height max_coeff_prod_le_prod_polynomial_l1_norm_height mv_polynomial_l1_norm_finset_sum_le mv_polynomial_l1_norm_monomial
  mv_polynomial_l1_norm_zero mv_polynomial_l1_norm_neg)
open Fintype (card)

namespace valuation_growth_transfer

variable {κ : Type}

theorem mono_valuation_growth_transfer {g g' : ℕ} {P : MvPolynomial κ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem product_degree_bound_homogenization_degree_bounds_2 {a b : ℕ} {P Q : MvPolynomial κ ℤ} (hP : main_estimates_and_descent a P) (hQ : main_estimates_and_descent b Q) :
    main_estimates_and_descent (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (mv_polynomial_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem pow_bounded_complexity_framework {a : ℕ} {P : MvPolynomial κ ℤ} (hP : main_estimates_and_descent a P) (k : ℕ) : main_estimates_and_descent (k * a) (P ^ k) :=
  ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (max_coeff_pow_le_pow_polynomial_l1_norm_height P k).trans (by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hP.2 k)⟩

theorem mv_poly_degree_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) (h : ι → ℕ)
    (hf : ∀ i ∈ s, main_estimates_and_descent (h i) (f i)) : main_estimates_and_descent (∑ i ∈ s, h i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact product_degree_bound_homogenization_degree_bounds_2 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem vgt_sum_finite {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) {k : ℕ} (hf : ∀ i ∈ s, main_estimates_and_descent k (f i)) :
    main_estimates_and_descent (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (mv_polynomial_l1_norm_finset_sum_le s f).trans ?_⟩
  calc ∑ i ∈ s, mv_polynomial_coefficient_sum_abs (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ k * 2 ^ s.card := by rw [mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := (pow_add _ _ _).symm

theorem vgt_constant {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : main_estimates_and_descent a (C m : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_C m).le.trans (Nat.zero_le _), by show mv_polynomial_coefficient_sum_abs (C m : MvPolynomial κ ℤ) ≤ _; rw [C_apply, mv_polynomial_l1_norm_monomial]; exact h⟩

theorem zero_has_property {a : ℕ} : main_estimates_and_descent a (0 : MvPolynomial κ ℤ) := by
  simpa using vgt_constant (κ := κ) (a := a) (m := 0) (by simp)

theorem one_has_property {a : ℕ} : main_estimates_and_descent a (1 : MvPolynomial κ ℤ) := by
  simpa using vgt_constant (κ := κ) (a := a) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem mvpoly_variable_satisfies (i : κ) : main_estimates_and_descent 1 (X i : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_X i).le, by show mv_polynomial_coefficient_sum_abs (X i : MvPolynomial κ ℤ) ≤ _; rw [X, mv_polynomial_l1_norm_monomial]; norm_num⟩

theorem degree_neg_height_degree_bounds_2 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : main_estimates_and_descent a P) : main_estimates_and_descent a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, by show mv_polynomial_coefficient_sum_abs (-P) ≤ _; rw [mv_polynomial_l1_norm_neg]; exact hP.2⟩

theorem degree_bound_rename_injective {τ : Type} (f : κ → τ) {a : ℕ} {P : MvPolynomial κ ℤ} (hP : main_estimates_and_descent a P) :
    main_estimates_and_descent a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show mv_polynomial_coefficient_sum_abs (rename f P) ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, mv_polynomial_l1_norm_monomial]


theorem wgt_hasseDeriv_doubling {b : ℕ} {a : Polynomial (MvPolynomial κ ℤ)} (ha : bounded_univariate_poly_of_mv b a) (j : ℕ) :
    bounded_univariate_poly_of_mv (b + b) (Polynomial.hasseDeriv j a) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le a j).trans (by have := ha.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ b
  · have hc : (((k + j).choose j : ℕ) : MvPolynomial κ ℤ) = C (((k + j).choose j : ℕ) : ℤ) := by simp
    rw [hc]
    refine product_degree_bound_homogenization_degree_bounds_2 (vgt_constant ?_) (ha.2 _)
    rw [Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := ha.1; omega), mul_zero]
    exact zero_has_property

theorem wgt_C_of_vgt {a : ℕ} {P : MvPolynomial κ ℤ} (hP : main_estimates_and_descent a P) : bounded_univariate_poly_of_mv a (Polynomial.C P) :=
  ⟨by simp, fun k => by rw [Polynomial.coeff_C]; split_ifs; exacts [hP, zero_has_property]⟩

theorem wgt_X {a : ℕ} (ha : 1 ≤ a) : bounded_univariate_poly_of_mv a (Polynomial.X : Polynomial (MvPolynomial κ ℤ)) :=
  ⟨Polynomial.natDegree_X_le.trans ha, fun k => by
    rw [Polynomial.coeff_X]; split_ifs; exacts [one_has_property, zero_has_property]⟩

theorem wgt_monotone {a a' : ℕ} (h : a ≤ a') {p : Polynomial (MvPolynomial κ ℤ)} (hp : bounded_univariate_poly_of_mv a p) :
    bounded_univariate_poly_of_mv a' p :=
  ⟨hp.1.trans h, fun k => mono_valuation_growth_transfer h (hp.2 k)⟩

theorem wgt_class_monotone {a a' : ℕ} {α ι ω ψ : Type} {𝒞 : auxiliary_decomposition_data_height_bound_specialization α ι ω ψ} (h : a ≤ a') (hC : is_good_parameter a 𝒞) :
    is_good_parameter a' 𝒞 :=
  ⟨mono_valuation_growth_transfer h hC.1, wgt_monotone h hC.2.1, fun f i => wgt_monotone h (hC.2.2.1 f i),
    fun f => wgt_monotone h (hC.2.2.2 f)⟩

variable {γ σ ν : Type}

theorem vgt_eval_summation {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b d : ℕ} (hd : a.natDegree ≤ d)
    (ha : ∀ k, main_estimates_and_descent b (a.coeff k)) : main_estimates_and_descent (b + d + (d + 1)) (polynomial_specialization_2 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) := by
  rw [polynomial_specialization_2, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  have h := vgt_sum_finite (Finset.range (d + 1))
    (fun k => hom_to_matroid γ σ ν (a.coeff k) * (X (.inr (.inr none)) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ k)
    (k := b + d) fun k hk => by
      have hk' := Finset.mem_range.1 hk
      refine mono_valuation_growth_transfer ?_ (product_degree_bound_homogenization_degree_bounds_2 (degree_bound_rename_injective _ (ha k)) (pow_bounded_complexity_framework (mvpoly_variable_satisfies _) k))
      omega
  simpa using h

theorem vgt_eval_wgt {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : bounded_univariate_poly_of_mv b a) :
    main_estimates_and_descent (4 * b + 1) (polynomial_specialization_2 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  mono_valuation_growth_transfer (by omega) (vgt_eval_summation ha.1 fun k => mono_valuation_growth_transfer (Nat.le_add_right b b) (ha.2 k))

theorem vgt_eval_hasseDeriv_wgt {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : bounded_univariate_poly_of_mv b a)
    (j : ℕ) : main_estimates_and_descent (4 * b + 1) (polynomial_specialization_2 (Polynomial.hasseDeriv j a) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  mono_valuation_growth_transfer (by omega) (vgt_eval_summation (d := b) ((Polynomial.natDegree_hasseDeriv_le a j).trans
    (by have := ha.1; omega)) (wgt_hasseDeriv_doubling ha j).2)

theorem vgt_class_W_element {ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) {b : ℕ} (hW : bounded_univariate_poly_of_mv b 𝒜.W) :
    main_estimates_and_descent (4 * b + 1) (renamed_derivative 𝒜) := by
  have h := vgt_eval_hasseDeriv_wgt (γ := γ) (σ := σ) (ν := ν) hW 1
  rwa [Polynomial.hasseDeriv_one'] at h

theorem variable_split_preserves_bound {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : main_estimates_and_descent a P) : main_estimates_and_descent a (hom_to_matroid γ σ ν P) :=
  degree_bound_rename_injective _ hP


theorem aeval_expansion_formula_valuation_growth_transfer {ι : Type} [Fintype ι] (τ : MvPolynomial ι ℤ) (y : ι → MvPolynomial κ ℤ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)) =
      ∑ α ∈ τ.support, Polynomial.C (C (τ.coeff α) * ∏ j, y j ^ α j) * Polynomial.X ^ (∑ j, α j) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Polynomial.C_mul, map_prod]
  simp only [Polynomial.C_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h : (algebraMap ℤ (Polynomial (MvPolynomial κ ℤ))) (τ.coeff α) = Polynomial.C (C (τ.coeff α)) := by simp
  rw [h]
  ring

theorem support_degree_bounded_by_b {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {b : ℕ} (hτ : main_estimates_and_descent b τ)
    {α : ι →₀ ℕ} (hα : α ∈ τ.support) : ∑ j, α j ≤ b := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hτ.1

theorem aeval_natDegree_le_b {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} (y : ι → MvPolynomial κ ℤ) {b : ℕ}
    (hτ : main_estimates_and_descent b τ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)).natDegree ≤ b := by
  rw [aeval_expansion_formula_valuation_growth_transfer]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (support_degree_bounded_by_b hτ hα)

theorem aeval_coeff_height_bound {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {y : ι → MvPolynomial κ ℤ} {b Y : ℕ}
    (hτ : main_estimates_and_descent b τ) (hy : ∀ j, main_estimates_and_descent Y (y j)) (k : ℕ) :
    main_estimates_and_descent (b + b * Y) ((MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ :
      Polynomial (MvPolynomial κ ℤ)).coeff k) := by
  have hq : ∀ α ∈ τ.support, main_estimates_and_descent (b * Y) (∏ j, y j ^ α j) := fun α hα => by
    refine mono_valuation_growth_transfer ?_ (mv_poly_degree_prod Finset.univ _ (fun j => α j * Y) fun j _ => pow_bounded_complexity_framework (hy j) _)
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (support_degree_bounded_by_b hτ hα)
  rw [aeval_expansion_formula_valuation_growth_transfer, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_), (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_⟩
  · split_ifs
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hq α hα).1.trans (Nat.le_add_left _ _)
    · simp
  · calc ∑ α ∈ τ.support, mv_polynomial_coefficient_sum_abs (if k = ∑ j, α j then C (τ.coeff α) * ∏ j, y j ^ α j else 0)
        ≤ ∑ α ∈ τ.support, (τ.coeff α).natAbs * 2 ^ (b * Y) := Finset.sum_le_sum fun α hα => by
          split_ifs
          · refine (mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) (hq α hα).2)
            rw [C_apply, mv_polynomial_l1_norm_monomial]
          · simp [mv_polynomial_l1_norm_zero]
      _ = mv_polynomial_coefficient_sum_abs τ * 2 ^ (b * Y) := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ b * 2 ^ (b * Y) := Nat.mul_le_mul_right _ hτ.2
      _ = 2 ^ (b + b * Y) := (pow_add _ _ _).symm

variable {ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

theorem coefficient_height_bound_valuation_growth_transfer {b : ℕ} (hW : bounded_univariate_poly_of_mv b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    main_estimates_and_descent ((𝒜.W.natDegree - j) * (4 * b + 1)) (hasse_coefficient 𝒜 j) := by
  have h := product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (pow_bounded_complexity_framework (degree_neg_height_degree_bounds_2 (one_has_property (κ := γ ⊕ (σ ⊕ Option ν)) (a := 0)))
    (𝒜.W.natDegree - j)) (vgt_eval_hasseDeriv_wgt hW (𝒜.W.natDegree - j)))
    (pow_bounded_complexity_framework (vgt_eval_wgt (ν := ν) hW) (𝒜.W.natDegree - j - 1))
  refine mono_valuation_growth_transfer (le_of_eq ?_) h
  have hj := j.isLt
  calc _ = (1 + (𝒜.W.natDegree - j - 1)) * (4 * b + 1) := by ring
    _ = _ := by rw [show 1 + (𝒜.W.natDegree - j - 1) = 𝒜.W.natDegree - j by omega]

theorem weighted_coefficient_height_bound {b : ℕ} (hW : bounded_univariate_poly_of_mv b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    main_estimates_and_descent (𝒜.W.natDegree * (4 * b + 1)) (hasse_coefficient 𝒜 j * renamed_derivative 𝒜 ^ (j : ℕ)) := by
  refine mono_valuation_growth_transfer (le_of_eq ?_) (product_degree_bound_homogenization_degree_bounds_2 (coefficient_height_bound_valuation_growth_transfer 𝒜 hW j) (pow_bounded_complexity_framework (vgt_class_W_element 𝒜 hW) j))
  have hj := j.isLt
  rw [← add_mul, Nat.sub_add_cancel hj.le]

theorem composed_polynomial_height_bound {b Y A : ℕ} (hτ : main_estimates_and_descent b τ) (hy : ∀ j, main_estimates_and_descent Y (hasse_coefficient 𝒜 j * renamed_derivative 𝒜 ^ (j : ℕ)))
    (hw : main_estimates_and_descent A (renamed_derivative 𝒜)) :
    main_estimates_and_descent (b + b * Y + b * (𝒜.W.natDegree * A) + (b + 1)) (homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ) := by
  have hm : (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree ≤ b := aeval_natDegree_le_b _ hτ
  have h := vgt_sum_finite (Finset.range ((auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree + 1))
    (fun k => (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).coeff k * (renamed_derivative 𝒜 ^ 𝒜.W.natDegree) ^ ((auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree - k))
    (k := b + b * Y + b * (𝒜.W.natDegree * A)) fun k _ => by
      refine mono_valuation_growth_transfer ?_ (product_degree_bound_homogenization_degree_bounds_2 (aeval_coeff_height_bound hτ hy k) (pow_bounded_complexity_framework (pow_bounded_complexity_framework hw _) _))
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ k).trans hm)) _
  rw [Finset.card_range] at h
  exact mono_valuation_growth_transfer (by omega) h

theorem product_height_bound_valuation_growth_transfer {b : ℕ} (hβ : ∀ f, bounded_univariate_poly_of_mv b (𝒜.β f)) (s : Finset φ) :
    main_estimates_and_descent (s.card * (4 * b + 1)) (∏ f ∈ s, polynomial_specialization_2 (𝒜.β f)) := by
  have h := mv_poly_degree_prod s (fun f => polynomial_specialization_2 (𝒜.β f)) (fun _ => 4 * b + 1) fun f _ => vgt_eval_wgt (hβ f)
  simpa using h

theorem growth_bound_square (g : ℕ) :
    g + (2 * g + 1) * (4 * g + 1) + g * (4 * g + 1) + (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) +
      (4 * g + 1) + g * (4 * g + 1) ≤ 32 * (g + 1) ^ 3 := by
  nlinarith [Nat.zero_le g, Nat.zero_le (g * g), Nat.zero_le (g * g * g)]

variable [Fintype φ]

theorem height_bound_main_construction {g : ℕ} (hg : M + card φ ≤ g) (hS : is_good_parameter g 𝒜) (hτ : main_estimates_and_descent g τ) :
    is_good_parameter (32 * (g + 1) ^ 3) (lift_to_extended_index 𝒜 M τ) := by
  have hN : 𝒜.W.natDegree ≤ g := hS.2.1.1
  have hex : finsupp_from_fin_function 𝒜 M ≤ 2 * g + 1 := by unfold finsupp_from_fin_function; omega
  have hw := vgt_class_W_element 𝒜 hS.2.1
  have hD : main_estimates_and_descent g (hom_to_matroid γ σ ν 𝒜.D) := variable_split_preserves_bound hS.1
  have hW : ∀ e ≤ finsupp_from_fin_function 𝒜 M, main_estimates_and_descent ((2 * g + 1) * (4 * g + 1)) (renamed_derivative 𝒜 ^ e) := fun e he =>
    mono_valuation_growth_transfer (Nat.mul_le_mul_right _ (he.trans hex)) (pow_bounded_complexity_framework hw e)
  have hB : ∀ s : Finset φ, main_estimates_and_descent (g * (4 * g + 1)) (∏ f ∈ s, polynomial_specialization_2 (𝒜.β f)) := fun s => by
    refine mono_valuation_growth_transfer (Nat.mul_le_mul_right _ ?_) (product_height_bound_valuation_growth_transfer 𝒜 hS.2.2.2 s)
    have := Finset.card_le_univ s
    omega
  have hT : main_estimates_and_descent (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) (homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ) := by
    refine mono_valuation_growth_transfer ?_ (composed_polynomial_height_bound 𝒜 τ hτ (weighted_coefficient_height_bound 𝒜 hS.2.1) hw)
    have h1 : 𝒜.W.natDegree * (4 * g + 1) ≤ g * (4 * g + 1) := Nat.mul_le_mul_right _ hN
    have h2 := Nat.mul_le_mul_left g h1
    omega
  have hU : main_estimates_and_descent (g * (g * (4 * g + 1))) ((renamed_derivative 𝒜 ^ 𝒜.W.natDegree) ^ (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree) := by
    refine mono_valuation_growth_transfer ?_ (pow_bounded_complexity_framework (pow_bounded_complexity_framework hw _) _)
    have hm : (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree ≤ g := aeval_natDegree_le_b _ hτ
    exact Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hN)
  have hV : ∀ j ≤ M, main_estimates_and_descent (g * (4 * g + 1)) ((-polynomial_specialization_2 𝒜.W) ^ j) := fun j hj => by
    refine mono_valuation_growth_transfer (Nat.mul_le_mul_right _ ?_) (pow_bounded_complexity_framework (degree_neg_height_degree_bounds_2 (vgt_eval_wgt hS.2.1)) j)
    omega
  have hC : ∀ j, main_estimates_and_descent (g * (4 * g + 1)) (hasse_coefficient 𝒜 j) := fun j => by
    refine mono_valuation_growth_transfer (Nat.mul_le_mul_right _ ?_) (coefficient_height_bound_valuation_growth_transfer 𝒜 hS.2.1 j)
    omega
  refine wgt_class_monotone (growth_bound_square g) ⟨?_, wgt_X (by omega), fun f w => wgt_C_of_vgt ?_,
    fun f => wgt_C_of_vgt ?_⟩
  · refine mono_valuation_growth_transfer ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 hD (hW _ le_rfl)) (hB _)) hT)
    omega
  · rcases w with j | ⟨_ | i, j⟩ | u
    · refine mono_valuation_growth_transfer ?_
        (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 hD (hW _ (Nat.sub_le _ _))) (hB _)) hT) (hC j))
      omega
    · refine mono_valuation_growth_transfer ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 hD
        (hW _ (Nat.sub_le _ _))) (hB _)) hT) (vgt_eval_hasseDeriv_wgt (hS.2.2.2 f) j))
        (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine mono_valuation_growth_transfer ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (hW _ (Nat.sub_le _ _))
        (hB _)) hT) (vgt_eval_hasseDeriv_wgt (hS.2.2.1 f i) j)) (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine mono_valuation_growth_transfer ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 hD (hW _ le_rfl)) (hB _)) hU)
      omega
  · refine mono_valuation_growth_transfer ?_
      (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (hW _ le_rfl) (hB _)) hT) (vgt_eval_wgt (hS.2.2.2 f)))
    omega


theorem lift_growth_bound_valuation_growth_transfer {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 32 * (g + 1) ^ 3 ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.lower_tail_sup g) (by norm_num)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have h32 : 32 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.thousand_le_double_iterate g)) (by norm_num)
  have hp : (g + 1) ^ 3 ≤ G^[3] g := hG.two_pow_q_le_C h1 h3
  exact hL.le (hG.entropy_subadditive h32 hp) (by norm_num)

end valuation_growth_transfer

theorem lift_preservation_main_conclusion : valuation_growth_transfer := by
  intro G G' hL γ σ ν ζ φ _ _ 𝒜 M g τ hg hS hτ
  exact ⟨polynomial_unit_cancellation.lift_to_extended_index 𝒜 M τ, valuation_growth_transfer.wgt_class_monotone (valuation_growth_transfer.lift_growth_bound_valuation_growth_transfer hL g)
    (valuation_growth_transfer.height_bound_main_construction 𝒜 M τ (by omega) hS hτ), polynomial_unit_cancellation.weierstrass_preparation_trivial 𝒜 M τ⟩

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
