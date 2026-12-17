module
public import Proofs.witt_vector_teichmuller_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.growth_lower_bounds
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.number_field_p_adic_transfer
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

theorem monotone_growth_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem grow_fun_quadratic_lower_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (b : ℕ) (h : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (monotone_growth_bound hG b) h

theorem iterate_growing_seq_sum_product_bound (hG : good_function_structure_probabilistic_independence_bounds G) {x y i j m b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i < m) (hj : j < m) : x + y ≤ G^[m] b ∧ x * y ≤ G^[m] b := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hx' := hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG b (Nat.lt_succ_iff.mp hi))
  have hy' := hy.trans (iterate_monotone_teichmuller_lift_construction_3 hG b (Nat.lt_succ_iff.mp hj))
  have h2 := grow_fun_quadratic_lower_bound hG (G^[m] b)
  rw [Function.iterate_succ_apply']
  constructor <;> nlinarith

end Bounds

section approximation_condition_weighted_triple_approximation
variable {ι : Type}

theorem mv_poly_coeff_sum_subadditive (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp [notMem_support_iff.mp ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      exact Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem nat_abs_sum_le_sum_nat_abs {κ : Type} (s : Finset κ) (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ i ∈ s, P i).support, ((∑ i ∈ s, P i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (P i).support, ((P i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mv_poly_coeff_sum_subadditive _ _).trans (Nat.add_le_add_left ih _)

theorem nat_abs_monomial_le_coeff (a : ι →₀ ℕ) (m : ℤ) :
    ∑ b ∈ (monomial a m).support, ((monomial a m).coeff b).natAbs ≤ m.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h
  · simp
  · simp

theorem nat_abs_rename_mul_X_pow_le (P : MvPolynomial ι ℤ) (k : ℕ) :
    ∑ a ∈ (rename some P * X none ^ k).support, ((rename some P * X none ^ k).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  have h : rename some P * X none ^ k =
      ∑ a ∈ P.support, monomial (Finsupp.mapDomain some a + Finsupp.single none k) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, rename_monomial, Finset.sum_mul, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one]
  rw [h]
  exact (nat_abs_sum_le_sum_nat_abs _ _).trans
    (Finset.sum_le_sum fun a _ => nat_abs_monomial_le_coeff _ _)

theorem degree_bound_preserved_under_rename_some {g : ℕ} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent g P) :
    main_estimates_and_descent g (rename some P) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, le_trans ?_ h.2⟩
  simpa using nat_abs_rename_mul_X_pow_le P 0

def eval_polynomial_as_mv (g : ℕ) (q : Polynomial (MvPolynomial ι ℤ)) : MvPolynomial (Option ι) ℤ :=
  ∑ k ∈ Finset.range (g + 1), rename some (q.coeff k) * X none ^ k

theorem eval_polynomial_doubles_degree_bound {g : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (h : bounded_univariate_poly_of_mv g q) :
    main_estimates_and_descent (2 * g) (eval_polynomial_as_mv g q) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), ?_⟩
  · have hk' : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (rename some (q.coeff k) * X none ^ k).totalDegree
        ≤ (rename some (q.coeff k)).totalDegree +
            (X (none : Option ι) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ g + k :=
          Nat.add_le_add ((totalDegree_rename_le _ _).trans (h.2 k).1) (by rw [totalDegree_X_pow])
      _ ≤ 2 * g := by omega
  · calc _ ≤ ∑ k ∈ Finset.range (g + 1),
          ∑ a ∈ (rename some (q.coeff k) * X none ^ k).support,
            ((rename some (q.coeff k) * X none ^ k).coeff a).natAbs := nat_abs_sum_le_sum_nat_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g :=
          Finset.sum_le_sum fun k _ => (nat_abs_rename_mul_X_pow_le _ _).trans (h.2 k).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

variable {γ F : Type} [Field F]

theorem aeval_rename_some_equals_derivation_eval (c : γ → F) (t : ι → F) (ϑ : F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (rename some P) = ring_hom_from_pq c t P := by
  rw [aeval_rename, aeval_eq_eval₂Hom, algebraMap_int_eq]
  rfl

theorem aeval_eval_polynomial_equals_split_hom_eval (c : γ → F) (t : ι → F) (ϑ : F) {g : ℕ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h : q.natDegree ≤ g) :
    aeval (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t)) (eval_polynomial_as_mv g q) =
      poly_eval_via_split_hom c t ϑ q := by
  rw [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h), eval_polynomial_as_mv, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_rename_some_equals_derivation_eval, aeval_X]
  rfl

end approximation_condition_weighted_triple_approximation
section section_main_5
variable {ι : Type}

theorem mono_algebraic_independence_bounding_2 {g g' : ℕ} {P : MvPolynomial ι ℤ} (hg : g ≤ g') (h : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem poly_of_mvpoly_bound_monotone {g g' : ℕ} {q : Polynomial (MvPolynomial ι ℤ)} (hg : g ≤ g')
    (h : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨h.1.trans hg, fun k => mono_algebraic_independence_bounding_2 hg (h.2 k)⟩

theorem algebra_bound_monotone {γ ζ φ : Type} {g g' : ℕ} {𝒜 : implicit_function_data_main_multivariable_approximation γ ι ζ φ} (hg : g ≤ g')
    (h : is_good_parameter g 𝒜) : is_good_parameter g' 𝒜 :=
  ⟨mono_algebraic_independence_bounding_2 hg h.1, poly_of_mvpoly_bound_monotone hg h.2.1, fun f i => poly_of_mvpoly_bound_monotone hg (h.2.2.1 f i),
    fun f => poly_of_mvpoly_bound_monotone hg (h.2.2.2 f)⟩

end section_main_5

theorem height_quotient_bound_iterate_coefficient_bounds {G : ℕ → ℕ} (quot : height_bound_from_witness G) {γ ι F : Type} [Fintype γ]
    [Fintype ι] [Field F] [NumberField F] {g : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) {D : MvPolynomial (γ ⊕ ι) ℤ}
    {q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_valuation_bound_5 : main_estimates_and_descent g D) (hq : bounded_univariate_poly_of_mv g q)
    {c : γ → F} {t : ι → F} {ϑ : F} (hc : ∀ j, ht (c j) ≤ g * J) (ht' : ∀ l, ht (t l) ≤ g * J)
    (h_threshold_pos : ht ϑ ≤ g * J) (hD : ring_hom_from_pq c t D ≠ 0) :
    ht (poly_eval_via_split_hom c t ϑ q / ring_hom_from_pq c t D) ≤
      ((G (2 * g) * (1 + card (Option (γ ⊕ ι)) * g) : ℕ) : ℝ) * J := by
  have hx : bounded_rational_expression (2 * g) (fun o : Option (γ ⊕ ι) => o.elim ϑ (Sum.elim c t))
      (poly_eval_via_split_hom c t ϑ q / ring_hom_from_pq c t D) := by
    refine ⟨eval_polynomial_as_mv g q, rename some D, eval_polynomial_doubles_degree_bound hq,
      mono_algebraic_independence_bounding_2 (by omega) (degree_bound_preserved_under_rename_some h_valuation_bound_5), ?_, ?_⟩
    · rwa [aeval_rename_some_equals_derivation_eval]
    · rw [aeval_rename_some_equals_derivation_eval, aeval_eval_polynomial_equals_split_hom_eval c t ϑ hq.1, mul_div_cancel₀ _ hD]
  have hsum : ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤
      card (Option (γ ⊕ ι)) * (g * J) := by
    calc ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t)) ≤ ∑ _o : Option (γ ⊕ ι), (g : ℝ) * J :=
          Finset.sum_le_sum fun o _ => by rcases o with _ | j | l; exacts [h_threshold_pos, hc j, ht' l]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_min_spec : (0 : ℝ) ≤ G (2 * g) := Nat.cast_nonneg _
  have cardinality_bound_2 : 0 ≤ (card (Option (γ ⊕ ι)) : ℝ) * g * (J - 1) := by
    have : (0 : ℝ) ≤ J - 1 := by linarith
    positivity
  calc ht (poly_eval_via_split_hom c t ϑ q / ring_hom_from_pq c t D)
      ≤ G (2 * g) * (1 + ∑ o : Option (γ ⊕ ι), ht (o.elim ϑ (Sum.elim c t))) := quot _ _ _ _ _ hx
    _ ≤ G (2 * g) * (1 + card (Option (γ ⊕ ι)) * (g * J)) := by gcongr
    _ ≤ G (2 * g) * ((1 + card (Option (γ ⊕ ι)) * g) * J) := by gcongr; nlinarith
    _ = _ := by push_cast; ring

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.growth_lower_bounds
