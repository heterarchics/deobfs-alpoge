module
public import Proofs.derivative_height_bound
import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

section Norm

variable {σ : Type}

private def polynomial_coefficient_norm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : polynomial_coefficient_norm P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (P + Q) ≤ polynomial_coefficient_norm P + polynomial_coefficient_norm Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (support_add (p := P) (q := Q)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem sum_le_algebraic_independence_bounding {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, polynomial_coefficient_norm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_coefficient_norm]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private theorem nat_degree_monomial_eq_nat_abs_coeff (m : σ →₀ ℕ) (c : ℤ) : polynomial_coefficient_norm (monomial m c) = c.natAbs := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors support_monomial_subset, Finset.sum_singleton]
  simp

private theorem component_le_degree (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  rw [Finsupp.sum]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem finsupp_remove_single_degree_decrements {m : σ →₀ ℕ} {i : σ} (hi : m i ≠ 0) :
    ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
  have h : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem pderiv_degree_and_natAbs_bound (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧
      polynomial_coefficient_norm (pderiv i P) ≤ polynomial_coefficient_norm P * P.totalDegree := by
  classical
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases hi : m i = 0
    · simp [hi]
    · have h1 := finsupp_remove_single_degree_decrements hi
      have h2 := le_totalDegree hm
      by_cases hc : P.coeff m * (m i : ℤ) = 0
      · simp [hc]
      · rw [totalDegree_monomial _ hc]
        omega
  · refine (sum_le_algebraic_independence_bounding _ _).trans ?_
    calc ∑ m ∈ P.support, polynomial_coefficient_norm (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [nat_degree_monomial_eq_nat_abs_coeff, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((component_le_degree m i).trans (le_totalDegree hm))
      _ = polynomial_coefficient_norm P * P.totalDegree := by rw [polynomial_coefficient_norm, Finset.sum_mul]

private theorem iterated_derivative_degree_bound (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      polynomial_coefficient_norm ((pderiv i)^[j] P) ≤ polynomial_coefficient_norm P * P.totalDegree ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := pderiv_degree_and_natAbs_bound i ((pderiv i)^[j] P)
    refine ⟨by omega, h2.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih.2 (ih.1.trans (Nat.sub_le _ _))

end Norm

section Root

variable {τ K : Type} [Field K]

private def aeval_option_to_polynomial_alg_hom (y : τ → K) : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial K :=
  aeval fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)

private theorem derivative_commutes_with_eval_hom (y : τ → K) (P : MvPolynomial (Option τ) ℤ) :
    Polynomial.derivative (aeval_option_to_polynomial_alg_hom y P) = aeval_option_to_polynomial_alg_hom y (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_option_to_polynomial_alg_hom]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [aeval_option_to_polynomial_alg_hom, Derivation.leibniz, hp] at * <;> ring

private theorem eval_eq_aeval_option_elim (y : τ → K) (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (aeval_option_to_polynomial_alg_hom y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_option_to_polynomial_alg_hom]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [aeval_option_to_polynomial_alg_hom, hp] at *

private theorem eval_hom_injective_of_alg_independent [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (aeval_option_to_polynomial_alg_hom y) := by
  have h : aeval_option_to_polynomial_alg_hom y = (Polynomial.mapAlgHom (aeval y)).comp (optionEquivLeft ℤ τ).toAlgHom := by
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o <;> simp [aeval_option_to_polynomial_alg_hom, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h, AlgHom.coe_comp, Polynomial.coe_mapAlgHom]
  refine (Polynomial.map_injective _ fun p q hpq => ?_).comp (optionEquivLeft ℤ τ).injective
  refine map_injective _ (algebraMap ℤ ℚ).injective_int (hy ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

private theorem iterated_derivative_commutes_with_eval_hom (y : τ → K) (P : MvPolynomial (Option τ) ℤ)
    (j : ℕ) : Polynomial.derivative^[j] (aeval_option_to_polynomial_alg_hom y P) = aeval_option_to_polynomial_alg_hom y ((pderiv none)^[j] P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      derivative_commutes_with_eval_hom]

private theorem exists_nonvanishing_derivative_polynomial_number_field_approximation_and_witt_vectors [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (hx : bounded_dependence_with_constant g y x) :
    ∃ R : MvPolynomial (Option τ) ℤ, main_estimates_and_descent ((g + 1) ^ 2) R ∧
      aeval (fun o : Option τ => o.elim x y) R = 0 ∧
      aeval (fun o : Option τ => o.elim x y) (pderiv none R) ≠ 0 := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_remaining_11⟩ := hx
  set q := aeval_option_to_polynomial_alg_hom y H
  have hq : q ≠ 0 := fun h => h_alg_indep_apply (eval_hom_injective_of_alg_independent hy (h.trans (map_zero _).symm))
  have tower_growth_result : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[j] H) := fun j => by
    rw [iterated_derivative_commutes_with_eval_hom, eval_eq_aeval_option_elim]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, eval_eq_aeval_option_elim]; exact h_remaining_11)
  have h_valuation_prop_3 : aeval (fun o : Option τ => o.elim x y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← tower_growth_result, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨total_coeff_degree, hnorm⟩ := iterated_derivative_degree_bound none H (m - 1)
  have filter_eval_clear_denominator : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := h_second_component_11.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at h_valuation_prop_3
    exact h_valuation_prop_3 rfl
  have hsize : g + g * g ≤ (g + 1) ^ 2 := by nlinarith
  have hg2 : g ≤ (g + 1) ^ 2 := by nlinarith
  refine ⟨(pderiv none)^[m - 1] H, ⟨total_coeff_degree.trans ((Nat.sub_le _ _).trans (h_second_component_11.1.trans hg2)), ?_⟩, ?_,
    by rwa [← hsucc]⟩
  · change polynomial_coefficient_norm _ ≤ _
    calc polynomial_coefficient_norm ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul h_second_component_11.2 ?_)
          exact (Nat.pow_le_pow_left h_second_component_11.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ ((g + 1) ^ 2) := Nat.pow_le_pow_right (by omega) hsize
  · rw [← tower_growth_result]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end Root

section Laws

variable {σ : Type}

private theorem integrality_degree_monotone_polynomial_homogenization_lift {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem one_has_property (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, hC, -⟩ := bounded_poly_closure_properties_holds σ σ g g 0 0
  simpa using hC 1 (by simp [Nat.one_le_two_pow])

private theorem zero_has_property (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

private theorem degree_neg_height_degree_bounds_2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) := by
  obtain ⟨-, -, -, -, hneg, -⟩ := bounded_poly_closure_properties_holds σ σ g g P P
  exact hneg hP

private theorem degree_add_height_degree_bounds_2 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (g + 1) (P + Q) := by
  obtain ⟨-, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := bounded_poly_closure_properties_holds σ σ g g P Q
  exact bound_add_diophantine_approximation_bounds_7 hP hQ

private theorem product_degree_bound_homogenization_degree_bounds_2 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := bounded_poly_closure_properties_holds σ σ g g' P Q
  exact hmul hP hQ

private theorem degree_pderiv {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (i : σ) :
    main_estimates_and_descent (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := bounded_poly_closure_properties_holds σ σ g g P P
  exact hpd hP i

private theorem degree_bound_rename_injective {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (f : σ → τ) : main_estimates_and_descent g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_8, -⟩ := bounded_poly_closure_properties_holds σ τ g g P P
  exact h_aeval_eq_8 hP f

private theorem height_finset_sum_prod_number_field_approximation_and_witt_vectors {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) ∧ main_estimates_and_descent (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, homogeneous_submodule_as_span, -⟩ := bounded_poly_closure_properties_holds σ ι g g 0 0
  exact homogeneous_submodule_as_span s f hf

private theorem height_matrix_det_bound {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, main_estimates_and_descent g (M i j)) :
    main_estimates_and_descent (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, det_bound_divisibility, -⟩ := bounded_poly_closure_properties_holds σ ι g g 0 0
  exact det_bound_divisibility M hM

end Laws

section Chain

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

omit [DecidableEq ι] in
private theorem derivation_chain_rule_mvpolynomial (D : Derivation ℚ K K) (v : ι → K) (P : MvPolynomial ι ℤ) :
    D (aeval v P) = ∑ j, aeval v (pderiv j P) * D (v j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_mul, Finset.sum_add_distrib]
    have sieve_exists : ∑ j, aeval v p * aeval v ((Pi.single j 1 : ι → MvPolynomial ι ℤ) n) * D (v j) =
        aeval v p * D (v n) := by
      rw [Finset.sum_eq_single n (fun j _ hj => by simp [Ne.symm hj])
        (fun h => absurd (Finset.mem_univ n) h)]
      simp
    rw [sieve_exists, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)

private def derivation_correction_sum (den num : ι → MvPolynomial ι ℤ) (A : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ b, pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b'

private theorem derivation_product_rule_number_field_approximation_and_witt_vectors (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) (A : MvPolynomial ι ℤ) :
    aeval x (∏ b, den b) * D (aeval x A) = aeval x (derivation_correction_sum den num A) := by
  rw [derivation_chain_rule_mvpolynomial, Finset.mul_sum, derivation_correction_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hΔ : aeval x (∏ b, den b) =
      aeval x (den b) * ∏ b' ∈ Finset.univ.erase b, aeval x (den b') := by
    rw [map_prod]
    exact (Finset.mul_prod_erase _ (fun b => aeval x (den b)) (Finset.mem_univ b)).symm
  rw [hΔ, map_mul, map_mul, map_prod, ← hden b]
  ring

private theorem derivation_quotient_rule_number_field_approximation_and_witt_vectors (x : ι → K) (D : Derivation ℚ K K) (den num : ι → MvPolynomial ι ℤ)
    (hden : ∀ b, aeval x (den b) * D (x b) = aeval x (num b)) {A B : MvPolynomial ι ℤ} {u : K}
    (hu : aeval x B * u = aeval x A) :
    aeval x (B * B * ∏ b, den b) * D u =
      aeval x (B * derivation_correction_sum den num A - A * derivation_correction_sum den num B) := by
  have h1 := derivation_product_rule_number_field_approximation_and_witt_vectors x D den num hden A
  have h2 := derivation_product_rule_number_field_approximation_and_witt_vectors x D den num hden B
  have hl : D (aeval x A) = aeval x B * D u + u * D (aeval x B) := by
    rw [← hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [map_sub, map_mul, map_mul, map_mul, map_mul]
  linear_combination aeval x B * h1 - aeval x A * h2 -
    aeval x B * aeval x (∏ b, den b) * hl - aeval x (∏ b, den b) * D (aeval x B) * hu

private theorem correction_sum_height_bound {den num : ι → MvPolynomial ι ℤ} {A : MvPolynomial ι ℤ}
    {h s c : ℕ} (hc : Fintype.card ι ≤ c) (hden : ∀ b, main_estimates_and_descent s (den b))
    (hnum : ∀ b, main_estimates_and_descent s (num b)) (hA : main_estimates_and_descent h A) :
    main_estimates_and_descent (2 * h + s + c * s + c) (derivation_correction_sum den num A) := by
  have log_height_bound_2 : ∀ b ∈ (Finset.univ : Finset ι),
      main_estimates_and_descent (2 * h + s + c * s) (pderiv b A * num b * ∏ b' ∈ Finset.univ.erase b, den b') := by
    intro b _
    have hp := (height_finset_sum_prod_number_field_approximation_and_witt_vectors (Finset.univ.erase b) den fun b' _ => hden b').2
    have hcard : (Finset.univ.erase b).card ≤ c := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]; omega
    refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (degree_pderiv hA b) (hnum b)) hp)
    have := Nat.mul_le_mul_right s hcard
    omega
  have hsum := (height_finset_sum_prod_number_field_approximation_and_witt_vectors _ _ log_height_bound_2).1
  refine integrality_degree_monotone_polynomial_homogenization_lift ?_ hsum
  rw [Finset.card_univ]
  omega

end Chain

private theorem exponential_bound_via_relation {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G') (g : ℕ) :
    (g + 2) ^ 100 ≤ G' g := by
  obtain ⟨⟨-, hG⟩, is_match_at⟩ := hS
  have reduce_polynomial_identity_to_S : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold tower_growth_function_number_field_approximation_and_witt_vectors
      calc b ≤ a + b + 2 := by omega
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _) (hG b)
  have homogeneous_component_id : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact reduce_polynomial_identity_to_S _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (is_match_at g)
    rw [Function.iterate_succ_apply]
    exact homogeneous_component_id 8 (G g)
  have h2 : (g + 2) ^ 100 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    calc (g + 2) ^ 100 ≤ (g + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            ((show 100 = 10 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_left (by omega) 2))
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact h2.trans ((hG g).trans h1)

private theorem good_seq_iterated_bound (g c : ℕ) (hc : c ≤ g + 1) :
    let W := 4 * g + 2 + 2 * (g + 1) ^ 2 + c * (2 * (g + 1) ^ 2) + c
    W + c * (W + c) ≤ (g + 2) ^ 100 := by
  intro W
  have hs : c * (2 * (g + 1) ^ 2) ≤ 2 * (g + 2) ^ 3 := by
    calc c * (2 * (g + 1) ^ 2) ≤ (g + 2) * (2 * (g + 2) ^ 2) := by
          apply Nat.mul_le_mul (by omega)
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2 * (g + 2) ^ 3 := by ring
  have pfaffian_as_determinant_of_submatrix : 2 * (g + 1) ^ 2 ≤ 2 * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hN : 2 ≤ g + 2 := by omega
  have hN2 : (g + 2) * 2 ≤ (g + 2) ^ 2 := by nlinarith
  have h_scaled_bound_7 : (g + 2) ^ 2 * 2 ≤ (g + 2) ^ 3 := by nlinarith
  have hW : W ≤ 7 * (g + 2) ^ 3 := by
    simp only [W]; nlinarith
  have s_comp_c_eq : c * (W + c) ≤ (g + 2) * (8 * (g + 2) ^ 3) := by
    apply Nat.mul_le_mul (by omega); nlinarith
  have h4 : (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 8 := by
    have : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left hN _
    calc (g + 2) ^ 4 * 16 ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_left _ this
      _ = (g + 2) ^ 8 := by ring
  have z_sub_x_ne_zero : (g + 2) ^ 8 ≤ (g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
  have hA : W + c * (W + c) ≤ (g + 2) ^ 4 * 16 := by
    have e1 : (g + 2) * (8 * (g + 2) ^ 3) = 8 * (g + 2) ^ 4 := by ring
    have e2 : 7 * (g + 2) ^ 3 ≤ 7 * (g + 2) ^ 4 := by
      have : (g + 2) ^ 3 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  omega

theorem auxiliary_polynomial_vanishing_from_jacobian_lift : induction_scheme_wrapper_number_field_approximation_and_witt_vectors nondeg_jacobian_and_lift := by
  intro a G G' hS g P T hP
  have h_det_norm_lower_bound := exponential_bound_via_relation hS g
  obtain ⟨hMr, hind, halg, -⟩ := hP
  have hR : ∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, main_estimates_and_descent ((g + 1) ^ 2) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0 :=
    fun b => exists_nonvanishing_derivative_polynomial_number_field_approximation_and_witt_vectors hind (halg b)
  refine ⟨hR, fun hD => ?_⟩
  choose R hRb r_nonneg hR1 using hR
  have complex_sign_to_zmod2 : ∀ b (Q : MvPolynomial (Option (Fin P.n)) ℤ),
      aeval P.x (rename (fun o : Option (Fin P.n) => o.elim b T) Q) =
        aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) Q := by
    intro b Q
    have hcomp : P.x ∘ (fun o : Option (Fin P.n) => o.elim b T) =
        fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T) := by
      funext o
      cases o <;> rfl
    rw [aeval_rename, hcomp]
  set den : Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun b => rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv none (R b)) with rename_eq_x
  set num : Fin P.n → Fin (P.M + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun j b => -rename (fun o : Option (Fin P.n) => o.elim b T) (pderiv (some j) (R b))
    with h_with
  have h_denom_witness : ∀ b, aeval P.x (den b) ≠ 0 := fun b => by
    simp only [rename_eq_x]
    rw [complex_sign_to_zmod2]
    exact hR1 b
  have h_ne_zero_right : aeval P.x (∏ b, den b) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => h_denom_witness b
  have hdx : ∀ j b, aeval P.x (den b) * P.shift_deriv j (P.x b) = aeval P.x (num j b) := by
    intro j b
    simp only [rename_eq_x, h_with, map_neg, complex_sign_to_zmod2]
    have h := derivation_chain_rule_mvpolynomial (P.shift_deriv j)
      (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (R b)
    have hD' : ∀ i, P.shift_deriv j (P.x (T i)) = if i = j then 1 else 0 := fun i => hD i j
    rw [r_nonneg b, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, hD', mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    linear_combination -h
  have hs : ∀ j b, main_estimates_and_descent (2 * (g + 1) ^ 2) (den b) ∧ main_estimates_and_descent (2 * (g + 1) ^ 2) (num j b) :=
    fun j b => ⟨degree_bound_rename_injective (degree_pderiv (hRb b) _) _,
      degree_neg_height_degree_bounds_2 (degree_bound_rename_injective (degree_pderiv (hRb b) _) _)⟩
  have hn : P.n ≤ P.M + 1 := by
    have hinj : Function.Injective T := fun i i' h => hind.injective (by simp [h])
    simpa using Fintype.card_le_of_injective T hinj
  have log_height_upper_bound_height_bounds_and_monotonicity := good_seq_iterated_bound g (P.M + 1) (by omega)
  simp only at log_height_upper_bound_height_bounds_and_monotonicity
  have hderiv : ∀ (u : P.K) (j : Fin P.n) (A B : MvPolynomial (Fin (P.M + 1)) ℤ),
      main_estimates_and_descent g A → main_estimates_and_descent g B → aeval P.x B * u = aeval P.x A →
      main_estimates_and_descent (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * derivation_correction_sum den (num j) A - A * derivation_correction_sum den (num j) B) ∧
      main_estimates_and_descent (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1))
        (B * B * ∏ b, den b) ∧
      aeval P.x (B * B * ∏ b, den b) * P.shift_deriv j u =
        aeval P.x (B * derivation_correction_sum den (num j) A - A * derivation_correction_sum den (num j) B) := by
    intro u j A B hA hB hu
    have hermitian_matrix_eq := correction_sum_height_bound (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hA
    have h_nonvanishing_2 := correction_sum_height_bound (den := den) (num := num j) (c := P.M + 1) (by simp)
      (fun b => (hs j b).1) (fun b => (hs j b).2) hB
    have hΔ := (height_finset_sum_prod_number_field_approximation_and_witt_vectors Finset.univ den fun b _ => (hs j b).1).2
    rw [Finset.card_univ, Fintype.card_fin] at hΔ
    have hsub := degree_add_height_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 hB hermitian_matrix_eq) (degree_neg_height_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 hA h_nonvanishing_2))
    rw [← sub_eq_add_neg] at hsub
    refine ⟨integrality_degree_monotone_polynomial_homogenization_lift ?_ hsub, integrality_degree_monotone_polynomial_homogenization_lift ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 hB hB) hΔ),
      derivation_quotient_rule_number_field_approximation_and_witt_vectors P.x (P.shift_deriv j) den (num j) (hdx j) hu⟩
    · omega
    · omega
  refine ⟨fun u j hu => ?_, fun u hu => ?_⟩
  · obtain ⟨A, B, hA, hB, hB0, h_bounded_3⟩ := hu
    obtain ⟨hN, h_clearable_product, heq⟩ := hderiv u j A B hA hB h_bounded_3
    refine ⟨_, _, integrality_degree_monotone_polynomial_homogenization_lift ?_ hN, integrality_degree_monotone_polynomial_homogenization_lift ?_ h_clearable_product, ?_, heq⟩
    · omega
    · omega
    · simp only [map_mul]
      exact mul_ne_zero (mul_ne_zero hB0 hB0) h_ne_zero_right
  · choose A B hA hB hB0 h_bounded_3 using hu
    by_cases hz : ∃ i, aeval P.x (A i) = 0
    · obtain ⟨i, hi⟩ := hz
      have hu0 : u i = 0 := by
        have := h_bounded_3 i
        rw [hi] at this
        exact (mul_eq_zero.mp this).resolve_left (hB0 i)
      have hL : P.determinant_ratio u = 0 := by
        unfold Pair.determinant_ratio
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hu0]
      rw [hL]
      exact ⟨0, 1, zero_has_property _, one_has_property _, by simp, by simp⟩
    · push Not at hz
      set N : Matrix (Fin P.n) (Fin P.n) (MvPolynomial (Fin (P.M + 1)) ℤ) :=
        Matrix.of fun i j => B i * derivation_correction_sum den (num j) (A i) - A i * derivation_correction_sum den (num j) (B i)
        with h_n_def
      set q : Fin P.n → MvPolynomial (Fin (P.M + 1)) ℤ := fun i => B i * (∏ b, den b) * A i
        with h_def_q
      have zero_character_bounded_denominator : ∀ i, aeval P.x (q i) ≠ 0 := fun i => by
        simp only [h_def_q, map_mul]
        exact mul_ne_zero (mul_ne_zero (hB0 i) h_ne_zero_right) (hz i)
      have hentry : ∀ i j, P.shift_deriv j (u i) / u i = (aeval P.x (q i))⁻¹ * aeval P.x (N i j) := by
        intro i j
        obtain ⟨-, -, h1⟩ := hderiv (u i) j (A i) (B i) (hA i) (hB i) (h_bounded_3 i)
        have hui : u i ≠ 0 := by
          intro h0
          apply hz i
          rw [← h_bounded_3 i, h0, mul_zero]
        have coeff_is_algebraic := h_bounded_3 i
        have hBi := hB0 i
        simp only [h_n_def, h_def_q, Matrix.of_apply, map_mul] at h1 ⊢
        rw [← h1, ← coeff_is_algebraic]
        field_simp
      have hL : P.determinant_ratio u =
          (∏ i, (aeval P.x (q i))⁻¹) * (N.map (aeval P.x)).det := by
        rw [← Matrix.det_mul_column]
        unfold Pair.determinant_ratio
        congr 1
        ext i j
        simp [hentry]
      refine ⟨N.det, ∏ i, q i, ?_, ?_, ?_, ?_⟩
      · have h_sc_reaches : ∀ i j, main_estimates_and_descent
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (N i j) :=
          fun i j => (hderiv (u i) j (A i) (B i) (hA i) (hB i) (h_bounded_3 i)).1
        refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (height_matrix_det_bound N h_sc_reaches)
        rw [Fintype.card_fin]
        have := Nat.mul_le_mul hn (Nat.add_le_add_left hn
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)))
        omega
      · have hqb : ∀ i ∈ (Finset.univ : Finset (Fin P.n)), main_estimates_and_descent
            (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (q i) := by
          intro i _
          have hΔ := (height_finset_sum_prod_number_field_approximation_and_witt_vectors Finset.univ den fun b _ =>
            (degree_bound_rename_injective (degree_pderiv (hRb b) none) _ :
              main_estimates_and_descent (2 * (g + 1) ^ 2) (den b))).2
          rw [Finset.card_univ, Fintype.card_fin] at hΔ
          refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (hB i) hΔ) (hA i))
          omega
        refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (height_finset_sum_prod_number_field_approximation_and_witt_vectors _ _ hqb).2
        rw [Finset.card_univ, Fintype.card_fin]
        have := Nat.mul_le_mul_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) hn
        have := Nat.mul_le_mul_left (P.M + 1) (Nat.le_add_right
          (4 * g + 2 + 2 * (g + 1) ^ 2 + (P.M + 1) * (2 * (g + 1) ^ 2) + (P.M + 1)) (P.M + 1))
        omega
      · rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => zero_character_bounded_denominator i
      · rw [hL, map_prod, AlgHom.map_det, ← mul_assoc, ← Finset.prod_mul_distrib,
          Finset.prod_eq_one (fun i _ => mul_inv_cancel₀ (zero_character_bounded_denominator i)), one_mul]
        rfl

end bounded_height_framework.V.four_distinct_indices
