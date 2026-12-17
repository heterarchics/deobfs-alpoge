module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

section Norm

variable {σ : Type}

private def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (support_add (p := P) (q := Q)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem weight_sum_le_sum_weight_bounded_complexity_framework {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private theorem weight_of_monomial_bounded_complexity_framework (m : σ →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors support_monomial_subset, Finset.sum_singleton]
  simp

private theorem le_finsum_of_finsupp (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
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
      sum_abs_coeffs_bounded_complexity_framework (pderiv i P) ≤ sum_abs_coeffs_bounded_complexity_framework P * P.totalDegree := by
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
  · refine (weight_sum_le_sum_weight_bounded_complexity_framework _ _).trans ?_
    calc ∑ m ∈ P.support, sum_abs_coeffs_bounded_complexity_framework (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [weight_of_monomial_bounded_complexity_framework, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((le_finsum_of_finsupp m i).trans (le_totalDegree hm))
      _ = sum_abs_coeffs_bounded_complexity_framework P * P.totalDegree := by rw [sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul]

private theorem iterated_pderiv_degree_and_natAbs_bound (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      sum_abs_coeffs_bounded_complexity_framework ((pderiv i)^[j] P) ≤ sum_abs_coeffs_bounded_complexity_framework P * P.totalDegree ^ j := by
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

end Root

private theorem lift_growth_lower_bound_bounded_complexity_framework {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g + g * g ≤ G' g := by
  obtain ⟨⟨-, hG⟩, is_match_at⟩ := hL
  have reduce_polynomial_identity_to_S : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG b))
  have homogeneous_component_id : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact reduce_polynomial_identity_to_S _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (is_match_at g)
    rw [Function.iterate_succ_apply]
    exact homogeneous_component_id 98 (G g)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG g]

theorem lift_preserves_separating_polynomial : lift_preserves_prop_j_bounded_complexity_framework_3 := by
  intro G G' hL E g x ⟨H, h_alg_indep_apply, h_second_component_16, h_remaining_13⟩
  set q := aeval_option_to_polynomial_alg_hom E.y H
  have hq : q ≠ 0 := fun h => h_alg_indep_apply (eval_hom_injective_of_alg_independent E.indep (h.trans (map_zero _).symm))
  have tower_growth_result : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[j] H) := fun j => by
    rw [iterated_derivative_commutes_with_eval_hom, eval_eq_aeval_option_elim]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, eval_eq_aeval_option_elim]; exact h_remaining_13)
  have h_valuation_prop : aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← tower_growth_result, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨total_coeff_degree, hnorm⟩ := iterated_pderiv_degree_and_natAbs_bound none H (m - 1)
  have filter_eval_clear_denominator : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := h_second_component_16.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at h_valuation_prop
    exact h_valuation_prop rfl
  have hsize := lift_growth_lower_bound_bounded_complexity_framework hL g
  refine ⟨(pderiv none)^[m - 1] H, ⟨by have := h_second_component_16.1; omega, ?_⟩, ?_, by rwa [← hsucc]⟩
  · change sum_abs_coeffs_bounded_complexity_framework _ ≤ _
    calc sum_abs_coeffs_bounded_complexity_framework ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul h_second_component_16.2 ?_)
          exact (Nat.pow_le_pow_left h_second_component_16.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by omega) hsize
  · rw [← tower_growth_result]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
