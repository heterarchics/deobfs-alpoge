import Proofs.height_bound_conjectures_lattice
import Proofs.transcendence_height_approximation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open MvPolynomial NumberField Filter
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)

theorem eventually_property_derivation_evaluation_and_height_bounds {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, ∀ g', g ≤ g' → main_estimates_and_descent g' P :=
  (eventually_ge_atTop (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs)).mono fun _ h _ h' =>
    ⟨((Nat.le_add_right _ _).trans h).trans h', (((Nat.le_add_left _ _).trans h).trans h').trans Nat.lt_two_pow_self.le⟩

theorem finite_set_property {σ : Type} [Fintype σ] (e : ℕ) : {H : MvPolynomial σ ℤ | H ≠ 0 ∧ main_estimates_and_descent e H}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := fun H (μ : σ → Fin (e + 1)) => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℕ) : ℤ) (2 ^ e : ℕ)) (fun H h μ _ => ?_) (fun H h H' h' q => ?_)
    (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · generalize (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) = s
    have : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans h.2.2
      · simp [notMem_support_iff.1 hs]
    constructor <;> omega
  · ext s
    by_cases hs : ∀ i, s i ≤ e
    · have a := congrFun q fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
      simpa using a
    · have z : ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e → P.coeff s = 0 := fun P d => notMem_support_iff.1 fun m =>
        hs fun i => ((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree P i)).trans d
      rw [z H h.2.1, z H' h'.2.1]

theorem pderiv_aeval_sum_identity {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

theorem conditional_valuation_height_approximation {E : ℕ → ℕ} (h : bounded_height_framework.number_field_height.polynomial_height_and_nat_abs_sum E) : adjoin_singleton_over_rat := by
  intro σ ν _ _ _ _ ρ ε ε0
  classical
  obtain ⟨g, ⟨g1, g2⟩, ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩, integer_null_vector_existence_result, existence_bound_lie_auxiliary⟩ := (((eventually_all.2 fun i => eventually_property_derivation_evaluation_and_height_bounds (ρ i)).and
    (eventually_all.2 fun l : σ ⊕ ν => eventually_property_derivation_evaluation_and_height_bounds (X l))).and (((eventually_all.2 fun l : σ ⊕ ν => eventually_property_derivation_evaluation_and_height_bounds (1 + X l)).and
    (eventually_property_derivation_evaluation_and_height_bounds (σ := σ ⊕ ν) 1)).and ((eventually_ge_atTop (Fintype.card (σ ⊕ ν) + Fintype.card ((σ ⊕ ν) × Fin 3))).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds ε0))))).exists
  refine ⟨_, E g * (3 * (E g).factorial), finite_set_property (E g), fun a => a.1 rfl, fun F _ _ x v hT => ?_⟩
  refine (h g σ ν ((σ ⊕ ν) × Fin 3) ρ (fun k => ![X k.1, 1 + X k.1, if x k.1 = 0 then 1 else 1 + X k.1] k.2)
    (fun k => ![1, 1, if x k.1 = 0 then 1 else X k.1] k.2) integer_null_vector_existence_result
    (fun i => g1 i _ (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) ?_ F x v (fun k => triple_y_one_one_y_inv (x k.1) k.2)
    (fun s k => v s k.1 * finite_dimensional_join (x k.1) k.2) hT ?_ ?_).imp (fun ⟨H, a, b, c⟩ => ⟨H, ⟨a, b⟩, c⟩) fun a A B A1 germ_valuation_axioms =>
      (a A B A1 germ_valuation_axioms).trans (add_le_add (mul_le_mul_of_nonneg_right existence_bound_lie_auxiliary (Finset.sum_nonneg fun _ _ =>
        Height.zero_le_logHeight₁ _)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · rintro ⟨l, i⟩
    fin_cases i
    · exact ⟨g2 l g le_rfl, analytic_zeta_polynomial_dependence_result g le_rfl⟩
    · exact ⟨eta2_over_eta3_cubed l g le_rfl, analytic_zeta_polynomial_dependence_result g le_rfl⟩
    · change main_estimates_and_descent g (if _ then _ else _) ∧ main_estimates_and_descent g (if _ then _ else _)
      split_ifs
      exacts [⟨analytic_zeta_polynomial_dependence_result g le_rfl, analytic_zeta_polynomial_dependence_result g le_rfl⟩, ⟨eta2_over_eta3_cubed l g le_rfl, g2 l g le_rfl⟩]
  · rintro ⟨l, i⟩
    fin_cases i
    · simp [triple_y_one_one_y_inv]
    · simp [triple_y_one_one_y_inv]
    · by_cases z : x l = 0
      · simp [triple_y_one_one_y_inv, z]
      · simp [triple_y_one_one_y_inv, z, mul_add, add_comm]
  · rintro s ⟨l, i⟩
    fin_cases i
    · simpa [finite_dimensional_join, -pderiv_X] using (pderiv_aeval_sum_identity x (v s) l 1).symm
    · simpa [finite_dimensional_join, -pderiv_X] using (pderiv_aeval_sum_identity x (v s) l 1).symm
    · by_cases z : x l = 0
      · simp [finite_dimensional_join, z]
      · refine Eq.trans ?_ ((pderiv_aeval_sum_identity x (v s) l (-(x l)⁻¹)).symm.trans (Finset.sum_congr rfl fun k _ => ?_))
        · simp [finite_dimensional_join, z]; field_simp
        · simp [triple_y_one_one_y_inv, z, -pderiv_X, mul_add]
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ F := Nat.one_le_cast.2 Module.finrank_pos
    have p_adic_prime_nonzero : 0 ≤ Real.log |(discr F : ℝ)| / Module.finrank ℚ F :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (by linarith)
    have f1 : (1 : ℝ) ≤ (E g).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) (E g)
    rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))
      (show (0 : ℝ) ≤ Module.finrank ℚ F * (E g).factorial by positivity)
    rw [bounded_height_framework.algebraic_number_theory_minkowski.height_error_bound, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change _ + Real.log |(discr F : ℝ)| / Module.finrank ℚ F ≤ _
    nlinarith

theorem adjoin_singleton_over_rat_holds : adjoin_singleton_over_rat :=
  conditional_valuation_height_approximation (bounded_height_framework.number_field_height.conjecture_A_instance bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.degree_function_properties_hold _ bounded_height_framework.number_field_height.is_height_bound_conjectures_and_lattice_reduction_2)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
