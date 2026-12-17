module
public import Proofs.modular_form_slash_action

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 diophantine_approximation_height_bounds UpperHalfPlane Matrix CongruenceSubgroup MvPolynomial
open scoped MatrixGroups ModularForm Classical Manifold

namespace aeval_weighted_homogeneous_decomposition

def extended_weight_vector {ι : Type} (k : ι → ℕ) : ι ⊕ Fin 2 → ℕ := Sum.elim k ![4, 6]

noncomputable def extended_modular_form_values {ι : Type} (g : ι → ℍ → ℂ) (τ : ℍ) : ι ⊕ Fin 2 → ℂ :=
  Sum.elim (fun i => g i τ) ![ModularForm.E₄ τ, ModularForm.E₆ τ]

theorem aeval_component_formula {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (j : ι ⊕ Fin 2) (x : ℍ × ℂ) :
    generators_with_eisenstein k g j x = x.2 ^ extended_weight_vector k j * extended_modular_form_values g x.1 j := by
  rcases j with i | j
  · rfl
  · fin_cases j <;> rfl

theorem aeval_equals_eval_at_point {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (x : ℍ × ℂ) :
    aeval (generators_with_eisenstein k g) P x = eval (fun j => x.2 ^ extended_weight_vector k j * extended_modular_form_values g x.1 j) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, aeval_component_formula]

theorem weighted_homogeneous_eval_scaling_aeval_weighted_homogeneous_decomposition {σ : Type} [Fintype σ] (wt : σ → ℕ) {Q : MvPolynomial σ ℂ}
    {w : ℕ} (hQ : Q.IsWeightedHomogeneous wt w) (μ : ℂ) (v : σ → ℂ) :
    eval (fun j => μ ^ wt j * v j) Q = μ ^ w * eval v Q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight wt d = w := hQ (mem_support_iff.mp hd)
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul, mul_comm (wt _)]
  ring

theorem weighted_homogeneous_decomposition_aeval_weighted_homogeneous_decomposition {σ : Type} (wt : σ → ℕ) (P : MvPolynomial σ ℂ) :
    ∑ m ∈ Finset.range (weightedTotalDegree wt P + 1), weightedHomogeneousComponent wt m P = P := by
  conv_rhs => rw [← sum_weightedHomogeneousComponent wt P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hm ⊢
  by_contra h
  exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))


noncomputable def weighted_component_evaluation {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) (w : ℕ)
    (τ : ℍ) : ℂ :=
  eval (extended_modular_form_values g τ) (weightedHomogeneousComponent (extended_weight_vector k) w P)

theorem aeval_weighted_degree_expansion {ι : Type} [Fintype ι] (k : ι → ℕ) (g : ι → ℍ → ℂ)
    (P : MvPolynomial (ι ⊕ Fin 2) ℂ) (x : ℍ × ℂ) :
    aeval (generators_with_eisenstein k g) P x = ∑ w ∈ Finset.range (weightedTotalDegree (extended_weight_vector k) P + 1),
      x.2 ^ w * weighted_component_evaluation k g P w x.1 := by
  conv_lhs => rw [← weighted_homogeneous_decomposition_aeval_weighted_homogeneous_decomposition (extended_weight_vector k) P]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [aeval_equals_eval_at_point, weighted_homogeneous_eval_scaling_aeval_weighted_homogeneous_decomposition _
    (weightedHomogeneousComponent_isWeightedHomogeneous _ _)]
  rfl

theorem polynomial_coefficient_injection {W : ℕ} {a b : ℕ → ℂ}
    (h : ∀ μ : ℂ, ∑ w ∈ Finset.range (W + 1), μ ^ w * a w = ∑ w ∈ Finset.range (W + 1), μ ^ w * b w)
    {w : ℕ} (hw : w ≤ W) : a w = b w := by
  have hp : (∑ v ∈ Finset.range (W + 1), Polynomial.C (a v - b v) * Polynomial.X ^ v : Polynomial ℂ) = 0 := by
    refine Polynomial.funext fun μ => ?_
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← sub_eq_zero.mpr (h μ), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff w) hp
  have hw' : w < W + 1 := by omega
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, hw', ite_true, Polynomial.coeff_zero] at hc
  exact sub_eq_zero.mp hc

theorem almost_holomorphic_form_sl2z_invariance {ι : Type} [Fintype ι] (k : ι → ℕ) (g : ι → ℍ → ℂ)
    (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (hP : ∀ γ : SL(2, ℤ), slash_action γ (aeval (generators_with_eisenstein k g) P) = aeval (generators_with_eisenstein k g) P)
    (γ : SL(2, ℤ)) (w : ℕ) (τ : ℍ) :
    weighted_component_evaluation k g P w (γ • τ) * denom γ τ ^ (-(w : ℤ)) = weighted_component_evaluation k g P w τ := by
  by_cases hw : w ≤ weightedTotalDegree (extended_weight_vector k) P
  · refine polynomial_coefficient_injection (a := fun v => weighted_component_evaluation k g P v (γ • τ) * denom γ τ ^ (-(v : ℤ)))
      (b := fun v => weighted_component_evaluation k g P v τ)
      (fun μ => ?_) hw
    have hμ := congrFun (hP γ) (τ, μ)
    simp only [slash_action] at hμ
    rw [aeval_weighted_degree_expansion, aeval_weighted_degree_expansion] at hμ
    rw [← hμ]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hden : ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) = denom γ τ := by simp [denom]
    simp only [hden, div_pow, _root_.zpow_neg, zpow_natCast]
    ring
  · have house_zero_eq_zero_house_function_and_theta_polynomials : weightedHomogeneousComponent (extended_weight_vector k) w P = 0 :=
      weightedHomogeneousComponent_eq_zero _ _ (by omega)
    simp [weighted_component_evaluation, house_zero_eq_zero_house_function_and_theta_polynomials]


theorem almost_holomorphic_form_sl2z_invariance_simplified {ι : Type} [Fintype ι] (k : ι → ℕ) (g : ι → ℍ → ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (hP : ∀ γ : SL(2, ℤ), slash_action γ (aeval (generators_with_eisenstein k g) P) = aeval (generators_with_eisenstein k g) P)
    (γ : SL(2, ℤ)) (w : ℕ) : weighted_component_evaluation k g P w ∣[(w : ℤ)] γ = weighted_component_evaluation k g P w := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  exact almost_holomorphic_form_sl2z_invariance k g P hP γ w τ

theorem eval_polynomial_modular_forms_mdiff {N : ℕ} {ι : Type} {k : ι → ℕ} (g : ∀ i, ModularForm (Gamma N) (k i))
    (Q : MvPolynomial (ι ⊕ Fin 2) ℂ) : MDiff (fun τ => eval (extended_modular_form_values (fun i => ⇑(g i)) τ) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using mdifferentiable_const
  | add p q hp hq =>
    simp only [eval_add]
    have hsum := hp.add hq
    rwa [Pi.add_def] at hsum
  | mul_X p j hp =>
    simp only [eval_mul, eval_X]
    refine hp.mul ?_
    rcases j with i | j
    · exact (g i).holo'
    · fin_cases j
      · exact ModularForm.E₄.holo'
      · exact ModularForm.E₆.holo'

theorem eval_polynomial_modular_forms_bounded_at_cusp {N : ℕ} (hN : 1 ≤ N) {ι : Type} {k : ι → ℕ}
    (g : ∀ i, ModularForm (Gamma N) (k i)) (Q : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    IsBoundedAtImInfty (fun τ => eval (extended_modular_form_values (fun i => ⇑(g i)) τ) Q) := by
  have : NeZero N := ⟨by omega⟩
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact Filter.const_boundedAtFilter _ a
  | add p q hp hq =>
    simp only [eval_add]
    have hsum := hp.add hq
    rwa [Pi.add_def] at hsum
  | mul_X p j hp =>
    simp only [eval_mul, eval_X]
    refine hp.mul ?_
    rcases j with i | j
    · exact ModularFormClass.bdd_at_infty (g i)
    · fin_cases j
      · exact ModularFormClass.bdd_at_infty ModularForm.E₄
      · exact ModularFormClass.bdd_at_infty ModularForm.E₆

noncomputable def mk_modular_form_from_polynomial {N : ℕ} (hN : 1 ≤ N) {ι : Type} [Fintype ι] {k : ι → ℕ}
    (g : ∀ i, ModularForm (Gamma N) (k i)) (P : MvPolynomial (ι ⊕ Fin 2) ℂ)
    (hP : ∀ γ : SL(2, ℤ), slash_action γ (aeval (generators_with_eisenstein k fun i => ⇑(g i)) P) =
      aeval (generators_with_eisenstein k fun i => ⇑(g i)) P) (w : ℕ) : ModularForm 𝒮ℒ w where
  toFun := weighted_component_evaluation k (fun i => ⇑(g i)) P w
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ almost_holomorphic_form_sl2z_invariance_simplified k _ P hP γ w
  holo' := eval_polynomial_modular_forms_mdiff g _
  bdd_at_cusps' {c} hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [almost_holomorphic_form_sl2z_invariance_simplified k _ P hP γ w]
    exact eval_polynomial_modular_forms_bounded_at_cusp hN g _

end aeval_weighted_homogeneous_decomposition

theorem invariant_is_polynomial_in_E4_E6_modular_forms_eisenstein_galois_3 : aeval_weighted_homogeneous_decomposition := by
  intro N ι _ k g hN F hF hinv
  rw [adjoin_generators_subalgebra, Algebra.adjoin_range_eq_range_aeval] at hF
  obtain ⟨P, rfl⟩ := hF
  exact ⟨_, aeval_weighted_homogeneous_decomposition.mk_modular_form_from_polynomial hN g P hinv,
    aeval_weighted_homogeneous_decomposition.aeval_weighted_degree_expansion k _ P⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
