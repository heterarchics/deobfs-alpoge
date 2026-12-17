import Proofs.height_bound_constructions
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace denominator_clearing_height

variable {τ Ψ : Type} [Fintype Ψ]

def elimination_polynomial_def (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem prod_split_sum_type {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem clear_denominators_eval {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (elimination_polynomial_def g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [elimination_polynomial_def, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g :=
      fun f => (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.support_exponent_le_total_degree_polynomial_l1_norm_height h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [prod_split_sum_type, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem monomial_height_bound_denominator_clearing_height {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : main_estimates_and_descent g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height _ ≤ _
    rw [height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.coeff_nat_abs_monomial]
    simpa using Nat.one_le_two_pow

theorem height_mul_pow_bound {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : main_estimates_and_descent e num)
    (hd : main_estimates_and_descent e den)
    (hk : k ≤ g) : main_estimates_and_descent (g * e) (num ^ k * den ^ (g - k)) := by
  have := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound hn k)
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem height_linear_combination_bound_denominator_clearing_height {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, main_estimates_and_descent G (T a)) :
    main_estimates_and_descent (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height _ ≤ _
    have log_height_bound : ∀ a ∈ s, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height (C (c a) * T a) ≤ (c a).natAbs * 2 ^
        G := fun a ha => by
      refine (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.coeff_nat_abs_mul_le _ _).trans ?_
      rw [C_apply, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.coeff_nat_abs_monomial]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^
          G :=
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.coeff_nat_abs_finset_sum_le _ _).trans (Finset.sum_le_sum log_height_bound)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem clear_denominators_height_bound {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : main_estimates_and_descent g h) :
    main_estimates_and_descent (g + (g + card Ψ * (g * e))) (elimination_polynomial_def g num den h) := by
  refine height_linear_combination_bound_denominator_clearing_height h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (monomial_height_bound_denominator_clearing_height hh.1 ha) ?_
  have := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.prod_polynomial_norm_height_bounds (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      height_mul_pow_bound (hnd f).1 (hnd f).2 ((height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.support_exponent_le_total_degree_polynomial_l1_norm_height h
          ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end denominator_clearing_height

theorem height_bound_for_rational_function_bounded_height_main_theorem_3 : denominator_clearing_height := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw h_cubic_bound_3 h hh h0
  have hK := denominator_clearing_height.clear_denominators_eval num den hh.1 y q fun f => (hy f).2
  have hS := denominator_clearing_height.clear_denominators_eval num den hh.1 w q' fun f => (hw f).2
  have hB : main_estimates_and_descent (2 * (g + 1) * (card Ψ * e + 1)) (denominator_clearing_height.elimination_polynomial_def g num den h) :=
    height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
        (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (denominator_clearing_height.clear_denominators_height_bound num den hnd hh)
  have h1 := h_cubic_bound_3 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
