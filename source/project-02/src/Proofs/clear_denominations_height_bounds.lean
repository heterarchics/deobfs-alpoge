module
public import Proofs.rational_height_bound
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open Fintype (card)

namespace denominator_clearing_height

variable {τ Ψ : Type} [Fintype Ψ]

def polynomial_of_mvar_eval (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial τ ℤ :=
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

theorem aeval_clear_denominations {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (polynomial_of_mvar_eval g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [polynomial_of_mvar_eval, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (support_exponent_le_total_degree_polynomial_l1_norm_height h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [prod_split_sum_type, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem monomial_in {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : bounded_height_number_field_structure g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change mv_polynomial_l1_norm_polynomial_l1_norm_height _ ≤ _
    rw [mv_polynomial_l1_norm_monomial]
    simpa using Nat.one_le_two_pow

theorem mul_pow_clear_denominations_height_bounds {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : bounded_height_number_field_structure e num) (hd : bounded_height_number_field_structure e den)
    (hk : k ≤ g) : bounded_height_number_field_structure (g * e) (num ^ k * den ^ (g - k)) := by
  have := valuation_mul_ball_containment_transcendence (height_pow_number_field_approximation_and_witt_vectors hn k) (height_pow_number_field_approximation_and_witt_vectors hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem linear_combination_clear_denominations_height_bounds {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ) (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, bounded_height_number_field_structure G (T a)) :
    bounded_height_number_field_structure (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change mv_polynomial_l1_norm_polynomial_l1_norm_height _ ≤ _
    have log_height_bound : ∀ a ∈ s, mv_polynomial_l1_norm_polynomial_l1_norm_height (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
      rw [C_apply, mv_polynomial_l1_norm_monomial]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (mv_polynomial_l1_norm_finset_sum_le _ _).trans (Finset.sum_le_sum log_height_bound)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem weighted_substitution_divisibility {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, bounded_height_number_field_structure e (num f) ∧ bounded_height_number_field_structure e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hh : bounded_height_number_field_structure g h) :
    bounded_height_number_field_structure (g + (g + card Ψ * (g * e))) (polynomial_of_mvar_eval g num den h) := by
  refine linear_combination_clear_denominations_height_bounds h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    valuation_mul_ball_containment_transcendence (monomial_in hh.1 ha) ?_
  have := height_finset_prod_number_field_approximation_and_witt_vectors (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      mul_pow_clear_denominations_height_bounds (hnd f).1 (hnd f).2 ((support_exponent_le_total_degree_polynomial_l1_norm_height h ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end denominator_clearing_height

theorem height_bound_field_extension_main_result : denominator_clearing_height := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw h_cubic_bound_6 h hh h0
  have hK := denominator_clearing_height.aeval_clear_denominations num den hh.1 y q fun f => (hy f).2
  have hS := denominator_clearing_height.aeval_clear_denominations num den hh.1 w q' fun f => (hw f).2
  have hB : bounded_height_number_field_structure (2 * (g + 1) * (card Ψ * e + 1)) (denominator_clearing_height.polynomial_of_mvar_eval g num den h) :=
    poly_degree_monotone_algebraic_independence_bounding (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (denominator_clearing_height.weighted_substitution_divisibility num den hnd hh)
  have h1 := h_cubic_bound_6 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
