import Mathlib
import Proofs.sl3_derivation_taylor_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.polynomial_coefficient_identities

open Polynomial

noncomputable section

section Field

variable {sum_lo_sq_times K : Type} [Field sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]

theorem transcendental_of_nonzero_derivation [CharZero sum_lo_sq_times] (generator_difference : Derivation sum_lo_sq_times K K) (l : K) (hdl : generator_difference l ≠ 0) :
    Transcendental sum_lo_sq_times l := by
  intro halg
  have hint : IsIntegral sum_lo_sq_times l := halg.isIntegral
  have hsep : (minpoly sum_lo_sq_times l).Separable := (minpoly.irreducible hint).separable
  have h1 := generator_difference.map_aeval (minpoly sum_lo_sq_times l) l
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  exact hdl ((mul_eq_zero.mp h1.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval sum_lo_sq_times l)))

open IntermediateField.algebraAdjoinAdjoin in
theorem algebraic_over_adjoin_transcendental (s l : K)
    (hfin : Module.Finite (IntermediateField.adjoin sum_lo_sq_times {s}) K) (hl : Transcendental sum_lo_sq_times l)
    (r : K) : IsAlgebraic (Algebra.adjoin sum_lo_sq_times {l}) r := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin sum_lo_sq_times {s}) K := by
    have : Algebra.IsAlgebraic (IntermediateField.adjoin sum_lo_sq_times {s}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin sum_lo_sq_times {s}) (IntermediateField.adjoin sum_lo_sq_times {s}) K
  have h2 : Algebra.trdeg sum_lo_sq_times K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk sum_lo_sq_times ({s} : Set K)
    simpa using this
  have h3 : ¬ AlgebraicIndependent sum_lo_sq_times (fun o : Option Unit => o.elim r (fun _ => l)) := by
    intro hx
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : Cardinal.mk (Option Unit) = 2 := by simp
    rw [h5] at h4
    have := h4.trans h2
    norm_num at this
  rw [AlgebraicIndependent.option_iff] at h3
  have h4 : AlgebraicIndependent sum_lo_sq_times (fun _ : Unit => l) := algebraicIndependent_unique_type_iff.mpr hl
  have h5 : ¬ Transcendental (Algebra.adjoin sum_lo_sq_times (Set.range fun _ : Unit => l)) r :=
    fun h => h3 ⟨h4, h⟩
  rw [Set.range_const] at h5
  exact not_not.mp h5


def ev (l r : K) (G : (sum_lo_sq_times[X])[X]) : K := G.eval₂ (aeval l : sum_lo_sq_times[X] →ₐ[sum_lo_sq_times] K).toRingHom r

def formal_derivative_coefficientwise (G : (sum_lo_sq_times[X])[X]) : (sum_lo_sq_times[X])[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (derivative (G.coeff i))

omit [Field K] [Algebra sum_lo_sq_times K] in
theorem formal_derivative_coefficientwise_coeff (G : (sum_lo_sq_times[X])[X]) (i : ℕ) : (formal_derivative_coefficientwise G).coeff i = derivative (G.coeff i) := by
  simp only [formal_derivative_coefficientwise, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem ev_C (l r : K) (c : sum_lo_sq_times[X]) : ev l r (C c) = aeval l c := by simp [ev]

theorem ev_variable (l r : K) : ev l r (X : (sum_lo_sq_times[X])[X]) = r := by simp [ev]

theorem ev_add_tree_pullback_submodule (l r : K) (G H : (sum_lo_sq_times[X])[X]) : ev l r (G + H) = ev l r G + ev l r H := by
  simp [ev]

theorem ev_mul_approximation (l r : K) (G H : (sum_lo_sq_times[X])[X]) : ev l r (G * H) = ev l r G * ev l r H := by
  simp [ev, eval₂_mul]

theorem map_evaluation_lemma (l r : K) (G H : (sum_lo_sq_times[X])[X]) : ev l r (G - H) = ev l r G - ev l r H := by
  simp [ev, eval₂_sub]

theorem ev_X_squared (l r : K) : ev l r ((X : (sum_lo_sq_times[X])[X]) ^ 2) = r ^ 2 := by simp [ev]

theorem ev_monomial (l r : K) (n : ℕ) (c : sum_lo_sq_times[X]) : ev l r (monomial n c) = aeval l c * r ^ n := by
  simp [ev]

theorem derivation_ev_formula (generator_difference : Derivation sum_lo_sq_times K K) (l r : K) (G : (sum_lo_sq_times[X])[X]) :
    generator_difference (ev l r G) = ev l r (formal_derivative_coefficientwise G) * generator_difference l + ev l r (derivative G) * generator_difference r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : formal_derivative_coefficientwise (p + q) = formal_derivative_coefficientwise p + formal_derivative_coefficientwise q := by ext i; simp [formal_derivative_coefficientwise_coeff]
    rw [ev_add_tree_pullback_submodule, map_add, hp, hq, this, derivative_add, ev_add_tree_pullback_submodule, ev_add_tree_pullback_submodule]; ring
  | monomial n c =>
    have : formal_derivative_coefficientwise (monomial n c) = monomial n (derivative c) := by
      ext i; simp only [formal_derivative_coefficientwise_coeff, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial, ev_monomial, ev_monomial, ev_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, generator_difference.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def isogeny_rational_function (G : (sum_lo_sq_times[X])[X]) : (sum_lo_sq_times[X])[X] :=
  C (2 * X * (X - 1)) * formal_derivative_coefficientwise G - (C (X ^ 2 - X) + X ^ 2) * derivative G

theorem ev_auxiliary_vanishes [CharZero sum_lo_sq_times] (generator_difference : Derivation sum_lo_sq_times K K) (l r : K) (hdl : generator_difference l ≠ 0)
    (h_entropy_bound_8 : 2 * l * (l - 1) * generator_difference r + generator_difference l * (l ^ 2 - l + r ^ 2) = 0) (G : (sum_lo_sq_times[X])[X])
    (hG : ev l r G = 0) : ev l r (isogeny_rational_function G) = 0 := by
  have hE := derivation_ev_formula generator_difference l r G
  rw [hG, map_zero] at hE
  have h1 : ev l r (isogeny_rational_function G) = 2 * l * (l - 1) * ev l r (formal_derivative_coefficientwise G)
      - (l ^ 2 - l + r ^ 2) * ev l r (derivative G) := by
    rw [isogeny_rational_function, map_evaluation_lemma, ev_mul_approximation, ev_mul_approximation, ev_add_tree_pullback_submodule, ev_C, ev_C, ev_X_squared]
    simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat, map_one]
  have h2 : generator_difference l * ev l r (isogeny_rational_function G) = 0 := by
    rw [h1]; linear_combination (-(2 * l * (l - 1))) * hE - ev l r (derivative G) * h_entropy_bound_8
  exact (mul_eq_zero.mp h2).resolve_left hdl

theorem existence_nonzero_vanishing_polynomial_polynomial_coefficient_identities (l r : K) (hl : Transcendental sum_lo_sq_times l) (hr : IsAlgebraic (Algebra.adjoin sum_lo_sq_times {l}) r) :
    ∃ G : (sum_lo_sq_times[X])[X], G ≠ 0 ∧ ev l r G = 0 := by
  have hinj : Function.Injective (aeval l : sum_lo_sq_times[X] →ₐ[sum_lo_sq_times] K) := transcendental_iff_injective.mp hl
  let e := AlgEquiv.ofInjective (aeval l : sum_lo_sq_times[X] →ₐ[sum_lo_sq_times] K) hinj
  have heq : Algebra.adjoin sum_lo_sq_times {l} = (aeval l : sum_lo_sq_times[X] →ₐ[sum_lo_sq_times] K).range :=
    Algebra.adjoin_singleton_eq_range_aeval sum_lo_sq_times l
  let ψ : Algebra.adjoin sum_lo_sq_times {l} →+* sum_lo_sq_times[X] :=
    (e.symm.toRingHom).comp (Subalgebra.equivOfEq _ _ heq).toRingHom
  have key : ∀ c, aeval l (ψ c) = (c : K) := by
    intro c
    have h := congrArg Subtype.val (e.apply_symm_apply (Subalgebra.equivOfEq _ _ heq c))
    simp only [e, AlgEquiv.ofInjective_apply] at h
    simpa [ψ] using h
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (aeval l) hxy
    rw [key, key] at this
    exact Subtype.ext this
  obtain ⟨p, hp0, hp⟩ := hr
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
  rw [ev, eval₂_map]
  have : ((aeval l : sum_lo_sq_times[X] →ₐ[sum_lo_sq_times] K).toRingHom).comp ψ = algebraMap (Algebra.adjoin sum_lo_sq_times {l}) K := by
    ext c; simp [key]
  rw [this, ← aeval_def, hp]

end Field

section Poly

variable {sum_lo_sq_times : Type} [Field sum_lo_sq_times]

theorem gauss_sum_quadratic (G : (sum_lo_sq_times[X])[X]) (hprim : ∀ c : sum_lo_sq_times[X], C c ∣ G → IsUnit c) (g : sum_lo_sq_times[X]) :
    g ≠ 0 → ∀ h : sum_lo_sq_times[X], C g ∣ C h * G → g ∣ h := by
  refine UniqueFactorizationMonoid.induction_on_prime g ?_ ?_ ?_
  · intro h0; exact absurd rfl h0
  · intro x hx _ h _; exact hx.dvd
  · intro a p ha hp ih _ h hd
    have h_left_inverse : C p ∣ C h * G := dvd_trans ⟨C a, by rw [C_mul]⟩ hd
    have h_map_algebra : Prime (C p) := Polynomial.prime_C_iff.mpr hp
    rcases h_map_algebra.dvd_or_dvd h_left_inverse with h1 | h1
    · obtain ⟨h₁, rfl⟩ : p ∣ h := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1 0
      have : C a ∣ C h₁ * G := by
        rw [C_mul, C_mul, mul_assoc] at hd
        exact (mul_dvd_mul_iff_left (by simpa using hp.ne_zero)).mp hd
      exact mul_dvd_mul_left p (ih ha h₁ this)
    · exact absurd (hprim p h1) hp.not_isUnit

theorem derivative_binomial_shift (e : ℕ) :
    derivative ((X + C (1 : sum_lo_sq_times)) ^ e) * (X + C 1) = C (e : sum_lo_sq_times) * (X + C 1) ^ e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_X_add_C_pow]; simp [pow_succ]; ring

theorem no_linear_wronskian_solution (A : sum_lo_sq_times[X]) (hA : A ≠ 0) (c₁ c₂ : sum_lo_sq_times)
    (h : (X + C 1) ^ 2 * derivative A = (C c₁ + C c₂ * X) * A) (hc : c₁ - c₂ ≠ 0) : False := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA (-1)
  have hX : (X - C (-1) : sum_lo_sq_times[X]) = X + C 1 := by simp [sub_eq_add_neg]
  rw [hX] at hq hnd
  set e := rootMultiplicity (-1) A
  have integral_valued_implies_bounded_denominator : q.eval (-1) ≠ 0 := by
    intro h0; apply hnd
    have := (dvd_iff_isRoot (p := q) (a := -1)).mpr h0
    simpa [sub_eq_add_neg] using this
  have kernel_nonzero : ((X + C 1 : sum_lo_sq_times[X]) ^ e) ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have key : (X + C 1) ^ e * ((X + C 1) * (C (e : sum_lo_sq_times) * q + (X + C 1) * derivative q)) =
      (X + C 1) ^ e * ((C c₁ + C c₂ * X) * q) := by
    have h2 : (X + C 1) ^ 2 * derivative A =
        (X + C 1) ^ e * ((X + C 1) * (C (e : sum_lo_sq_times) * q + (X + C 1) * derivative q)) := by
      rw [hq, derivative_mul]
      linear_combination (X + C 1) * q * derivative_binomial_shift (sum_lo_sq_times := sum_lo_sq_times) e
    rw [← h2, h, hq]; ring
  have degree_formula_local_embedding_approximation := congrArg (eval (-1)) (mul_left_cancel₀ kernel_nonzero key)
  simp at degree_formula_local_embedding_approximation
  rcases degree_formula_local_embedding_approximation with degree_formula_local_embedding_approximation | degree_formula_local_embedding_approximation
  · exact hc (by linear_combination degree_formula_local_embedding_approximation)
  · exact integral_valued_implies_bounded_denominator degree_formula_local_embedding_approximation

end Poly

end

end elliptic_torsion_conjecture.M.polynomial_coefficient_identities
