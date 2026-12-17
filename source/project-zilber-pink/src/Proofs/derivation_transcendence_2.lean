import Mathlib
import Proofs.sl3_derivation_taylor_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.polynomial_coefficient_identities

open Polynomial

noncomputable section

section Field

variable {entropy_bound_function K : Type} [Field entropy_bound_function] [Field K] [Algebra entropy_bound_function K]

theorem transcendental_of_nonzero_derivation [CharZero entropy_bound_function] (indicator_vec : Derivation entropy_bound_function K K) (l : K) (hdl : indicator_vec l ≠ 0) :
    Transcendental entropy_bound_function l := by
  intro halg
  have hint : IsIntegral entropy_bound_function l := halg.isIntegral
  have hsep : (minpoly entropy_bound_function l).Separable := (minpoly.irreducible hint).separable
  have h1 := indicator_vec.map_aeval (minpoly entropy_bound_function l) l
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  exact hdl ((mul_eq_zero.mp h1.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval entropy_bound_function l)))

open IntermediateField.algebraAdjoinAdjoin in
theorem algebraic_over_adjoin_transcendental (s l : K)
    (hfin : Module.Finite (IntermediateField.adjoin entropy_bound_function {s}) K) (hl : Transcendental entropy_bound_function l)
    (r : K) : IsAlgebraic (Algebra.adjoin entropy_bound_function {l}) r := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin entropy_bound_function {s}) K := by
    have : Algebra.IsAlgebraic (IntermediateField.adjoin entropy_bound_function {s}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin entropy_bound_function {s}) (IntermediateField.adjoin entropy_bound_function {s}) K
  have h2 : Algebra.trdeg entropy_bound_function K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk entropy_bound_function ({s} : Set K)
    simpa using this
  have h3 : ¬ AlgebraicIndependent entropy_bound_function (fun o : Option Unit => o.elim r (fun _ => l)) := by
    intro hx
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : Cardinal.mk (Option Unit) = 2 := by simp
    rw [h5] at h4
    have := h4.trans h2
    norm_num at this
  rw [AlgebraicIndependent.option_iff] at h3
  have h4 : AlgebraicIndependent entropy_bound_function (fun _ : Unit => l) := algebraicIndependent_unique_type_iff.mpr hl
  have h5 : ¬ Transcendental (Algebra.adjoin entropy_bound_function (Set.range fun _ : Unit => l)) r :=
    fun h => h3 ⟨h4, h⟩
  rw [Set.range_const] at h5
  exact not_not.mp h5


def ev (l r : K) (G : (entropy_bound_function[X])[X]) : K := G.eval₂ (aeval l : entropy_bound_function[X] →ₐ[entropy_bound_function] K).toRingHom r

def det_delta_matrix (G : (entropy_bound_function[X])[X]) : (entropy_bound_function[X])[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (derivative (G.coeff i))

omit [Field K] [Algebra entropy_bound_function K] in
theorem formal_derivative_coefficientwise_coeff (G : (entropy_bound_function[X])[X]) (i : ℕ) : (det_delta_matrix G).coeff i = derivative (G.coeff i) := by
  simp only [det_delta_matrix, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem ev_C (l r : K) (c : entropy_bound_function[X]) : ev l r (C c) = aeval l c := by simp [ev]

theorem ev_coeff (l r : K) : ev l r (X : (entropy_bound_function[X])[X]) = r := by simp [ev]

theorem ev_add_valuation_approximation_4 (l r : K) (G H : (entropy_bound_function[X])[X]) : ev l r (G + H) = ev l r G + ev l r H := by
  simp [ev]

theorem mul_maps_to_mul (l r : K) (G H : (entropy_bound_function[X])[X]) : ev l r (G * H) = ev l r G * ev l r H := by
  simp [ev, eval₂_mul]

theorem aeval_sub_2 (l r : K) (G H : (entropy_bound_function[X])[X]) : ev l r (G - H) = ev l r G - ev l r H := by
  simp [ev, eval₂_sub]

theorem ev_X_squared (l r : K) : ev l r ((X : (entropy_bound_function[X])[X]) ^ 2) = r ^ 2 := by simp [ev]

theorem ev_monomial (l r : K) (n : ℕ) (c : entropy_bound_function[X]) : ev l r (monomial n c) = aeval l c * r ^ n := by
  simp [ev]

theorem derivation_ev_formula (indicator_vec : Derivation entropy_bound_function K K) (l r : K) (G : (entropy_bound_function[X])[X]) :
    indicator_vec (ev l r G) = ev l r (det_delta_matrix G) * indicator_vec l + ev l r (derivative G) * indicator_vec r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : det_delta_matrix (p + q) = det_delta_matrix p + det_delta_matrix q := by ext i; simp [formal_derivative_coefficientwise_coeff]
    rw [ev_add_valuation_approximation_4, map_add, hp, hq, this, derivative_add, ev_add_valuation_approximation_4, ev_add_valuation_approximation_4]; ring
  | monomial n c =>
    have : det_delta_matrix (monomial n c) = monomial n (derivative c) := by
      ext i; simp only [formal_derivative_coefficientwise_coeff, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial, ev_monomial, ev_monomial, ev_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, indicator_vec.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def isogeny_rational_function (G : (entropy_bound_function[X])[X]) : (entropy_bound_function[X])[X] :=
  C (2 * X * (X - 1)) * det_delta_matrix G - (C (X ^ 2 - X) + X ^ 2) * derivative G

theorem ev_auxiliary_vanishes [CharZero entropy_bound_function] (indicator_vec : Derivation entropy_bound_function K K) (l r : K) (hdl : indicator_vec l ≠ 0)
    (h_entropy_bound_12 : 2 * l * (l - 1) * indicator_vec r + indicator_vec l * (l ^ 2 - l + r ^ 2) = 0) (G : (entropy_bound_function[X])[X])
    (hG : ev l r G = 0) : ev l r (isogeny_rational_function G) = 0 := by
  have hE := derivation_ev_formula indicator_vec l r G
  rw [hG, map_zero] at hE
  have h1 : ev l r (isogeny_rational_function G) = 2 * l * (l - 1) * ev l r (det_delta_matrix G)
      - (l ^ 2 - l + r ^ 2) * ev l r (derivative G) := by
    rw [isogeny_rational_function, aeval_sub_2, mul_maps_to_mul, mul_maps_to_mul, ev_add_valuation_approximation_4, ev_C, ev_C, ev_X_squared]
    simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat, map_one]
  have h2 : indicator_vec l * ev l r (isogeny_rational_function G) = 0 := by
    rw [h1]; linear_combination (-(2 * l * (l - 1))) * hE - ev l r (derivative G) * h_entropy_bound_12
  exact (mul_eq_zero.mp h2).resolve_left hdl

theorem algebraic_dependence_from_bounded_cover (l r : K) (hl : Transcendental entropy_bound_function l) (hr : IsAlgebraic (Algebra.adjoin entropy_bound_function {l}) r) :
    ∃ G : (entropy_bound_function[X])[X], G ≠ 0 ∧ ev l r G = 0 := by
  have hinj : Function.Injective (aeval l : entropy_bound_function[X] →ₐ[entropy_bound_function] K) := transcendental_iff_injective.mp hl
  let e := AlgEquiv.ofInjective (aeval l : entropy_bound_function[X] →ₐ[entropy_bound_function] K) hinj
  have heq : Algebra.adjoin entropy_bound_function {l} = (aeval l : entropy_bound_function[X] →ₐ[entropy_bound_function] K).range :=
    Algebra.adjoin_singleton_eq_range_aeval entropy_bound_function l
  let ψ : Algebra.adjoin entropy_bound_function {l} →+* entropy_bound_function[X] :=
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
  have : ((aeval l : entropy_bound_function[X] →ₐ[entropy_bound_function] K).toRingHom).comp ψ = algebraMap (Algebra.adjoin entropy_bound_function {l}) K := by
    ext c; simp [key]
  rw [this, ← aeval_def, hp]

end Field

section Poly

variable {entropy_bound_function : Type} [Field entropy_bound_function]

theorem exists_valuation (G : (entropy_bound_function[X])[X]) (hprim : ∀ c : entropy_bound_function[X], C c ∣ G → IsUnit c) (g : entropy_bound_function[X]) :
    g ≠ 0 → ∀ h : entropy_bound_function[X], C g ∣ C h * G → g ∣ h := by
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
    derivative ((X + C (1 : entropy_bound_function)) ^ e) * (X + C 1) = C (e : entropy_bound_function) * (X + C 1) ^ e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_X_add_C_pow]; simp [pow_succ]; ring

theorem no_linear_wronskian_solution (A : entropy_bound_function[X]) (hA : A ≠ 0) (c₁ c₂ : entropy_bound_function)
    (h : (X + C 1) ^ 2 * derivative A = (C c₁ + C c₂ * X) * A) (hc : c₁ - c₂ ≠ 0) : False := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA (-1)
  have hX : (X - C (-1) : entropy_bound_function[X]) = X + C 1 := by simp [sub_eq_add_neg]
  rw [hX] at hq hnd
  set e := rootMultiplicity (-1) A
  have integral_valued_implies_bounded_denominator : q.eval (-1) ≠ 0 := by
    intro h0; apply hnd
    have := (dvd_iff_isRoot (p := q) (a := -1)).mpr h0
    simpa [sub_eq_add_neg] using this
  have kernel_nonzero : ((X + C 1 : entropy_bound_function[X]) ^ e) ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have key : (X + C 1) ^ e * ((X + C 1) * (C (e : entropy_bound_function) * q + (X + C 1) * derivative q)) =
      (X + C 1) ^ e * ((C c₁ + C c₂ * X) * q) := by
    have h2 : (X + C 1) ^ 2 * derivative A =
        (X + C 1) ^ e * ((X + C 1) * (C (e : entropy_bound_function) * q + (X + C 1) * derivative q)) := by
      rw [hq, derivative_mul]
      linear_combination (X + C 1) * q * derivative_binomial_shift (entropy_bound_function := entropy_bound_function) e
    rw [← h2, h, hq]; ring
  have matrix_left_inverse := congrArg (eval (-1)) (mul_left_cancel₀ kernel_nonzero key)
  simp at matrix_left_inverse
  rcases matrix_left_inverse with matrix_left_inverse | matrix_left_inverse
  · exact hc (by linear_combination matrix_left_inverse)
  · exact integral_valued_implies_bounded_denominator matrix_left_inverse

end Poly

end

end elliptic_torsion_conjecture.M.polynomial_coefficient_identities
