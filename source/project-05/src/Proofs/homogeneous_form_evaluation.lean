module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial

namespace homogeneous_form_evaluation

def homogeneous_form_eval_homogeneous_form_evaluation {A : Type} [CommRing A] [Algebra ℚ A] (R : MvPolynomial (Fin 2) ℚ) (N : ℕ)
    (a b c : A) : A :=
  ∑ m ∈ R.support, algebraMap ℚ A (R.coeff m) * a ^ m 0 * b ^ m 1 * c ^ (N - m 0 - m 1)

theorem homogeneous_form_eval_commutes_with_alg_hom {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (R : MvPolynomial (Fin 2) ℚ) (N : ℕ) (a b c : A) :
    f (homogeneous_form_eval_homogeneous_form_evaluation R N a b c) = homogeneous_form_eval_homogeneous_form_evaluation R N (f a) (f b) (f c) := by
  simp [homogeneous_form_eval_homogeneous_form_evaluation, map_sum, map_mul, map_pow]

theorem homogeneous_form_eval_dehomogenization {F : Type} [Field F] [CharZero F] (R : MvPolynomial (Fin 2) ℚ) {N : ℕ}
    (hN : R.totalDegree ≤ N) (a b : F) {c : F} (hc : c ≠ 0) :
    homogeneous_form_eval_homogeneous_form_evaluation R N a b c = c ^ N * MvPolynomial.aeval ![a / c, b / c] R := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, homogeneous_form_eval_homogeneous_form_evaluation]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m 0 + m 1 ≤ N := by
    have := MvPolynomial.le_totalDegree hm
    simp only [Finsupp.sum_fintype, Fin.sum_univ_two, implies_true] at this
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show m 0 + m 1 + k - m 0 - m 1 = k by omega, div_pow, div_pow]
  field_simp
  ring

theorem transcendental_aeval_nonzero_homogeneous_form_evaluation {F : Type} [Field F] [CharZero F] {R : MvPolynomial (Fin 2) ℚ}
    (hR : ¬ MvPolynomial.X 0 ∣ R) {τ : F} (hτ : Transcendental ℚ τ) :
    MvPolynomial.aeval ![0, τ] R ≠ 0 := by
  intro h
  apply hτ
  have hp : Polynomial.aeval τ (MvPolynomial.aeval ![0, (X : ℚ[X])] R) = 0 := by
    have e : (fun i => Polynomial.aeval τ (![0, (X : ℚ[X])] i)) = ![0, τ] := by
      funext i
      fin_cases i <;> simp
    rw [← h, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, e]
  refine ⟨_, fun hp0 => hR ?_, hp⟩
  have key : (Ideal.Quotient.mkₐ ℚ (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)})) =
      (Ideal.Quotient.mkₐ ℚ (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)})).comp
        (MvPolynomial.aeval ![0, MvPolynomial.X 1]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  have h1 : MvPolynomial.aeval ![(0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1] R =
      Polynomial.aeval (MvPolynomial.X 1) (MvPolynomial.aeval ![0, (X : ℚ[X])] R) := by
    have e : (fun i => Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
        (![0, (X : ℚ[X])] i)) = ![0, MvPolynomial.X 1] := by
      funext i
      fin_cases i <;> simp
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, e]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℚ,
    key, AlgHom.comp_apply, h1, hp0, map_zero, map_zero]

theorem polynomial_map_injective_homogeneous_form_evaluation {K : Type} [Field K] [CharZero K] (P : integral_data K) :
    Function.Injective P.over_of_apply := by
  have h : (aevalAeval P.x P.y : ℚ[X][X] →ₐ[ℚ] K) =
      (MvPolynomial.aeval ![P.x, P.y]).comp (Bivariate.equivMvPolynomial ℚ).toAlgHom := by
    ext <;> simp [Bivariate.equivMvPolynomial]
  intro g g' hg
  change aevalAeval P.x P.y g = aevalAeval P.x P.y g' at hg
  rw [h, AlgHom.comp_apply, AlgHom.comp_apply] at hg
  exact (Bivariate.equivMvPolynomial ℚ).injective (P.independent hg)

end homogeneous_form_evaluation

open homogeneous_form_evaluation in
theorem algebraic_independence_of_ratios_bivariate_transcendence_valuation : homogeneous_form_evaluation := by
  intro K Ω _ _ _ _ P x ρ U V W hU hUx hT
  have hw : aevalAeval x ρ W ≠ 0 := by
    intro h
    apply hT
    rw [h, div_zero]
    exact isAlgebraic_zero
  have hW : W ≠ 0 := by
    rintro rfl
    exact hw (map_zero _)
  have hc : P.over_of_apply W ≠ 0 := fun h =>
    hW (polynomial_map_injective_homogeneous_form_evaluation P (h.trans (map_zero (aevalAeval P.x P.y)).symm))
  have ha : P.over_of_apply U / P.over_of_apply W ≠ 0 :=
    div_ne_zero (fun h => hU (polynomial_map_injective_homogeneous_form_evaluation P (h.trans (map_zero (aevalAeval P.x P.y)).symm))) hc
  rw [algebraicIndependent_iff]
  intro R
  induction hd : R.totalDegree using Nat.strong_induction_on generalizing R with
  | _ d ih =>
  intro hR
  by_cases hX : MvPolynomial.X 0 ∣ R
  · obtain ⟨R', rfl⟩ := hX
    rw [map_mul, MvPolynomial.aeval_X] at hR
    have hR' : MvPolynomial.aeval ![P.over_of_apply U / P.over_of_apply W, P.over_of_apply V / P.over_of_apply W] R' = 0 :=
      (mul_eq_zero.1 hR).resolve_left (by simpa using ha)
    by_cases h_r_ne_zero_2 : R' = 0
    · simp [h_r_ne_zero_2]
    exfalso
    refine h_r_ne_zero_2 (ih R'.totalDegree ?_ R' rfl hR')
    rw [← hd, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero _) h_r_ne_zero_2,
      MvPolynomial.totalDegree_X]
    omega
  · exfalso
    have h1 : homogeneous_form_eval_homogeneous_form_evaluation R d (P.over_of_apply U) (P.over_of_apply V) (P.over_of_apply W) = 0 := by
      rw [homogeneous_form_eval_dehomogenization R hd.le _ _ hc, hR, mul_zero]
    have h2 : homogeneous_form_eval_homogeneous_form_evaluation R d U V W = 0 := by
      apply polynomial_map_injective_homogeneous_form_evaluation P
      change aevalAeval P.x P.y _ = aevalAeval P.x P.y 0
      rw [homogeneous_form_eval_commutes_with_alg_hom, map_zero]
      exact h1
    have h3 := congrArg (aevalAeval x ρ) h2
    rw [homogeneous_form_eval_commutes_with_alg_hom, map_zero, hUx, homogeneous_form_eval_dehomogenization R hd.le _ _ hw, zero_div] at h3
    exact transcendental_aeval_nonzero_homogeneous_form_evaluation hX hT ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hw))

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
