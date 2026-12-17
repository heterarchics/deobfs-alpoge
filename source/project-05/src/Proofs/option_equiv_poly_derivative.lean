module
public import Proofs.derivation_height_nonvanishing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem aeval_optionEquivLeft_eval2 {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem optionEquivLeft_pderiv_derivative {R σ : Type} [CommRing R] (P : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (pderiv none P) = Polynomial.derivative (optionEquivLeft R σ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Derivation.leibniz, hp, optionEquivLeft_X_none, Polynomial.derivative_mul, mul_comm]
    | some i =>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_some, Polynomial.derivative_mul,
        pderiv_X_of_ne (Option.some_ne_none i), mul_comm]
theorem schanuel_bounded_degree_relation {G : ℕ → ℕ} (hT : derivation_height_bounds G) {K κ τ : Type} [Field K] [CharZero K]
    [Fintype κ] [Fintype τ] (y : τ → K) (hy : AlgebraicIndependent ℚ y) (M : ℕ)
    (hcard : Fintype.card κ + Fintype.card τ + 1 ≤ M) (Z : κ → K) (morphism_evaluation_at_points : ∀ j, bounded_dependence_with_constant M y (Z j)) (z : K)
    (hz : bounded_dependence_with_constant M y z) (halg : IsAlgebraic (gen Z) z) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), 1 ≤ R.natDegree ∧ R.natDegree ≤ G M ∧ (∀ k, bounded_height_number_field_structure (G M) (R.coeff k)) ∧
      R.eval₂ (aeval Z).toRingHom z = 0 ∧ aeval Z R.leadingCoeff ≠ 0 := by
  classical
  have closed_under_d : size_bound_class.exists_nonzero_deriv_poly G := hT.1.2.2.2.1
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := τ, y := y, indep := hy }
  have hc : E.good_tuple_structure_truncated_gauge_approximation M Z := ⟨show Fintype.card τ ≤ M by omega, by omega, morphism_evaluation_at_points⟩
  have hw : E.good_tuple_structure_truncated_gauge_approximation M fun _ : Unit => z := ⟨show Fintype.card τ ≤ M by omega, by simp; omega, fun _ => hz⟩
  have not_indep_x : ¬ AlgebraicIndependent (gen Z) fun _ : Unit => z := by
    rw [algebraicIndependent_unique_type_iff]
    exact fun h => h halg
  obtain ⟨P, hPb, hP0, i, h_divides_2⟩ := closed_under_d E M κ Unit Z (fun _ => z) hc hw not_indep_x
  let f : κ ⊕ Unit → Option κ := Sum.elim some fun _ => none
  have hfi : Function.Injective f := by rintro (a | a) (b | b) h <;> simp_all [f]
  let φ : MvPolynomial κ ℤ →+* K := (aeval Z).toRingHom
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Q : MvPolynomial (κ ⊕ Unit) ℤ,
      aeval (Sum.elim Z fun _ => z) Q = (optionEquivLeft ℤ κ (rename f Q)).eval₂ φ z := by
    intro Q
    have h_sum_elim_eq_2 : (fun o : Option κ => o.elim z Z) ∘ f = Sum.elim Z fun _ => z := by
      funext s
      cases s <;> rfl
    rw [← aeval_optionEquivLeft_eval2, aeval_rename, h_sum_elim_eq_2]
  set p := optionEquivLeft ℤ κ (rename f P) with hp
  have hpz : p.eval₂ φ z = 0 := (homogeneous_form_eval_diophantine_approximation_main_2 P).symm.trans hP0
  have det_nonzero_2 : (Polynomial.derivative p).eval₂ φ z ≠ 0 := by
    rw [hp, ← optionEquivLeft_pderiv_derivative, show (none : Option κ) = f (.inr i) from rfl, pderiv_rename hfi, ← homogeneous_form_eval_diophantine_approximation_main_2]
    exact h_divides_2
  set q := p.map φ with hq
  have hqc : ∀ k, q.coeff k = φ (p.coeff k) := fun k => Polynomial.coeff_map _ _
  have zero_character_bounded_denominator : q ≠ 0 := by
    intro h
    apply det_nonzero_2
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, ← hq, h]
    simp
  set d := q.natDegree with hd
  let R : Polynomial (MvPolynomial κ ℤ) :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k
  have h_transform_set : ∀ k, R.coeff k = if k ≤ d then p.coeff k else 0 := by
    intro k
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
  have period_pair_lattice : R.map φ = q := by
    ext k
    rw [Polynomial.coeff_map, h_transform_set, hqc]
    split_ifs with hk
    · rfl
    · rw [map_zero, ← hqc]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hpd : φ (p.coeff d) ≠ 0 := by
    rw [← hqc]
    exact Polynomial.leadingCoeff_ne_zero.mpr zero_character_bounded_denominator
  have h_has_fderiv : R.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [h_transform_set]
      split_ifs
      · omega
      · rfl
    · simp only [h_transform_set, le_refl, ↓reduceIte]
      exact fun h => hpd (by rw [h, map_zero])
  have moller_column_decomposition : 1 ≤ d := by
    by_contra h
    have h_smooth_bound : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hz' : q.eval z = 0 := by rw [hq, Polynomial.eval_map]; exact hpz
    rw [h_smooth_bound, Polynomial.eval_C] at hz'
    exact zero_character_bounded_denominator (by rw [h_smooth_bound, hz', map_zero])
  refine ⟨R, h_has_fderiv ▸ moller_column_decomposition, ?_, fun k => ?_, ?_, ?_⟩
  · rw [h_has_fderiv]
    calc d ≤ p.natDegree := Polynomial.natDegree_map_le
      _ = (rename f P).degreeOf none := natDegree_optionEquivLeft ℤ _
      _ ≤ (rename f P).totalDegree := degreeOf_le_totalDegree _ _
      _ ≤ G M := (hPb.rename f).1
  · rw [h_transform_set]
    split_ifs
    · exact (hPb.rename f).v_bound_preserved_under_coeff_extraction k
    · exact height_zero_polynomial_l1_norm_height _
  · rw [← Polynomial.eval_map, period_pair_lattice, hq, Polynomial.eval_map]
    exact hpz
  · simp only [Polynomial.leadingCoeff, h_has_fderiv, h_transform_set, le_refl, ↓reduceIte]
    exact hpd

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
