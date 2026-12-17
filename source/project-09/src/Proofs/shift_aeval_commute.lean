import Proofs.complex_field_embeddings
import Proofs.hensel_lift_adic

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.complex_embedding_hensel_lift

open MvPolynomial V.extended_scheme_height_properties

theorem algHom_commutes_aeval_complex_embedding_hensel_lift {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Subsingleton (R →+* B)] (k : A →+* B) (v : σ → A)
    (p : MvPolynomial σ R) : k (aeval v p) = aeval (k ∘ v) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (k.comp (algebraMap R A)) (algebraMap R B)]

@[simp] theorem cons_zero_returns_head {R : Type} (a : R) (v : ℕ → R) : cons_nat a v 0 = a := rfl

@[simp] theorem cons_succ_returns_tail {R : Type} (a : R) (v : ℕ → R) (l : ℕ) : cons_nat a v (l + 1) = v l := rfl

theorem prepend_map_commute {R S : Type} (k : R → S) (a : R) (v : ℕ → R) :
    k ∘ cons_nat a v = cons_nat (k a) (k ∘ v) := by
  funext l
  cases l <;> rfl

theorem list_lookup_commutes_with_map {R S : Type} [Zero R] [Zero S] (k : R → S) (hk : k 0 = 0) (T : List ℕ)
    (v : ℕ → R) : k ∘ indicator_fin2 T v = indicator_fin2 T (k ∘ v) := by
  funext l
  simp only [Function.comp_apply, indicator_fin2, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[l]? <;> simp [hk]

theorem aeval_shift_eval_eq {R : Type} [CommRing R] [i₁ : Algebra ℤ R] [i₂ : Algebra ℤ (Polynomial R)]
    (a : R) (v : ℕ → R) (p : MvPolynomial ℕ ℤ) :
    (aeval (cons_nat Polynomial.X fun l => Polynomial.C (v l)) p).eval a = aeval (cons_nat a v) p := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  rw [← Polynomial.coe_evalRingHom, algHom_commutes_aeval_complex_embedding_hensel_lift, prepend_map_commute]
  have : (Polynomial.eval a ∘ fun l => Polynomial.C (v l)) = v := by
    funext l
    simp
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, this]

theorem derivative_aeval_shift {R : Type} [CommRing R] [i₂ : Algebra ℤ (Polynomial R)] (v : ℕ → R)
    (p : MvPolynomial ℕ ℤ) :
    Polynomial.derivative (aeval (cons_nat Polynomial.X fun l => Polynomial.C (v l)) p) =
      aeval (cons_nat Polynomial.X fun l => Polynomial.C (v l)) (pderiv 0 p) := by
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    cases j with
    | zero => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring
    | succ k => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring

theorem maps_to_val_eq (hC : eval_ring_homomorphism_properties) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : signed_nat_list) :
    p.val x = aeval x (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem val_X_pderiv (hC : eval_ring_homomorphism_properties) (p : signed_nat_list) (l : ℕ) :
    signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) (p.expand_by_count l) = pderiv l (signed_nat_list.val X p) :=
  (hC p p).2.2.2.1 l

theorem aeval_shift_list_lookup_bind {R : Type} [CommRing R] [i₁ : Algebra ℤ R] (z : ℕ → R) (i : ℕ)
    (T : List ℕ) (p : MvPolynomial ℕ ℤ) :
    aeval (cons_nat (z i) (indicator_fin2 T z)) p = aeval z (bind₁ (cons_nat (X i) (indicator_fin2 T X)) p) := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  rw [aeval_bind₁]
  have h : (fun l => aeval z (cons_nat (X i) (indicator_fin2 T (X : ℕ → MvPolynomial ℕ ℤ)) l)) =
      cons_nat (z i) (indicator_fin2 T z) := by
    funext l
    cases l with
    | zero => simp
    | succ l =>
      have := congrFun (list_lookup_commutes_with_map (aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) (map_zero _) T X) l
      simp only [Function.comp_apply] at this
      have hz : (⇑(aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) ∘ X) = z := by
        funext j
        simp
      rw [cons_succ_returns_tail, cons_succ_returns_tail, this, hz]
  rw [h]

theorem aeval_X_eq_map_rat_complex {n : ℕ} (g : MvPolynomial (Fin n) ℚ) :
    aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = map (algebraMap ℚ ℂ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem algIndep_C_plus_X {n : ℕ} (y : Fin n → ℂ) :
    AlgebraicIndependent ℚ fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l :
      MvPowerSeries (Fin n) ℂ) := by
  rw [algebraicIndependent_iff]
  intro g hg
  let t' : Fin n → MvPolynomial (Fin n) ℂ := fun l => MvPolynomial.C (y l) + X l
  let s : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (aeval fun l => X l - MvPolynomial.C (y l)).toRingHom
  have h₁ : ((↑) : MvPolynomial (Fin n) ℂ → MvPowerSeries (Fin n) ℂ) (aeval t' g) = 0 := by
    have h : (⇑MvPolynomial.coeToMvPowerSeries.ringHom ∘ t') =
        fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l : MvPowerSeries (Fin n) ℂ) := by
      funext l
      simp [t']
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, algHom_commutes_aeval_complex_embedding_hensel_lift, h, hg]
  have h₂ : aeval t' g = 0 := MvPolynomial.coe_injective (Fin n) ℂ
    (by rw [h₁, MvPolynomial.coe_zero])
  have h₃ : aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = 0 := by
    have := congrArg s h₂
    have h : (⇑s ∘ t') = X := by
      funext l
      simp [s, t']
    rwa [algHom_commutes_aeval_complex_embedding_hensel_lift, map_zero, h] at this
  rw [aeval_X_eq_map_rat_complex] at h₃
  exact map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h₃)

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.complex_embedding_hensel_lift
