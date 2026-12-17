import Proofs.auxiliary_transcendence

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
open MvPolynomial

namespace auxiliary_divisor_statement

variable {s : ℕ} {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]

def sum_option_equiv : ι ⊕ Option (Fin s) ≃ Option (ι ⊕ Fin s) where
  toFun := Sum.elim (fun l => some (.inl l)) fun o => o.elim none fun i => some (.inr i)
  invFun := fun o => o.elim (.inr none) (Sum.elim .inl fun i => .inr (some i))
  left_inv := by rintro (l | _ | i) <;> rfl
  right_inv := by rintro (_ | l | i) <;> rfl

def mv_to_poly_equiv : MvPolynomial (ι ⊕ Option (Fin s)) F ≃ₐ[F] Polynomial (MvPolynomial (ι ⊕ Fin s) F) :=
  (renameEquiv F sum_option_equiv).trans (optionEquivLeft F _)

def aeval_sum_elim (t : Fin s → K) : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K :=
  aeval (Sum.elim X fun i => C (t i))

def linear_form_polynomial_equivalences_and_derivatives (x : ι → K) : MvPolynomial ι K := ∑ l, C (x l) * X l

theorem pderiv_none_eq_derivative_polynomial_equivalences_and_derivatives {S : Type} (p : MvPolynomial (Option S) F) :
    optionEquivLeft F S (pderiv none p) = Polynomial.derivative (optionEquivLeft F S p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    cases n <;> simp [Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, h, mul_comm]

omit [Fintype ι] in
theorem equiv_pderiv_inr_none (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    mv_to_poly_equiv (pderiv (.inr none) p) = Polynomial.derivative (mv_to_poly_equiv p) := by
  have h := pderiv_rename (R := F) (sum_option_equiv (ι := ι) (s := s)).injective (.inr none) p
  simp only [mv_to_poly_equiv, AlgEquiv.trans_apply, renameEquiv_apply, ← h]
  exact pderiv_none_eq_derivative_polynomial_equivalences_and_derivatives _

theorem aeval_decomposition_sum_type (x : ι → K) (t : Fin s → K) (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aeval (eval_map_with_constants x t) p = (mv_to_poly_equiv p).eval₂ (aeval_sum_elim t).toRingHom (linear_form_polynomial_equivalences_and_derivatives x) := by
  have hX : ∀ n, aeval (eval_map_with_constants x t) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F) =
      (mv_to_poly_equiv (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)).eval₂ (aeval_sum_elim t).toRingHom
          (linear_form_polynomial_equivalences_and_derivatives x) := by
    rintro (l | _ | i) <;> simp [mv_to_poly_equiv, sum_option_equiv, aeval_sum_elim, eval_map_with_constants, linear_form_polynomial_equivalences_and_derivatives]
  induction p using MvPolynomial.induction_on with
  | C a => simp [mv_to_poly_equiv, aeval_sum_elim, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => rw [map_mul, map_mul, Polynomial.eval₂_mul, h, hX]

omit [Fintype ι] in
theorem aeval_sum_elim_injective {t : Fin s → K} (ht : AlgebraicIndependent F t) :
    Function.Injective (aeval_sum_elim (F := F) (ι := ι) t) := by
  have h : (aeval_sum_elim (F := F) (ι := ι) t : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K) =
      (mapAlgHom (aeval t)).comp (sumAlgEquiv F ι (Fin s)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (l | i) <;> simp [aeval_sum_elim, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  rw [h]
  exact (map_injective _ (algebraicIndependent_iff_injective_aeval.mp ht)).comp
    (sumAlgEquiv F ι (Fin s)).injective

theorem irreducible_factor_killed_by_ring_hom {A B : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B]
    [IsDomain B] (φ : A →+* B) {W : A} (hW : W ≠ 0) (hz : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  revert hW hz
  refine UniqueFactorizationMonoid.induction_on_prime W ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro u hu _ hz
    exact absurd hz (hu.map φ).ne_zero
  · intro a p _ hp ih hW hz
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨V, hV, hd, hz'⟩ := ih (right_ne_zero_of_mul hW) h
      exact ⟨V, hV, hd.mul_left p, hz'⟩

theorem total_degree_bound_under_linear_substitution {σ τ R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (g : σ → MvPolynomial τ A) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (g i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
            (by simpa using Nat.mul_le_mul_left (m i) (hg i))
    _ ≤ p.totalDegree := le_totalDegree hm

theorem pderiv_total_degree_le_coeff_nat_abs_norm {σ R : Type} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  refine le_trans ?_ (le_totalDegree hmem)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_right _ _

theorem exists_nonvanishing_natural_evaluation [CharZero K] {Q : MvPolynomial ι K} (hQ : Q ≠ 0) {d : ℕ}
    (hd : Q.totalDegree ≤ d) :
    ∃ μ : ι → ℕ, (∀ l, μ l ≤ d) ∧ eval (fun l => (μ l : K)) Q ≠ 0 := by
  classical
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  apply hQ
  refine eq_zero_of_eval_zero_at_prod_finset Q
      (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → K))
    (fun l => ?_) (fun y hy => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q l).trans hd)
  · choose μ hμ using fun l => Finset.mem_image.mp (hy l)
    have hy' : y = fun l => (μ l : K) := funext fun l => ((hμ l).2).symm
    rw [hy']
    exact kernel_nonzero μ (fun l => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hμ l).1))

theorem eval_aeval_shift (μ : ι → ℕ) (x : ι → K) (t : Fin s → K)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    eval (fun l => (μ l : K)) (aeval (eval_map_with_constants x t) p) = aeval (evaluation_map_with_auxiliary μ x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [map_mul, h]
    rcases n with l | _ | i <;> simp [eval_map_with_constants, evaluation_map_with_auxiliary, mul_comm]

theorem partial_derivative_chain_rule_polynomial_substitution_derivative_equivalences (x : ι → K) (t : Fin s → K) (l : ι)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv l (aeval (eval_map_with_constants x t) p) = aeval (eval_map_with_constants x t) (pderiv (.inl l) p) +
      C (x l) * aeval (eval_map_with_constants x t) (pderiv (.inr none) p) := by
  classical
  have hX : ∀ n, pderiv l (eval_map_with_constants x t n) =
      aeval (eval_map_with_constants x t) (pderiv (.inl l) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) +
        C (x l) * aeval (eval_map_with_constants x t)
            (pderiv (.inr none) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) := by
    rintro (j | _ | i)
    · by_cases hj : j = l
      · subst hj
        simp [eval_map_with_constants]
      · simp [eval_map_with_constants, pderiv_X_of_ne hj, pderiv_X_of_ne (Sum.inl_injective.ne hj)]
    · simp [eval_map_with_constants, pderiv_X, Pi.single_apply]
    · simp [eval_map_with_constants]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p n h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h, hX]
    ring

theorem eval₂_derivative_ne_zero {R B : Type} (k L : Type) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    [CharZero R] [CommRing B] [IsDomain B] [Field k] [Algebra R k] [IsFractionRing R k] [Field L]
        [Algebra B L]
    [IsFractionRing B L] (ψ : R →+* B) (hψ : Function.Injective ψ) {p : Polynomial R}
        (hp : Irreducible p)
    (total_coeff_degree : p.natDegree ≠ 0) {θ : B} (hθ : p.eval₂ ψ θ = 0) :
        (Polynomial.derivative p).eval₂ ψ θ ≠ 0 := by
  have hg : Function.Injective ((algebraMap B L).comp ψ) := (IsFractionRing.injective B L).comp hψ
  have hj : (IsFractionRing.lift (K := k) hg).comp (algebraMap R k) = (algebraMap B L).comp ψ := by
    ext r
    exact IsFractionRing.lift_algebraMap hg r
  have heval : ∀ q : Polynomial R, (q.map (algebraMap R k)).eval₂ (IsFractionRing.lift hg)
      (algebraMap B L θ) = algebraMap B L (q.eval₂ ψ θ) := by
    intro q
    rw [Polynomial.eval₂_map, hj, Polynomial.hom_eval₂]
  have irreducible_reduction := ((hp.isPrimitive total_coeff_degree).irreducible_iff_irreducible_map_fraction_map (K := k)).mp hp
  have hsep : (p.map (algebraMap R k)).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero irreducible_reduction, Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R k)).mpr
      fun h => total_coeff_degree (Polynomial.derivative_eq_zero.mp h)
  have h1 := hsep.eval₂_derivative_ne_zero (IsFractionRing.lift hg) (x := algebraMap B L θ)
    (by rw [heval, hθ, map_zero])
  rw [Polynomial.derivative_map, heval] at h1
  exact fun h => h1 (by rw [h, map_zero])

theorem substitution_totalDegree_le_one (x : ι → K) (t : Fin s → K) (n : ι ⊕ Option (Fin s)) :
    (eval_map_with_constants x t n).totalDegree ≤ 1 := by
  rcases n with l | _ | i
  · exact (totalDegree_X l).le
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X l).le
  · simp [eval_map_with_constants]

theorem derivative_nonzero_for_irreducible_algebraic_independent [CharZero F] {x : ι → K} {t : Fin s → K}
    (ht : AlgebraicIndependent F t)
    {V : MvPolynomial (ι ⊕ Option (Fin s)) F} (hV : Irreducible V)
    (hz : aeval (eval_map_with_constants x t) V = 0) :
    aeval (eval_map_with_constants x t) (pderiv (.inr none) V) ≠ 0 := by
  have hirr : Irreducible (mv_to_poly_equiv V) :=
    (MulEquiv.irreducible_iff (mv_to_poly_equiv (F := F) (ι := ι) (s := s)).toMulEquiv).mpr hV
  have hpz : (mv_to_poly_equiv V).eval₂ (aeval_sum_elim t).toRingHom (linear_form_polynomial_equivalences_and_derivatives x) = 0 := by
    rw [← aeval_decomposition_sum_type]
    exact hz
  have total_coeff_degree : (mv_to_poly_equiv V).natDegree ≠ 0 := by
    intro h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hc, Polynomial.eval₂_C] at hpz
    have h1 : (mv_to_poly_equiv V).coeff 0 = 0 := aeval_sum_elim_injective ht (by simpa using hpz)
    exact hirr.ne_zero (by rw [hc, h1, map_zero])
  rw [aeval_decomposition_sum_type, equiv_pderiv_inr_none]
  exact eval₂_derivative_ne_zero (FractionRing (MvPolynomial (ι ⊕ Fin s) F))
      (FractionRing (MvPolynomial ι K)) _
    (aeval_sum_elim_injective ht) hirr total_coeff_degree hpz

end auxiliary_divisor_statement

open auxiliary_divisor_statement in
theorem main_theorem_12 : auxiliary_divisor_statement := by
  intro s F K ι _ _ _ _ _ W x t hW ht hz
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨V, hirr, hdvd, hV⟩ := irreducible_factor_killed_by_ring_hom (aeval (eval_map_with_constants x t)).toRingHom hW hz
  replace hV : aeval (eval_map_with_constants x t) V = 0 := hV
  have hD := derivative_nonzero_for_irreducible_algebraic_independent ht hirr hV
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hirr.ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (V.coeff α)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ inv_ne_zero hα
  have h_alg_map_in_e : algebraMap F K c ≠ 0 := (map_ne_zero _).mpr hc0
  have h_intro_var_10 : ∀ P, aeval (eval_map_with_constants x t) (C c * P) =
      C (algebraMap F K c) * aeval (eval_map_with_constants x t) P := by
    intro P
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_apply]
  have hVW : C c * V ∣ W := (IsUnit.mul_left_dvd ((Ne.isUnit hc0).map C)).mpr hdvd
  have hQ : aeval (eval_map_with_constants x t) (pderiv (.inr none) (C c * V)) ≠ 0 := by
    rw [pderiv_C_mul, h_intro_var_10]
    exact mul_ne_zero (by simpa using h_alg_map_in_e) hD
  have total_coeff_degree : (aeval (eval_map_with_constants x t) (pderiv (.inr none) (C c * V))).totalDegree ≤
      W.totalDegree := by
    obtain ⟨U, hU⟩ := hVW
    have h_bound_24 : U ≠ 0 := by
      rintro rfl
      exact hW (by simpa using hU)
    have hV0 : C c * V ≠ 0 := mul_ne_zero (by simpa using hc0) hirr.ne_zero
    have h1 := total_degree_bound_under_linear_substitution (R := F) (A := K) (eval_map_with_constants x t)
        (substitution_totalDegree_le_one x t)
      (pderiv (.inr none) (C c * V))
    have h2 := pderiv_total_degree_le_coeff_nat_abs_norm (.inr none) (C c * V)
    have h3 : (C c * V).totalDegree ≤ W.totalDegree := by
      rw [hU, totalDegree_mul_of_isDomain hV0 h_bound_24]
      exact Nat.le_add_right _ _
    exact h1.trans (h2.trans h3)
  obtain ⟨μ, hμ, h_mu_comm⟩ := exists_nonvanishing_natural_evaluation hQ total_coeff_degree
  refine ⟨C c * V, μ, hVW, ⟨α, by rw [coeff_C_mul, hc, inv_mul_cancel₀ hα]⟩, hμ, ?_, ?_, ?_⟩
  · rw [← eval_aeval_shift, h_intro_var_10, hV, mul_zero, map_zero]
  · rwa [← eval_aeval_shift]
  · intro l
    have h := partial_derivative_chain_rule_polynomial_substitution_derivative_equivalences x t l (C c * V)
    rw [h_intro_var_10, hV, mul_zero, map_zero] at h
    have h2 := congrArg (eval fun l => (μ l : K)) h
    rw [map_zero, map_add, MvPolynomial.eval_mul, eval_C, eval_aeval_shift,
        eval_aeval_shift] at h2
    linear_combination -h2

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
