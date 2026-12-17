import Proofs.auxiliary_transcendence
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition

def eval_tau_vars_as_algebra_hom {τ σ F : Type} [CommRing F] (w : τ → F) :
    MvPolynomial (τ ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F :=
  aeval (Sum.elim (fun k => C (w k)) X)

theorem subst_eq_eval_tau_hom {τ σ F : Type} [CommRing F] (w : τ → F) (R : MvPolynomial (τ ⊕ σ) ℤ) :
    height_bound_framework_3.recursive_height_bound_chain.subst w R = eval_tau_vars_as_algebra_hom w R := rfl

def lift_poly_with_tau_coefficients {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    MvPolynomial (τ ⊕ σ) ℤ :=
  ∑ α : Q.support, X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) 1

theorem eval_lift_matches_original {τ σ F S : Type} [CommRing F] [CommRing S] [Algebra F S]
    (Q : MvPolynomial σ F)
    (p : Q.support → τ) (φ : τ ⊕ σ → S) (hφ : ∀ α, φ (Sum.inl (p α)) = algebraMap F S (Q.coeff α)) :
    aeval φ (lift_poly_with_tau_coefficients Q p) = aeval (φ ∘ Sum.inr) Q := by
  classical
  conv_rhs => rw [Q.as_sum]
  rw [lift_poly_with_tau_coefficients, map_sum, map_sum, ← Finset.sum_coe_sort Q.support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, hφ, aeval_monomial, aeval_monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp

theorem eval_lift_recovers_Q {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ)
    (w : τ → F)
    (hw : ∀ α, w (p α) = Q.coeff α) : eval_tau_vars_as_algebra_hom w (lift_poly_with_tau_coefficients Q p) = Q := by
  have h := eval_lift_matches_original (S := MvPolynomial σ F) Q p (Sum.elim (fun k => C (w k)) X)
    (fun α => by simp [hw, MvPolynomial.algebraMap_eq])
  simp only [Function.comp_def, Sum.elim_inr, aeval_X_left_apply] at h
  rw [eval_tau_vars_as_algebra_hom]
  convert h using 3 <;> exact Subsingleton.elim _ _

theorem lift_poly_degree_bound {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    main_estimates_and_descent (Q.totalDegree + 1 + Q.support.card) (lift_poly_with_tau_coefficients Q p) := by
  classical
  have hm : ∀ α : Q.support, main_estimates_and_descent Q.totalDegree
      (monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) (1 : ℤ) : MvPolynomial (τ ⊕ σ) ℤ) := by
    intro α
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact le_totalDegree α.2
    · change height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height _ ≤ _
      rw [height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.coeff_nat_abs_monomial]
      simpa using Nat.one_le_two_pow
  have h := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds (σ := τ ⊕ σ) (g := 1 + Q.totalDegree)
      Finset.univ
    (fun α : Q.support => X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ))
        (1 : ℤ))
    (fun α _ => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _) (hm α))
  simpa [lift_poly_with_tau_coefficients, Finset.card_univ, Fintype.card_coe, add_comm] using h

theorem coeff_of_eval_tau_hom {π σ F : Type} [CommRing F] (w : π → F) (R : MvPolynomial (π ⊕ σ) ℤ)
    (β : σ →₀ ℕ) :
    (eval_tau_vars_as_algebra_hom w R).coeff β = aeval w ((sumAlgEquiv ℤ σ π (rename Sum.swap R)).coeff β) := by
  have h : (eval_tau_vars_as_algebra_hom w : MvPolynomial (π ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F).toRingHom =
      (map (aeval w).toRingHom).comp ((sumAlgEquiv ℤ σ π).toRingHom.comp
          (rename Sum.swap).toRingHom) := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | i <;> simp [eval_tau_vars_as_algebra_hom, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  have := congrArg (fun f => (f R).coeff β) h
  simpa [coeff_map] using this

theorem pderiv_commutes_with_aeval_linear {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (f : σ → MvPolynomial σ' A) (i : σ) (i' : σ')
    (hf : ∀ j, pderiv i' (f j) = if j = i then 1 else 0)
    (P : MvPolynomial σ R) : pderiv i' (aeval f P) = aeval f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hf, Derivation.leibniz, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp [mul_comm]

theorem total_degree_bound_under_linear_substitution {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (f : σ → MvPolynomial σ' A) (hf : ∀ j, (f j).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simpa [Finsupp.sum] using le_totalDegree hα

theorem support_card_bound_substitution_evaluation_and_degree_bounds {σ F : Type} [Fintype σ] [CommRing F] (Q : MvPolynomial σ F) :
    Q.support.card ≤ (Q.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have h : Fintype.card Q.support ≤ Fintype.card (σ → Fin (Q.totalDegree + 1)) :=
    Fintype.card_le_of_injective (fun α i => ⟨(α : σ →₀ ℕ) i,
      Nat.lt_succ_of_le ((monomial_le_degreeOf i α.2).trans (degreeOf_le_totalDegree Q i))⟩)
      (fun α β h => Subtype.ext (Finsupp.ext fun i => by simpa using congrFun h i))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

def mv_to_poly_equiv {τ : Type} {s : ℕ} (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ (τ ⊕ Fin s) (rename (Sum.elim (fun k => some (Sum.inl k))
      (Option.map Sum.inr)) R)

theorem option_poly_degree_preservation {τ : Type} {s g : ℕ} {R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ}
    (hR : main_estimates_and_descent g R) :
    bounded_univariate_poly_of_mv g (mv_to_poly_equiv R) :=
  height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.option_equiv_preserves_property_polynomial_norm_height_bounds
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves hR _)

theorem option_poly_map_commutes {τ F : Type} [CommRing F] {s : ℕ} (w : τ → F)
    (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    (mv_to_poly_equiv R).map (eval_tau_vars_as_algebra_hom w : MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial
      (Fin s) F).toRingHom = optionEquivLeft F (Fin s) (eval_tau_vars_as_algebra_hom w R) := by
  have h : (Polynomial.mapRingHom (eval_tau_vars_as_algebra_hom w :
      MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom).comp
      ((optionEquivLeft ℤ (τ ⊕ Fin s)).toRingHom.comp (rename (Sum.elim (fun k => some (Sum.inl k))
        (Option.map Sum.inr))).toRingHom) =
      (optionEquivLeft F (Fin s)).toRingHom.comp (eval_tau_vars_as_algebra_hom w).toRingHom := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | (_ | i) <;> simp [eval_tau_vars_as_algebra_hom, optionEquivLeft_X_none, optionEquivLeft_X_some,
        optionEquivLeft_C]
  exact RingHom.congr_fun h R

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition

theorem witt_poly_eval_factorization {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') t = (aeval t).toRingHom.comp
      (eval_tau_vars_as_algebra_hom c' : MvPolynomial (γ' ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom :=
  ringHom_ext (fun r => by simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous])
      (fun i => by rcases i with k | i <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, eval_tau_vars_as_algebra_hom])

theorem eval2_option_equiv_left_aeval {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ}
    (t : Fin s → K) (y : K)
    (Q : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) Q).eval₂ (aeval t).toRingHom y =
        aeval (fun o : Option (Fin s) => o.elim y t) Q := by
  have h : (Polynomial.eval₂RingHom (aeval t).toRingHom y).comp
      (optionEquivLeft F (Fin s)).toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim y t)).toRingHom :=
    ringHom_ext (fun r => by simp [optionEquivLeft_C])
      (fun i => by rcases i with _ | i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some])
  exact RingHom.congr_fun h Q

def loc_scale {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (q.coeff k * ℓ ^ (D - k)) * Polynomial.X ^ k

theorem scaled_polynomial_coeff_formula {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) (k : ℕ) :
    (loc_scale ℓ D q).coeff k = if k ≤ D then q.coeff k * ℓ ^ (D - k) else 0 := by
  rw [loc_scale, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem scaled_polynomial_degree_bound {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) :
    (loc_scale ℓ D q).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

theorem eval2_scaled_polynomial_expansion {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ℓ : R) (D : ℕ)
    (q : Polynomial R)
    (y : S) : (loc_scale ℓ D q).eval₂ f (f ℓ * y) = f ℓ ^ D * ∑ k ∈ Finset.range (D + 1),
        f (q.coeff k) * y ^ k := by
  rw [loc_scale, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow,
    ← pow_sub_mul_pow (f ℓ) hk]
  ring

theorem degree_bound_composition_polynomial_lift_degree_substitution_bounds {σ : Type} {m D : ℕ} {ℓ : MvPolynomial σ ℤ}
    {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv m q) (hℓ : main_estimates_and_descent m ℓ) : bounded_univariate_poly_of_mv (D + m + D * m) (loc_scale ℓ D q) := by
  refine ⟨(scaled_polynomial_degree_bound ℓ D q).trans (by omega), fun k => ?_⟩
  rw [scaled_polynomial_coeff_formula]
  split_ifs with hk
  · refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 ?_ (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height
      (hq.2 k) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound hℓ (D - k)))
    have := Nat.mul_le_mul_right m (Nat.sub_le D k)
    linarith
  · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _

theorem degree_bound_add_monomial {σ : Type} {m d : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : bounded_univariate_poly_of_mv m p)
    (hd : d ≤ m) : bounded_univariate_poly_of_mv (m + 1) (Polynomial.X ^ d + p) := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by have := hp.1; omega)), fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound ?_ (hp.2 k)
  split_ifs
  · simpa using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := σ) (g := m) (m := 1)
      (by simpa using Nat.one_le_two_pow)
  · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x m

theorem nonvanishing_criterion {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F)
    (t : Fin s → K)
    (h_total_degree_bound_2 : K) (ℓ : MvPolynomial (γ' ⊕ Fin s) ℤ) (d : ℕ)
    (W : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
    (hW : W.degree = d) (hℓ : eval_tau_vars_as_algebra_hom c' ℓ ≠ 0)
    (exists_orthogonal_nilpotent_element : ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < d →
      b.eval₂ (aeval t).toRingHom h_total_degree_bound_2 = 0 → b = 0) :
    multivariate_polynomial_homogeneous.recursive_system_structure.polynomial_coefficient_vanishing_integral_over_ideal (algebraMap F K ∘ c') t (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') t ℓ * h_total_degree_bound_2)
        W := by
  intro a ha hav k
  by_cases h0 : a = 0
  · simp [h0]
  have he := witt_poly_eval_factorization c' t
  have block_sign_matrix : a.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hW ▸ ha)
  have hb : ((a.map (eval_tau_vars_as_algebra_hom c').toRingHom).comp
      (Polynomial.C (eval_tau_vars_as_algebra_hom c' ℓ) * Polynomial.X)).natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_comp_le) ?_
    have h1 : (Polynomial.C (eval_tau_vars_as_algebra_hom c' ℓ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h2 : (a.map (eval_tau_vars_as_algebra_hom c').toRingHom).natDegree ≤ a.natDegree :=
        Polynomial.natDegree_map_le
    calc (a.map (eval_tau_vars_as_algebra_hom c').toRingHom).natDegree *
          (Polynomial.C (eval_tau_vars_as_algebra_hom c' ℓ) * Polynomial.X).natDegree
        ≤ a.natDegree * 1 := Nat.mul_le_mul h2 h1
      _ < d := by simpa using block_sign_matrix
  have homogeneous_form_eval_diophantine_approximation_main_2 : ((a.map (eval_tau_vars_as_algebra_hom c').toRingHom).comp
      (Polynomial.C (eval_tau_vars_as_algebra_hom c' ℓ) * Polynomial.X)).eval₂
      (aeval t).toRingHom h_total_degree_bound_2 = 0 := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h1 : (aeval t).toRingHom (eval_tau_vars_as_algebra_hom c' ℓ) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c') t ℓ := by
      rw [he]; rfl
    rw [h1, ← he]
    exact hav
  rcases Polynomial.comp_eq_zero_iff.mp (exists_orthogonal_nilpotent_element _ hb homogeneous_form_eval_diophantine_approximation_main_2) with h | ⟨_, h⟩
  · have h1 := congrArg (fun q => q.coeff k) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [he]
    change (aeval t) ((eval_tau_vars_as_algebra_hom c').toRingHom (a.coeff k)) = 0
    rw [h1, map_zero]
  · have h1 := congrArg (fun q => q.coeff 1) h
    simp at h1
    exact absurd h1 hℓ

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition

theorem pderiv_commutes_with_substitution_polynomial_lift_degree_substitution_bounds {τ σ F : Type} [CommRing F] [DecidableEq σ] (w : τ → F) (i : σ)
    (R : MvPolynomial (τ ⊕ σ) ℤ) : pderiv i (eval_tau_vars_as_algebra_hom w R) =
        eval_tau_vars_as_algebra_hom w (pderiv (Sum.inr i) R) := by
  classical
  refine pderiv_commutes_with_aeval_linear _ (Sum.inr i) i (fun j => ?_) R
  rcases j with k | j
  · simp
  · simp [pderiv_X, Pi.single_apply]

def aeval_substitution_alg_hom {τ ι : Type} {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ →ₐ[ℤ] MvPolynomial (τ ⊕ Option (Fin s)) ℤ :=
  aeval (Sum.elim (fun k => X (Sum.inl k))
      (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o))))

def eval_eliminate_index_vars_field {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (ι ⊕ Option (Fin s)) F →ₐ[F] MvPolynomial (Option (Fin s)) F :=
  aeval (Sum.elim (fun l => C (μ l : F)) X)

theorem eval_elim_commutes_with_substitution {τ ι F : Type} [CommRing F] {s : ℕ} (w : τ → F) (μ : ι → ℕ)
    (R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ) :
    eval_tau_vars_as_algebra_hom w (aeval_substitution_alg_hom μ R) = eval_eliminate_index_vars_field μ (eval_tau_vars_as_algebra_hom w R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp [eval_tau_vars_as_algebra_hom, aeval_substitution_alg_hom, eval_eliminate_index_vars_field]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    rcases i with k | l | o <;> simp [eval_tau_vars_as_algebra_hom, aeval_substitution_alg_hom, eval_eliminate_index_vars_field]

theorem total_degree_nonincreasing_under_substitution {ι F : Type} [Field F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    (eval_eliminate_index_vars_field μ R).totalDegree ≤ R.totalDegree :=
  total_degree_bound_under_linear_substitution _ (fun j => by
    rcases j with l | o
    · exact (totalDegree_C _).le.trans zero_le_one
    · exact (totalDegree_X o).le) R

theorem pderiv_none_commutes_with_substitution {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ)
    (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv none (eval_eliminate_index_vars_field μ R) = eval_eliminate_index_vars_field μ (pderiv (Sum.inr none) R) := by
  classical
  refine pderiv_commutes_with_aeval_linear _ (Sum.inr none) none (fun j => ?_) R
  rcases j with l | o
  · simp
  · simp [pderiv_X, Pi.single_apply]

theorem divisor_total_degree_leq {σ F : Type} [Field F] {V W : MvPolynomial σ F} (hW : W ≠ 0)
    (h : V ∣ W) :
    V.totalDegree ≤ W.totalDegree := by
  obtain ⟨q, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hW) (right_ne_zero_of_mul hW)]
  omega

theorem poly_height_le_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : bounded_univariate_poly_of_mv g q)
    (hg : g ≤ g') : bounded_univariate_poly_of_mv g' q :=
  ⟨h.1.trans hg, fun k => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 hg (h.2 k)⟩

theorem degree_one_is_any {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  simpa using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := σ) (g := g) (m := 1)
      (by simpa using Nat.one_le_two_pow)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results.substitution_evaluation_and_degree_bounds
