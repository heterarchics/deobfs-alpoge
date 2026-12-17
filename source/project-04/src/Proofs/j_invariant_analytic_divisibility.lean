module
public import Proofs.torsion_bound_weierstrass
public import Proofs.truncated_poly_valuation
public import Proofs.vanishing_order_divisibility
public import Proofs.analytic_j_invariant
public import Proofs.poly_coeff_factorization
public import Proofs.modular_j_derivative

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open Polynomial UpperHalfPlane Filter

private lemma j_invariant_analytic_at (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => modular_j_invariant_ratio (ofComplex z)) (τ : ℂ) :=
  (DifferentiableOn.analyticOnNhd (fun z hz =>
    (derivative_of_j_invariant ⟨z, hz⟩).differentiableAt.differentiableWithinAt)
    isOpen_upperHalfPlaneSet) τ τ.im_pos

private lemma eval_comp_ring_hom_identity {K : Subfield ℂ} (x₀ : K) (y : ℂ) :
    (evalRingHom y).comp ((mapRingHom K.subtype).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id K)) ![Polynomial.C x₀, Polynomial.X])) =
    (MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    fin_cases i <;> simp

private lemma polynomial_eval_map_commute {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (x₀ : K) (y : ℂ) :
    ((bivariate_polynomial_substitution (RingHom.id K) Q x₀).map (mapRingHom K.subtype)).map (evalRingHom y) =
      Q.map ((MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype)) := by
  rw [bivariate_polynomial_substitution, Polynomial.map_map, Polynomial.map_map, RingHom.comp_assoc,
    ← eval_comp_ring_hom_identity x₀ y]

theorem divisibility_and_root_of_transformed_polynomial {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (hQ : Q.Monic) {ιF : Type} [Fintype ιF] (F : ιF → ℍ → ℍ → ℂ)
    (H_product_rule : ∀ z₁ z₂ : ℍ, Q.map ((MvPolynomial.eval ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂]).comp
      (MvPolynomial.map K.subtype)) = ∏ k, (X - C (F k z₁ z₂)))
    (τ₀ τ₁ : ℍ) (x₀ x₁ : K) (hx₀ : (x₀ : ℂ) = modular_j_invariant_ratio τ₀) (hx₁ : (x₁ : ℂ) = modular_j_invariant_ratio τ₁)
    (h0 : modular_j_invariant_ratio τ₁ ≠ 0) (h_1728_ne_zero : modular_j_invariant_ratio τ₁ ≠ 1728) (e : ℕ)
    (hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (bivariate_polynomial_substitution (RingHom.id K) Q x₀).coeff i) ∧
    ∀ (k₀ : ιF) (H : ℂ → ℂ), ContinuousAt H τ₁ →
      (∀ᶠ z in nhds (τ₁ : ℂ), F k₀ τ₀ (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₁) ^ e * H z) →
      ∀ h : H τ₁ ∈ K, (truncated_polynomial_transform (bivariate_polynomial_substitution (RingHom.id K) Q x₀) x₁ e).IsRoot ⟨H τ₁, h⟩ := by
  classical
  set S := bivariate_polynomial_substitution (RingHom.id K) Q x₀ with hS
  have h_monic_4 : S.Monic := hQ.map _
  have h_remainder_25 : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have hcard : Fintype.card ιF = Q.natDegree := by
    have h := congrArg natDegree (H_product_rule τ₀ τ₀)
    rw [hQ.natDegree_map, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)] at h
    simpa using h.symm
  have hP : ∀ w : ℍ, (S.map (mapRingHom K.subtype)).map (evalRingHom (modular_j_invariant_ratio w)) =
      ∏ k, (X - C (F k τ₀ w)) := by
    intro w
    rw [hS, polynomial_eval_map_commute, hx₀]
    exact H_product_rule τ₀ w
  have h_deg : ∀ i ≤ Q.natDegree, ∀ z : ℂ,
      ((S.coeff i).map K.subtype).eval (modular_j_invariant_ratio (ofComplex z)) =
        ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) := by
    intro i hi z
    have h3 := congrArg (fun p => p.coeff i) (hP (ofComplex z))
    simp only [coeff_map, coe_mapRingHom, coe_evalRingHom] at h3
    rw [h3]
    simp_rw [sub_eq_add_neg, ← map_neg C]
    rw [Finset.prod_X_add_C_coeff _ _ (by simpa [hcard] using hi)]
    simp only [Finset.card_univ, hcard]
  have hdvd : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ S.coeff i := by
    intro i
    by_cases hi : i ≤ Q.natDegree
    swap
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
    apply vanishing_order_divisibility K.subtype _ τ₁ x₁ hx₁ h0 h_1728_ne_zero
    rw [show (fun z : ℂ => ((S.coeff i).map K.subtype).eval (modular_j_invariant_ratio (ofComplex z))) =
      fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) from funext (h_deg i hi)]
    have hg : ∀ k, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
        ∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (z - τ₁) ^ e • g z :=
      fun k => (natCast_le_analyticOrderAt (hF k).1).mp (hF k).2
    choose g hga h_estimate_2 using hg
    refine (natCast_le_analyticOrderAt ?_).mpr
      ⟨fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
        ∏ k ∈ t, -g k z, ?_, ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hF k).1.neg
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hga k).neg
    · filter_upwards [Filter.eventually_all.mpr h_estimate_2] with z hz
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.prod_congr rfl fun k _ => show -F k τ₀ (ofComplex z) =
        (z - τ₁) ^ e * -g k z by rw [hz k, smul_eq_mul]; ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ht.2, ← pow_mul, mul_comm e]
  refine ⟨hdvd, ?_⟩
  intro k₀ H h_continuous_on kernel_ball_eq hmem
  have hq : ∀ k, ∃ height_invariance_and_tuple_bounds : ℂ → ℂ, AnalyticAt ℂ height_invariance_and_tuple_bounds τ₁ ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₁) ^ e * height_invariance_and_tuple_bounds z) ∧
      (analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ = e → height_invariance_and_tuple_bounds τ₁ ≠ 0) :=
    fun k => analytic_factorization_j_invariant (hF k).1 h0 h_1728_ne_zero e (hF k).2
  choose height_invariance_and_tuple_bounds h_multiplier h_multiplier_structure _ using hq
  let H' : ιF → ℂ → ℂ := fun k => if k = k₀ then H else height_invariance_and_tuple_bounds k
  have a_sq_le_j := j_invariant_analytic_at τ₁
  have j_nonzero : ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, modular_j_invariant_ratio (ofComplex z) ≠ (x₁ : ℂ) := by
    rcases a_sq_le_j.eventually_eq_or_eventually_ne (analyticAt_const (v := (x₁ : ℂ))) with h | h
    · exfalso
      have htop : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt
          (fun z : ℂ => ((X - C x₁).map K.subtype).eval (modular_j_invariant_ratio (ofComplex z))) (τ₁ : ℂ) := by
        rw [analyticOrderAt_eq_top.mpr]
        · exact le_top
        · filter_upwards [h] with z hz
          simp [hz]
      have hd := vanishing_order_divisibility K.subtype (X - C x₁) τ₁ x₁ hx₁ h0 h_1728_ne_zero 2 htop
      have := natDegree_le_of_dvd hd (X_sub_C_ne_zero x₁)
      simp at this
    · exact h
  have bounded_integral_power_and_root := root_of_transformed_polynomial (Q := S.map (mapRingHom K.subtype))
    (h_monic_4.map _) (x := (x₁ : ℂ)) (z₀ := (τ₁ : ℂ)) (e := e)
    (J := fun z => modular_j_invariant_ratio (ofComplex z)) a_sq_le_j.continuousAt
    (by simp only [ofComplex_apply, hx₁]) j_nonzero
    (F := fun k z => F k τ₀ (ofComplex z)) (H := H')
    (fun k => by
      by_cases hk : k = k₀
      · simp only [H', hk, ite_true]; exact h_continuous_on
      · simp only [H', hk, ite_false]; exact (h_multiplier k).continuousAt)
    (by
      refine Filter.eventually_all.mpr fun k => ?_
      by_cases hk : k = k₀
      · subst hk
        filter_upwards [kernel_ball_eq] with z hz
        simp only [H', ite_true, hz, hx₁]
      · filter_upwards [h_multiplier_structure k] with z hz
        simp only [H', hk, ite_false, hz, hx₁])
    (Filter.Eventually.of_forall fun z => hP (ofComplex z))
    (by
      intro i
      rw [(h_monic_4).natDegree_map, h_remainder_25, coeff_map, coe_mapRingHom]
      simpa using Polynomial.map_dvd K.subtype (hdvd i))
    k₀
  simp only [H', ite_true] at bounded_integral_power_and_root
  rw [← isRoot_map_iff (f := K.subtype) Subtype.coe_injective, truncated_transform_commutes_with_ring_map]
  exact bounded_integral_power_and_root

end valuation_height_bounds_4.entropy_structure
