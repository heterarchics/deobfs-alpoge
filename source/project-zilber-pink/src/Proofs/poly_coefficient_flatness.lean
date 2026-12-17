import Proofs.cyclotomic_height_bounds
import Proofs.flat_vanishing_divisibility

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.polynomial_degree_bounds_approximation
open Polynomial
theorem existence_delta_property {σ A : Type} [CommRing A] [Algebra (MvPolynomial σ ℂ) A] {e : ℕ} {x : A} {p : (MvPolynomial σ ℂ)[X]} (p0 : p ≠ 0)
    (p1 : p.natDegree ≤ e) (p2 : cyclic_vector_property_cartan_subalgebra_spectral e p) (two_pow_le_ack_three : aeval x p = 0) (k : Fin (e + 1)) : ∃ c : Fin (e + 1) → MvPolynomial σ ℂ,
      (∀ j, (c j).totalDegree ≤ e) ∧ ∑ j, algebraMap _ A (c j) * x ^ (j : ℕ) = algebraMap _ A p.leadingCoeff * x * x ^ (k : ℕ) := by
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ : ∃ q : (MvPolynomial σ ℂ)[X], q.natDegree < e + 1 ∧ cyclic_vector_property_cartan_subalgebra_spectral e q ∧
      aeval x q = algebraMap _ A p.leadingCoeff * x ^ ((k : ℕ) + 1) := by
    obtain l | l := (Nat.lt_succ_iff.1 k.2).lt_or_eq
    · refine ⟨monomial (k + 1) p.leadingCoeff, (natDegree_monomial_le _).trans_lt (by omega), fun i => ?_, aeval_monomial _⟩
      rw [coeff_monomial]
      split_ifs
      exacts [p2 _, by simp]
    · have a := congrArg (aeval x) (p * X ^ (e + 1 - p.natDegree)).eraseLead_add_monomial_natDegree_leadingCoeff
      have d : (p * X ^ (e + 1 - p.natDegree)).natDegree = e + 1 := by rw [natDegree_mul_X_pow _ p0]; omega
      refine ⟨-(p * X ^ (e + 1 - p.natDegree)).eraseLead, ?_, fun i => ?_, ?_⟩
      · rw [natDegree_neg]
        exact (eraseLead_natDegree_le _).trans_lt (by omega)
      · rw [coeff_neg, MvPolynomial.totalDegree_neg, eraseLead_coeff, coeff_mul_X_pow']
        split_ifs
        exacts [by simp, p2 _, by simp]
      · rw [map_add, aeval_monomial, d, leadingCoeff_mul_X_pow, map_mul, two_pow_le_ack_three, zero_mul] at a
        rw [map_neg, l]
        linear_combination -a
  refine ⟨fun j => q.coeff j, fun j => pm_identity j, ?_⟩
  rw [mul_assoc, ← pow_succ', ← ev_negation_identity, aeval_eq_sum_range' q_bracket_bound, Finset.sum_range]
  simp only [Algebra.smul_def]
theorem multivariate_algebraic_independence_bound {n e : ℕ} {κ A : Type} [Fintype κ] [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra (MvPolynomial (Fin n) ℂ) A]
    (hC : ∀ c, algebraMap (MvPolynomial (Fin n) ℂ) A (.C c) = algebraMap ℂ A c)
    (inj : ∀ r, algebraMap (MvPolynomial (Fin n) ℂ) A r = 0 → r = 0) {φ : κ → A}
    (h : ∀ i, ∃ p : (MvPolynomial (Fin n) ℂ)[X], p ≠ 0 ∧ p.natDegree ≤ e ∧ cyclic_vector_property_cartan_subalgebra_spectral e p ∧ aeval (φ i) p = 0) :
    ∀ P : MvPolynomial κ ℂ, MvPolynomial.aeval φ P ≠ 0 → ∃ r : MvPolynomial (Fin n) ℂ, r ≠ 0 ∧
      r.totalDegree ≤ (e + 1) ^ Fintype.card κ * (Fintype.card κ * e + e) * P.totalDegree ∧ MvPolynomial.aeval φ P ∣ algebraMap _ A r := by
  classical
  choose p p0 p1 p2 two_pow_le_ack_three using h
  choose a c1 c2 using fun i => existence_delta_property (p0 i) (p1 i) (p2 i) (two_pow_le_ack_three i)
  obtain ⟨b, hb⟩ : ∃ b : (κ → Fin (e + 1)) → A, ∀ ν, b ν = ∏ i, φ i ^ (ν i : ℕ) := ⟨_, fun _ => rfl⟩
  have index_three : b ≠ 0 := fun z => by simpa [hb] using congrFun z 0
  have height_zero_real : ∀ i, structure_lt_m (σ := Fin n) b e (algebraMap _ A (p i).leadingCoeff * φ i) := fun i =>
    ⟨.of fun ν μ => ∑ j, if μ = Function.update ν i j then a i (ν i) j else 0, fun ν μ =>
      MvPolynomial.totalDegree_finsetSum_le fun j _ => by
        split_ifs
        exacts [c1 _ _ _, by simp], funext fun ν => by
      have u : ∀ j, b (Function.update ν i j) = φ i ^ (j : ℕ) * ∏ l ∈ Finset.univ.erase i, φ l ^ (ν l : ℕ) := fun j => by
        rw [hb, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun l m => by rw [Function.update_of_ne (Finset.ne_of_mem_erase m)])
      have v := u (ν i)
      rw [Function.update_eq_self] at v
      rw [Pi.smul_apply, v, smul_eq_mul, ← mul_assoc, ← c2]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_sum, Finset.sum_mul, apply_ite (algebraMap _ A),
        map_zero, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, u, mul_assoc]⟩
  have dg : ∀ s : Finset κ, (∏ j ∈ s, (p j).leadingCoeff).totalDegree ≤ Fintype.card κ * e := fun s =>
    (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun j _ => p2 j _).trans
      (Nat.mul_le_mul_right e s.card_le_univ))
  have r1 : ∀ i, structure_lt_m (σ := Fin n) b (Fintype.card κ * e + e) (algebraMap _ _ (∏ j, (p j).leadingCoeff) * φ i) := fun i => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc]
    exact (bounded_degree_scalar_action_algebra_map (dg _)).mul (height_zero_real i)
  have hc := (dg Finset.univ).trans (Nat.le_add_right _ e)
  have zero_pos_def := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => leadingCoeff_ne_zero.2 (p0 i)
  generalize ∏ j, (p j).leadingCoeff = D at r1 hc zero_pos_def
  generalize Fintype.card κ * e + e = c at r1 hc ⊢
  have r2 : ∀ (ν : κ → ℕ) (s : Finset κ), structure_lt_m (σ := Fin n) b (c * ∑ i ∈ s, ν i) (∏ i ∈ s, (algebraMap _ _ D * φ i) ^ ν i) := fun ν s => by
    induction s using Finset.induction_on with
    | empty => simpa using bounded_degree_scalar_action_algebra_map (σ := Fin n) (b := b) (r := 1) (e := 0) (by simp)
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_add]; exact ((r1 i).pow _).mul ih
  intro P y0_in_domain_X
  have minimum_exponential_sum_implies_zero_derivative : structure_lt_m (σ := Fin n) b (c * P.totalDegree) (algebraMap _ _ D ^ P.totalDegree * MvPolynomial.aeval φ P) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_induction _ _ (fun _ _ => structure_lt_m.add) (by simpa using bounded_degree_scalar_action_algebra_map (σ := Fin n) (b := b) (r := 0) (by simp))
      fun ν hν => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (MvPolynomial.le_totalDegree hν)
    convert ((r2 ν ν.support).mul ((bounded_degree_scalar_action_algebra_map (r := D) hc).pow k)).mul (bounded_degree_scalar_action_algebra_map (MvPolynomial.totalDegree_C (P.coeff ν)).le) using 1
    · rw [hk, mul_add]
      rfl
    · rw [hk, pow_add, hC]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      ring
  obtain ⟨r, height_zero_real, fin24_to_fin4_integer_table, hz⟩ := minimum_exponential_sum_implies_zero_derivative.divisibility_lift_from_elements index_three (mul_ne_zero (pow_ne_zero _ (mt (inj D) zero_pos_def)) y0_in_domain_X)
  exact ⟨r, height_zero_real, by rwa [Fintype.card_fun, Fintype.card_fin, ← mul_assoc] at fin24_to_fin4_integer_table, (dvd_mul_left _ _).trans hz⟩
end almost_complex_lattice_automorphic.H.polynomial_degree_bounds_approximation

namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.flat_vanishing_divisibility
open Matrix MvPolynomial
theorem flatness_implies_vanishing_criterion : fast_growing_bounds_algebraic.transcendence_flatness_framework.flatness_vanishing_criterion := by
  intro A _ _ N R _ h1 κ _ φ I normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound hk h2 h3
  have sz : (normalized_valuation_ratio_diophantine_approximation_and_valuation + 1) ^ Fintype.card κ * (Fintype.card κ * normalized_valuation_ratio_diophantine_approximation_and_valuation + normalized_valuation_ratio_diophantine_approximation_and_valuation) ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation := by
    have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
    have : Fintype.card κ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_self_add.trans hk
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  let j : MvPolynomial (Fin (N + 1)) ℂ →ₐ[ℂ] Polynomial A := aeval fun i => Polynomial.C ((φ ∘ I) i) * Polynomial.X
  letI := j.toRingHom.toAlgebra
  have key : ∀ (r : MvPolynomial (Fin (N + 1)) ℂ) y, R.Flat r.totalDegree y → Polynomial.C y ∣ j r → r = 0 := fun r y hy h => by
    rw [← sum_homogeneousComponent r] at h ⊢
    refine Finset.sum_eq_zero fun i hi => flat_homogeneous_vanishes (h1 _ h2) i _ (homogeneousComponent_isHomogeneous i r) ?_
    obtain ⟨z, hz⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).1 h i
    simp only [j, map_sum, hom _ (homogeneousComponent_isHomogeneous _ r), Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, if_pos hi] at hz
    exact hz ▸ flat_mul_right (fun w hw => hy w (hw.trans (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))) z
  have al : ∀ a, ∃ p : Polynomial (MvPolynomial (Fin (N + 1)) ℂ), p ≠ 0 ∧ p.natDegree ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ H.polynomial_degree_bounds_approximation.cyclic_vector_property_cartan_subalgebra_spectral normalized_valuation_ratio_diophantine_approximation_and_valuation p ∧
      Polynomial.aeval (Polynomial.C (φ a) * Polynomial.X) p = 0 := fun a => by
    obtain ⟨e, l, P, P0, poly_q, lie_adjoint_and_bilinear_forms⟩ := h3 a
    replace l := poly_q.totalDegree_le.trans l
    refine ⟨optionEquivLeft ℂ _ P, (map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 P0, (natDegree_optionEquivLeft _ _).trans_le
      ((degreeOf_le_totalDegree _ _).trans l), fun i => (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans l, ?_⟩
    have := hom (fun o : Option _ => φ (o.elim a I)) poly_q
    rw [lie_adjoint_and_bilinear_forms, map_zero, zero_mul] at this
    exact (DFunLike.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom j.toRingHom _).comp (optionEquivLeft ℂ _).toRingEquiv.toRingHom)
      (g := (aeval _).toRingHom) (fun c => by simp [j]) fun o => by cases o <;> simp [j]) P).trans this
  have hc := H.polynomial_degree_bounds_approximation.multivariate_algebraic_independence_bound j.commutes (fun r e => key r 0 (fun w _ => (is_linear_map R w).map_zero) (Dvd.intro 0 ((mul_zero _).trans e.symm))) al
  generalize (normalized_valuation_ratio_diophantine_approximation_and_valuation + 1) ^ Fintype.card κ * (Fintype.card κ * normalized_valuation_ratio_diophantine_approximation_and_valuation + normalized_valuation_ratio_diophantine_approximation_and_valuation) = c at hc sz
  refine ⟨c, sz, fun e P poly_q lie_adjoint_and_bilinear_forms => by_contra fun y0_in_domain_X => ?_⟩
  have := hc P
  rw [hom φ poly_q] at this
  obtain ⟨r, height_zero_real, r1, r2⟩ := this (mul_ne_zero (Polynomial.C_ne_zero.2 y0_in_domain_X) (pow_ne_zero _ Polynomial.X_ne_zero))
  exact height_zero_real (key r _ (fun w hw => lie_adjoint_and_bilinear_forms w (hw.trans (r1.trans (Nat.mul_le_mul_left c poly_q.totalDegree_le)))) (dvd_of_mul_right_dvd r2))
end almost_complex_lattice_automorphic.transcendence_flatness_framework.flat_vanishing_divisibility
