module
public import Proofs.frobenius_weighted_homogeneity
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem frobenius_int {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

theorem frobenius_nat {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := frobenius_int (p := p) (R := R) (n : ℤ)
  simpa using h

theorem pderiv_expand {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    pderiv 0 (expand p f) = (p : MvPolynomial (Fin 2) R) * X 0 ^ (p - 1) * expand p (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, mul_add]
  | mul_X f n ih =>
    by_cases h : n = 0
    · subst h
      simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul] <;> ring
    · simp [Derivation.leibniz, Derivation.leibniz_pow, ih, nsmul_eq_mul, smul_eq_mul, pderiv_X,
        Pi.single_apply, h] <;> ring

theorem pderiv_commutes_with_map_weighted_homogeneity_frobenius_approximation {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 2)
    (f : MvPolynomial (Fin 2) R) : pderiv i (map φ f) = map φ (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f n ih =>
    by_cases h : n = i
    · subst h
      simp [Derivation.leibniz, ih]
    · simp [Derivation.leibniz, ih, pderiv_X, Pi.single_apply, h]

theorem pderiv_pow_p_eq_zero (i : Fin 2) (f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) : pderiv i (f ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem expand_int_cast_eq_pow {S : Type*} [CommRing S] [CharP S p] (f : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom S) (expand p f) = map (Int.castRingHom S) f ^ p := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [expand_C, map_C, eq_intCast, ← C_pow, frobenius_int]
  | add f g hf hg => simp only [map_add, hf, hg, add_pow_char]
  | mul_X f n ih => simp only [map_mul, expand_X, ih, map_pow, map_X, mul_pow]

theorem expand_minus_pow_p_identity (Ψ : MvPolynomial (Fin 2) ℤ) :
    (p : MvPolynomial (Fin 2) ℤ) * frobenius_defect_divided p Ψ = expand p Ψ - Ψ ^ p := by
  set F := expand p Ψ - Ψ ^ p with hF
  have hdvd : ∀ m, (p : ℤ) ∣ F.coeff m := by
    intro m
    have h0 : map (Int.castRingHom (ZMod p)) F = 0 := by
      rw [hF, map_sub, map_pow, expand_int_cast_eq_pow, sub_self]
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) => q.coeff m) h0
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] at h1
    exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mp h1
  rw [frobenius_defect_divided, ← hF, Finset.mul_sum]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, C_mul_monomial, Int.mul_ediv_cancel' (hdvd m)]

theorem pderiv_defect_identity (Ψ : MvPolynomial (Fin 2) ℤ) :
    pderiv 0 (reduce_frobenius_defect p Ψ) = X 0 ^ (p - 1) * pderiv 0 (reduce_phi_mod_p p Ψ) ^ p - reduce_phi_mod_p p Ψ ^ (p - 1) * pderiv 0 (reduce_phi_mod_p p Ψ) := by
  have hp0 : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p]
    exact fun h => (Fact.out : p.Prime).ne_zero (by exact_mod_cast (C_eq_zero.mp h))
  have morphism_evaluation_at_points : pderiv 0 (frobenius_defect_divided p Ψ) = X 0 ^ (p - 1) * expand p (pderiv 0 Ψ) - Ψ ^ (p - 1) * pderiv 0 Ψ := by
    apply mul_left_cancel₀ hp0
    have h := congrArg (pderiv 0) (expand_minus_pow_p_identity (p := p) Ψ)
    rw [← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, pderiv_C_mul, map_natCast, map_sub,
      pderiv_expand, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    rw [h]
    ring
  simp only [reduce_frobenius_defect, reduce_phi_mod_p, pderiv_commutes_with_map_weighted_homogeneity_frobenius_approximation, morphism_evaluation_at_points, map_sub, map_mul, map_pow, map_X, expand_int_cast_eq_pow]

theorem linear_polynomial_transform (b : ℕ) (u v : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) :
    twisted_derivative_operator p b (Polynomial.C u * Polynomial.X + Polynomial.C v) =
      Polynomial.C (pderiv 0 u) * Polynomial.X +
        Polynomial.C (pderiv 0 v - C (b : base_ring_p p) * X 1 ^ p * X 0 ^ (p - 1) * u) := by
  have hsum : (Polynomial.C u * Polynomial.X + Polynomial.C v).sum
      (fun j q => Polynomial.monomial j (pderiv 0 q)) =
      Polynomial.C (pderiv 0 u) * Polynomial.X + Polynomial.C (pderiv 0 v) := by
    rw [Polynomial.sum_add_index _ _ (fun j q => Polynomial.monomial j (pderiv 0 q)) (fun _ => by simp)
      (fun _ _ _ => by simp [map_add]), Polynomial.C_mul_X_eq_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_C_index (by simp)]
    simp only [← Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_zero_left]
  rw [twisted_derivative_operator, hsum]
  simp [Polynomial.C_sub, Polynomial.C_mul] <;> ring

theorem weighted_homogeneous_preserved {a b d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Ψ d) :
    (reduce_phi_mod_p p Ψ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d := by
  intro m hm
  rw [reduce_phi_mod_p, MvPolynomial.coeff_map] at hm
  apply hΨ
  intro h0
  rw [h0, map_zero] at hm
  exact hm rfl

theorem euler_relation_for {a b δ : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ} (hΨ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Ψ δ) :
    (a : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 0 ^ p * pderiv 0 (reduce_phi_mod_p p Ψ) ^ p + (b : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 1 ^ p * pderiv 1 (reduce_phi_mod_p p Ψ) ^ p =
      (δ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * reduce_phi_mod_p p Ψ ^ p := by
  have h := (weighted_homogeneous_preserved (p := p) hΨ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, frobenius_nat] at h2
  linear_combination h2

theorem twisted_derivative_operator_identities : operator_identities := by
  intro p _ a b δ Ψ
  have hc := pderiv_defect_identity (p := p) Ψ
  have house_pow_le_pow_house : reduce_phi_mod_p p Ψ ^ p = reduce_phi_mod_p p Ψ ^ (p - 1) * reduce_phi_mod_p p Ψ := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hB : ∀ f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, pderiv 0 (C (b : base_ring_p p) * X 1 ^ p * f) = C (b : base_ring_p p) * X 1 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, pderiv_pow_p_eq_zero, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  have hA : ∀ f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, pderiv 0 (C (a : base_ring_p p) * X 0 ^ p * f) = C (a : base_ring_p p) * X 0 ^ p * pderiv 0 f := by
    intro f
    simp only [Derivation.leibniz, pderiv_pow_p_eq_zero, pderiv_C, smul_zero, add_zero, zero_add, smul_eq_mul]
    ring
  refine ⟨?_, fun hΨ l m => ?_⟩
  · rw [auxiliary_poly_b, linear_polynomial_transform, pderiv_pow_p_eq_zero, hB, hc]
    simp only [map_zero, zero_mul, zero_add]
    rw [← Polynomial.C_neg]
    congr 1
    ring
  · set l' : mv_poly_ring_weighted_homogeneity_frobenius_approximation p := C (algebraMap (ZMod p) (base_ring_p p) l) with hl
    set m' : mv_poly_ring_weighted_homogeneity_frobenius_approximation p := C (algebraMap (ZMod p) (base_ring_p p) m) with hm
    have hD : weighted_difference_poly p a b l m Ψ = Polynomial.C (l' * pderiv 0 (reduce_phi_mod_p p Ψ) ^ p + m' * pderiv 1 (reduce_phi_mod_p p Ψ) ^ p) *
        Polynomial.X + Polynomial.C (l' * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Ψ) -
          m' * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Ψ)) := by
      simp only [weighted_difference_poly, auxiliary_poly_b, auxiliary_poly_a, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_sub]
      ring
    have hu : pderiv 0 (l' * pderiv 0 (reduce_phi_mod_p p Ψ) ^ p + m' * pderiv 1 (reduce_phi_mod_p p Ψ) ^ p) = 0 := by
      simp only [map_add, Derivation.leibniz, pderiv_pow_p_eq_zero, hl, hm, pderiv_C, smul_zero, add_zero]
    have boolean_component_weight : pderiv 0 (l' * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Ψ) - m' * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Ψ)) =
        l' * (C (b : base_ring_p p) * X 1 ^ p * pderiv 0 (reduce_frobenius_defect p Ψ)) - m' * (C (a : base_ring_p p) * X 0 ^ p * pderiv 0 (reduce_frobenius_defect p Ψ)) := by
      simp only [map_sub, Derivation.leibniz, hl, hm, pderiv_C, pderiv_pow_p_eq_zero, smul_zero, add_zero, zero_add,
        smul_eq_mul]
      ring
    have hE : C (a : base_ring_p p) * X 0 ^ p * pderiv 0 (reduce_phi_mod_p p Ψ) ^ p + C (b : base_ring_p p) * X 1 ^ p * pderiv 1 (reduce_phi_mod_p p Ψ) ^ p =
        C (δ : base_ring_p p) * reduce_phi_mod_p p Ψ ^ p := by
      simpa only [map_natCast] using euler_relation_for (p := p) hΨ
    refine ⟨-(l' * (C (b : base_ring_p p) * X 1 ^ p) * pderiv 0 (reduce_phi_mod_p p Ψ)) +
      m' * (C (a : base_ring_p p) * X 0 ^ p) * pderiv 0 (reduce_phi_mod_p p Ψ) - m' * X 0 ^ (p - 1) * C (δ : base_ring_p p) * reduce_phi_mod_p p Ψ, ?_⟩
    rw [hD, linear_polynomial_transform, hu, boolean_component_weight, hc]
    simp only [map_zero, zero_mul, zero_add]
    congr 1
    linear_combination (-(m' * X 0 ^ (p - 1))) * hE - m' * X 0 ^ (p - 1) * C (δ : base_ring_p p) * house_pow_le_pow_house

end

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
