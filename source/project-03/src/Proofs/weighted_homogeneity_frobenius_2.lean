module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_4 {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (reduce_phi_mod_p p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [reduce_phi_mod_p, coeff_map, h0]

private theorem pderiv_preserves_weighted_homogeneity {w : Fin 2 → ℕ} {φ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem const_mul_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_3 {w : Fin 2 → ℕ} {φ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {δ : ℕ} (c : base_ring_p p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem operator_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (computably_presentable_predicate_closure p l m Φ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w := by
  have h0 := pderiv_preserves_weighted_homogeneity (map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_4 (p := p) hΦ) 0
  have h1 := pderiv_preserves_weighted_homogeneity (map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_4 (p := p) hΦ) 1
  have e0 : bounded_height_framework.diophantine_approximation_bounds_2.wt a b 0 = a := rfl
  have e1 : bounded_height_framework.diophantine_approximation_bounds_2.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (const_mul_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_3 _ h0).add (const_mul_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_3 _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : computably_presentable_predicate_closure p 0 m Φ = C (algebraMap (ZMod p) (base_ring_p p) m) * pderiv 1 (reduce_phi_mod_p p Φ) := by simp [computably_presentable_predicate_closure]
      rw [this]
      exact const_mul_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_3 _ h1
    · refine ⟨δ - a, ?_⟩
      have : computably_presentable_predicate_closure p l 0 Φ = C (algebraMap (ZMod p) (base_ring_p p) l) * pderiv 0 (reduce_phi_mod_p p Φ) := by simp [computably_presentable_predicate_closure]
      rw [this]
      exact const_mul_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_3 _ h0

private theorem frobenius_formula_for_operator (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    computably_presentable_predicate_closure p l m Φ ^ p = C (algebraMap (ZMod p) (base_ring_p p) l) * pderiv 0 (reduce_phi_mod_p p Φ) ^ p +
      C (algebraMap (ZMod p) (base_ring_p p) m) * pderiv 1 (reduce_phi_mod_p p Φ) ^ p := by
  haveI : CharP (base_ring_p p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (base_ring_p p)).injective p
  haveI : CharP (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) p := charP_of_injective_algebraMap (algebraMap (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)).injective p
  rw [computably_presentable_predicate_closure, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (base_ring_p p)),
    ← map_pow (algebraMap (ZMod p) (base_ring_p p)), ZMod.pow_card, ZMod.pow_card]

theorem operator_identities_implies_base_vanishing (operator_identities_2 : operator_identities) : base_vanishing_condition := by
  intro p _ a b δ Φ l m hΦ hrel hab
  haveI : DecompositionMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
  obtain ⟨w, hw⟩ := operator_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation (p := p) hΦ hab
  obtain ⟨g, hg⟩ := (operator_identities_2 p a b δ Φ).2 hΦ l m
  refine ⟨computably_presentable_predicate_closure p l m Φ ^ p,
    C (algebraMap (ZMod p) (base_ring_p p) l) * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Φ) -
      C (algebraMap (ZMod p) (base_ring_p p) m) * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Φ), g, p • w, ?_, hw.pow p,
    hrel.pow_left, hg⟩
  rw [frobenius_formula_for_operator, weighted_difference_poly, auxiliary_poly_b, auxiliary_poly_a]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
