module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem frobenius_int {R : Type*} [CommRing R] [CharP R p] (z : ℤ) : (z : R) ^ p = z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro n ih
    push_cast at ih ⊢
    rw [add_pow_char, ih, one_pow]
  · intro n ih
    push_cast at ih ⊢
    rw [sub_pow_char, ih, one_pow]

private theorem frobenius_nat {R : Type*} [CommRing R] [CharP R p] (n : ℕ) : (n : R) ^ p = n := by
  have h := frobenius_int (p := p) (R := R) (n : ℤ)
  simpa using h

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

private theorem euler_frobenius_identity {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Φ δ) :
    (a : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 0 ^ p * pderiv 0 (reduce_phi_mod_p p Φ) ^ p + (b : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * X 1 ^ p * pderiv 1 (reduce_phi_mod_p p Φ) ^ p =
      (δ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * reduce_phi_mod_p p Φ ^ p := by
  haveI : CharP (base_ring_p p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (base_ring_p p)).injective p
  haveI : CharP (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) p := charP_of_injective_algebraMap (algebraMap (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)).injective p
  have h := (map_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation_4 (p := p) hΦ).sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  have h2 := congrArg (· ^ p) h
  simp only [add_pow_char, mul_pow, frobenius_nat] at h2
  linear_combination h2

private theorem polynomial_identity_with_parameters (a b : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    weighted_difference_poly p a b l m Φ = Polynomial.C (computably_presentable_predicate_closure p l m Φ ^ p) * Polynomial.X +
      Polynomial.C (C (algebraMap (ZMod p) (base_ring_p p) l) * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Φ) -
        C (algebraMap (ZMod p) (base_ring_p p) m) * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Φ)) := by
  rw [frobenius_formula_for_operator, weighted_difference_poly, auxiliary_poly_b, auxiliary_poly_a]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

private theorem operator_commutator_identity {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) Φ δ) (l m l' m' : ZMod p) :
    Polynomial.C (computably_presentable_predicate_closure p l m Φ ^ p) * weighted_difference_poly p a b l' m' Φ = Polynomial.C (computably_presentable_predicate_closure p l' m' Φ ^ p) * weighted_difference_poly p a b l m Φ +
      Polynomial.C (reduce_phi_mod_p p Φ ^ p * (reduce_frobenius_defect p Φ * (C (algebraMap (ZMod p) (base_ring_p p) l') * C (algebraMap (ZMod p) (base_ring_p p) m) -
        C (algebraMap (ZMod p) (base_ring_p p) l) * C (algebraMap (ZMod p) (base_ring_p p) m')) * (δ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p))) := by
  have E := euler_frobenius_identity (p := p) hΦ
  have hR : computably_presentable_predicate_closure p l m Φ ^ p * (C (algebraMap (ZMod p) (base_ring_p p) l') * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Φ) -
        C (algebraMap (ZMod p) (base_ring_p p) m') * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Φ)) =
      computably_presentable_predicate_closure p l' m' Φ ^ p * (C (algebraMap (ZMod p) (base_ring_p p) l) * (C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p Φ) -
        C (algebraMap (ZMod p) (base_ring_p p) m) * (C (a : base_ring_p p) * X 0 ^ p * reduce_frobenius_defect p Φ)) +
      reduce_phi_mod_p p Φ ^ p * (reduce_frobenius_defect p Φ * (C (algebraMap (ZMod p) (base_ring_p p) l') * C (algebraMap (ZMod p) (base_ring_p p) m) -
        C (algebraMap (ZMod p) (base_ring_p p) l) * C (algebraMap (ZMod p) (base_ring_p p) m')) * (δ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p)) := by
    rw [frobenius_formula_for_operator, frobenius_formula_for_operator]
    simp only [map_natCast]
    linear_combination (reduce_frobenius_defect p Φ * (C (algebraMap (ZMod p) (base_ring_p p) l') * C (algebraMap (ZMod p) (base_ring_p p) m) -
        C (algebraMap (ZMod p) (base_ring_p p) l) * C (algebraMap (ZMod p) (base_ring_p p) m'))) * E
  rw [polynomial_identity_with_parameters a b l m, polynomial_identity_with_parameters a b l' m']
  have hC := congrArg (Polynomial.C : mv_poly_ring_weighted_homogeneity_frobenius_approximation p → poly_over_mv_poly p) hR
  simp only [map_mul, map_add, map_sub] at hC ⊢
  linear_combination hC

private theorem weighted_homogeneous_substitution_weighted_homogeneity_frobenius_approximation {a b r w' : ℕ} {h u u' t : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {om subspace_membership_implies_domain Q : poly_over_mv_poly p}
    (hu' : u'.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w') (hrel : IsRelPrime u' h)
    (heq : Polynomial.C u * subspace_membership_implies_domain = Polynomial.C u' * om + Polynomial.C (h ^ p * t))
    (hQ : coprime_factorization_condition p a b h om r Q) : coprime_factorization_condition p a b h subspace_membership_implies_domain r Q := by
  haveI : DecompositionMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
  obtain ⟨s, w, n, c, hs, h_approx_cond_2, hdvd, h_s_q_le_eta⟩ := hQ
  obtain ⟨y, hy⟩ : ∃ y : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, y = -(h ^ p * t) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → mv_poly_ring_weighted_homogeneity_frobenius_approximation p, ∀ j i, d j i = u ^ i * y ^ (j - i) * (j.choose i : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) :=
    ⟨_, fun _ _ => rfl⟩
  have exp_nilpotent_intertiner : ∀ j ∈ Finset.range (n + 1), (Polynomial.C u' * om) ^ j =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * subspace_membership_implies_domain ^ i := by
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.1 hj
    have e1 : Polynomial.C u' * om = Polynomial.C u * subspace_membership_implies_domain + Polynomial.C y := by
      rw [heq, hy, map_neg]
      ring
    rw [e1]
    calc (Polynomial.C u * subspace_membership_implies_domain + Polynomial.C y) ^ j
        = ∑ i ∈ Finset.range (j + 1), (Polynomial.C u * subspace_membership_implies_domain) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : poly_over_mv_poly p) := add_pow _ _ _
      _ = ∑ i ∈ Finset.range (n + 1), (Polynomial.C u * subspace_membership_implies_domain) ^ i * Polynomial.C y ^ (j - i) *
            (j.choose i : poly_over_mv_poly p) := by
          apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
          intro i _ hi
          rw [Finset.mem_range, not_lt] at hi
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      _ = ∑ i ∈ Finset.range (n + 1), Polynomial.C (d j i) * subspace_membership_implies_domain ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hd, map_mul, map_pow, map_natCast]
          ring
  refine ⟨u' ^ n * s, n • w' + w, n, fun i => ∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i,
    (hu'.pow n).mul hs, hrel.pow_left.mul_left h_approx_cond_2, ?_, ?_⟩
  · intro i
    apply Finset.dvd_sum
    intro j _
    by_cases hij : i ≤ j
    · have hpy : y ^ (j - i) = h ^ (p * (j - i)) * (-t) ^ (j - i) := by
        rw [hy, ← mul_neg, mul_pow, pow_mul]
      have hle : r - p * i ≤ (r - p * j) + p * (j - i) := by
        have e : p * (j - i) + p * i = p * j := by rw [← mul_add, Nat.sub_add_cancel hij]
        omega
      refine (pow_dvd_pow h hle).trans ?_
      rw [pow_add]
      have e2 : c j * u' ^ (n - j) * d j i =
          c j * h ^ (p * (j - i)) * (u' ^ (n - j) * u ^ i * (-t) ^ (j - i) * (j.choose i : mv_poly_ring_weighted_homogeneity_frobenius_approximation p)) := by
        rw [hd, hpy]
        ring
      rw [e2]
      exact (mul_dvd_mul (hdvd j) (dvd_refl _)).mul_right _
    · have eval_rename_sum_inr_eq_aeval_map : (j.choose i : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) = 0 := by
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hd, eval_rename_sum_inr_eq_aeval_map, mul_zero, mul_zero]
      exact dvd_zero _
  · calc Polynomial.C (u' ^ n * s) * Q = Polynomial.C (u' ^ n) * (Polynomial.C s * Q) := by
          rw [map_mul]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j * u' ^ (n - j)) * (Polynomial.C u' * om) ^ j := by
          rw [h_s_q_le_eta, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have bounded_rational_projection_from_linear_map : u' ^ n = u' ^ (n - j) * u' ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
          rw [bounded_rational_projection_from_linear_map]
          simp only [map_mul, map_pow, mul_pow]
          ring
      _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (c j * u' ^ (n - j) * d j i) * subspace_membership_implies_domain ^ i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [exp_nilpotent_intertiner j hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul Polynomial.C (c j * u' ^ (n - j)) (d j i)]
          ring
      _ = ∑ i ∈ Finset.range (n + 1),
            Polynomial.C (∑ j ∈ Finset.range (n + 1), c j * u' ^ (n - j) * d j i) * subspace_membership_implies_domain ^ i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, Finset.sum_mul]

theorem vanishing_condition_invariant_under_linear_change : invariant_under_linear_change := by
  intro p _ a b δ r Φ l m l' m' Q hD _ _ _ _ h_alg_extension_eq hab' hQ
  obtain ⟨w', hw'⟩ := operator_preserves_weighted_homogeneity_weighted_homogeneity_frobenius_approximation (p := p) hD.iso hab'
  exact weighted_homogeneous_substitution_weighted_homogeneity_frobenius_approximation (hw'.pow p) h_alg_extension_eq.pow_left (operator_commutator_identity hD.iso l m l' m') hQ

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
