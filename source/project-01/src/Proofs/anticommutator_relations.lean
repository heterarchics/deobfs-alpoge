import Proofs.spectral_sl2_analytic_2

noncomputable section

open Polynomial Complex

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.dvr_uniformizer_order

section alg
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem aeval_commute_with_X {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on with
  | C a => simp only [aeval_C]; exact Algebra.commutes a X
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial m a hm =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval T), aeval_X, aeval_X, mul_assoc, h, ← mul_assoc, hm, mul_assoc]

theorem pair_of_fin2 {x y : A} (h : x + x = y + y) : x = y := by
  have h2 : (2 : ℂ) • x = (2 : ℂ) • y := by rw [two_smul, two_smul, h]
  have := congrArg (fun z => (2 : ℂ)⁻¹ • z) h2
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using this

theorem involution_preserves_property {m : ℕ} {T t : A} (hT : is_nodal_root m T) (ht : t * t = 1) (hc : Commute T t) : is_nodal_root (m + 1) (T + t) := by
  unfold is_nodal_root at hT ⊢
  have e1 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (pair_index_to_nat (m + 1))).comp (X + 1) =
      Lagrange.nodal (Finset.range (m + 1)) (pair_index_to_nat m) * (X - C (pair_index_to_nat m (m + 1))) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, ← Finset.prod_range_succ (fun i => X - C (pair_index_to_nat m i)), Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    have : pair_index_to_nat (m + 1) j = pair_index_to_nat m j + 1 := by simp only [pair_index_to_nat]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_add, map_one]
    ring
  have e2 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (pair_index_to_nat (m + 1))).comp (X - 1) =
      Lagrange.nodal (Finset.range (m + 1)) (pair_index_to_nat m) * (X - C (pair_index_to_nat (m + 1) 0)).comp (X - 1) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_range_succ', mul_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have : pair_index_to_nat (m + 1) (j + 1) = pair_index_to_nat m j - 1 := by simp only [pair_index_to_nat]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_sub, map_one]
    ring
  have f1 := congrArg (aeval T) e1
  have f2 := congrArg (aeval T) e2
  rw [aeval_comp, map_mul, hT, zero_mul] at f1 f2
  simp only [map_add, map_sub, aeval_X, map_one] at f1 f2
  have g1 : (T + t) * (1 + t) = (1 + t) * (T + 1) := by
    linear_combination (norm := noncomm_ring) ht + hc.eq
  have g2 : (T + t) * (1 - t) = (1 - t) * (T - 1) := by
    linear_combination (norm := noncomm_ring) - ht - hc.eq
  have nat_index_eq := aeval_commute_with_X g1 (Lagrange.nodal (Finset.range (m + 1 + 1)) (pair_index_to_nat (m + 1)))
  have pair_two_eq_add := aeval_commute_with_X g2 (Lagrange.nodal (Finset.range (m + 1 + 1)) (pair_index_to_nat (m + 1)))
  rw [f1, mul_zero] at nat_index_eq
  rw [f2, mul_zero] at pair_two_eq_add
  apply pair_of_fin2
  linear_combination (norm := noncomm_ring) nat_index_eq + pair_two_eq_add

theorem sum_of_involutions_property {ι : Type} (t : ι → A) (ht : ∀ j, t j * t j = 1) (hc : ∀ j k, j ≠ k → Commute (t j) (t k)) (s : Finset ι) :
    is_nodal_root s.card (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [is_nodal_root, Lagrange.nodal_eq, pair_index_to_nat]
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm (t i)]
    exact involution_preserves_property ih (ht i) (Commute.sum_left _ _ _ fun j hj => hc j i fun e => hi (e ▸ hj))

theorem anticommutator_commutator_identity (p q y : A) (α β : ℂ) (h1 : y * p + p * y = α • 1) (h2 : y * q + q * y = β • 1) :
    (p * q - 1) * y - y * (p * q - 1) = β • p - α • q := by
  have e1 : (y * p + p * y) * q = α • q := by rw [h1, smul_mul_assoc, one_mul]
  have e2 : p * (y * q + q * y) = β • p := by rw [h2, mul_smul_comm, mul_one]
  rw [← e1, ← e2]
  noncomm_ring

theorem bilinear_anticommutator_closure {x₁ x₂ y₁ y₂ : A} (hd_one_one : x₁ * y₁ + y₁ * x₁ = 0) (h12 : x₁ * y₂ + y₂ * x₁ = 0) (h21 : x₂ * y₁ + y₁ * x₂ = 0)
    (blocks_eq : x₂ * y₂ + y₂ * x₂ = 0) (r s s' : ℂ) :
    (r • (x₁ + s • x₂)) * (r • (y₁ + s' • y₂)) + (r • (y₁ + s' • y₂)) * (r • (x₁ + s • x₂)) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  linear_combination (norm := module) (r * r) • hd_one_one + (r * r * s') • h12 + (r * r * s) • h21 + (r * r * s * s') • blocks_eq

def matrix_det_factorization {n : ℕ} (j k : Fin n) : ℂ := if j = k then 1 else 0

theorem kronecker_delta_symmetric {n : ℕ} (j k : Fin n) : matrix_det_factorization j k = matrix_det_factorization k j := by simp only [matrix_det_factorization, eq_comm]

structure dual_anticommuting_system {n : ℕ} (a b a' b' : Fin n → A) : Prop where
  enumerate_c_and_d : ∀ j k, a j * a k + a k * a j = 0
  a_anticommutes_with_b : ∀ j k, a j * b k + b k * a j = 0
  local_pairing_log : ∀ j k, b j * b k + b k * b j = 0
  dual_anticommuting : ∀ j k, a' j * a' k + a' k * a' j = 0
  anticommuting_2 : ∀ j k, a' j * b' k + b' k * a' j = 0
  anticommuting : ∀ j k, b' j * b' k + b' k * b' j = 0
  aa' : ∀ j k, a j * a' k + a' k * a j = matrix_det_factorization j k • 1
  E0_mul_vanishes : ∀ j k, a j * b' k + b' k * a j = 0
  anticommute : ∀ j k, b j * a' k + a' k * b j = 0
  anticommutator_eq_scalar : ∀ j k, b j * b' k + b' k * b j = matrix_det_factorization j k • 1

variable {n : ℕ} {a b a' b' : Fin n → A}

theorem dual_anticommuting_system.C0_at_least_one (h : dual_anticommuting_system a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a k - b' k) + (a k - b' k) * (a j + s • b' j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.enumerate_c_and_d j k - h.E0_mul_vanishes j k + s • h.E0_mul_vanishes k j - s • h.anticommuting j k

theorem dual_anticommuting_system.C0prime_lower_bound (h : dual_anticommuting_system a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a' k - b k) + (a' k - b k) * (a j + s • b' j) = ((1 - s) * matrix_det_factorization j k) • 1 := by
  have e := h.anticommutator_eq_scalar k j
  rw [kronecker_delta_symmetric] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aa' j k - h.a_anticommutes_with_b j k + s • h.anticommuting_2 k j - s • e

theorem dual_anticommuting_system.parameter_y_at_least_one (h : dual_anticommuting_system a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a k - b' k) + (a k - b' k) * (a' j + s • b j) = ((1 - s) * matrix_det_factorization j k) • 1 := by
  have e := h.aa' k j
  rw [kronecker_delta_symmetric] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) e - h.anticommuting_2 j k + s • h.a_anticommutes_with_b k j - s • h.anticommutator_eq_scalar j k

theorem dual_anticommuting_system.fin_two_is_type_valued (h : dual_anticommuting_system a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a' k - b k) + (a' k - b k) * (a' j + s • b j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.dual_anticommuting j k - h.anticommute k j + s • h.anticommute j k - s • h.local_pairing_log j k

def tower_monotonicity_hilbert_irreducibility_nullstellensatz (a b a' b' : Fin n → A) (k : Fin n) : A := (a k - b' k) * (a' k - b k) - 1

theorem dual_anticommuting_system.commutator_defect_with_ab (h : dual_anticommuting_system a b a' b') (s : ℂ) (j k : Fin n) :
    tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k * (a j + s • b' j) - (a j + s • b' j) * tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k = ((1 - s) * matrix_det_factorization j k) • (a k - b' k) := by
  rw [tower_monotonicity_hilbert_irreducibility_nullstellensatz, anticommutator_commutator_identity _ _ _ _ _ (h.C0_at_least_one s j k) (h.C0prime_lower_bound s j k), zero_smul, sub_zero]

theorem dual_anticommuting_system.index_family_pullback_morphism (h : dual_anticommuting_system a b a' b') (s : ℂ) (j k : Fin n) :
    tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k * (a' j + s • b j) - (a' j + s • b j) * tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k = -(((1 - s) * matrix_det_factorization j k) • (a' k - b k)) := by
  rw [tower_monotonicity_hilbert_irreducibility_nullstellensatz, anticommutator_commutator_identity _ _ _ _ _ (h.parameter_y_at_least_one s j k) (h.fin_two_is_type_valued s j k), zero_smul, zero_sub]

theorem dual_anticommuting_system.summed_defect_commutator_unprimed (h : dual_anticommuting_system a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k) * (a j + s • b' j) - (a j + s • b' j) * ∑ k, tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k = (1 - s) • (a j - b' j) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.commutator_defect_with_ab s j k]
  simp [matrix_det_factorization]

theorem dual_anticommuting_system.adic_completion_fundamentals (h : dual_anticommuting_system a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k) * (a' j + s • b j) - (a' j + s • b j) * ∑ k, tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k = -((1 - s) • (a' j - b j)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.index_family_pullback_morphism s j k]
  simp [matrix_det_factorization]

theorem dual_anticommuting_system.subring_of_pairs (h : dual_anticommuting_system a b a' b') : is_nodal_root n (∑ k, tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k) := by
  have := sum_of_involutions_property (tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b') (fun j => ?_) (fun j k hjk => ?_) Finset.univ
  · simpa only [Finset.card_univ, Fintype.card_fin] using this
  · have e1 := h.C0_at_least_one (-1) j j
    have e2 := h.C0prime_lower_bound (-1) j j
    have phi_preserves_sum_condition : ((1 - -1) * matrix_det_factorization j j : ℂ) • (1 : A) = 1 + 1 := by
      rw [matrix_det_factorization, if_pos rfl, mul_one, sub_neg_eq_add, add_smul, one_smul]
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at e1 e2
    rw [phi_preserves_sum_condition] at e2
    rw [zero_smul] at e1
    have bounded_rational_projection_from_linear_map : (a j - b' j) * (a j - b' j) = 0 := pair_of_fin2 (by rw [e1, add_zero])
    unfold tower_monotonicity_hilbert_irreducibility_nullstellensatz
    generalize a j - b' j = p at *
    generalize a' j - b j = q at *
    linear_combination (norm := noncomm_ring) p * e2 * q - bounded_rational_projection_from_linear_map * q * q
  · have e1 := h.commutator_defect_with_ab (-1) k j
    have e2 := h.index_family_pullback_morphism (-1) k j
    rw [neg_smul, one_smul, ← sub_eq_add_neg, matrix_det_factorization, if_neg hjk.symm, mul_zero, zero_smul] at e1 e2
    rw [neg_zero] at e2
    have c1 : Commute (tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' j) (a k - b' k) := sub_eq_zero.1 e1
    have c2 : Commute (tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' j) (a' k - b k) := sub_eq_zero.1 e2
    exact (c1.mul_right c2).sub_right (Commute.one_right _)

theorem dual_anticommuting_system.prop_to_sign (hP : spectral_decomposition_axioms) (h : dual_anticommuting_system a b a' b') (j : Fin n) (σ : A) (hσ : σ = sign_of_bool n (∑ k, tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k)) :
    σ * a j = b' j * σ ∧ σ * b' j = a j * σ ∧ σ * a' j = b j * σ ∧ σ * b j = a' j * σ := by
  obtain ⟨p1, -, main_composite_result_height_bounds, -⟩ := hP A n (∑ k, tower_monotonicity_hilbert_irreducibility_nullstellensatz a b a' b' k)
  obtain ⟨-, -, -, -, -, -, field_extension_valuation_closure, existence_of_t_and_pi, -⟩ := main_composite_result_height_bounds h.subring_of_pairs
  have e1 := h.summed_defect_commutator_unprimed 1 j
  have e2 := h.adic_completion_fundamentals 1 j
  have phi_preserves_sum_condition := h.summed_defect_commutator_unprimed (-1) j
  have bounded_rational_projection_from_linear_map := h.adic_completion_fundamentals (-1) j
  rw [one_smul, sub_self, zero_smul] at e1 e2
  rw [neg_zero] at e2
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_neg_eq_add, one_add_one_eq_two] at phi_preserves_sum_condition bounded_rational_projection_from_linear_map
  rw [← neg_smul] at bounded_rational_projection_from_linear_map
  have f1 := (p1 _ _ (sub_eq_zero.1 e1)).2
  have f2 := (p1 _ _ (sub_eq_zero.1 e2)).2
  have pair_three_eq_not := (existence_of_t_and_pi _ phi_preserves_sum_condition).2.2
  have pair_four_eq_and := (field_extension_valuation_closure _ bounded_rational_projection_from_linear_map).2.2
  rw [← hσ] at f1 f2 pair_three_eq_not pair_four_eq_and
  refine ⟨pair_of_fin2 ?_, pair_of_fin2 ?_, pair_of_fin2 ?_, pair_of_fin2 ?_⟩
  · linear_combination (norm := noncomm_ring) f1 + pair_three_eq_not
  · linear_combination (norm := noncomm_ring) f1 - pair_three_eq_not
  · linear_combination (norm := noncomm_ring) f2 + pair_four_eq_and
  · linear_combination (norm := noncomm_ring) f2 - pair_four_eq_and

theorem anticommutes_with_Lambda (hP : spectral_decomposition_axioms) {L Λ h N : A} (hs : sl2_triple_structure_spectral_sl2_analytic L Λ h) (c1 : Commute N L) (c2 : Commute N Λ)
    (hg : is_nodal_root n (N + I • (L - Λ))) : sign_of_bool n (N + I • (L - Λ)) * Λ = -(L * sign_of_bool n (N + I • (L - Λ))) := by
  obtain ⟨p1, -, main_composite_result_height_bounds, -⟩ := hP A n (N + I • (L - Λ))
  obtain ⟨-, -, -, -, -, -, field_extension_valuation_closure, existence_of_t_and_pi, -⟩ := main_composite_result_height_bounds hg
  have matrix_divisibility_implies_subspace_preservation : Commute N h := hs.commutator_eq_h ▸ (c1.mul_right c2).sub_right (c2.mul_right c1)
  have r1 := hs.commutator_eq_h
  have r2 : h * L - L * h = (2 : ℂ) • L := hs.hL
  have real_inequality_convexity : h * Λ - Λ * h = (-2 : ℂ) • Λ := hs.hΛ
  have hI : (I * I) • (L + Λ) = -(L + Λ) := by rw [I_mul_I, neg_smul, one_smul]
  have e0 : (N + I • (L - Λ)) * (L - Λ) = (L - Λ) * (N + I • (L - Λ)) :=
    ((c1.sub_right c2).add_left ((Commute.refl _).smul_left I)).eq
  have e1 : weight_data (N + I • (L - Λ)) (L + Λ + I • h) 2 := by
    unfold weight_data
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq + I • matrix_divisibility_implies_subspace_preservation.eq + (2 * I) • r1 - (I * I) • r2 + (I * I) • real_inequality_convexity - (2 : ℂ) • hI
  have e2 : weight_data (N + I • (L - Λ)) (L + Λ - I • h) (-2) := by
    unfold weight_data
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq - I • matrix_divisibility_implies_subspace_preservation.eq + (2 * I) • r1 + (I * I) • r2 - (I * I) • real_inequality_convexity + (2 : ℂ) • hI
  have pair_zero_eq_eq := (p1 _ _ e0).2
  have f1 := (existence_of_t_and_pi _ e1).2.2
  have f2 := (field_extension_valuation_closure _ e2).2.2
  generalize sign_of_bool n (N + I • (L - Λ)) = σ at *
  generalize I • h = h' at *
  refine pair_of_fin2 (pair_of_fin2 ?_)
  linear_combination (norm := noncomm_ring) f1 + f2 - pair_zero_eq_eq - pair_zero_eq_eq

end alg

theorem positive_real_part_from_clifford_system {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] (x x' : ι → V →L[ℂ] V)
    (H : V → V →L[ℂ] ℂ) (hxx : ∀ i k, x i * x k + x k * x i = 0) (hd : ∀ i, x i * x' i + x' i * x i = 1)
    (ho : ∀ i k, i ≠ k → x i * x' k + x' k * x i = 0)
    (h1 : ∀ i u v, H (x i u) v = H u (x' i v)) (h2 : ∀ i u v, H (x' i u) v = H u (x i v))
    (h0 : ∀ u, u ≠ 0 → (∀ i, x i u = 0) → 0 < (H u u).re) (u : V) (hu : u ≠ 0) : 0 < (H u u).re := by
  classical
  suffices key : ∀ s : Finset ι, ∀ u, u ≠ 0 → (∀ i, i ∉ s → x i u = 0) → 0 < (H u u).re from
    key Finset.univ u hu fun i hi => absurd (Finset.mem_univ i) hi
  have sq : ∀ i v, x i (x i v) = 0 := fun i v => by
    have : x i * x i = 0 := pair_of_fin2 (by rw [hxx, add_zero])
    exact congrArg (fun f : V →L[ℂ] V => f v) this
  have dec : ∀ i v, x i (x' i v) + x' i (x i v) = v := fun i v => congrArg (fun f : V →L[ℂ] V => f v) (hd i)
  have nat_index_eq : ∀ i k v, x k v = 0 → x k (x i v) = 0 := fun i k v ratio_le_sum_cross => by
    have : x k (x i v) + x i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (hxx k i)
    rwa [ratio_le_sum_cross, map_zero, add_zero] at this
  have pair_two_eq_add : ∀ i k v, k ≠ i → x k v = 0 → x k (x' i v) = 0 := fun i k v hk ratio_le_sum_cross => by
    have : x k (x' i v) + x' i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (ho k i hk)
    rwa [ratio_le_sum_cross, map_zero, add_zero] at this
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun u hu h => h0 u hu fun i => h i (Finset.notMem_empty i)
  | insert i s hi ih =>
    intro u hu h
    have ih' : ∀ u, (∀ i, i ∉ s → x i u = 0) → 0 ≤ (H u u).re := fun u h => by
      by_cases e : u = 0
      · rw [e, map_zero, zero_re]
      · exact (ih u e h).le
    have m1 : ∀ k, k ∉ s → x k (x i u) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact nat_index_eq _ _ _ (h k (by simp [e, hk]))
    have rho_inv_mul_eq_one : ∀ k, k ∉ s → x k (x i (x' i u)) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact nat_index_eq _ _ _ (pair_two_eq_add _ _ _ e (h k (by simp [e, hk])))
    have e : H u u = H (x i (x' i u)) (x i (x' i u)) + H (x i u) (x i u) := by
      have : x i (x' i (x i (x' i u))) = x i (x' i u) := by
        have := dec i (x i (x' i u))
        rwa [sq, map_zero, add_zero] at this
      rw [h1, h2, this, h1, ← map_add, dec]
    rw [e, add_re]
    by_cases z : x i u = 0
    · have : x i (x' i u) ≠ 0 := by
        have := dec i u
        rw [z, map_zero, add_zero] at this
        rwa [this]
      exact add_pos_of_pos_of_nonneg (ih _ this rho_inv_mul_eq_one) (ih' _ m1)
    · exact add_pos_of_nonneg_of_pos (ih' _ rho_inv_mul_eq_one) (ih _ z m1)

end ideal_saturation_main_theorems.spectral_sl2_analytic.dvr_uniformizer_order
