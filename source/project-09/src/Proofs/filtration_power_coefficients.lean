module
public import Proofs.witt_filtration_graded

@[expose] public section

namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open MvPolynomial

section Lemmas

private theorem filtered_ring_structure_witt_verschiebung_filtration.graded_algebra_pow {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) {x : R}
    (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx

private theorem filtered_ring_structure_witt_verschiebung_filtration.graded_algebra_finset_prod {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) {ι : Type}
    (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem filtered_ring_structure_witt_verschiebung_filtration.filtration_inverse_power_membership {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H)
    {ξ index_map_x : R} (hξ : ξ * index_map_x = 1) (h₁ : ξ ∈ Φ.F 1) (h₂ : index_map_x ∈ Φ.F 1) {N d e : ℕ} (hle : d ≤ N + e)
    (independent_on_Z : N ≤ d + e) : index_map_x ^ N * ξ ^ d ∈ Φ.F e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : index_map_x ^ N * ξ ^ (N + k) = ξ ^ k := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm index_map_x, hξ, one_pow, one_mul]
    rw [hk]
    exact Φ.mono (by omega) (Φ.graded_algebra_pow h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : index_map_x ^ (d + k) * ξ ^ d = index_map_x ^ k := by
      rw [pow_add, mul_comm (index_map_x ^ d), mul_assoc, ← mul_pow, mul_comm index_map_x, hξ, one_pow, mul_one]
    rw [hk]
    exact Φ.mono (by omega) (Φ.graded_algebra_pow h₂ k)

variable (p : ℕ) [Fact p.Prime]

theorem prod_power_finsupp_weight_identity {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) = ∏ i, ξ i ^ Finsupp.weight (weight_exponent p i) b := by
  classical
  rw [Finsupp.prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [weight_exponent, Ne.symm hi]) (by simp)]
  rw [weight_exponent, if_pos rfl, ← pow_mul, mul_comm]

theorem aeval_monomial_coefficient {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (weight_exponent p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul]
  rw [← prod_power_finsupp_weight_identity p ξ b]
  simp only [Finsupp.prod, map_prod, map_pow]

theorem aeval_coefficient_scaling {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (Q : mv_poly_ring_witt_verschiebung_filtration R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (weight_exponent p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [aeval_monomial_coefficient, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, zero_mul]

theorem transformed_polynomial_coefficient {R : Type} [CommRing R] {s m : ℕ} (ξ index_map_x : Fin s → R) (N : ℕ) (Q : mv_poly_ring_witt_verschiebung_filtration R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (scaled_aeval_transform p ξ index_map_x N Q).coeff b = (∏ i, index_map_x i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (weight_exponent p i) b) := by
  rw [scaled_aeval_transform, coeff_C_mul, aeval_coefficient_scaling]

theorem eval2_aeval_composition_identity {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (ξ index_map_x : Fin s → R)
    (hξ : ∀ i, ξ i * index_map_x i = 1) (f : R →+* A) (x : Fin s × Fin m → A) (Q : mv_poly_ring_witt_verschiebung_filtration R s m) :
    eval₂ f (fun v => x v * f (index_map_x v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) = eval₂ f x Q := by
  have h : (eval₂Hom f fun v : Fin s × Fin m => x v * f (index_map_x v.1) ^ p ^ ((v.2 : ℕ) + 1)).comp
      (aeval (R := R) (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v)).toRingHom =
      eval₂Hom f x := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq,
        coe_eval₂Hom, eval₂_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, coe_eval₂Hom,
        eval₂_mul, eval₂_C, eval₂_X]
      rw [map_pow, mul_left_comm, ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one]
  exact RingHom.congr_fun h Q

end Lemmas

end bounded_height_framework.height_bound_implications.bounded_pole_structure

open MvPolynomial in
theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.main_result_in_char_p_holds : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    bounded_height_framework.height_bound_implications.bounded_pole_structure.transformed_poly_properties p K := by
  intro p _ K _ _ s H m l c w₀ D R _ _ Φ ξ index_map_x Q hξ hQ hD
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [mem_support_iff, bounded_height_framework.height_bound_implications.bounded_pole_structure.transformed_polynomial_coefficient] at hb
    have hb' : Q.coeff b ≠ 0 := fun h => hb (by rw [h, zero_mul, mul_zero])
    exact (hQ b (mem_support_iff.mpr hb')).2.1
  · intro b
    rw [bounded_height_framework.height_bound_implications.bounded_pole_structure.transformed_polynomial_coefficient]
    by_cases hb : b ∈ Q.support
    · obtain ⟨hd, -, -⟩ := hQ b hb
      have key : (∏ i, index_map_x i) ^ (l * p ^ m) * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (bounded_height_framework.height_bound_implications.bounded_pole_structure.weight_exponent p i) b) =
          Q.coeff b * ∏ i, (index_map_x i ^ (l * p ^ m) * ξ i ^ Finsupp.weight (bounded_height_framework.height_bound_implications.bounded_pole_structure.weight_exponent p i) b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
        ring
      rw [key]
      refine Φ.mono ?_ (Φ.mul (hD b) (Φ.graded_algebra_finset_prod Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      · simp [Finset.sum_const, mul_assoc]
      · have hi := abs_le.mp (hd i)
        refine Φ.filtration_inverse_power_membership (hξ i).1 (hξ i).2.1 (hξ i).2.2 ?_ ?_
        · zify
          linarith [hi.1, hi.2]
        · zify
          linarith [hi.1, hi.2]
    · have h0 : Q.coeff b = 0 := by simpa using hb
      rw [h0, zero_mul, mul_zero]
      exact (Φ.F _).zero_mem
  · intro A _ f x
    rw [bounded_height_framework.height_bound_implications.bounded_pole_structure.scaled_aeval_transform, eval₂_mul, eval₂_C,
      bounded_height_framework.height_bound_implications.bounded_pole_structure.eval2_aeval_composition_identity p ξ index_map_x (fun i => (hξ i).1), ← mul_assoc, map_pow f (∏ i, index_map_x i), ← mul_pow, ← map_mul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => (hξ i).1), map_one, one_pow, one_mul]
