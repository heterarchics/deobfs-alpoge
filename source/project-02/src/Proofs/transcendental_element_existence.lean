import Proofs.sequence_algebraic_solution_shift
import Mathlib.Analysis.Complex.Cardinality
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace transcendental_element_existence
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel

theorem eval_as_aeval_transcendental_element_existence {R : Type} [CommRing R] (v : ℕ → R) (c : signed_nat_list) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← ring_hom_preserves_interleave_val (aeval (R := ℤ) v)]; simp only [aeval_X]

theorem rational_polynomial_clear_denominators_transcendental_element_existence (r : MvPolynomial ℕ ℚ) : ∃ n : ℕ, n ≠ 0 ∧ ∃ R : MvPolynomial ℕ ℤ,
    ∀ v : ℕ → ℂ, (n : ℂ) * aeval v r = aeval v R := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_nz, C a.num, fun v => ?_⟩
    have e : (a : ℂ) = a.num / a.den := Rat.cast_def a
    have hd : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    simp only [aeval_C, map_intCast, eq_intCast]
    rw [show algebraMap ℚ ℂ a = (a : ℂ) from rfl, e]
    field_simp
  | add p q hp hq =>
    obtain ⟨n₁, h₁, R₁, e₁⟩ := hp
    obtain ⟨n₂, h₂, R₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, mul_ne_zero h₁ h₂, (n₂ : MvPolynomial ℕ ℤ) * R₁ + (n₁ : MvPolynomial ℕ ℤ) * R₂, fun v => ?_⟩
    simp only [map_add, map_mul, map_natCast, ← e₁ v, ← e₂ v]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨n, h, R, e⟩ := hp
    exact ⟨n, h, R * X i, fun v => by simp only [map_mul, aeval_X, ← e v]; ring⟩

theorem fraction_ring_representation (x : ℕ → ℂ) (z : ℂ) (hz : z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ P Q : MvPolynomial ℕ ℤ, aeval x Q ≠ 0 ∧ z * aeval x Q = aeval x P := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).mp hz
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨n, hn, R, inverse_complexity_factor⟩ := rational_polynomial_clear_denominators_transcendental_element_existence r
  obtain ⟨m, hm, S, C_times_plus_T_pow⟩ := rational_polynomial_clear_denominators_transcendental_element_existence s
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine ⟨(m : MvPolynomial ℕ ℤ) * R, (n : MvPolynomial ℕ ℤ) * S, ?_, ?_⟩
  · simp only [map_mul, map_natCast, ← C_times_plus_T_pow]
    exact mul_ne_zero hn' (mul_ne_zero hm' hs)
  · simp only [map_mul, map_natCast, ← inverse_complexity_factor, ← C_times_plus_T_pow]
    field_simp

theorem common_denominator_for_finite_set_transcendental_element_existence (x : ℕ → ℂ) (l : List ℂ) (hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ D : MvPolynomial ℕ ℤ, aeval x D ≠ 0 ∧ ∀ z ∈ l, ∃ P : MvPolynomial ℕ ℤ, z * aeval x D = aeval x P := by
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons z l ih =>
    obtain ⟨D, hD, hP⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨P, Q, hQ, e⟩ := fraction_ring_representation x z (hl z (by simp))
    refine ⟨Q * D, by simp [hQ, hD], fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨P * D, by simp only [map_mul]; rw [← mul_assoc, e]⟩
    · obtain ⟨P', e'⟩ := hP w hw
      exact ⟨Q * P', by simp only [map_mul]; rw [mul_left_comm, e']⟩

theorem algebraic_iff_polynomial_vanishes (hc : eval_ring_homomorphism_properties) (x : ℕ → ℂ) (t : ℂ) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
      ∃ p : signed_nat_list, p.val (cons_nat t x) = 0 ∧ ∃ t', p.val (cons_nat t' x) ≠ 0 := by
  constructor
  · rintro ⟨g, hg, hgt⟩
    obtain ⟨D, hD, hP⟩ := common_denominator_for_finite_set_transcendental_element_existence x ((List.range (g.natDegree + 1)).map fun k => (g.coeff k : ℂ))
      fun z hz => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
        exact (g.coeff k).2
    have hP' : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (g.coeff k : ℂ) * aeval x D = aeval x P := by
      intro k
      by_cases hk : k < g.natDegree + 1
      · exact hP _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    choose P hP using hP'
    let G : MvPolynomial ℕ ℤ := ∑ k ∈ Finset.range (g.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k
    have hG : ∀ s : ℂ, aeval (cons_nat s x) G = aeval x D * Polynomial.aeval s g := by
      intro s
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      simp only [G, map_sum, map_mul, map_pow, aeval_rename, aeval_X]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 : (cons_nat s x ∘ Nat.succ) = x := rfl
      have e0 : cons_nat s x 0 = s := rfl
      rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    obtain ⟨r, hr, -⟩ := (hc [] []).2.2.2.2.2.2 G
    have complex_sign_to_zmod2 : ∀ v : ℕ → ℂ, r.val v = aeval v G := fun v => by rw [eval_as_aeval_transcendental_element_existence, hr]
    refine ⟨r, by rw [complex_sign_to_zmod2, hG, hgt, mul_zero], ?_⟩
    by_contra cubic_diophantine_bound_for_helper_fn
    simp only [not_exists, not_not] at cubic_diophantine_bound_for_helper_fn
    apply hg
    have h0 : g.map (algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ) = 0 := Polynomial.funext fun s => by
      have h1 := cubic_diophantine_bound_for_helper_fn s
      rw [complex_sign_to_zmod2, hG] at h1
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.eval_zero]
      exact (mul_eq_zero.mp h1).resolve_left hD
    exact Polynomial.map_injective _ (algebraMap _ ℂ).injective (by rw [h0, Polynomial.map_zero])
  · rintro ⟨p, hp, t', ht'⟩
    refine ⟨(mv_to_poly_equiv (p.val X)).map (aeval (R := ℤ) (adjoin_element_of_sequence x)).toRingHom, fun h0 => ht' ?_, ?_⟩
    · rw [eval_as_aeval_transcendental_element_existence, ← polynomial_aeval_map_shift, h0, map_zero]
    · rw [polynomial_aeval_map_shift, ← eval_as_aeval_transcendental_element_existence]
      exact hp

theorem existence_of_transcendental_element_transcendental_element_existence (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) (morphism_evaluation_at_points : Z.Countable) :
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t := by
  have hK : Cardinal.mk (IntermediateField.adjoin ℚ (Set.range x)) ≤ Cardinal.aleph0 := by
    refine (IntermediateField.cardinalMk_adjoin_le ℚ _).trans ?_
    have : Countable (Set.range x) := (Set.countable_range x).to_subtype
    simp only [sup_le_iff, le_refl, and_true]
    exact ⟨Cardinal.mkRat.le, Cardinal.mk_le_aleph0⟩
  have hA : {t : ℂ | IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t}.Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    exact (Algebraic.cardinalMk_le_max _ ℂ).trans (max_le hK le_rfl)
  obtain ⟨t, ht⟩ : (Z ∪ {t : ℂ | IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t})ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    exact not_countable_complex (h ▸ morphism_evaluation_at_points.union hA)
  exact ⟨t, fun h => ht (Or.inl h), fun h => ht (Or.inr h)⟩

end transcendental_element_existence
end bounded_height_framework.algebraic_independence_bounding
