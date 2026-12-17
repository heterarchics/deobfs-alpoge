module
public import Proofs.qexp_companion_eisenstein

@[expose] public section
namespace valuation_height_bounds_4

private theorem companion_matrix_power_entry {R : Type*} [CommRing R] {l : ℕ} (t : R) (k : ℕ) (hk : k ≤ l)
    (s i : Fin l) : (companion_matrix_valuation_height_bounds_5 l t ^ k) s i =
      if (s : ℕ) = i + k then 1 else if (s : ℕ) + l = i + k then t else 0 := by
  induction k generalizing s i with
  | zero =>
    have hs := s.isLt
    rw [pow_zero, Matrix.one_apply]
    have hsi : s = i ↔ (s : ℕ) = i + 0 := by rw [add_zero, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  | succ k ih =>
    have ih' := fun s j => ih (by omega) s j
    have hs := s.isLt
    have hi := i.isLt
    rw [pow_succ, Matrix.mul_apply]
    rcases Nat.lt_or_ge ((i : ℕ) + 1) l with h | h
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
      · rw [ih']
        simp only [companion_matrix_valuation_height_bounds_5, Matrix.of_apply]
        split_ifs <;> first | rfl | (exfalso; omega) | simp
      · intro b _ hb
        have hb' : (b : ℕ) ≠ i + 1 := fun e => hb (Fin.ext e)
        simp only [companion_matrix_valuation_height_bounds_5, Matrix.of_apply]
        split_ifs <;> first | (exfalso; omega) | simp
      · simp
    · have zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℕ) + 1 = l := by omega
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [ih']
        simp only [companion_matrix_valuation_height_bounds_5, Matrix.of_apply, zero_set_degree_bound_degree_bounds_and_linear_dependence, and_true]
        split_ifs <;> first | rfl | (exfalso; omega) | simp
      · intro b _ hb
        have hb' : (b : ℕ) ≠ 0 := fun e     => hb (Fin.ext e)
        have hb2 := b.isLt
        simp only [companion_matrix_valuation_height_bounds_5, Matrix.of_apply]
        split_ifs <;> first | (exfalso;     omega) | simp
      · simp

private theorem companion_matrix_pow_l {R : Type*} [CommRing R] (l : ℕ) (t : R) :
    companion_matrix_valuation_height_bounds_5 l t ^ l = t • (1 : Matrix (Fin l) (Fin l) R) := by
  ext s i
  have hs := s.isLt
  rw [companion_matrix_power_entry t l le_rfl, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsi : s = i ↔ (s : ℕ) + l = i + l := by rw [Nat.add_right_cancel_iff, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | simp_all

private theorem circulant_as_aeval {R : Type*} [CommRing R] (l : ℕ) (t : R) (g : Fin l → R) :
    det_matrix_from_remainders l t g = Polynomial.aeval (companion_matrix_valuation_height_bounds_5 l t)
      (∑ r : Fin l, Polynomial.C (g r) * Polynomial.X ^ (r : ℕ)) := by
  simp only [det_matrix_from_remainders, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    Algebra.smul_def]

private theorem circulant_pow_l_scalar {R : Type*} [CommRing R] {l : ℕ} [Fact l.Prime] [CharP R l]
    (t : R) (g : Fin l → R) :
    det_matrix_from_remainders l t g ^ l =
      (∑ r : Fin l, t ^ (r : ℕ) * g r ^ l) • (1 : Matrix (Fin l) (Fin l) R) := by
  rw [circulant_as_aeval, ← map_pow, sum_pow_char, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_pow, ← pow_mul, pow_mul']
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [companion_matrix_pow_l, smul_pow, one_pow, ← map_pow, ← Algebra.smul_def, smul_smul,
    mul_comm (g r ^ l)]

private theorem charpoly_expand_frobenius {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (p : ℕ) [Fact p.Prime] [CharP R p] (M : Matrix n n R) :
    Polynomial.expand R p (M ^ p).charpoly = M.charpoly ^ p := by
  unfold Matrix.charpoly
  rw [AlgHom.map_det, ← Matrix.coe_detMonoidHom,
    ← (Matrix.detMonoidHom : Matrix n n (Polynomial R) →* Polynomial R).map_pow]
  apply congr_arg Matrix.det
  refine matPolyEquiv.injective ?_
  rw [map_pow, Matrix.matPolyEquiv_charmatrix, sub_pow_char_of_commute, ← Polynomial.C_pow]
  · exact (id (matPolyEquiv_eq_X_pow_sub_C p M) :)
  · exact (Polynomial.C M).commute_X

private theorem circulant_charpoly {R : Type*} [CommRing R] [IsDomain R] {l : ℕ}
    [Fact l.Prime] [CharP R l] (t : R) (g : Fin l → R) :
    (det_matrix_from_remainders l t g).charpoly =
      Polynomial.X ^ l - Polynomial.C (∑ r : Fin l, t ^ (r : ℕ) * g r ^ l) := by
  have : Nonempty (Fin l) := ⟨⟨0, (Fact.out : l.Prime).pos⟩⟩
  apply frobenius_inj (Polynomial R) l
  rw [frobenius_def, frobenius_def, ← charpoly_expand_frobenius, circulant_pow_l_scalar,
    Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow, map_sub, Polynomial.expand_X, Polynomial.expand_C]

private theorem comm_ring_hom_map_commutes_with_poly_construction {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) : (companion_matrix_valuation_height_bounds_5 l t).map f = companion_matrix_valuation_height_bounds_5 l (f t) := by
  ext s i
  simp only [companion_matrix_valuation_height_bounds_5, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private theorem comm_ring_hom_map_commutes_with_matrix_poly_construction {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) (g : Fin l → R) : (det_matrix_from_remainders l t g).map f = det_matrix_from_remainders l (f t) (f ∘ g) := by
  change f.mapMatrix (det_matrix_from_remainders l t g) = _
  simp only [det_matrix_from_remainders, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← comm_ring_hom_map_commutes_with_poly_construction f l t, ← RingHom.mapMatrix_apply, ← map_pow]
  ext s i
  simp [Matrix.smul_apply]

theorem circulant_charpoly_mod_p (l : ℕ) (hl : l.Prime) :
    ∃ Q : Polynomial (MvPolynomial (Option (Fin l)) ℤ),
      (det_matrix_from_remainders l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).charpoly =
        Polynomial.X ^ l - Polynomial.C (∑ r : Fin l,
          MvPolynomial.X none ^ (r : ℕ) * MvPolynomial.X (some r) ^ l) +
        (l : Polynomial (MvPolynomial (Option (Fin l)) ℤ)) * Q := by
  have : Fact l.Prime := ⟨hl⟩
  let φ : MvPolynomial (Option (Fin l)) ℤ →+* MvPolynomial (Option (Fin l)) (ZMod l) :=
    MvPolynomial.map (σ := Option (Fin l)) (Int.castRingHom (ZMod l))
  set D : Polynomial (MvPolynomial (Option (Fin l)) ℤ) :=
    (det_matrix_from_remainders l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).charpoly -
    (Polynomial.X ^ l - Polynomial.C (∑ r : Fin l,
      MvPolynomial.X none ^ (r : ℕ) * MvPolynomial.X (some r) ^ l)) with hD
  have existence_of_differentiable_determinant_function : D ∈ RingHom.ker (Polynomial.mapRingHom φ) := by
    rw [RingHom.mem_ker, Polynomial.coe_mapRingHom, hD, Polynomial.map_sub, ← Matrix.charpoly_map,
      comm_ring_hom_map_commutes_with_matrix_poly_construction, circulant_charpoly, sub_eq_zero]
    simp [φ, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
  rw [Polynomial.ker_mapRingHom, MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span,
    Ideal.map_span, Set.image_singleton, Set.image_singleton, Ideal.mem_span_singleton'] at existence_of_differentiable_determinant_function
  obtain ⟨Q, hQ⟩ := existence_of_differentiable_determinant_function
  refine ⟨Q, ?_⟩
  rw [← sub_eq_iff_eq_add', ← hD, ← hQ, mul_comm]
  simp

end valuation_height_bounds_4
