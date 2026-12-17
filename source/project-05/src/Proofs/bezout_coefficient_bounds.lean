module
public import Proofs.polynomial_height_bounds_2
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def coefficient_bound_formula (e H : ℕ) : ℕ := (2 * e + 1) ^ (2 * e + 1) * (H + 1) ^ (2 * e)

theorem coefficient_bound_monotone_valuation_height_bounds_5_2 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') : coefficient_bound_formula e H ≤ coefficient_bound_formula e' H' := by
  unfold coefficient_bound_formula
  refine Nat.mul_le_mul ?_ ?_
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem coefficient_bound_primrec : Primrec₂ coefficient_bound_formula := by
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h2_applied : Primrec fun p : ℕ × ℕ => 2 * p.1 := Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst
  have h_primrec_double_plus_one : Primrec fun p : ℕ × ℕ => 2 * p.1 + 1 := Primrec.nat_add.comp h2_applied (Primrec.const 1)
  exact Primrec.nat_mul.comp (house_pow_le_pow_house.comp h_primrec_double_plus_one h_primrec_double_plus_one)
    (house_pow_le_pow_house.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) h2_applied)

private lemma poly_bounded_coeffs.ring_hom_factorization_derivation_valuation_restriction_tools_dup {p : ℚ[X]} {e H : ℕ} (h : poly_bounded_coeffs p e H) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = p ∧ ∀ i, |P.coeff i| ≤ (H : ℤ) := by
  have hl : p ∈ lifts (Int.castRingHom ℚ) := (lifts_iff_coeff_lifts p).mpr fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨P, hP⟩ := mem_lifts p |>.mp hl
  refine ⟨P, hP, fun i => ?_⟩
  obtain ⟨z, hz, hzi⟩ := h.2 i
  have hc : ((P.coeff i : ℤ) : ℚ) = z := by
    rw [hzi, ← hP, coeff_map, eq_intCast]
  rw [show P.coeff i = z by exact_mod_cast hc]
  exact hz

private lemma resultant_nonzero_for_coprime {p q : ℚ[X]} (hpq : IsCoprime p q) {N : ℕ}
    (h_det_nonzero : max p.natDegree q.natDegree = N) (hN : 1 ≤ N) : p.resultant q N N ≠ 0 := by
  rcases le_total q.natDegree p.natDegree with h | h
  · have h_intro_30 : p.natDegree = N := by omega
    have hp0 : p ≠ 0 := by rintro rfl;    simp at h_intro_30; omega
    have key := resultant_add_right_deg   (f := p) (g := q) (m := N) (n := q.natDegree)
      (k := N - q.natDegree) le_rfl
    rw [Nat.add_sub_cancel' (by omega)]   at key
    rw [key, ← h_intro_30, coeff_natDegree]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp0)) (resultant_ne_zero p q hpq)
  · have h_log_le_transfer : q.natDegree = N := by omega
    have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at h_log_le_transfer; omega
    have key := resultant_add_left_deg    (f := p) (g := q) (m := p.natDegree) (n := N)
      (k := N - p.natDegree) le_rfl
    rw [Nat.add_sub_cancel' (by omega)]   at key
    rw [key, ← h_log_le_transfer, coeff_natDegree]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr zero_character_bounded_denominator)))
      (resultant_ne_zero p q hpq)

private lemma scaled_integer_poly_coefficient_bound {Y : ℤ[X]} {R : ℤ} (hR : R ≠ 0) {e B : ℕ} (hd : Y.natDegree ≤ e)
    (h_subalgebra_le : |R| ≤ (B : ℤ)) (h_y_b : ∀ i, |Y.coeff i| ≤ (B : ℤ)) :
    poly_cleared_bounded (C ((R : ℚ)⁻¹) * Y.map (Int.castRingHom ℚ)) e B := by
  have period_pair_lattice : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  refine ⟨R.natAbs, Int.natAbs_pos.mpr hR, ?_, ?_, fun i => ?_⟩
  · have : (R.natAbs : ℤ) ≤ B := by rw [Int.natCast_natAbs]; exact h_subalgebra_le
    exact_mod_cast this
  · refine natDegree_C_mul_le _ _ |>.trans ?_
    refine natDegree_C_mul_le _ _ |>.trans ?_
    exact (natDegree_map_le).trans hd
  · have hm : ((R.natAbs : ℕ) : ℚ) = |(R : ℚ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rcases lt_or_gt_of_ne hR with h | h
    · refine ⟨-Y.coeff i, by rw [abs_neg]; exact h_y_b i, ?_⟩
      have h_rat_neg : (R : ℚ) < 0 := by exact_mod_cast h
      rw [coeff_C_mul, coeff_C_mul, coeff_map, eq_intCast, hm, abs_of_neg h_rat_neg]
      field_simp
      push_cast
      ring
    · refine ⟨Y.coeff i, h_y_b i, ?_⟩
      have h_r_nonneg : (0 : ℚ) < R := by exact_mod_cast h
      rw [coeff_C_mul, coeff_C_mul, coeff_map, eq_intCast, hm, abs_of_pos h_r_nonneg]
      field_simp

theorem bezout_with_coefficient_bounds {p q f : ℚ[X]} {e H H' : ℕ} (hpq : IsCoprime p q) (hp : poly_bounded_coeffs p e H)
    (hq : poly_bounded_coeffs q e H) (hN : 1 ≤ max p.natDegree q.natDegree)
    (hf : poly_bounded_coeffs f (2 * max p.natDegree q.natDegree - 1) H') :
    ∃ c d : ℚ[X], c.natDegree ≤ max p.natDegree q.natDegree - 1 ∧
      d.natDegree ≤ max p.natDegree q.natDegree - 1 ∧ c * p + d * q = f ∧
      poly_cleared_bounded c e (coefficient_bound_formula e H * (H' + 1)) ∧ poly_cleared_bounded d e (coefficient_bound_formula e H * (H' + 1)) := by
  have hNe : max p.natDegree q.natDegree ≤ e := max_le hp.1 hq.1
  have h_prime_contains : p.natDegree ≤ max p.natDegree q.natDegree := le_max_left _ _
  have h_rat_between : q.natDegree ≤ max p.natDegree q.natDegree := le_max_right _ _
  have hres := resultant_nonzero_for_coprime hpq rfl hN
  generalize max p.natDegree q.natDegree = N at hN hf hNe h_prime_contains h_rat_between hres ⊢
  obtain ⟨P, hPp, h_height_bound_16⟩ := hp.ring_hom_factorization_derivation_valuation_restriction_tools_dup
  obtain ⟨Q, hQq, h_height_bound_13⟩ := hq.ring_hom_factorization_derivation_valuation_restriction_tools_dup
  obtain ⟨F, hFf, hFH⟩ := hf.ring_hom_factorization_derivation_valuation_restriction_tools_dup
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have h_divides_2 : P.natDegree ≤ N := by rw [← natDegree_map_eq_of_injective hinj, hPp]; exact h_prime_contains
  have hq_exists : Q.natDegree ≤ N := by rw [← natDegree_map_eq_of_injective hinj, hQq]; exact h_rat_between
  have h_exists_f : F ∈ degreeLT ℤ (N + N) := by
    have h1 : F.natDegree ≤ 2 * N - 1 := by rw [← natDegree_map_eq_of_injective hinj, hFf]; exact hf.1
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show F.natDegree < N + N by omega))
  have hR : P.resultant Q N N ≠ 0 := by
    intro h0
    rw [← hPp, ← hQq, resultant_map_map, h0, map_zero] at hres
    exact hres rfl
  obtain ⟨Y, h_y_def_3⟩ : ∃ Y, Y = adjSylvester (m := N) (n := N) P Q ⟨F, h_exists_f⟩ := ⟨_, rfl⟩
  have hY : P * (Y.2 : ℤ[X]) + Q * (Y.1 : ℤ[X]) = C (P.resultant Q N N) * F := by
    have := congr(($(sylveserMap_comp_adjSylvester P Q h_divides_2 hq_exists) ⟨F, h_exists_f⟩).1)
    rw [LinearMap.comp_apply, ← h_y_def_3] at this
    simpa [Algebra.smul_def] using this
  have h_bound_15 : ∀ k l, |P.sylvester Q N N k l| ≤ (H : ℤ) := by
    intro k l
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) l <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> simp [h_height_bound_16, h_height_bound_13]
  set A := (N + N).factorial * (H + 1) ^ (N + N) with ha_def_2
  have hadj : ∀ i j, |(P.sylvester Q N N).adjugate i j| ≤ (A : ℤ) := by
    intro i j
    rw [Matrix.adjugate_apply]
    have h := Matrix.det_le (A := (P.sylvester Q N N).updateRow j (Pi.single i 1))
      (abv := AbsoluteValue.abs) (x := ((H + 1 : ℕ) : ℤ)) ?_
    · simpa [ha_def_2, Fintype.card_fin, nsmul_eq_mul] using h
    · intro k l
      simp only [AbsoluteValue.abs_apply, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · simp
        · simp only [abs_zero]; positivity
      · exact (h_bound_15 k l).trans (by push_cast; omega)
  have hRA : |P.resultant Q N N| ≤ (A : ℤ) := by
    have h := Matrix.det_le (A := P.sylvester Q N N) (abv := AbsoluteValue.abs) (x := ((H + 1 : ℕ) : ℤ))
      fun k l => (h_bound_15 k l).trans (by push_cast; omega)
    simpa [resultant, ha_def_2, Fintype.card_fin, nsmul_eq_mul] using h
  have h_deg : ∀ j, (((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv).repr Y j =
      ∑ l, (P.sylvester Q N N).adjugate j l * F.coeff l := by
    intro j
    rw [h_y_def_3, adjSylvester, ← LinearMap.toMatrix_mulVec_repr (degreeLT.basis ℤ (N + N))
      (((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv), LinearMap.toMatrix_toLin]
    simp [Matrix.mulVec, dotProduct]
  have h_y_b : ∀ j, |(((degreeLT.basis ℤ N).prod (degreeLT.basis ℤ N)).reindex finSumFinEquiv).repr Y j| ≤
      (((N + N) * A * H' : ℕ) : ℤ) := by
    intro j
    rw [h_deg]
    calc |∑ l, (P.sylvester Q N N).adjugate j l * F.coeff l|
        ≤ ∑ l, |(P.sylvester Q N N).adjugate j l * F.coeff l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin (N + N), (A : ℤ) * H' := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hadj j l) (hFH l) (abs_nonneg _) (by positivity)
      _ = (((N + N) * A * H' : ℕ) : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ (Z : degreeLT ℤ N) k, N ≤ k → (Z : ℤ[X]).coeff k = 0 := fun Z k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Z.2).trans_le (by exact_mod_cast hk))
  have total_coeff_degree : ∀ Z : degreeLT ℤ N, (Z : ℤ[X]).natDegree ≤ N - 1 := fun Z =>
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => house_zero_eq_zero_house_function_and_theta_polynomials Z k (by omega)
  have hK : (N + N) * A ≤ coefficient_bound_formula e H := by
    unfold coefficient_bound_formula
    rw [ha_def_2, ← mul_assoc]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) (by omega))
    calc (N + N) * (N + N).factorial ≤ (N + N) * (N + N) ^ (N + N) :=
          Nat.mul_le_mul le_rfl (Nat.factorial_le_pow _)
      _ = (N + N) ^ (N + N + 1) := by ring
      _ ≤ (2 * e + 1) ^ (N + N + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * e + 1) ^ (2 * e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : ∀ z : ℤ, |z| ≤ (((N + N) * A * H' : ℕ) : ℤ) → |z| ≤ ((coefficient_bound_formula e H * (H' + 1) : ℕ) : ℤ) := by
    intro z hz
    refine hz.trans ?_
    have : (N + N) * A * H' ≤ coefficient_bound_formula e H * (H' + 1) :=
      (Nat.mul_le_mul hK le_rfl).trans (Nat.mul_le_mul le_rfl (Nat.le_succ _))
    exact_mod_cast this
  have h_subalgebra_le : |P.resultant Q N N| ≤ ((coefficient_bound_formula e H * (H' + 1) : ℕ) : ℤ) := by
    refine hRA.trans ?_
    have : A ≤ coefficient_bound_formula e H * (H' + 1) :=
      (Nat.le_mul_of_pos_left A (by omega)).trans (hK.trans (Nat.le_mul_of_pos_right _ (by omega)))
    exact_mod_cast this
  have h_bound_plus_kappa : ∀ k, |(Y.2 : ℤ[X]).coeff k| ≤ ((coefficient_bound_formula e H * (H' + 1) : ℕ) : ℤ) := by
    intro k
    by_cases hk : k < N
    · refine hB _ ?_
      have h := h_y_b (finSumFinEquiv (Sum.inr ⟨k, hk⟩))
      rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inr,
        degreeLT.basis_repr] at h
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials Y.2 k (by omega), abs_zero]; positivity
  have h_r_bound_le_qy : ∀ k, |(Y.1 : ℤ[X]).coeff k| ≤ ((coefficient_bound_formula e H * (H' + 1) : ℕ) : ℤ) := by
    intro k
    by_cases hk : k < N
    · refine hB _ ?_
      have h := h_y_b (finSumFinEquiv (Sum.inl ⟨k, hk⟩))
      rwa [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.prod_repr_inl,
        degreeLT.basis_repr] at h
    · rw [house_zero_eq_zero_house_function_and_theta_polynomials Y.1 k (by omega), abs_zero]; positivity
  have period_pair_lattice : ((P.resultant Q N N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hR
  refine ⟨C ((P.resultant Q N N : ℚ)⁻¹) * (Y.2 : ℤ[X]).map (Int.castRingHom ℚ),
    C ((P.resultant Q N N : ℚ)⁻¹) * (Y.1 : ℤ[X]).map (Int.castRingHom ℚ),
    natDegree_C_mul_le _ _ |>.trans (natDegree_map_le.trans (total_coeff_degree Y.2)),
    natDegree_C_mul_le _ _ |>.trans (natDegree_map_le.trans (total_coeff_degree Y.1)), ?_,
    scaled_integer_poly_coefficient_bound hR ((total_coeff_degree Y.2).trans (by omega)) h_subalgebra_le h_bound_plus_kappa,
    scaled_integer_poly_coefficient_bound hR ((total_coeff_degree Y.1).trans (by omega)) h_subalgebra_le h_r_bound_le_qy⟩
  have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hY
  simp only [Polynomial.map_add, Polynomial.map_mul, hPp, hQq, hFf, eq_intCast, Polynomial.map_intCast] at h
  calc C ((P.resultant Q N N : ℚ)⁻¹) * (Y.2 : ℤ[X]).map (Int.castRingHom ℚ) * p +
        C ((P.resultant Q N N : ℚ)⁻¹) * (Y.1 : ℤ[X]).map (Int.castRingHom ℚ) * q =
        C ((P.resultant Q N N : ℚ)⁻¹) * (p * (Y.2 : ℤ[X]).map (Int.castRingHom ℚ) +
          q * (Y.1 : ℤ[X]).map (Int.castRingHom ℚ)) := by ring
    _ = f := by rw [h, ← C_eq_intCast, ← mul_assoc, ← C_mul, inv_mul_cancel₀ period_pair_lattice, C_1, one_mul]

end valuation_height_bounds_4
