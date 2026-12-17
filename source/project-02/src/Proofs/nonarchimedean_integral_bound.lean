import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree.nonarchimedean_integral_bound

open Module IntermediateField special_subvariety_dynamical_conjectures

theorem nonarchimedean_absval_integral_le_one {L : Type} [Field L] (v : AbsoluteValue L ℝ) (frame_derivative_formula : IsNonarchimedean v)
    {y : L} (hy : IsIntegral ℤ y) : v y ≤ 1 := by
  by_contra! h
  obtain ⟨q, hq, hq_mem⟩ := hy
  have hint : ∀ z : ℤ, v (z : L) ≤ 1 := fun z =>
    frame_derivative_formula.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)
  have hn : q.natDegree ≠ 0 := by
    intro h0
    rw [hq.natDegree_eq_zero] at h0
    simp [h0] at hq_mem
  rw [hq.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hq_mem
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hq_mem
  have key : y ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, (q.coeff i : L) * y ^ i := by
    rw [eq_neg_iff_add_eq_zero, ← hq_mem]
    simp
  obtain ⟨i, hi, hle⟩ := frame_derivative_formula.finset_image_add_of_nonempty (fun i => (q.coeff i : L) * y ^ i)
    (Finset.nonempty_range_iff.mpr hn)
  have hi' : i ≤ q.natDegree - 1 := by simp at hi; omega
  have h1 : v y ^ q.natDegree ≤ v y ^ (q.natDegree - 1) := by
    rw [← map_pow, key, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i : L) * v y ^ i ≤ 1 * v y ^ (q.natDegree - 1) := by
          gcongr
          · exact hint _
          · exact h.le
      _ = v y ^ (q.natDegree - 1) := one_mul _
  have h2 : v y ^ (q.natDegree - 1) < v y ^ q.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

end bounded_height_framework.scheme_height_bounds.binary_tree.nonarchimedean_integral_bound

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Module IntermediateField special_subvariety_dynamical_conjectures bounded_height_framework.scheme_height_bounds.binary_tree.nonarchimedean_integral_bound

theorem single_hypothesis_implication_b : single_implication_b := by
  intro hP F _ _ _ c p hp hc
  have hint : IsIntegral F c := (show IsAlgebraic F c from ⟨p, hp, hc⟩).isIntegral
  have : FiniteDimensional F F⟮c⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮c⟯ := Module.Finite.trans F F⟮c⟯
  have : NumberField F⟮c⟯ := {}
  have total_coeff_degree : finrank F F⟮c⟯ ≤ p.natDegree := by
    rw [adjoin.finrank hint]
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c hp hc)
  have h_aux_3 : finrank ℚ F⟮c⟯ = finrank ℚ F * finrank F F⟮c⟯ :=
    (Module.finrank_mul_finrank ℚ F F⟮c⟯).symm
  set x : F⟮c⟯ := AdjoinSimple.gen F c with hx
  have bound_monotone_exponent : up x = c := AdjoinSimple.algebraMap_gen F c
  obtain ⟨M, omega1_relation, place_log_norm_bound, h_det_integral⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have m_pos_x : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero omega1_relation
  have nonvanishing_log_representation : Real.log M ≤ Height.logHeight₁ x := Real.log_le_log m_pos_x place_log_norm_bound
  have valuation_bound_estimate_discriminant_solution_decomposition := hP.part.2 F⟮c⟯ (Fin 1) ![x] 0
  have h_sum_elim_eq_2 : (fun i => up (![x] i)) = ![c] := by
    funext i
    fin_cases i
    simpa using bound_monotone_exponent
  rw [h_sum_elim_eq_2] at valuation_bound_estimate_discriminant_solution_decomposition
  have h0 : 0 ≤ ht ![c] :=
    (hP.part.1 (Fin 1) (Fin 1) ![c] ![c] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  refine ⟨M, omega1_relation, ?_, ?_⟩
  · have hle : (finrank ℚ F⟮c⟯ : ℝ) ≤ p.natDegree * finrank ℚ F := by
      rw [h_aux_3, mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ total_coeff_degree
    calc Real.log M ≤ Height.logHeight₁ x := nonvanishing_log_representation
      _ ≤ finrank ℚ F⟮c⟯ * ht ![c] := by simpa using valuation_bound_estimate_discriminant_solution_decomposition
      _ ≤ p.natDegree * finrank ℚ F * ht ![c] := mul_le_mul_of_nonneg_right hle h0
  · intro v frame_derivative_formula
    have hI : IsIntegral ℤ (up ((M : F⟮c⟯) * x)) :=
      h_det_integral.map (algebraMap F⟮c⟯ dual_algebraic_closure_Q).toIntAlgHom
    have he : up ((M : F⟮c⟯) * x) = (M : dual_algebraic_closure_Q) * c := by
      show algebraMap F⟮c⟯ dual_algebraic_closure_Q ((M : F⟮c⟯) * x) = _
      rw [map_mul, map_natCast]
      exact congrArg _ bound_monotone_exponent
    rw [he] at hI
    rw [← map_mul]
    exact nonarchimedean_absval_integral_le_one v frame_derivative_formula hI

end bounded_height_framework.scheme_height_bounds.binary_tree
