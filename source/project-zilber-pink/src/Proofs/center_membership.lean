import Proofs.growth_bound_predicates

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.H.G
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.group_action_analytic_chart_data Matrix fast_growing_bounds_algebraic.K
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out)
variable {s : Sc} {i j n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic}
theorem twist_unit {R : ℕ} (h : h_structure D R) : Z (sc_from_ack_two (gl_scaling_invariance.tower_one_lower_bound h.tower_one_lower_bound (j := 6))) D := by
  have : sc_reaches_class (sc_from_ack_two h.tower_one_lower_bound) D.n 0 := ⟨h.sz.1⟩
  obtain ⟨a, a1, a2, a3⟩ : ∃ a : ℕ, sc_reaches_class (sc_from_ack_two h.tower_one_lower_bound) a 3 ∧ 1 ≤ (a : ℤ) ∧ ∀ i j, |transpose_relation D.L ℤ i j| ≤ a := ⟨D.n * D.n * (R * R) + 1, ⟨count_in_set _ _ _⟩,
    by push_cast; exact le_add_of_nonneg_left (by positivity), fun i j => by
      have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 (h.sz.2 i j k))
      change |∑ k, ∑ l, D.L.c i k l * D.L.c j l k| ≤ _
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le (mul_le_mul (c i k l) (c j l k) (abs_nonneg _)
          R.cast_nonneg)))).trans ?_
      simp [mul_assoc]⟩
  have d : ∀ M : sq_matrix D.n ℤ, (∀ i j, |M i j| ≤ a) → |M.det| ≤ A 5 R := fun M m => (Matrix.det_le (abv := AbsoluteValue.abs) m).trans (by
    rw [Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast count_in_set (sc_from_ack_two h.tower_one_lower_bound) (D.n.factorial * a ^ D.n) 5)
  have transition_matrix_e7_padic_matrix_and_dense_action : ∀ i j, |(transpose_relation D.L ℤ).adjugate i j| ≤ A 5 R := fun i j => adjugate_apply (transpose_relation D.L ℤ) i j ▸ d _ fun k l => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [a2, zero_le_one.trans a2, a3 k l]
  have u : (A 5 R : ℤ) ≤ A 6 R := Int.ofNat_le.2 (gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide))
  have k : ∀ (K : Type) [NormedField K], (∀ x : ℤ, ‖(x : K)‖ = |(x : ℝ)|) → shift_le_out (A 6 R) (transpose_relation D.L K) ∧ shift_le_out (A 6 R) (transpose_relation D.L K)⁻¹ :=
    fun K _ e => ⟨fun i j => (e _).trans_le (by exact_mod_cast (a3 i j).trans (Int.ofNat_le.2 (count_in_set (sc_from_ack_two h.tower_one_lower_bound) a 6))), fun i j => by
      rw [show transpose_relation D.L K = (Int.castRingHom K).mapMatrix (transpose_relation D.L ℤ) from rfl, inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((e _).trans_le (by exact_mod_cast (transition_matrix_e7_padic_matrix_and_dense_action i j).trans u))
      rw [eq_intCast, e]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1
        ((Int.cast_det _).trans_ne (L.M_nonsingular (R := ℝ) D.mem))))⟩
  refine ⟨h.up (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl), k ℝ fun _ => rfl, k ℂ Complex.norm_intCast, fun i j => ?_,
    ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le ((d _ a3).trans u))⟩⟩
  change |((_ * _ : ℤ) : ℝ)| ≤ A 6 R
  exact_mod_cast (abs_mul _ _).trans_le ((mul_le_mul (d _ a3) (transition_matrix_e7_padic_matrix_and_dense_action i j) (abs_nonneg _) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast gl_scaling_invariance.filter_mul_step h.tower_one_lower_bound le_rfl le_rfl))
end fast_growing_bounds_algebraic.H.G
