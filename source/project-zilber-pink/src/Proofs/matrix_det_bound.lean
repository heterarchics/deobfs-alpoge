import Proofs.fibonacci_growth_bounds

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic
variable {F : ℕ → ℕ} (g : fast_growing_structure F) {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (s : bounded_integral_element_bounded_integrality D R)
include g s
theorem matrix_entry_state_sequence_property (i j) : vanishing_ideal_cone_geometry (F R) (transpose_relation D.L ℂ i j) := by
  have := g.prod_pow_units s.1
  have r : (D.n : ℤ) ≤ R := Int.ofNat_le.2 s.2.1.1
  have a : ∀ (f : Fin D.n → ℤ) (b : ℤ), 0 ≤ b → (∀ x, |f x| ≤ b) → |∑ x, f x| ≤ R * b := fun f b p h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => h x).trans (by
      rw [Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right r p))
  refine tower_exp_and_integral_bounds.alpha_k_is_integer ((a _ _ (by positivity) fun x => a _ (R * R) (by positivity) fun y => (abs_mul _ _).trans_le
    (mul_le_mul (s.2.1.2 ..) (s.2.1.2 ..) (abs_nonneg _) (by positivity))).trans ?_) (by omega)
  exact_mod_cast (show R * (R * (R * R)) = R ^ 4 by ring).trans_le (g.pow R)
theorem matrix_det_natAbs_bound : (transpose_relation D.L ℤ).det.natAbs ≤ F (F R) := by
  have := g.prod_pow_units s.1
  have := s.2.1.1
  have := ((fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (g.bounded_det_F (matrix_entry_state_sequence_property g s) (by rw [Fintype.card_fin]; omega))).2.2.2.2.2.2 ((transpose_relation D.L ℤ).det : ℤ)
    (((Int.castRingHom ℂ).map_det (transpose_relation D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rwa [Rat.num_intCast, ← Int.natCast_natAbs, Nat.cast_le] at this
end fast_growing_bounds_algebraic.M
