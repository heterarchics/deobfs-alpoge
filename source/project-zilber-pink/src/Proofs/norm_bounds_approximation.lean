import Proofs.iterate_growth_bounds
import Proofs.bounded_complex_property

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.nilpotent_adjoint_growth_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℝ} {N : Fin a → vec_2 D.n ℝ} {p : sq_matrix D.n ℝ}

theorem exists_derivative_operator (N : Fin a → vec_2 D.n ℚ) (k) : int_to_rat_coe (∑ j ∈ Iic k, N j) = U (int_to_rat_coe ∘ N) (prod_pow_units k) := funext fun i => by
  rw [← filter_ge_eq_Iic, sum_filter]
  simp [int_to_rat_coe, U, prod_pow_units, apply_ite, ite_apply]
theorem nonunit_iff_valuation_lt_one (l : a ≤ X) (v : ∀ j, ‖N j‖ ≤ X) (k) : ‖U N (prod_pow_units k)‖ ≤ (X : ℝ) ^ 2 :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (X : ℝ) fun j _ => by rw [prod_pow_units]; split_ifs <;> simp [v j]).trans
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, sq]; gcongr))
theorem trace_of_triple_product (b : growth_param_conditions X) (s : choice_admissibility D.L X) (v : shift_le_out X 1 p) (u : ‖x‖ ≤ X) : shift_le_out X 18 (q p x) :=
  have n := s.1
  have c := (option_condition s (T_maps_B_to_L u)).mul n (option_condition s (T_maps_B_to_L u))
  (v.transpose_2.mul n (k' := 14) (M' := D.real_quadratic_operator x) fun i j => (abs_neg _).trans_le ((specific_ad_norm_bound_four s).mul n (shift_le_out.add (k := 8) b (fun i j => by
    have := probability_x b (Nat.zero_le 8)
    rw [one_apply]; split_ifs
    exacts [by simpa using this, by simp]) (by rw [two_smul, sq]; exact c.add b c)) i j)).mul n v
theorem dot_product_eval (Q : sq_matrix n ℤ) : (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds Q).det = Q.det := ((Int.castRingHom ℝ).map_det Q).symm
theorem inverse_matrix_boundedness (b : growth_param_conditions X) (s : choice_admissibility D.L X) : shift_le_out X (D.n + 4 * D.n) (transpose_relation D.L ℝ)⁻¹ :=
  shift_le_out.action_preserves_membership (P := transpose_relation D.L ℤ) b s.1 (fun e => M_nonsingular (R := ℝ) D.mem ((dot_product_eval (transpose_relation D.L ℤ)).trans (by rw [e, Int.cast_zero]))) (specific_ad_norm_bound_four s)
theorem evaluation_norm_bound {v : vec_2 n ℚ} (s : ∀ i, vanishing_ideal_cone_geometry X (v i)) : ‖int_to_rat_coe v‖ ≤ X + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  show |(v i : ℝ)| ≤ _
  simpa using (K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality X _ (K.dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℂ) (s i))).1
theorem trace_nilpotency_bound {e : vec_2 D.n ℚ} (t : ad D.L ℚ e ^ 3 = 0) : ad D.L ℝ (int_to_rat_coe e) ^ 3 = 0 := by
  rw [ad_real_commutes_with_coe]
  exact (map_pow (Rat.castHom ℝ).mapMatrix _ 3).symm.trans (by rw [t, map_zero])
theorem mono_order {t : Fin a → ℝ} (analytic : Antitone t) (t0 : ∀ j, 0 ≤ t j) : Antitone fun k => if c : k < a then t ⟨k, c⟩ else 0 := fun i j e => by
  dsimp only; split_ifs
  exacts [analytic e, by omega, t0 _, le_rfl]

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.nilpotent_adjoint_growth_bounds
