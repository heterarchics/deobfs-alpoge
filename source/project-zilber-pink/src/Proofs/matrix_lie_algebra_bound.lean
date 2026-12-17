import Proofs.orbit_lie_algebra
set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.R
open Matrix almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)
open scoped Kronecker
variable {n : ℕ} {L : structure_alt_jac n} {y z : vec_2 n ℝ}

theorem truncated_composition_in_kernel (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (eval_shift_hom : all_subsets_satisfy_property) : self_referential_property := fun D => by
  obtain ⟨c, hc, H⟩ := level3_element_fixes_z gamma_existence_2 choice_q_H_pi_bound D.n
  choose P χ w using fun y : D.X => H _ (bounded_lattice_approximation.posDef_bounded_lattice_approximation y.2)
  have : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  let β := fun y => (P y)⁻¹.1 * poly_bounded_at D.L ℤ * ((P y).1 ⊗ₖ (P y).1)
  have hm : ∀ a b, β a = β b → parabolic_automorphism_structure D.L (P a * (P b)⁻¹).1 := fun a b e => admissibility_via_column_maps.2 (by
    have := congrArg (fun X => (P a).1 * X * ((P b)⁻¹.1 ⊗ₖ (P b)⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 := fun y => ad_intertwining_map (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z integer_matrix_one total_scale power_p_minus_one_in_closure using fun y => eval_shift_hom _ _ _ D.mem _ ((h1 y).special_mu_set (gl_int_to_matrix_R_inv _).1 D.mem)
  have four_vector_interleave := fun y => (power_p_minus_one_in_closure y).symm ▸ exp_ad_preserves_set (Y y) (mem_connectedComponentIn (integer_matrix_one y))
  let f := fun y => (β y, z y, (P y).1.map (Int.cast : ℤ → ZMod 3))
  have fin : (Set.range f).Finite := ((finiteness_of_conjugated_lattice_matrices cancellation_mod_three iterated_ack_right_bound D hc).prod ((card_zmod_prime D.mem).prod Set.finite_univ)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨_, _, ⟨y.2, _, w y⟩, rfl⟩, ⟨integer_matrix_one y, total_scale y⟩, trivial⟩)
  refine ⟨c, (fin.image fun t => P (Function.invFun f t)).toFinset, hc, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f ⟨y, hy⟩) := ⟨_, rfl⟩
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ : β x = β ⟨y, hy⟩ ∧ z x = z ⟨y, hy⟩ ∧ _ := by
    simpa only [f, Prod.mk.injEq] using (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f ⟨y, hy⟩)
  have a := hm _ _ e1
  have i := (gl_int_to_matrix_R_inv (R := ℝ) (P x * (P ⟨y, hy⟩)⁻¹)).1
  have m : gl_int_to_matrix_R ℝ (P x * (P ⟨y, hy⟩)⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := group_action_preserves_orbit_backward (h1 x) (gl_int_to_matrix_R_inv _).1 D.mem (four_vector_interleave x) (e2 ▸ four_vector_interleave ⟨y, hy⟩)
    rwa [mulVec_mulVec, int_matrix_to_real_matrix_quadratic_form_bounds, ← gl_int_to_matrix_R_mul, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have property_N : preserves_structure D.L D.y₀ (P x * (P ⟨y, hy⟩)⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => group_action_preserves_orbit_forward (ad_intertwining_map a) i D.mem m h) fun v h =>
      ⟨_, group_action_preserves_orbit_backward (ad_intertwining_map a) i D.mem m h, by rw [multiplicative_action_instance, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine ⟨_, Subgroup.subset_closure ⟨property_N, fun p q => ?_⟩, P x, (Set.Finite.mem_toFinset _).2 ⟨_, ⟨_, rfl⟩, congrArg P hx.symm⟩,
    bounded_lattice_approximation.action_preserves_parabolic property_N hy, χ ⟨y, hy⟩, ?_⟩
  · rw [Units.val_mul, ← (P ⟨y, hy⟩).mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun g_inverse_lipschitz p) k).symm) _
  · have e : gl_int_to_matrix_R ℝ (P x) = gl_int_to_matrix_R ℝ (P x * (P ⟨y, hy⟩)⁻¹) * gl_int_to_matrix_R ℝ (P ⟨y, hy⟩) := by rw [← gl_int_to_matrix_R_mul, inv_mul_cancel_right]
    have k := (ad_intertwining_map a).transpose_relation i
    have t := (ad_intertwining_map a).left_mult_conjugation (y := y) i
    convert w ⟨y, hy⟩ using 1
    change (gl_int_to_matrix_R ℝ (P x))ᵀ * -(transpose_relation D.L ℝ * left_mult_conjugation D.L (int_matrix_to_real_matrix_quadratic_form_bounds _ *ᵥ y)) * gl_int_to_matrix_R ℝ (P x) = (gl_int_to_matrix_R ℝ _)ᵀ * -(transpose_relation D.L ℝ * left_mult_conjugation D.L y) * gl_int_to_matrix_R ℝ _
    rw [t, e]
    nth_rewrite 2 [← k]
    simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, int_matrix_to_real_matrix_quadratic_form_bounds]
    rw [← mul_assoc (gl_int_to_matrix_R ℝ _⁻¹), (gl_int_to_matrix_R_inv _).2, one_mul]

end almost_complex_lattice_automorphic.R
