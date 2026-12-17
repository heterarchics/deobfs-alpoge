import Proofs.equiv_adjoint_intertwining

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem mul_integral_extension_automorphism_2 {m n k : ℕ} (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (B : algebraic_structure_data_centralizer_adjoin_approximation n k ℤ) : map_int_to_rat (A * B) = map_int_to_rat A * map_int_to_rat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem norm_injective {m n : ℕ} {A B : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ} (h : map_int_to_rat A = map_int_to_rat B) : A = B := Matrix.map_injective Int.cast_injective h
theorem ad_compatibility_int_rational (x : vec_2 D.n ℤ) : map_int_to_rat (ad D.L ℤ x) = ad D.L ℚ (cast_vec_int_to_rat x) := map_matrix_adjoint_commutes D.L (Int.castRingHom ℚ) x

theorem special_perm_commutes_with_product : commutant_extension_with_group_action := fun D D' β h => by
  have im : (map_to_real_x β).mulVec '' D.X = D'.X := (Set.image_subset_iff.2 h.2.2.2).antisymm (equiv_implies_bijective_and_image_containment h).2
  refine ⟨im, fun M p => ?_⟩
  obtain ⟨β', i, i'⟩ := full_rank_square_matrix_invertible h.1 h.2.1
  obtain ⟨d, A, -, q, a, -⟩ := exists_common_denominator_for_two_matrices β β
  obtain ⟨d', B, -, q', b, -⟩ := exists_common_denominator_for_two_matrices β' β'
  have o : ∀ {n : ℕ} (c : ℕ) (Z : sq_matrix n ℤ), map_int_to_rat (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • map_int_to_rat Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.tag_of (M * (d * d')), ∃ G : sq_matrix D'.n ℤ, congruent_mod_n M G 1 ∧ map_int_to_rat G = β * int_vec_to_rat γ * β' := fun γ g => by
    choose Z z using (((field_property_instance D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : int_vec_to_rat γ = map_int_to_rat (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg map_int_to_rat (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  refine ⟨_, Nat.mul_pos p (Nat.mul_pos q q'), Dvd.intro _ rfl, fun γ g => ?_⟩
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : map_int_to_rat G * β = β * int_vec_to_rat γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := norm_injective (by
    rw [mul_integral_extension_automorphism_2, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show int_vec_to_rat γ * int_vec_to_rat γ⁻¹ = 1 from (gl_int_to_matrix_R_inv γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have property_N := (((field_property_instance D _).1 γ).1 g).1
  refine ⟨⟨G, G', gg, mul_eq_one_comm.1 gg⟩, ((field_property_instance D' M).1 _).2 ⟨⟨fun x => norm_injective ?_, ?_⟩, c⟩, s⟩
  · rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, ad_compatibility_int_rational, ad_compatibility_int_rational, embedding_mul_vec, f]
    exact height_mul_le_add_height_log_max_one_inequalities (equiv_inverse_is_equiv h.2.2.1 i i') (height_mul_le_add_height_log_max_one_inequalities ((field_property_instance D M).2 γ property_N).2.2.1 h.2.2.1) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ property_N.2).trans im))
    rw [Set.image_image, Set.image_image, ← bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, ← bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding]
    refine Set.image_congr fun x _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec, ← rat_det_mul, ← rat_det_mul, ← s]; rfl

end almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
