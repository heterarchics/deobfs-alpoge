import Proofs.lattice_approximation_reduction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure multiplicative_submultiplicative irreducibility_and_nonzero)
open N.A (quasi_parallelogram_law cartan_involution_structure filtration_structure_filtration_weight_decomposition Dual analytic_continuation_data spectral_gap_data to_onnf_abbrev filtered_submodule_membership_filtration_weight_decomposition filtered_submodule_minimal filtered_submodule_antitone basis_element_in_filtered_submodule quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl matrix_entrywise_differentiable_analytic_growth_bounds_2 twisted_bilinear_form_eval ad_kernel_isotropic_subspace)
open scoped N.special_point_condition
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic}

theorem mapping_identity (γ : gl_int n) : over_morphism_component_properties (map_int_to_rat γ) = gl_int_to_matrix_R ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem cast_preserves_multiplication (A B : sq_matrix n ℚ) : over_morphism_component_properties (A * B) = over_morphism_component_properties A * over_morphism_component_properties B := rat_det_mul A B

theorem bounded_coset_covering {Γ : Subgroup (gl_int D.n)} {Y : ℕ} (v : filtration_pair D Γ Y) : ∃ R : Finset (gl_int D.n), R.card ≤ Y ∧ ∀ γ ∈ D.tag_of 3, ∃ δ ∈ R,
    δ ∈ D.tag_of 3 ∧ δ * γ ∈ Γ := by
  classical
  have : Finite (D.tag_of 3 ⧸ Γ.subgroupOf (D.tag_of 3)) := Nat.finite_of_card_ne_zero v.2.1.ne'
  have := Fintype.ofFinite (D.tag_of 3 ⧸ Γ.subgroupOf (D.tag_of 3))
  exact ⟨Finset.univ.image fun q : D.tag_of 3 ⧸ Γ.subgroupOf (D.tag_of 3) => (q.out⁻¹).1,
    Finset.card_image_le.trans ((Finset.card_univ.trans Nat.card_eq_fintype_card.symm).trans_le v.2.2), fun γ m =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), Subtype.prop _,
      by simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul] using
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := Γ.subgroupOf (D.tag_of 3)) (QuotientGroup.mk ⟨γ, m⟩))⟩⟩

theorem existence_polynomial_bound_exponent (w : spectral_and_orbit_bound) : uniform_property_wrapper fun c D X => 0 < c ∧ ∀ Z y, section_data D Z y → ∃ P, bounded_quadratic_form_condition_main_reduction_assembly D y P ((X + Z + 2) ^ c) := fun n =>
  let ⟨c, w⟩ := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [basis_vector_as_transpose_row, ← quadratic_form_equals_bilinear]
      exact (a i).trans (computable_pred_nat_le_computable_function_closure_5 Y c.le_succ)⟩⟩⟩

theorem delta_bound_existence (l : D.n ≤ n) {T : ℝ} (t : 2 ≤ T) : ∃ s : Finset (sq_matrix D.n ℚ × vec_2 D.n ℝ),
    (s.card : ℝ) ≤ T ^ (e2 n + (exp_decay_factor n + 3 * n + 4 + 3) * (3 * (n * n))) ∧ ∀ (B : ℕ) α x P, B ≤ T → D.matroid_isomorphism D α → denominators_bounded_by B α →
      integrality_conditions_main α x = x → bounded_quadratic_form_condition_main_reduction_assembly D x P T → ∃ γ ∈ D.tag_of 3, ∃ p ∈ s, p.1 * map_int_to_rat γ = map_int_to_rat γ * α ∧ integrality_conditions_main p.1 p.2 = p.2 ∧ compatible_subring_structure D (1 / B) p.2 (multiplicative_action_instance γ x) := by
  classical
  obtain ⟨S, c1, c2⟩ := zmod_char_group_homomorphism l t (A := {p : (sq_matrix D.n ℚ × vec_2 D.n ℝ) × gl_int D.n × ℕ // bounded_quadratic_form_condition_main_reduction_assembly D p.1.2 p.2.1 T ∧ N.is_good_transform D (over_morphism_component_properties p.1.1) ∧
      over_morphism_component_properties p.1.1 *ᵥ p.1.2 = p.1.2 ∧ p.2.2 ≤ T ∧ ∀ i j, (p.1.1 i j).den ∣ p.2.2}) (ι := Fin 3 × Fin D.n × Fin D.n)
    (·.1.1.2) (·.1.2.1) (·.2.1) (fun a p => ![(a.1.2.2 : ℝ), (fin2_to_int_embedding a.1.2.1).repr ((a.1.2.2 : ℝ) • over_morphism_component_properties a.1.1.1 *ᵥ fin2_to_int_embedding a.1.2.1 p.2.1) p.2.2,
      T ^ (n + 2) * (fin2_to_int_embedding a.1.2.1).repr a.1.1.2 p.2.1] p.1) (N := fun _ => T ^ (exp_decay_factor n + 3 * n + 4))
    (fun _ => pow_nonneg (by linarith) _) (by
      rintro ⟨⟨⟨α, x⟩, P, q⟩, s, a, e, b, -⟩ ⟨c, i, j⟩
      have k := square_power_bound t q.cast_nonneg (b.trans_eq (pow_one T).symm)
      fin_cases c
      · exact ad_orthogonality t k (by omega)
      · have := quadratic_form_invariance_under_group a x (fin2_to_int_embedding P i) (fin2_to_int_embedding P i)
        rw [e] at this
        exact ad_orthogonality t (s.restrict_upper l ((quadratic_form_scalar_homogeneity_filtration_weight_decomposition _ _).trans_le (product_le_pow_sum t k (this.trans_le (s.one_2 i)) ((matrix_entry_bound_conjTranspose s.1).twisted_form_nonneg _))) j) (by omega)
      · exact ad_orthogonality t (s.scaled_y0 l _ i) (by omega))
  refine ⟨S.image (·.1.1), (Nat.cast_le.2 Finset.card_image_le).trans (c1.trans ?_), fun B α x P b a ⟨q, q0, q_bracket_bound, d⟩ e s => ?_⟩
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact product_le_pow_sum t le_rfl (product_power_bound_main_reduction_assembly t _ (by gcongr)) (by positivity)
  obtain ⟨⟨⟨⟨α', x'⟩, P', q'⟩, s', a', e', b', d'⟩, m, v, k⟩ := c2 ⟨((α, x), P, q), s, (rational_point_implies_lattice_condition a).1, e, (Nat.cast_le.2 q_bracket_bound).trans b, d⟩
  dsimp only at v
  have r := membership_implies_lattice_condition v
  refine ⟨_, v, _, Finset.mem_image_of_mem _ m, Matrix.map_injective (Rat.cast_injective (α := ℝ)) ((cast_preserves_multiplication _ _).trans
    (.trans ?_ (cast_preserves_multiplication _ _).symm)), e', s'.1, (twisted_bilinear_form_eval _ _ _).ge.trans (limit_height_le_a (r.2 x s.1) (P := P') (sq_nonneg _)
      (R := fun _ => T ^ (n + 2)) (fun i => ?_) fun i => ?_).1⟩
  · rw [mapping_identity]
    refine toLin'.injective ((fin2_to_int_embedding P).ext fun i => (fin2_to_int_embedding P').ext_elem fun j => ?_)
    have matrix_right_inverse : (q' : ℝ) = q := integers_separated_by_one ⟨q', rfl⟩ ⟨q, rfl⟩ (k (0, i, j))
    have matrix_left_inverse := integers_separated_by_one (basis_repr_is_integer (scaled_rational_matrix_maps_lattice_into_lattice d' (basis_vector_in_lattice i)) j) (basis_repr_is_integer (scaled_rational_matrix_maps_lattice_into_lattice d (basis_vector_in_lattice i)) j) (k (1, i, j))
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, matrix_right_inverse] at matrix_left_inverse
    simp only [toLin'_apply, ← mulVec_mulVec, basis_change_action_on_standard_basis, repr_invariance_under_change_of_basis]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 q0.ne') matrix_left_inverse
  · rw [multiplicative_action_instance, repr_invariance_under_change_of_basis]
    exact k (2, i, i)
  · have e_base_sequence : (0 : ℝ) < B := Nat.cast_pos.2 (q0.trans_le q_bracket_bound)
    rw [← basis_change_action_on_standard_basis (P := P), quadratic_form_invariance_under_group r.1, one_div, inv_pow, le_inv_mul_iff₀ (pow_pos e_base_sequence 2), ← pow_mul]
    exact (product_le_pow_sum t (square_power_bound t e_base_sequence.le (b.trans_eq (pow_one T).symm)) (count_in_set l t ((matrix_entry_bound_conjTranspose s.1).twisted_form_nonneg _) (s.one_2 i))
      (mul_nonneg (sq_nonneg _) ((matrix_entry_bound_conjTranspose s.1).twisted_form_nonneg _))).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))

theorem finsupp_of_tuple (w : spectral_and_orbit_bound) : property_with_bound := fun n => by
  classical
  obtain ⟨c, w⟩ := existence_polynomial_bound_exponent w n
  refine ⟨1 + c * (e2 n + (exp_decay_factor n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have index_three : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := delta_bound_existence l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := bounded_coset_covering v
  refine ⟨(R ×ˢ S).image fun p => (map_int_to_rat p.1 * p.2.1 * map_int_to_rat p.1⁻¹, multiplicative_action_instance p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := membership_implies_lattice_condition g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ g_inverse_lipschitz, ?_⟩
  · show gl_int_to_matrix_R ℚ δ * p.1 * gl_int_to_matrix_R ℚ δ⁻¹ * gl_int_to_matrix_R ℚ (δ * γ) = gl_int_to_matrix_R ℚ (δ * γ) * α
    rw [mul_assoc, ← gl_int_to_matrix_R_mul, inv_mul_cancel_left, gl_int_to_matrix_R_mul, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show over_morphism_component_properties _ *ᵥ gl_int_to_matrix_R ℝ δ *ᵥ p.2 = gl_int_to_matrix_R ℝ δ *ᵥ p.2
    rw [cast_preserves_multiplication, cast_preserves_multiplication, mapping_identity, mapping_identity, mulVec_mulVec, mul_assoc, (gl_int_to_matrix_R_inv δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← twisted_bilinear_form_eval, ← quadratic_form_invariance_under_group r.1, mulVec_sub] at eventually_property_c_at_top
    rw [← twisted_bilinear_form_eval, bounded_lattice_approximation.action_composition_group_action_height_bounds_2]
    exact eventually_property_c_at_top

theorem opaque_prop_from_hypotheses : central_finiteness_implies_main := fun _ => finsupp_of_tuple

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
