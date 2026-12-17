import Proofs.matrix_block_submatrix_ops
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.G
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series (base_scale_factor L separable_element symplectic_family_condition projective_three_points general_block_matrix ad_cubed_eq_ad operator_trace_invariance block_matrix_type cast_vec_int_to_rat construct_H_from_e map_ofReal_formula lifting_with_ring_hom three_way_index_sum_type zmod_matrix_equiv_iff congruence_iff_mod_reduction lattice_polarization_property equiv_iff_symplectic_conj theta_function_properties_trace_identities_and_valuation_bounds shift_le_out matrix_offdiag_left matrix_offdiag_right wittrig_evaluation_condition_instance)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : triplet_structure (g + r)} {u : ℕ → matrix_over (g + r) ℤ}

def le_pow_base_bound {a b : Type} (X : Matrix a b ℚ) : Matrix a b ℂ := X.map (Rat.castHom ℂ)
theorem complexify_rational_matrix {a b : Type} (X : Matrix a b ℚ) : real_cast_bound_at_level (map_to_real_x X) = le_pow_base_bound X := by ext; simp [real_cast_bound_at_level, map_to_real_x, le_pow_base_bound]
theorem integer_matrix_cast_commutes_with_embedding {a b : Type} (X : Matrix a b ℤ) : le_pow_base_bound (X.map Int.cast) = lifting_with_ring_hom X := by ext; simp [lifting_with_ring_hom, le_pow_base_bound]
theorem mul_integral_extension_automorphism_4 {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) : le_pow_base_bound (X * Y) = le_pow_base_bound X * le_pow_base_bound Y := Matrix.map_mul
theorem complexify_preserves_matrix_mul {a b c : Type} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) : real_cast_bound_at_level (X * Y) = real_cast_bound_at_level X * real_cast_bound_at_level Y :=
  Matrix.map_mul (f := ofRealHom)
theorem map_q_matrix_smul {a b : Type} (q : ℚ) (X : Matrix a b ℚ) : le_pow_base_bound (q • X) = (q : ℂ) • le_pow_base_bound X := by ext; simp [le_pow_base_bound]
theorem map_q_matrix_add {a b : Type} (X Y : Matrix a b ℚ) : le_pow_base_bound (X + Y) = le_pow_base_bound X + le_pow_base_bound Y := by ext; simp [le_pow_base_bound]
theorem content_sub {a b : Type} (X Y : Matrix a b ℚ) : le_pow_base_bound (X - Y) = le_pow_base_bound X - le_pow_base_bound Y := by ext; simp [le_pow_base_bound]
theorem map_q_matrix_injective {a b : Type} {X Y : Matrix a b ℚ} (h : le_pow_base_bound X = le_pow_base_bound Y) : X = Y := by
  ext i j; exact (Rat.castHom ℂ).injective (congrFun (congrFun h i) j)
theorem map_r_matrix_injective {a b : Type} {X Y : Matrix a b ℝ} (h : real_cast_bound_at_level X = real_cast_bound_at_level Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem map_q_J_eq_int_J : le_pow_base_bound (J (Fin g) ℚ) = map_ofReal_formula (J (Fin g) ℤ) := by rw [← torus_fourier_theta_series.intEmbed_symplectic_form]; exact integer_matrix_cast_commutes_with_embedding _
theorem map_r_J_eq_int_J : real_cast_bound_at_level (J (Fin g) ℝ) = map_ofReal_formula (J (Fin g) ℤ) := by rw [← torus_fourier_theta_series.scalar_extension_of_symplectic_form]; exact torus_fourier_theta_series.ofReal_conj_compatibility _
theorem map_q_matrix_real_entries {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : shift_le_out fun _ => le_pow_base_bound X := by
  obtain ⟨N, hN, m, h⟩ := torus_fourier_theta_series.rational_vector_has_rational_scaling fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem real_entry_matrix_is_rational {a b : Type} {X : Matrix a b ℂ} (h : shift_le_out fun _ => X) : ∃ Y, X = le_pow_base_bound Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h 0
  exact ⟨(D : ℚ)⁻¹ • Z.map Int.cast, by
    rw [map_q_matrix_smul, integer_matrix_cast_commutes_with_embedding, ← e, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem map_q_spiece_compatible (γ : matrix_over g ℚ) (b : is_product_function g r ℚ) (c : neighborhood_structure r ℚ) : cancellation_mod_three (le_pow_base_bound (six_zero_instance γ b c)) = ad_cubed_eq_ad (J (Fin g) ℤ) (le_pow_base_bound γ) (le_pow_base_bound b) (le_pow_base_bound c) := by
  have : cancellation_mod_three (six_zero_instance γ b c) = general_block_matrix γ b (-(bᵀ * J (Fin g) ℚ * γ)) 1 (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b)) := by
    rw [six_zero_instance, fromBlocks_2, bottom_right_submatrix_reindex_inverse, general_block_matrix, one_smul]
  refine (congrArg le_pow_base_bound this).trans ((torus_fourier_theta_series.block_matrix_map_ring_hom _ _ _ _ _ _).trans ?_)
  rw [ad_cubed_eq_ad, map_one, ← map_q_J_eq_int_J]
  congr 1 <;> (ext; simp [le_pow_base_bound, mul_apply])
theorem spiece_action_decomposition (choice_q_H_pi_bound : symplectic_action_axiom) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (hT : T ∈ extended_siegel_domain g r) {γ : matrix_over g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : is_product_function g r ℚ)
    {c : neighborhood_structure r ℚ} (hc : c.IsSymm) : mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T ∈ extended_siegel_domain g r ∧ delta_i (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T) = mobius_transform_matrix_quadratic_form_bounds γ (delta_i T) ∧
      real_cast_bound_at_level (abs_ev (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T)) = le_pow_base_bound γ * real_cast_bound_at_level (abs_ev T) + le_pow_base_bound b ∧ at_5 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T) = at_5 T + (le_pow_base_bound c + (2 : ℂ)⁻¹ •
        ((le_pow_base_bound γ * real_cast_bound_at_level (abs_ev T))ᵀ * map_ofReal_formula (J (Fin g) ℤ) * le_pow_base_bound b - (le_pow_base_bound b)ᵀ * map_ofReal_formula (J (Fin g) ℤ) * (le_pow_base_bound γ * real_cast_bound_at_level (abs_ev T)))) := by
  obtain ⟨a1, a2, -⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  have e := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T) _ a2).2.2.2.2 γ hγ b c hc
  rw [a1] at e
  have witt_trunc_lift : (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * abs_ev T)).IsSymm := (hc.map _).add (IsSymm.smul (by
    generalize toR γ * abs_ev T = q
    simp [IsSymm, make_tuple, J_transpose, Matrix.mul_assoc, sub_eq_add_neg, add_comm]) _)
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ (torus_fourier_theta_series.equivariance_of_embedding choice_q_H_pi_bound hγ hT.2).1 (toR γ * abs_ev T + map_to_real_x b) _ (a2.add (witt_trunc_lift.map ofReal))
  have x : le_pow_base_bound γ * real_cast_bound_at_level (abs_ev T) = real_cast_bound_at_level (toR γ * abs_ev T) := by rw [complexify_preserves_matrix_mul, ← complexify_rational_matrix]; rfl
  rw [e, x]
  refine ⟨c1, c2, (congrArg real_cast_bound_at_level abs_le_one_cases).trans ?_, main_result_step_three.trans (congrArg _ ?_)⟩
  · ext; simp [real_cast_bound_at_level, map_to_real_x, le_pow_base_bound]
  · rw [← map_r_J_eq_int_J]
    generalize toR γ * abs_ev T = q
    ext; simp [real_cast_bound_at_level, map_to_real_x, le_pow_base_bound, make_tuple, mul_apply]
theorem spiece_injective_triple (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (hT : T ∈ extended_siegel_domain g r) (hT' : T' ∈ extended_siegel_domain g r) (a : delta_i T = delta_i T') (b : real_cast_bound_at_level (abs_ev T) = real_cast_bound_at_level (abs_ev T'))
    (c : at_5 T = at_5 T') : T = T' := by
  rw [← ((ad_J_is_idempotent_cubed g r).1 T hT).1, a, map_r_matrix_injective b, c, ((ad_J_is_idempotent_cubed g r).1 T' hT').1]
theorem conjugate_sequences_equivalence {G : ℕ} {u u' : ℕ → matrix_over G ℤ} (c : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N'))
    (c' : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u' N) (u' N')) {α β : matrix_over G ℚ}
    (h : theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (u' K) * le_pow_base_bound α - le_pow_base_bound β * map_ofReal_formula (u K)) : canonical_submodule_pair u u' α β := by
  obtain ⟨D, A, hD, hA⟩ := torus_fourier_theta_series.rational_finite_set_common_denominator α
  obtain ⟨E, B, hE, hB⟩ := torus_fourier_theta_series.rational_finite_set_common_denominator β
  refine ⟨E * D, (E : ℤ) • A, (D : ℤ) • B, by positivity, by rw [torus_fourier_theta_series.int_to_rat_smul, hA, smul_smul]; norm_cast,
    by rw [torus_fourier_theta_series.int_to_rat_smul, hB, smul_smul, mul_comm]; norm_cast, fun N hN => ?_⟩
  obtain ⟨K, hK, h⟩ := h N hN
  have p : 0 < K * N := by positivity
  obtain ⟨Z, e⟩ := h (K * N) p (Dvd.intro _ rfl)
  have a : lifting_with_ring_hom A = (D : ℂ) • le_pow_base_bound α := by rw [← integer_matrix_cast_commutes_with_embedding]; exact (congrArg le_pow_base_bound hA).trans (map_q_matrix_smul _ _)
  have b : lifting_with_ring_hom B = (E : ℂ) • le_pow_base_bound β := by rw [← integer_matrix_cast_commutes_with_embedding]; exact (congrArg le_pow_base_bound hB).trans (map_q_matrix_smul _ _)
  have := zmod_matrix_equiv_iff.1 (torus_fourier_theta_series.congruence_from_scalar_eq (A := u' (K * N) * (E : ℤ) • A) (B := (D : ℤ) • B * u (K * N)) (N := N)
    (Z := (E * D : ℤ) • Z) (by
      simp only [torus_fourier_theta_series.map_mul_int_to_complex, torus_fourier_theta_series.cast_matrix_smul, a, b, smul_comm (N : ℂ), ← e, mul_smul_comm, smul_mul_assoc]
      change _ • _ • (map_ofReal_formula _ * _) - _ • _ • (_ * map_ofReal_formula _) = _
      push_cast; module))
  rw [map_mul, map_mul, ← zmod_matrix_equiv_iff.1 (c N _ p (Dvd.intro_left _ rfl)), ← zmod_matrix_equiv_iff.1 (c' N _ p (Dvd.intro_left _ rfl)),
    ← map_mul, ← map_mul] at this
  exact zmod_matrix_equiv_iff.2 this
theorem preserves_bilinear (A B C D : matrix_over (g + r) ℂ) : cancellation_mod_three (A * B - C * D) = cancellation_mod_three A * cancellation_mod_three B - cancellation_mod_three C * cancellation_mod_three D := by
  rw [← bottom_right_submatrix_mul, ← bottom_right_submatrix_mul]; rfl
theorem conjugation_preserves_relation_matrix_block_congruence {a b : Type} [Fintype a] {N : ℕ} {X Y : Matrix a a ℤ} (h : torus_fourier_theta_series.matrices_congruent_mod_n N X Y) (D : Matrix a b ℤ) :
    torus_fourier_theta_series.matrices_congruent_mod_n N (Dᵀ * X * D) (Dᵀ * Y * D) := congruence_iff_mod_reduction.2 (by simp only [Matrix.map_mul]; rw [congruence_iff_mod_reduction.1 h])
theorem sequence_property_lift {X : ℕ → matrix_over (g + r) ℂ} (h : theta_function_properties_trace_identities_and_valuation_bounds fun K => cancellation_mod_three (X K)) : theta_function_properties_trace_identities_and_valuation_bounds X :=
  (h.submatrix_2 (fun i _ => (g_inverse_lipschitz g r).symm i) fun _ j => (g_inverse_lipschitz g r).symm j).congr fun K _ => by ext; simp [cancellation_mod_three]
theorem symplectic_scaling_decomposition {α : matrix_over g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {D : ℕ} (hD : 0 < D) {A : matrix_over g ℤ}
    (hA : omega_is_good A = (D : ℚ) • α) : Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ ∧ le_pow_base_bound α = (D : ℂ)⁻¹ • map_ofReal_formula A :=
  ⟨torus_fourier_theta_series.intEmbed_injective (by
    rw [torus_fourier_theta_series.int_to_rat_mul, torus_fourier_theta_series.int_to_rat_mul, torus_fourier_theta_series.intEmbed_transpose, torus_fourier_theta_series.int_to_rat_smul, torus_fourier_theta_series.intEmbed_symplectic_form, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast), by
    rw [show map_ofReal_formula A = (D : ℂ) • le_pow_base_bound α from (integer_matrix_cast_commutes_with_embedding A).symm.trans ((congrArg le_pow_base_bound hA).trans (map_q_matrix_smul _ _)),
      inv_smul_smul₀ (by exact_mod_cast hD.ne')]⟩
theorem main_composition_compatibility_result (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (hF : pushout_property) (bound_iterated : germ_valuation_axioms) : composition_compatibility_prop_theta_series_lie_algebra := by
  intro g r σ T T' T'' u u'' α hα m m''
  obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((double_poly_map g r).1 ℚ).1 α).1 hα
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := spiece_action_decomposition choice_q_H_pi_bound ad_J_is_idempotent_cubed m.src hγ b hc
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, span_of_algebra_map_image⟩, e⟩ := torus_fourier_theta_series.automorphism_symplectic_coherence_torus_fourier_theta_series l1 choice_q_H_pi_bound g σ _ _ _ _ _ γ hγ m.pure (a2 ▸ m''.pure)
  obtain ⟨b', hb'⟩ : ∃ b', real_cast_bound_at_level (abs_ev T'') = le_pow_base_bound β * real_cast_bound_at_level (abs_ev T') + b' := ⟨_, (add_sub_cancel _ _).symm⟩
  obtain ⟨c', hc'⟩ : ∃ c', at_5 T'' = at_5 T' + (c' + (2 : ℂ)⁻¹ • ((le_pow_base_bound β * real_cast_bound_at_level (abs_ev T'))ᵀ * map_ofReal_formula (J (Fin g) ℤ) * b' -
    b'ᵀ * map_ofReal_formula (J (Fin g) ℤ) * (le_pow_base_bound β * real_cast_bound_at_level (abs_ev T')))) := ⟨at_5 T'' - at_5 T' - _, by rw [sub_add_cancel, add_sub_cancel]⟩
  have sc : c'.IsSymm := by
    have hO : (map_ofReal_formula (J (Fin g) ℤ))ᵀ = -map_ofReal_formula (J (Fin g) ℤ) := by rw [← torus_fourier_theta_series.int_to_complex_matrix_transpose, J_transpose, map_neg]
    rw [← add_assoc, ← sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at hc'
    rw [← hc']
    refine (((ad_J_is_idempotent_cubed g r).1 _ m''.tgt).2.1.sub (IsSymm.smul ?_ _)).sub ((ad_J_is_idempotent_cubed g r).1 _ m.tgt).2.1
    generalize le_pow_base_bound β * real_cast_bound_at_level (abs_ev T') = q
    simp [IsSymm, hO, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := torus_fourier_theta_series.riccati_equivalence_under_integral_transform (lattice_polarization_property l1 m.pure.src) (lattice_polarization_property l1 m''.pure.src) (lattice_polarization_property l1 m.pure.tgt) (lattice_polarization_property l1 m''.pure.tgt)
    (of_mem_x hF m''.pure.src) (of_mem_x hF m''.pure.tgt) (max_bound_bounded_arithmetic_instances_3_2 bound_iterated m) (max_bound_bounded_arithmetic_instances_3_2 bound_iterated m'') hD (symplectic_scaling_decomposition hγ hD hA).1
    (by rw [a2, ← torus_fourier_theta_series.toR_map_int_cast, hA, torus_fourier_theta_series.toR_map_smul, smul_mul_assoc, mul_smul_comm, (torus_fourier_theta_series.equivariance_of_embedding choice_q_H_pi_bound hγ m.pure.src).2])
    (symplectic_scaling_decomposition hβ hD hB).1 (by simp only [← top_left_block_equals_original]; exact span_of_algebra_map_image) (symplectic_scaling_decomposition hγ hD hA).2 (symplectic_scaling_decomposition hβ hD hB).2 (matrix_property _) (matrix_property _)
    (matrix_property _) (map_q_matrix_real_entries b) (map_q_matrix_real_entries c) (hc.map _) sc a3 a_le_t_minus_invR_times_J_with_Q hb' hc'
  obtain ⟨b', rfl⟩ := real_entry_matrix_is_rational p1
  obtain ⟨c', rfl⟩ := real_entry_matrix_is_rational p2
  have sc' : c'.IsSymm := map_q_matrix_injective sc
  obtain ⟨d1, d2, d3, D4_vec_mul_injective⟩ := spiece_action_decomposition choice_q_H_pi_bound ad_J_is_idempotent_cubed m.tgt hβ b' sc'
  exact ⟨_, (((double_poly_map g r).1 ℚ).1 _).2 ⟨β, hβ, b', c', sc', rfl⟩, conjugate_sequences_equivalence m.galois_equivariant_pair_implies_approx_sequence m''.galois_equivariant_pair_implies_approx_sequence (sequence_property_lift (two_pow_le_ack_three.congr fun K _ =>
      (preserves_bilinear _ _ _ _).trans (by rw [map_q_spiece_compatible, map_q_spiece_compatible]; rfl))),
    spiece_injective_triple ad_J_is_idempotent_cubed m''.tgt d1 (e.trans d2.symm) (hb'.trans d3.symm) (hc'.trans D4_vec_mul_injective.symm)⟩
theorem ring_equiv_pullback_property (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (bound_iterated : germ_valuation_axioms) (γ : multiplicative_submultiplicative (g + r)) (hγ : fixes_low_vectors γ) (h4 : approx_mod_integer 4 (submatrix_top_left_sum_type γ.1) 1)
    (hT : T ∈ extended_siegel_domain g r) : compatible_isomorphism_structure (RingEquiv.refl ℂ) T (multiplicative_action_instance γ.1 T) fun _ => γ.1 := by
  obtain ⟨of_symm_c, γ₀, -, -, e0, -⟩ := (double_poly_map g r).2.2.1 γ hγ
  obtain ⟨δ, hδ, b, c, hc, e⟩ := (((double_poly_map g r).1 ℚ).1 _).1 of_symm_c
  obtain rfl : omega_is_good γ₀.1 = δ := by rw [← (((double_poly_map g r).1 ℚ).2.2 δ hδ b c).1, ← e, e0]; rfl
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := spiece_action_decomposition choice_q_H_pi_bound ad_J_is_idempotent_cubed hT hδ b hc
  rw [← e, ← (choice_q_H_pi_bound _).1] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  obtain ⟨κ, hκ, h⟩ := torus_fourier_theta_series.theta_eq_smul l1 choice_q_H_pi_bound γ₀ (τ := delta_i T) hT.2 (torus_fourier_theta_series.norm_preservation_mod_2N l1 (N := 2) (Or.inl (e0 ▸ h4)))
  have q0 : le_pow_base_bound (omega_is_good γ₀.1) = map_ofReal_formula γ₀.1 := integer_matrix_cast_commutes_with_embedding _
  have e1 : map_ofReal_formula (cancellation_mod_three γ.1) = ad_cubed_eq_ad (J (Fin g) ℤ) (map_ofReal_formula γ₀.1) (le_pow_base_bound b) (le_pow_base_bound c) := by
    rw [← q0, ← map_q_spiece_compatible, ← e]; exact congrArg cancellation_mod_three (integer_matrix_cast_commutes_with_embedding γ.1).symm
  refine reduced_equiv_implies_equiv l1 bound_iterated hT a1 ⟨torus_fourier_theta_series.isometry_witnesses_relation ?_ ⟨κ, hκ, fun y => ?_⟩, fun _ j => funext fun a => ?_⟩
  · have := congrArg cancellation_mod_three (SymplecticGroup.mem_iff'.1 γ.2)
    rwa [bottom_right_submatrix_mul, bottom_right_submatrix_mul, proj_J_decomposition] at this
  · rw [a2, a3, a_le_t_minus_invR_times_J_with_Q, e1, q0, ad_cubed_eq_ad, torus_fourier_theta_series.quadratic_form_affine_transformation wittrig_evaluation_condition_instance (by
      rw [← torus_fourier_theta_series.int_to_complex_matrix_transpose, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 γ₀.2]), ← (choice_q_H_pi_bound _).1, separable_element, separable_element, torus_fourier_theta_series.L_apply_x,
      torus_fourier_theta_series.L_apply_x, h]
    ring
  · refine Int.cast_injective (α := ℂ) ((congrFun (congrFun e1 _) a).trans ((congrFun (torus_fourier_theta_series.block_matrix_is_identity_on_rho _ _ _ _ _ j) a).trans ?_))
    simp [Pi.single_apply]
theorem matrix_factorization_lift (l1 : inverse_sq_list) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (bound_iterated : germ_valuation_axioms) (m : compatible_isomorphism_structure σ T T' u) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℤ) :
    ∃ u', compatible_isomorphism_structure σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, submatrix_top_left_sum_type (u' N) = submatrix_top_left_sum_type (u N) ∧ (u' N).submatrix (g_inverse_lipschitz g r' ∘ .inl) (g_inverse_lipschitz g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (g_inverse_lipschitz g r ∘ .inl) (g_inverse_lipschitz g r ∘ .inr ∘ .inr) * D := by
  have X := max_bound_bounded_arithmetic_instances_3_2 bound_iterated m
  obtain ⟨κ, V⟩ := X.am.val
  obtain ⟨-, h, l⟩ := X.homogenize_with_none (lattice_polarization_property l1 m.pure.tgt) V
  have p : ∀ T ∈ extended_siegel_domain g r, _ := fun T hT => (ad_J_is_idempotent_cubed g r').2.1 (delta_i T) hT.2 (abs_ev T * map_to_real_x (D.map Int.cast))
    ((real_cast_bound_at_level (map_to_real_x (D.map Int.cast)))ᵀ * at_5 T * real_cast_bound_at_level (map_to_real_x (D.map Int.cast))) (by
      simp [IsSymm, ((ad_J_is_idempotent_cubed g r).1 T hT).2.1.eq, Matrix.mul_assoc])
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := p T m.src
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := p T' m.tgt
  obtain ⟨k, M⟩ := torus_fourier_theta_series.existence_of_k_from_valuation_data h (lattice_polarization_property l1 m.pure.tgt) V.1 (fun N N' a b => by
      have x : torus_fourier_theta_series.matrices_congruent_mod_n N (matrix_offdiag_left (cancellation_mod_three (u N))) (matrix_offdiag_left (cancellation_mod_three (u N'))) := fun i j => X.am.galois_equivariant_pair_implies_approx_sequence N N' a b _ _
      have y : torus_fourier_theta_series.matrices_congruent_mod_n N (matrix_offdiag_right (cancellation_mod_three (u N))) (matrix_offdiag_right (cancellation_mod_three (u N'))) := fun i j => X.am.galois_equivariant_pair_implies_approx_sequence N N' a b _ _
      simp only [congruence_iff_mod_reduction, Matrix.map_mul, congruence_iff_mod_reduction.1 x, congruence_iff_mod_reduction.1 y, and_self])
    (fun N hN => by
      obtain ⟨-, -, -, -, x⟩ := X.product_sum_eval wittrig_evaluation_condition_instance hN
      have := conjugation_preserves_relation_matrix_block_congruence x D
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, transpose_mul, transpose_transpose,
        Matrix.mul_assoc] using this) (l.pull D)
  refine ⟨_, reindex_equiv_preservation l1 bound_iterated a1 c1 (by rw [reduced_equiv_property, a2, a3, a_le_t_minus_invR_times_J_with_Q, c2, abs_le_one_cases, main_result_step_three, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, complexify_rational_matrix, integer_matrix_cast_commutes_with_embedding]; exact M),
    fun N => ⟨by rw [top_left_block_equals_original, top_left_block_equals_original, bottom_right_submatrix_reindex_inverse]; rfl, ?_⟩⟩
  exact (congrArg matrix_offdiag_left (bottom_right_submatrix_reindex_inverse _)).trans rfl

end theta_series_lie_algebra.G
