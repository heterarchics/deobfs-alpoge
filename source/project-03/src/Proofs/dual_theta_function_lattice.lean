import Proofs.dual_lattice_height_bounds
import Proofs.rational_function_approximation

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.dual_theta_function_lattice

open ring_automorphism_lifting.K galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T vanishing_ideal_cone_geometry sigma_decomposition_and_lattice lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion Matrix Filter Topology matrix_quadratic_forms

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem dual_action_eq_mulVec_add (Ω : Matrix (Fin g) (Fin g) ℂ) (b : pair_of_rational_vectors (Fin g)) :
    ring_automorphism_lifting.K.affine_transform Ω (replace_form b) = Dual.affine_transform Ω (Sum.elim b.1 b.2) := by
  rw [Dual.affine_transform, fromCols_mulVec, one_mulVec, ring_automorphism_lifting.K.affine_transform]
  congr 2 <;> exact funext fun i => by simp [re, embed_real_to_complex_complex_exponential_fundamentals]

theorem kernel_image_in_range {a : V (Fin g)} (h : a ∈ polarization_lattice g) : ring_automorphism_lifting.K.affine_transform Ω a ∈ torsion_subgroup_M Ω := by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_index.1 h
  exact ⟨Sum.elim l.1 l.2, (matrix_column_identity_galois_lattice_torsion Ω (Sum.elim l.1 l.2)).symm⟩

theorem bilinear_form_as_root_power {M : ℕ} (b : connected_decomposition_group_action (Fin g) M) : ∃ r : ℚ, bilinear_form_evaluation_matrix_quadratic_forms b = ex r :=
  ⟨∑ i, ((b.1 i : ℕ) : ℚ) / M * (((b.2 i : ℕ) : ℚ) / M), by
    simp [bilinear_form_evaluation_matrix_quadratic_forms, scaled_base_point, embed_real_to_complex_complex_exponential_fundamentals, dotProduct]⟩

theorem theta_function_proportionality_dual_theta_function_lattice (s : symmetric_positive_definite_imaginary Ω) (z : Fin g → ℂ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b : connected_decomposition_group_action (Fin g) 4,
    theta_series_with_shift_gaussian_theta_transformations_3 4 Ω ((4 : ℂ) • z) b = κ * (bilinear_form_evaluation_matrix_quadratic_forms b * discrete_gaussian_lattice 4 Ω z b) := by
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, d₀, hd⟩ := theta_function_proportional_to_lattice_sum (M := 4) s ((4 : ℝ) • a)
  refine ⟨d * ex (4 ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ ring_automorphism_lifting.K.affine_transform Ω a)), mul_ne_zero d₀ (approximation_hypotheses_valuation_definitions.ex_never_zero_periodic_function_fourier _), fun b => ?_⟩
  have v := congrFun (s.gaussian_power_formula 4 a) b
  simp only [ring_automorphism_lifting.K.one_point_coords, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at v
  rw [hP, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← omega_form_smul, hd, theta_shift_identity_matrix_quadratic_forms_2 s, v]
  push_cast
  ring

theorem sigma_fixes_period_lattice_point {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {c : ℂ} {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors (Fin g) → algebraic_closure_Q_galois_stabilizer_arithmetic} (half_dim_intersection : eigenform_compatibility_structure e Ω c E θ) {σ : RingAut ℂ}
    (h : ∀ x, σ (e x) = e x) (a : pair_of_rational_vectors (Fin g)) : sigma_equiv_mod_lattice (discrete_gaussian_lattice 4 Ω) σ (ring_automorphism_lifting.K.affine_transform Ω (replace_form a)) (ring_automorphism_lifting.K.affine_transform Ω (replace_form a)) := by
  have c₀ : c ≠ 0 := (nonvanishing_bilinear_form half_dim_intersection 0).elim fun _ => left_ne_zero_of_mul
  have val (b) : one_point_coords 4 Ω (replace_form a) b = c * e (theta_term_vanishing_ideal_cone_geometry 4 E θ a b) := by
    rw [← polarization_lattice_membership.evaluation_identity_theta_term, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, map_mul, half_dim_intersection.ex, half_dim_intersection.sc_nnreal, mul_left_comm]
  refine sigma_scales_basis_element half_dim_intersection.sg (d := σ c / c) fun b => ?_
  rw [val, map_mul, h]
  field_simp

theorem relation_mod_lattice (s : symmetric_positive_definite_imaginary Ω) {σ : RingAut ℂ} {z w w' : Fin g → ℂ} (h : sigma_equiv_mod_lattice (discrete_gaussian_lattice 4 Ω) σ z w)
    (hw : w - w' ∈ torsion_subgroup_M Ω) : sigma_equiv_mod_lattice (discrete_gaussian_lattice 4 Ω) σ z w' := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨c, hc⟩ := ((module_property_of_basis_function s (by decide) four_ne_zero).fibre w w').2 hw
  exact ⟨d * c, by rw [hd, hc, mul_smul]⟩

end bounded_height_framework.gaussian_theta_transformations.Dual.dual_theta_function_lattice

namespace bounded_height_framework.gaussian_theta_transformations.Dual

open ring_automorphism_lifting.K galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T vanishing_ideal_cone_geometry sigma_decomposition_and_lattice lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion Matrix Filter Topology matrix_quadratic_forms dual_theta_function_lattice AlgebraicGeometry

theorem dual_module_instance : dual_theta_function_lattice := by
  intro _ K M _ A ε g X π sc_iterate_predicate
  obtain ⟨j, t, hπ⟩ := sc_iterate_predicate.cone_eval_polynomial_analytic
  obtain ⟨U, s_component, u', N, hx, hN, h_j_comp_u⟩ := t.exp
  have s := t.sg
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  let u : (Fin g → ℂ) →+ A.morphism_group ((algebraMap dual_algebraic_closure_Q ℂ).comp (algebraMap K dual_algebraic_closure_Q)) :=
    u'.comp N.mulVecLin.toAddMonoidHom
  have hu (a) : j a = u (P a) := by rw [hP]; exact h_j_comp_u a
  have surj_witness (z) : u z = j (P.symm z) := by rw [hu, P.apply_symm_apply]
  obtain ⟨m, m₀, hm⟩ := t.ker.2
  let B : proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have inj := kz_exponential_property.map_injective_for_fields B (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) (algebraMap dual_algebraic_closure_Q ℂ) rfl
  refine ⟨m, u, Nat.pos_of_ne_zero m₀, ⟨fun z hz => ?_, ?_, fun O ⟨v⟩ => ?_, fun σ h z => ?_⟩, fun b => ?_⟩
  · rw [surj_witness] at hz
    obtain ⟨l, hl⟩ := mem_lattice_iff_exists_index.1 (t.ker.1 hz)
    refine ⟨Sum.elim l.1 l.2, ?_⟩
    rw [← P.apply_symm_apply z, hl, hP]
    refine (matrix_column_identity_galois_lattice_torsion X.Ω (Sum.elim l.1 l.2)).trans ?_
    simp [Dual.affine_transform]
  · rintro z ⟨n, rfl⟩
    have e : P.symm (Dual.affine_transform X.Ω fun j => (m : ℚ) * n j) = m • energy_vector (n ∘ Sum.inl, n ∘ Sum.inr) :=
      P.injective (by
        rw [P.apply_symm_apply, map_nsmul, hP, matrix_column_identity_galois_lattice_torsion, Dual.affine_transform, ← Nat.cast_smul_eq_nsmul ℂ, ← mulVec_smul]
        congr 1
        funext i
        simp)
    rw [surj_witness, e]
    exact hm _ (mem_lattice_iff_exists_index.2 ⟨_, rfl⟩)
  · have hx' : geometrically_integral_proper_over_spec.holomorphic_frame_condition (A := A) s_component u' := ⟨hx.1, hx.2, hx.3, hx.4⟩
    let T := (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).toContinuousLinearEquiv
    have op : IsOpen {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := (hx'.complex_analytic_subalgebra_discriminant_fiber_algebra O 0).1
    have de : Dense {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := fun w =>
      mem_closure_iff_frequently.2 (eventually_in_open_set hx' ⟨v.1, v.2⟩ w)
    exact residual_of_dense_open (op.preimage T.continuous) (de.preimage T.isOpenMap)
  · let τ : RingAut ℂ := σ.toRingEquiv
    have h₁ : ∀ x : algebraic_closure_Q_galois_stabilizer_arithmetic, τ (algebraMap dual_algebraic_closure_Q ℂ x) = algebraMap dual_algebraic_closure_Q ℂ x := fun x => σ.commutes x
    have hσ : ∀ x ∈ K, τ (algebraMap dual_algebraic_closure_Q ℂ x) = algebraMap dual_algebraic_closure_Q ℂ x := fun x _ => h₁ x
    have unit_product_from_list (n : ℕ) (a a' : V (Fin g)) (n₀ : n ≠ 0) (q : j (n • a) = 0) (p : tau_power_action B hσ (j a) = j a') :
        sigma_equiv_mod_lattice (discrete_gaussian_lattice 4 X.Ω) τ (ring_automorphism_lifting.K.affine_transform X.Ω a) (ring_automorphism_lifting.K.affine_transform X.Ω a') := by
      rw [ring_aut_trivial_on_gen h₁ (isOfFinAddOrder_iff_nsmul_eq_zero.2
        ⟨n, Nat.pos_of_ne_zero n₀, by rw [← map_nsmul]; exact q⟩)] at p
      obtain ⟨a₀, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation ((mem_lattice_iff_exists_index.1 (t.ker.1 q)).elim fun l q' =>
        ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n _).trans q'⟩)
      refine relation_mod_lattice s (sigma_fixes_period_lattice_point X.half_dim_intersection h₁ a₀) ?_
      rw [← hP, ← map_sub, hP]
      exact kernel_image_in_range (t.ker.1 (by rw [AddMonoidHom.mem_ker, map_sub, p, sub_self]))
    obtain ⟨a', ha'⟩ := t.surjective_cover (tau_power_action B hσ (j (P.symm z)))
    refine ⟨P a', ?_, ?_⟩
    · rw [← hu, ha', surj_witness]
      rfl
    · have monomial_eval_polynomial_representation_degree := torsion_implies_equivalence (hσ := hσ) t unit_product_from_list ha'.symm
      rw [← hP, P.apply_symm_apply] at monomial_eval_polynomial_representation_degree
      obtain ⟨d, hd⟩ := monomial_eval_polynomial_representation_degree
      obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := theta_function_proportionality_dual_theta_function_lattice s z
      obtain ⟨κ', scaling_factor, hκ'⟩ := theta_function_proportionality_dual_theta_function_lattice s (P a')
      refine ⟨τ κ * d / κ', funext fun b => ?_⟩
      obtain ⟨r, hr⟩ := bilinear_form_as_root_power b
      have fix : τ (bilinear_form_evaluation_matrix_quadratic_forms b) = bilinear_form_evaluation_matrix_quadratic_forms b := by rw [hr, ← X.half_dim_intersection.ex, h₁]
      have hb := congrFun hd b
      simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
      change τ (theta_series_with_shift_gaussian_theta_transformations_3 4 X.Ω ((4 : ℂ) • z) b) = _
      rw [hκ, hκ', map_mul, map_mul, fix, hb]
      field_simp
  · rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← dual_action_eq_mulVec_add, ← hP, ← hu, ← hπ]
    exact ⟨fun k => inj (k.trans (map_zero _).symm), fun k => by rw [k]; exact map_zero _⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
