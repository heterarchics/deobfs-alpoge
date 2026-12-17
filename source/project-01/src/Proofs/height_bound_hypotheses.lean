import Proofs.height_bound_galois_lift
import Proofs.galois_period_map
import Proofs.characteristic_transfer
import Proofs.theta_series_summability
import Proofs.torsion_character_kernel
set_option autoImplicit false

open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix theta_abelian_variety_heights.P.galois_period_proportionality in
open bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main (equivariant_ratio_condition) in
open matrix_quadratic_forms_2.field_jacobian_criterion_main (evaluate_period_matrix) in
theorem theta_abelian_variety_heights.P.snd (polarization_existence_assertion : theta_abelian_variety_heights.polarization_existence_theta_abelian_variety_heights) (main_implication_5 : theta_abelian_variety_heights.galois_equivariance_property_theta_abelian_variety_heights) (eigenvector_derivation : theta_abelian_variety_heights.morphism_compatibility_theta_abelian_variety_heights) (jet_galois_equivariance_local : theta_abelian_variety_heights.derivative_integral_vanishing) : theta_abelian_variety_heights.subgroup_order_bound := by
  intro K _ A m c s
  have sigma_mem_W_iff := s.ex_mem_degree_sum.sg
  have h_isomorphism := s.emb.tr.sg
  obtain ⟨Λ, hΛ, joint_vanishing_ideal⟩ := exists_perfect_closure_with_property sigma_mem_W_iff
  obtain ⟨P, hP⟩ := sigma_mem_W_iff.lift_equiv_from_images
  obtain ⟨P₀, hP₀⟩ := period_lift_condition.prime_subgroup h_isomorphism
  have on : ∀ z, ∃ b, affine_transform s.W b = z := hP ▸ P.surjective
  have ad : ∀ a b, affine_transform s.W (a + b) = affine_transform s.W a + affine_transform s.W b := hP ▸ map_add P
  have pointwise_subset_of_family_eq : ∀ a b, affine_transform s.W (a - b) = affine_transform s.W a - affine_transform s.W b := hP ▸ map_sub P
  have real_span_lie : ∀ a b : pair_of_rational_vectors (Fin (8 * A.dim)), replace_form (a - b) = replace_form a - replace_form b := map_sub (period_lift_condition.range_x_subset_elim_x_y _)
  have hD : Dense (Set.range fun a => affine_transform s.W (replace_form a)) := hP ▸ P.surjective.denseRange.comp (exponential_proportionality_density.den _) P.continuous
  obtain ⟨case_bound, Θ, h_total_degree_bound_3, depth_indicator, finite_place_pos_2, hΘ⟩ := cycle_depth_indicator polarization_existence_assertion c s.emb.tr
  obtain ⟨ψ, h1, h2, -⟩ := eigenvector_derivation K A m c s
  obtain ⟨a, sh⟩ := s.shear_map
  obtain ⟨χ, hχ, h_product_2⟩ := subst_scalar_commute (P₀.toLinearMap.toAddMonoidHom.comp (period_lift_condition.range_x_subset_elim_x_y _).toAddMonoidHom) (fun b => affine_transform s.W (replace_form b)) s.φ
    (fun i => (s.un.iso.lin i).imp fun N o b => (hP₀ _).symm.trans (o b)) ((0 : Fin 4).natAdd 4) (fun j : Fin 4 => j.castAdd 4) (a 0)
  obtain ⟨X, N, x1, C0prime_lower_bound⟩ := galois_period_proportionality.ext sigma_mem_W_iff h_isomorphism (f := χ) (h_product_2.imp fun N o b => (hP₀ _).trans (o b))
  obtain ⟨Y, N', parameter_y_at_least_one, y2⟩ := galois_period_proportionality.ext h_isomorphism sigma_mem_W_iff (h1 4).1.1
  have image_of_X_in_quotient : ∀ v, X (Y v) = v := period_lift_condition.den (X ∘ₗ Y) .id fun v => by
    obtain ⟨b, hb⟩ := s.un.mvpoly_eq_sum_monomials_from_support (Pi.single 4 v)
    have e := h2 b
    simp only [hb] at e
    rw [galois_period_proportionality.one_2] at e
    show X (Y (replace_form v)) = replace_form v
    rw [parameter_y_at_least_one, x1, ← e, hχ]
    simp only [hb]
    rw [step_5a17_reduction]
  have jx : ∀ b, s.j (X (replace_form b)) = axiom_bundle.valuation_ring_structure.map (to_algebra_object A) s.e rfl (s.π (χ b)) := fun b => by rw [x1, s.and_of_pred]
  have scalar_coefficient_map : ∀ b ∈ fiber_structure _, s.j (X b) = 0 := fun b o => by
    obtain ⟨b, rfl⟩ := period_lift_condition.exists_preimage_in_lattice o
    rw [jx, hχ, AddMonoidHom.mem_ker.1 ((sh b).1 (period_lift_condition.linear_form_shift.1 o) 0).2, map_zero]
  have span_decomposition_modular : ∀ v, s.j v = 0 → Y v ∈ fiber_structure _ := fun v o => by
    obtain ⟨b, rfl⟩ := period_lift_condition.exists_preimage_in_lattice (s.emb.tr.ker.1 o)
    rw [parameter_y_at_least_one]
    exact period_lift_condition.linear_form_shift.2 ((h1 4).1.2 b (axiom_bundle.map_injective_for_fields (to_algebra_object A) s.e rfl ((s.and_of_pred b).trans (o.trans (map_zero _).symm))))
  choose torus_section hl using case_bound
  refine ⟨X, fun a => Y (torus_section a), fun a => (congrArg s.j (image_of_X_in_quotient _)).trans (hl a), fun v => ⟨Y v, image_of_X_in_quotient v⟩, fun σ fx => ?_⟩
  obtain ⟨γ, hγ⟩ := project_x s.k s.e fx
  have k : ∀ z ∈ K, σ (s.e z) = s.e z := fun z o => fx ⟨z, s.le o⟩
  have v1 : ∀ b b', construction_data_foundations σ (ring_automorphism_lifting.K.to_int_finsupp 4 s.W b) (ring_automorphism_lifting.K.to_int_finsupp 4 s.W b') ↔ construction_data_foundations σ (discrete_gaussian_lattice 4 s.W (affine_transform s.W b)) (discrete_gaussian_lattice 4 s.W (affine_transform s.W b')) := fun b b' => by
    rw [sigma_mem_W_iff.gaussian_power_formula, sigma_mem_W_iff.gaussian_power_formula]
    exact spec_point_scalar_equiv (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have lv : evaluate_period_matrix s.W = ring_automorphism_lifting.K.to_int_finsupp 4 s.W := funext fun b => funext fun i => matrix_quadratic_forms_2.theta_lattice_translation_identity sigma_mem_W_iff.1 4 _ i
  have v2 : ∀ b b', equivariant_ratio_condition (evaluate_period_matrix s.W) σ b b' ↔ construction_data_foundations σ (discrete_gaussian_lattice 4 s.W (affine_transform s.W b)) (discrete_gaussian_lattice 4 s.W (affine_transform s.W b')) := fun b b' => by
    rw [lv]
    exact v1 b b'
  have v3 : ∀ b b', sieve_parameter_conditions (theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ b') (γ ∘ theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ b) → construction_data_foundations σ (discrete_gaussian_lattice 4 s.W (affine_transform s.W (replace_form b))) (discrete_gaussian_lattice 4 s.W (affine_transform s.W (replace_form b'))) := fun b b' o => by
    have e : ∀ b, ring_automorphism_lifting.K.to_int_finsupp 4 s.W (replace_form b) = s.κ • (s.e ∘ theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ b) := fun b => funext (lattice_reindexing_linear_maps.torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation s.ex_mem_degree_sum b)
    have kappa_witness : s.κ ≠ 0 := left_ne_zero_of_smul ((e b).symm.trans_ne ((teichmuller_lift_degree_bound sigma_mem_W_iff).ne _))
    rw [← v1, e, e, spec_point_scalar_equiv kappa_witness kappa_witness]
    exact adjoin_algebraic_of_algebraically_independent hγ o
  have tor : ∀ n : ℕ, n ≠ 0 → ∃ U : pair_of_rational_vectors (Fin (8 * A.dim)) →ₗ[ℚ] pair_of_rational_vectors (Fin (8 * A.dim)), ∀ b, n • b ∈ growth_condition_transcendence_degree_bounds_6 _ →
      construction_data_foundations σ (discrete_gaussian_lattice 4 s.W (affine_transform s.W (replace_form b))) (discrete_gaussian_lattice 4 s.W (affine_transform s.W (replace_form (U b)))) ∧ theta_abelian_variety_heights.implies_4 s.le γ • s.π (χ b) = s.π (χ (U b)) := fun n n0 => by
    obtain ⟨U, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := s.law γ n n0
    refine ⟨U, fun b o => ⟨v3 _ _ ⟨1, one_ne_zero, ((main_implication_5 _ _ _ _ _ _ s.ex_mem_degree_sum s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ n U _ n0 u1 primrec_snd_unpair o).symm.trans
      (one_smul _ _).symm⟩, ?_⟩⟩
    rw [hχ, hχ]
    exact box_eqv s.π (AddMonoidHom.mk' (fun P : main_structure_unitary_approximation_setup A => theta_abelian_variety_heights.implies_4 s.le γ • P) (smul_add _)) (a 0) (witt_vector_generator_root_height_bounds_3_2 b o _) fun j => witt_vector_generator_root_height_bounds_3_2 b o _
  have g1 : full_data_transcendence_bounded_freeness Λ fun z => Θ (N *ᵥ z) := ⟨h_total_degree_bound_3.comp (matrix_vector_mul_differentiable N), fun _ => depth_indicator _, fun z l o => by
    obtain ⟨z, rfl⟩ := on z
    obtain ⟨l, rfl⟩ := on l
    show ∃ c : ℂ, Θ (N *ᵥ _) = c • Θ (N *ᵥ _)
    rw [← ad, ← C0prime_lower_bound, ← C0prime_lower_bound]
    exact finite_place_pos_2 _ _ (by rw [map_add, map_add, scalar_coefficient_map l ((hΛ l).1 o), add_zero])⟩
  have g2 : full_data_transcendence_bounded_freeness Λ fun z => discrete_gaussian_lattice 4 s.W (N' *ᵥ (N *ᵥ z)) := ⟨joint_vanishing_ideal.diff.comp ((matrix_vector_mul_differentiable N').comp (matrix_vector_mul_differentiable N)), fun _ => joint_vanishing_ideal.ne _, fun z l o => (joint_vanishing_ideal.inj _ _).2 (by
    obtain ⟨l, rfl⟩ := on l
    rw [mulVec_add, mulVec_add, add_sub_cancel_left, ← C0prime_lower_bound, ← y2]
    exact (hΛ _).2 (span_decomposition_modular _ (scalar_coefficient_map l ((hΛ l).1 o))))⟩
  have nat_index_eq := F_b_relation (σ := σ) (orbit_set_is_closed joint_vanishing_ideal) joint_vanishing_ideal.diff joint_vanishing_ideal.ne joint_vanishing_ideal.inj hD g1 g1 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show construction_data_foundations σ (Θ (N *ᵥ affine_transform s.W (replace_form b))) (Θ (N *ᵥ affine_transform s.W (replace_form (U b))))
    rw [← C0prime_lower_bound, ← C0prime_lower_bound, hΘ σ k, jx, jx, galois_action_on_periods (to_algebra_object A) k (theta_abelian_variety_heights.implies_4 s.le γ) hγ, (hU b o).2])
  have pair_two_eq_add := F_b_relation (σ := σ) (orbit_set_is_closed joint_vanishing_ideal) joint_vanishing_ideal.diff joint_vanishing_ideal.ne joint_vanishing_ideal.inj hD g2 g2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨n, n0, o⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
    obtain ⟨U, hU⟩ := tor n n0
    refine ⟨_, (hU b o).1, ?_⟩
    show construction_data_foundations σ (discrete_gaussian_lattice 4 s.W (N' *ᵥ (N *ᵥ affine_transform s.W (replace_form b)))) (discrete_gaussian_lattice 4 s.W (N' *ᵥ (N *ᵥ affine_transform s.W (replace_form (U b)))))
    rw [← C0prime_lower_bound, ← C0prime_lower_bound, ← y2, ← y2, x1, x1, parameter_y_at_least_one, parameter_y_at_least_one]
    exact v3 _ _ (jet_galois_equivariance_local K A m c s _ (h1 4).1 γ _ _ (hU b o).2))
  have c1 : ∀ b, ∃ b', equivariant_ratio_condition (evaluate_period_matrix s.W) σ b b' := fun b => by
    obtain ⟨z, hz⟩ := (nat_index_eq (affine_transform s.W b)).1
    obtain ⟨b', rfl⟩ := on z
    exact ⟨b', (v2 _ _).2 hz⟩
  have matrix_divisibility_implies_subspace_preservation : ∀ b b', equivariant_ratio_condition (evaluate_period_matrix s.W) σ b b' → conjugate_clm (to_algebra_object A) k (s.j (X b)) = s.j (X b') := fun b b' o => by
    rw [← hΘ σ k, C0prime_lower_bound, C0prime_lower_bound]
    exact (nat_index_eq _).2 _ ((v2 _ _).1 o)
  refine ⟨c1, fun b b' d d' o o' => ?_, fun b b' o => ⟨RingHom.ext fun z => k z z.2, matrix_divisibility_implies_subspace_preservation b b' o⟩, fun p p' ⟨_, o⟩ => ?_⟩
  · rw [v2, pointwise_subset_of_family_eq, pointwise_subset_of_family_eq]
    refine galois_period_proportionality.sub_2 (orbit_set_is_closed joint_vanishing_ideal) joint_vanishing_ideal.diff joint_vanishing_ideal.ne joint_vanishing_ideal.inj hD ?_ ((v2 _ _).1 o) ((v2 _ _).1 o')
    rintro _ ⟨b, rfl⟩ _ ⟨d, rfl⟩
    obtain ⟨n, n0, o⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
    obtain ⟨n', h_nonzero_cond, o'⟩ := integral_lattice_valuation.norm_le_one_clears_denominator d
    obtain ⟨U, hU⟩ := tor (n * n') (mul_ne_zero n0 h_nonzero_cond)
    have w : (n * n') • b ∈ growth_condition_transcendence_degree_bounds_6 _ := by rw [mul_comm n, mul_smul]; exact nsmul_mem o _
    have w' : (n * n') • d ∈ growth_condition_transcendence_degree_bounds_6 _ := by rw [mul_smul]; exact nsmul_mem o' _
    have := (hU (b - d) (by rw [smul_sub]; exact sub_mem w w')).1
    rw [map_sub, real_span_lie, real_span_lie, pointwise_subset_of_family_eq, pointwise_subset_of_family_eq] at this
    exact ⟨_, _, (hU b w).1, (hU d w').1, this⟩
  · obtain ⟨b', q⟩ := c1 (Y (torus_section p))
    have e0 := matrix_divisibility_implies_subspace_preservation _ _ q
    rw [image_of_X_in_quotient] at e0
    have e := (congrArg (conjugate_clm (to_algebra_object A) k) (hl p)).symm.trans e0
    have r : construction_data_foundations σ (discrete_gaussian_lattice 4 s.W (N' *ᵥ (N *ᵥ affine_transform s.W (Y (torus_section p))))) (discrete_gaussian_lattice 4 s.W (N' *ᵥ (N *ᵥ affine_transform s.W b'))) := (pair_two_eq_add _).2 _ ((v2 _ _).1 q)
    rw [← C0prime_lower_bound, ← C0prime_lower_bound, image_of_X_in_quotient, ← y2, ← y2] at r
    refine (v2 _ _).2 (r.right ((joint_vanishing_ideal.inj _ _).2 ?_))
    show affine_transform s.W (Y (X b')) - affine_transform s.W (Y (torus_section p')) ∈ Λ
    rw [← pointwise_subset_of_family_eq, hΛ, ← map_sub]
    exact span_decomposition_modular _ ((map_sub s.j _ _).trans (sub_eq_zero.2 (e.symm.trans (Eq.trans o (hl p').symm))))
