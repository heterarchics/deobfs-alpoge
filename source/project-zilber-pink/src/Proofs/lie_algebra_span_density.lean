import Proofs.definable_set_parametrization
import Proofs.growth_function_iteration
import Proofs.matrix_solution_lift
import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.invariant_set_trichotomy
import Proofs.orthogonality_matrix_construction
import Proofs.sieve_transfer_base_change
import Proofs.polynomial_growth_bounds_4
import Proofs.integer_matrix_embedding
import Proofs.lie_algebra_intertwining
import Proofs.exp_submodule_coordinates

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.Q
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds almost_complex_lattice_automorphic.Top.special_element_embedding Matrix MvPolynomial fast_growing_bounds_algebraic.K basis_existence_decomposition
variable {D H : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {y z : vec_2 D.n ℝ} {α : Matrix (Fin D.n) (Fin H.n) ℚ} {R : ℕ}

theorem ad_product_in_span {x x'} (a : x ∈ U) (b : x' ∈ U) : ad D.L ℚ x *ᵥ x' ∈ D.shift_deriv U := Submodule.subset_span ⟨x, a, x', b, rfl⟩
theorem K_d_leq_m (h : D.Sub U) : D.shift_deriv U ≤ U := Submodule.span_le.2 (by rintro _ ⟨x, a, x', b, rfl⟩; exact h x a x' b)
theorem rho_of_ad_product : ∀ x ∈ real_span_lie U, ∀ x' ∈ real_span_lie U, ad D.L ℝ x *ᵥ x' ∈ real_span_lie (D.shift_deriv U) := ad_real_span_pair_closure fun _ a _ b => coe_mem_real_span (ad_product_in_span a b)
theorem span_is_dense (h : D.good_sequence_properties U y) : D.compatible_tau_lie (D.shift_deriv U) y :=
  ⟨h.1, fun _ a _ b => ad_product_in_span (K_d_leq_m h.2.1 a) (K_d_leq_m h.2.1 b), fun _ a => rho_of_ad_product y h.2.2 _ (coe_mem_real_span (K_d_leq_m h.2.1 a))⟩
theorem c_vertex_element (h : D.good_sequence_properties U y) {x} (a : x ∈ U) : ∃ v ∈ D.shift_deriv U, ∀ u ∈ U, ad D.L ℚ u *ᵥ x = ad D.L ℚ u *ᵥ v := by
  obtain ⟨v, v1, v2⟩ := orthogonal_complement_projection (D.shift_deriv U) (fun w => bounded_lattice_approximation.lie_module_property (span_is_dense h)) x
  refine ⟨v, v1, fun u b => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (bounded_lattice_approximation.lie_module_property (strong_implies_weak_condition h)
    (h.2.1 u b _ (sub_mem a (K_d_leq_m h.2.1 v1))) fun c q => ?_))⟩
  rw [ad_skew_orthogonality, v2 _ (ad_product_in_span b q), neg_zero]
theorem indicator_vec (h : D.good_sequence_properties U y) : D.shift_deriv (D.shift_deriv U) = D.shift_deriv U := (K_d_leq_m (span_is_dense h).2.1).antisymm (Submodule.span_le.2 (by
  rintro _ ⟨x, a, x', b, rfl⟩
  obtain ⟨v, v1, v2⟩ := c_vertex_element h a
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := c_vertex_element h b
  rw [w_of_WEx_identity x a, ad_antisymmetric_simultaneous_diagonalization_lie, v2 w (K_d_leq_m h.2.1 w_of_EE_identity)]
  exact neg_mem (ad_product_in_span w_of_EE_identity v1)))
theorem g_S_bound (h : D.good_sequence_properties U y) (hq : ∀ x, α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α) (hr : ∀ x, map_to_real_x α * ad H.L ℝ x = ad D.L ℝ (map_to_real_x α *ᵥ x) * map_to_real_x α)
    (e : D.shift_deriv U = Submodule.map α.mulVecLin ⊤) (z : ad D.L ℝ (y - map_to_real_x α *ᵥ H.y₀) * map_to_real_x α = 0) :
    compatible_embedding_structure H D α (y - map_to_real_x α *ᵥ H.y₀) ∧ h_omega_set D.L D.y₀ U = (map_to_real_x α *ᵥ · + (y - map_to_real_x α *ᵥ H.y₀)) '' H.X := by
  have x0 : H.y₀ ∈ H.X := mem_connectedComponentIn H.mem
  have uniform_exponent_for_power_equality_in_number_fields : ∀ x, x ∈ real_span_lie (D.shift_deriv U) ↔ ∃ z, map_to_real_x α *ᵥ z = x := fun x => by
    rw [e, span_map_eq_map_span]; exact exists_congr fun z => and_iff_right mem_real_span_top
  have le : ∀ x, map_to_real_x α *ᵥ x ∈ real_span_lie U := fun x => real_span_mono.2 (K_d_leq_m h.2.1) ((uniform_exponent_for_power_equality_in_number_fields _).2 ⟨x, rfl⟩)
  have k : ∀ Y, map_to_real_x α *ᵥ NormedSpace.exp (ad H.L ℝ Y) *ᵥ H.y₀ + (y - map_to_real_x α *ᵥ H.y₀) = NormedSpace.exp (ad D.L ℝ (map_to_real_x α *ᵥ Y)) *ᵥ y := fun Y => by
    have := ex_base_change (V := ⊤) (A := ad H.L ℝ Y) (y := H.y₀) (α := map_to_real_x α) (A' := ad D.L ℝ (map_to_real_x α *ᵥ Y)) (y' := y) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by
        rw [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, sub_eq_zero, ← hr] at z
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie (map_to_real_x α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec, z])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    rw [← this]; abel
  have mem : ∀ x ∈ H.X, map_to_real_x α *ᵥ x + (y - map_to_real_x α *ᵥ H.y₀) ∈ D.X := fun x p => by
    obtain ⟨Y, -, -, rfl⟩ := exists_exponential_coordinates (V := ⊤) x0 (fun _ _ _ _ => trivial) (fun _ _ => trivial) p trivial
    exact k Y ▸ exp_ad_preserves_set _ h.1
  refine ⟨⟨hq, ⟨z, Top.U.bot_iff.2 fun φ ψ => ?_⟩, mem⟩, Set.Subset.antisymm (fun x p => ?_)
    (Set.image_subset_iff.2 fun x p => ⟨mem x p, add_mem (le x) (sub_mem h.2.2 (le _))⟩)⟩
  · have m := toR_mem_span_toR.1 (sub_mem h.2.2 (le H.y₀))
    obtain ⟨v, v1, v2⟩ := c_vertex_element h (m ψ)
    obtain ⟨w, o⟩ := (uniform_exponent_for_power_equality_in_number_fields _).1 (coe_mem_real_span v1)
    rw [v2 _ (m φ), ← ad_map_linear_eq, ← o, mulVec_mulVec, z, zero_mulVec]
    exact funext fun _ => map_zero φ
  · obtain ⟨Y, a, b, rfl⟩ := exists_exponential_coordinates h.1 (sub_implies_lie_sub h.2.1) (sub_implies_lie_sub h.2.1 y h.2.2) p.1 (sub_mem p.2 h.2.2)
    obtain ⟨Y, rfl⟩ := (uniform_exponent_for_power_equality_in_number_fields Y).1 (neg_mem_iff.1 (anti_commutation_iff.1 b ▸ rho_of_ad_product y h.2.2 _ (sub_implies_lie_sub h.2.1 y h.2.2 Y a)))
    exact ⟨_, exp_ad_preserves_set Y x0, k Y⟩
theorem p_lifts_to_ring (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (sp : step_2_commutator_property) : main_statement_affine_parametrization := fun F g at_5 sub D R U sd u s ⟨y, one_le_y_x⟩ => by
  have sl := (property_iff.1 sd).1
  obtain ⟨-, -, u1, -, -, m, φ, p1, p2, two_pow_le_ack_three⟩ := (at_5 D R U U sl).2.2.2 u
  have uniform_exponent_for_power_equality_in_number_fields : ∀ x, x ∈ real_span_lie U ↔ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x := fun x => by
    rw [submodule_eq_image_of_mul_vec two_pow_le_ack_three, span_map_eq_map_span, algebra_map_int_to_real]; exact exists_congr fun z => and_iff_right mem_real_span_top
  have := holds_free_lattice_evaluation.opaque_prop_two_as_bounded_equivalence_instance_two.sc_from_growth g sd.1
  have : diophantine_approx_class (sc_from_growth g sd.1) D 0 := ⟨sd⟩
  have : sc_reaches_class (sc_from_growth g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  have : sc_reaches_class (sc_from_growth g sd.1) m 0 := ⟨p1.ge.trans (φ.rank_le_height.trans sd.2.1.1)⟩
  have : algebraic_element ℝ (sc_from_growth g sd.1) (φ.map (Int.cast : ℤ → ℝ)) 1 := ⟨fun j => algebraic_element_preserved_forward (Int.castRingHom ℝ) (p2 j.1 j.2.1)⟩
  obtain ⟨y, ⟨one_le_y_x, y2⟩, h_zero_set_cover⟩ := (diophantine_approximation_and_covering.cardinality_bound_real (S := fun x => x ∈ D.X ∧ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x) (iterate_preserves_bound g sd.1 60)
    (count_in_set (sc_from_growth g sd.1) _ 60) (predicate_approximation_truncation (sc_from_growth g sd.1) 60) ⟨one_le_y_x.1, (uniform_exponent_for_power_equality_in_number_fields y).1 one_le_y_x.2⟩).1
  have h : D.good_sequence_properties U y := ⟨one_le_y_x, s, (uniform_exponent_for_power_equality_in_number_fields y).2 y2⟩
  replace h_zero_set_cover : vector_weight_support (F^[61] R) y := (rank_condition_equiv.1 h_zero_set_cover).mono ((a_k_r_le_f_r_small_k g _).trans (Function.iterate_succ_apply' F 60 R).ge)
  obtain ⟨H, φ, inj, hom, la, z⟩ := existence_of_integer_embedding le_H_plus_one_times_pi sp (span_is_dense h) (indicator_vec h)
  have e : D.shift_deriv U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (submodule_eq_image_of_mul_vec la).trans (Submodule.map_top _)
  have hq := ad_int_to_ring_transfer_special_element_embedding hom ℚ
  rw [← algebra_map_int_to_real] at z
  obtain ⟨H', β, β', ψ, bound_iterated, -, -, -, block_matrix_assembly, le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold⟩ := sub D H _ (φ.map Int.cast) y (sl.mono (up g R 0 61)) (bounded_pseudoinverse_matrix_approx.rank_in_subset (mulvec_injective_trivial_kernel inj)) hq
    (e ▸ u1.mono (up g R 1 61)) h_zero_set_cover z
  rw [← e] at h_bound_le_threshold
  have hom' : ∀ x, ψ.map (Int.cast : ℤ → ℚ) * ad H'.L ℚ x = ad D.L ℚ (ψ.map (Int.cast : ℤ → ℚ) *ᵥ x) * ψ.map (Int.cast : ℤ → ℚ) := fun x => by
    rw [p_adic_quotient_comp, Matrix.mul_assoc, bound_iterated.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]
  have l : ∀ k, k ≤ 38 → F^[k] (F^[61] R) ≤ iterate_99 F R := fun k l => (Function.iterate_add_apply F k 61 R).ge.trans (up g R _ 99)
  obtain ⟨s1, s2⟩ := property_iff.1 le_two_pow_T
  refine ⟨H', ψ.map Int.cast, _, diag_bound_mono (l 1 (by omega)) le_two_pow_T, (poly_struct_invariance.map (Int.castRingHom ℚ)).mono (l 1 (by omega)), rank_condition_equiv.2 fun k =>
    tower_exp_and_integral_bounds.denominator_monotone (height_sub_basis_existence_decomposition g (f_preserves_bound g s1.1) (h_zero_set_cover.mono (up g _ 0 2) k) (matrix_vec_mult_preserves_integer_entries g s1.1 ((Fintype.card_fin _).trans_le s1.2.1)
      ((poly_struct_invariance.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) s2 k)) (l 3 (by omega)), g_S_bound h hom' (fun x => ?_) (submodule_eq_image_of_mul_vec h_bound_le_threshold) ?_⟩
  · induction (mem_real_span_top : x ∈ real_span_lie ⊤) using Submodule.span_induction with
    | mem _ h => obtain ⟨x, -, rfl⟩ := h; rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, ← rat_det_mul, hom']
    | zero => simp [ad_zero_simultaneous_diagonalization_lie]
    | add x y _ _ a b => rw [ad_additive_adjoint_structure_constants, mulVec_add, ad_additive_adjoint_structure_constants, Matrix.mul_add, Matrix.add_mul, a, b]
    | smul c x _ a => rw [ad_smul_linear_bilinear_symplectic_bounds, mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, a]
  · rw [p_adic_quotient_comp, rat_det_mul, ← mulVec_mulVec, ← Matrix.mul_assoc, show map_to_real_x β *ᵥ _ = _ from block_matrix_assembly]
    exact (congrArg (· * map_to_real_x β) z).trans (Matrix.zero_mul _)

theorem scaled_action_decomposition {t : gl_int D.n} (a : preserves_structure D.L D.y₀ t) (h : compatible_embedding_structure H D α z) :
    compatible_embedding_structure H D (gl_int_to_matrix_R ℚ t * α) (multiplicative_action_instance t z) ∧ ∀ x, map_to_real_x (gl_int_to_matrix_R ℚ t * α) *ᵥ x + multiplicative_action_instance t z = multiplicative_action_instance t (map_to_real_x α *ᵥ x + z) := by
  have e : map_to_real_x (gl_int_to_matrix_R ℚ t) = gl_int_to_matrix_R ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, map_to_real_x (gl_int_to_matrix_R ℚ t * α) *ᵥ x + multiplicative_action_instance t z = multiplicative_action_instance t (map_to_real_x α *ᵥ x + z) := fun x => by
    rw [rat_det_mul, e, ← mulVec_mulVec]; exact (mulVec_add _ _ _).symm
  refine ⟨⟨fun x => by rw [Matrix.mul_assoc, h.lie, ← Matrix.mul_assoc, ad_int_equivariance a, mulVec_mulVec, Matrix.mul_assoc], ⟨?_, Top.U.bot_iff.2 fun φ ψ => ?_⟩,
    fun x u => k x ▸ a.2.le ⟨_, h.mem x u, rfl⟩⟩, k⟩
  · rw [rat_det_mul, e, ← Matrix.mul_assoc, show ad D.L ℝ (multiplicative_action_instance t z) * gl_int_to_matrix_R ℝ t = _ from (ad_int_equivariance a z).symm, Matrix.mul_assoc, h.exists_commute.1, Matrix.mul_zero]
  · rw [show multiplicative_action_instance t z = map_to_real_x (gl_int_to_matrix_R ℚ t) *ᵥ z from e ▸ rfl, qlinear_map_matrix_vecMul_commute, qlinear_map_matrix_vecMul_commute, mulVec_mulVec, ← ad_int_equivariance a, ← mulVec_mulVec, Top.U.bot_iff.1 h.exists_commute.2,
      mulVec_zero]
variable (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (subgroup_finiteness_property_base : B.efficient_domain_existence)
include lv
theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension {M Γ} (M0 : 0 < M) (u : D.tag_of M ≤ Γ) (v : Γ ≤ D.tag_of 1) : galois_scheme_definitions D.L D.y₀ Γ := let ⟨_, T, _, h⟩ := fast_growing_bounds_algebraic.F.index (D := D) lv M0
  ⟨fun _ g => good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv (v g), T, T.finite_toSet, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩
include theta_specialization subgroup_finiteness_property_base
theorem swap_sum_components (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) : composition_compatibility := fun D M Γ M0 u v S V W o l => by
  obtain ⟨n, -⟩ := subgroup_finiteness_property_base D Γ (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension lv M0 u v)
  obtain ⟨-, -, -, shift_two, degree_triple⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, Set.subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  have e : is_irreducible_component_irreducible_component_dimension_3 D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (good_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_form D Γ) := by
    unfold is_irreducible_component_irreducible_component_dimension_3; rw [show ring_like_structure_on_relation D.L D.y₀ Γ = _ from funext fun W => propext (theta_specialization D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.dim D.X (good_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_form D Γ) := by unfold dim irreducible_chain_indices; rw [e]; rfl
  have p := (degree_triple W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, schneider_transcendence_height D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨S, l.1.1, b.trans Set.inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, schneider_transcendence_height D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := shift_two _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold codimension_irreducible_component_dimension_3 at *
  omega
theorem lt_def_2 (main_bounded_result : approximate_eigenvector_condition) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) : main_statement_definable_sets := fun F g re p_lifts_to_ring D C M R sd implies_E l Γ u v S ⟨B, bound_iterated, k_leq_R_bound, e⟩ => by
  obtain ⟨Y, nm, rfl, -⟩ := implies_E.filtration_matroid implies_E
  have g' := g.tofast_growing_structure
  have trace_zero_sl2_subalgebra : bounded_sum_inductive R (Submodule.span ℚ (cast_vec_int_to_rat '' B)) := Submodule.span_mono (Set.forall_mem_image.2 fun a h => ⟨Submodule.subset_span ⟨a, h, rfl⟩,
    fun i => tower_exp_and_integral_bounds.alpha_k_is_integer (by exact_mod_cast bound_iterated a h i) (basis_existence_decomposition.k_leq_R_bound sd.1)⟩)
  change D.Sub (Submodule.span ℚ (cast_vec_int_to_rat '' B)) at k_leq_R_bound
  change S = jet_universe_contains_special_set Γ (h_omega_set D.L D.y₀ (Submodule.span ℚ (cast_vec_int_to_rat '' B))) at e
  generalize Submodule.span ℚ (cast_vec_int_to_rat '' B) = U at *
  subst e
  have b := iterate_preserves_bound g' sd.1
  rcases (h_omega_set D.L D.y₀ U).eq_empty_or_nonempty with o | o
  · refine ⟨{1}, fun P p => p ▸ ⟨totalDegree_one.le.trans (Nat.zero_le _), fun m => ?_⟩, by simp [o, jet_universe_contains_special_set]⟩
    classical
    rw [coeff_one]
    split_ifs
    exacts [limit_coordinate_one (b 99), tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (basis_existence_decomposition.k_leq_R_bound (b 99))]
  have c := (main_bounded_result D M _ _ _ l.1 l.2.1 ((Y.C D).base M l.1 l.2.1).1 _).2 (And.imp_right (fun e => good_tuple_structure_polynomial_representation_and_determinant_solvers.closure_eq_invariant_set.2 fun γ h => good_tuple_structure_polynomial_representation_and_determinant_solvers.closure_eq_invariant_set.1 e γ (u h))
    (((embed_to_r_vector D Γ v).2.1 _).1 ((theta_specialization D Γ v _).1 ((subgroup_finiteness_property_base D Γ (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension lv l.1 u v)).2.2.1 _ ⟨U, k_leq_R_bound, o, rfl⟩).1)))
  obtain ⟨H, α, z, h1, h2, h3, h4, h5⟩ := p_lifts_to_ring D R U sd trace_zero_sl2_subalgebra k_leq_R_bound o
  have n := (Fintype.card_fin _).trans_le (sd.2.1.1.trans (r_le_f_r g' R))
  have choice_q_H_pi_bound : OpSubgroupStructure M (F^[2] R) := ⟨l.1, l.2.1, l.2.2.trans (up g' R 0 2)⟩
  have existence_transcendence_basis_solution := diag_bound_mono (up g' R 0 2) sd
  have product_in_dot_level_set := diag_bound_mono (up g' R 1 2) h1
  have r1 := (nm.nm D M _ existence_transcendence_basis_solution choice_q_H_pi_bound).r.trans (g.f_i_nonzero _)
  have d : complex_invariance (A 30 (F^[3] R)) (pair_in_scaled_fiber_product (jet_universe_contains_special_set Γ (h_omega_set D.L D.y₀ U)) ((Y.C D).θ M) ((Y.C D).θ M)) := by
    rintro _ _ _ q w ⟨_, ⟨γ, a, x, m, rfl⟩, s, s', s0, s1, rfl⟩
    obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (v a)
    obtain ⟨x, x1, rfl⟩ := h5.le m
    obtain ⟨p1, p2⟩ := scaled_action_decomposition (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv t2) h4
    have sg : theta_function_properties_trace_identities_and_valuation_bounds (F R) t.1 := fun i j => tower_exp_and_integral_bounds.alpha_k_is_integer (t1 i j).1 (basis_existence_decomposition.k_leq_R_bound (b 1))
    have := holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_ack_two (b 3)
    have : sc_reaches_class (sc_from_ack_two (b 3)) ((Y.C D).r M) 0 := ⟨r1⟩
    have : sc_reaches_class (sc_from_ack_two (b 3)) ((Y.C H).r M) 0 := ⟨(nm.nm H M _ product_in_dot_level_set choice_q_H_pi_bound).r.trans (g.f_i_nonzero _)⟩
    have : sc_reaches_class (sc_from_ack_two (b 3)) (F (F^[2] R)) 0 := ⟨le_rfl⟩
    have dg := fast_growing_bounds_algebraic.F.tower_pred_monotone (nm.to_onnf_abbrev H D (gl_int_to_matrix_R ℚ t * α) (multiplicative_action_instance t z) M M _ product_in_dot_level_set existence_transcendence_basis_solution choice_q_H_pi_bound choice_q_H_pi_bound (strong_pred_mul_left g' (b 1) n (sg.map (Int.castRingHom ℚ)) h2)
      (rank_condition_equiv.2 (matrix_vec_mult_preserves_integer_entries g' (b 1) n (sg.map (Int.castRingHom ℝ)) (rank_condition_equiv.1 h3))) p1) (g.f_i_nonzero _)
    simp only [p2] at dg
    have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two (b 3)) dg).comp
    obtain ⟨k, kappa_injective, matrix_right_inverse⟩ := (((Y.C D).base M l.1 l.2.1).1.sep _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv t2 m.1) _ (good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv (v a) m.1)).2
      ⟨_, fast_growing_bounds_algebraic.F.p_adic_norm_formula lv t t2 _ sum_bounded_by_next_growth, by rw [← good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2, inv_mul_cancel_right, mul_inv_cancel_left]⟩
    obtain ⟨_, ⟨x', c0_prime_bound, _, j, -, ring_int_embedding, i⟩, c, c0, i'⟩ := (bounded_equivalence_monotone (sc_from_ack_two (b 3)) 30 : complex_invariance _ fun p : (_ → ℂ) × (_ → ℂ) => ∃ a, pair_in_scaled_fiber_product H.X ((Y.C H).θ M)
      (fun x => (Y.C D).θ M (multiplicative_action_instance t (map_to_real_x α *ᵥ x + z))) (a, p.1) ∧ ∃ c : ℂ, ¬ c = 0 ∧ p.2 = c • p.1) _ _ _ q w
      ⟨_, ⟨x, x1, 1, s * k, one_ne_zero, mul_ne_zero s0 kappa_injective, Prod.ext rfl (by rw [mul_smul, ← matrix_right_inverse])⟩, s' / s, div_ne_zero s1 s0, by
        rw [smul_smul, div_mul_cancel₀ _ s0]⟩
    replace i := congrArg Prod.snd i
    exact ⟨_, ⟨t, by simpa using mul_mem a (inv_mem (u sum_bounded_by_next_growth)), _, h5.ge ⟨x', c0_prime_bound, rfl⟩, rfl⟩, j, c * j, ring_int_embedding, mul_ne_zero c0 ring_int_embedding,
      Prod.ext i (i'.trans (by rw [mul_smul]; exact congrArg _ i))⟩
  obtain ⟨T, t, e⟩ := c
  refine ⟨{G | analytic_path_structure (A 11 (A 30 (F^[3] R))) G ∧ ∀ y ∈ jet_universe_contains_special_set Γ (h_omega_set D.L D.y₀ U), ∀ s : ℂ, s ≠ 0 → eval (s • (Y.C D).θ M y) G = 0},
    fun P p => main_structure_graded_algebra_evaluation_complex.mv_poly_pred_monotone p.1 ?_, Set.Subset.antisymm (fun y a => ⟨(e.le a).1, fun P p => main_structure_graded_algebra_evaluation_complex.eval_smul_zero_forall (p.2 y a)⟩) fun y a => e.ge ⟨a.1, fun f o => ?_⟩⟩
  · rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence]
    exact (infl_bound_via_A g' (n := 5) (by omega) _).trans ((Function.iterate_add_apply F 5 3 R).ge.trans (up g' R 8 99))
  · obtain ⟨j, P, p, -, rfl⟩ := t o
    exact fast_growing_bounds_algebraic.F.vanishing_of_homogeneous_polynomial_at_point (holds_free_lattice_evaluation.to_mvpolynomial ℂ) holds_free_lattice_evaluation.witt_ideal (gl_scaling_invariance.tower_one_lower_bound (b 3)) le_rfl (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer r1) d _ (fun G x w => one_smul ℂ ((Y.C D).θ M y) ▸ a.2 G ⟨x, w⟩ 1) j P p
      fun y w => (e.le w).2 _ o

end fast_growing_bounds_algebraic.Q
