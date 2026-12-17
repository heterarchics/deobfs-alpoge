import Proofs.ramsey_galois_iteration
import Proofs.galois_fixed_valuation
import Proofs.galois_equivariant_equiv

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2)
open almost_complex_lattice_automorphic.transfer_structure_congruence (map_int_to_rat congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class)
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions transpose_2)
open complex_matrix_G (theta_submodule descent_data_centralizer_adjoin_approximation)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p M : ℕ} {γ : gl_int D.n} {δ β : sq_matrix D.n ℚ}
theorem convergence_implies_bounded_preimage {ℱ : ℕ → ℕ} (S : zeta_measure_structure) (cn : fast_growing_bounds_algebraic.M.finite_covering_property_approximate_eigen_valuation ℱ) : fast_growing_bounds_algebraic.M.bounded_preimage_property ℱ S := by
  classical
  intro D C M T o m R z₀ c 𝔱 fin2_to_int_embedding
  have is := z₀.is
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (cn D c 𝔱 M R fin2_to_int_embedding z₀.tower_10_pow_100) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (mat_image_characterization is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact mul_preserves_valuation_integral_closure_convergence b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (mat_image_characterization is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem many_conditions_imply_pair_stability {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (e2 : galois_descent_framework.central_idempotent_axioms) (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) (nat_literal_bound : basis_diagonalization) (en : fast_growing_bounds_algebraic.M.schwarz_vanishing_approximation ℱ) (f_preserves_bound : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (A_factorial_bound : fast_growing_bounds_algebraic.M.galois_symmetry ℱ S)
    (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) (mk : fast_growing_bounds_algebraic.M.m_def_9 ℱ S) (rec : fast_growing_bounds_algebraic.M.auxiliary_predicate_property ℱ S) (fixed_point_neighborhood_convergence : fast_growing_bounds_algebraic.M.hensel_lifting_etale ℱ S) : fast_growing_bounds_algebraic.M.pair_stability_property (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  rintro D c 𝔱 _ T o m R fin2_to_int_embedding z₀ rfl
  obtain ⟨M0, block_matrix_type, is, -⟩ := z₀.exists_witness_bounded_search_witness
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have tower_one_lower_bound := fin2_to_int_embedding.2.1
  obtain ⟨x₀, rfl, xs⟩ := (f_preserves_bound D _ 3 T o m R z₀).1 c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1 fin2_to_int_embedding.2.2.1
  have r := xs.proportional_entries_from
  obtain ⟨E, ev⟩ := ramsey_exists_E_condition isomorphism_property_F term_soudpy e2 poly_size_bound en f_preserves_bound theta_log_map mk z₀
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (rec D (S.C D) _ 𝔱 R rfl fin2_to_int_embedding).1.2 (fixed_point_neighborhood_convergence D _ 𝔱 3 T o m R fin2_to_int_embedding z₀))
    (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift ev) (galois_conjugate_property isomorphism_property_F derive_transcendence_axioms_from_chain A_factorial_bound z₀.up xs (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1 (fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius fin2_to_int_embedding.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, etale_and_subring⟩, ev, fx⟩ δ x y i ty one_point_to_k integer_matrix_one pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.theta_log_map N j k
  have F' : function_definable v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ one_point_to_k integer_matrix_one
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((coprime_from_set_membership hp ev.two_pow_le_ack_three).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← one_point_to_k] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (equivariance_implies ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (etale_and_subring N j A k l)
  obtain ⟨γ, d, d'⟩ := (mat_image_characterization is).1 b.1
  obtain ⟨γ', f, f'⟩ := (mat_image_characterization is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom hp k)) (pow_pos hp.pos j)
  have integer_matrix_one := Nat.mul_pos three_pos z0
  obtain ⟨y₂, sum_problem_instance_parameters, n₂, c⟩ := (transfer_from_class (S.C D)).tot _ σ _ _ u₀ integer_matrix_one (Dvd.intro _ rfl) n₀ _ (pr_maps_into_D_X_representation_galois_scaled_hom (g • y))
  obtain ⟨β, q, rfl, c'⟩ := two_relations_factor n₂ (pr_action_via_representation d' y ▸ twist_action_mul_inverse n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (mat_eq_implies_membership ev.P ev.i l) _ x₂ sum_problem_instance_parameters n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := mat_image_surjectivity is q
  have e : map_int_to_rat β.1 * o.mat δ * map_int_to_rat γ.1 = map_int_to_rat (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, mul_integral_extension_automorphism_2, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.f_preserves_bound N j A k l (etale_and_subring N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.mapped_G_satisfies_condition] using relation_invariant_under_group_action_representation_galois_scaled_hom L r cg⟩
  rw [pr_action_via_representation r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← hom_composition_action, ← hom_composition_action, e] at sp
  have component_x := relation_right_group_multiplication ev.P ev.i γ d (equiv_trans_approximation_and_galois_equivariance ev.P ev.i (relation_left_multiplication ev.P ev.i β.1 rc) (mul_integral_extension_automorphism_2 β.1 _ ▸ relation_from_congruence ev.P ev.i (relation_M_symmetric
    (relation_M_transitive (c' _ z0) (approx_cong_mul congruent_mod_N_refl (relation_M_transitive (galois_equivariant_pair_implies_approx_sequence n₂ _ _ integer_matrix_one (Dvd.intro_left _ rfl)) (relation_M_transitive (approx_cong_of_dvd (Dvd.intro_left _ rfl) c)
      (relation_M_symmetric (galois_equivariant_pair_implies_approx_sequence n₀ _ _ integer_matrix_one (Dvd.intro_left _ rfl))))))))))
  rw [← mul_integral_extension_automorphism_2, Units.inv_mul_cancel_right, e] at component_x
  exact ⟨_, mul_mem q f, by rwa [← hom_group_action_equiv, ← hom_composition_action], (equivalence_factorization ev.P ev.i hp (Nat.mul_pos three_pos (coprime_implies_positive_representation_galois_scaled_hom hp k)) (galois_equivariant_pair_implies_approx_sequence n)).1 component_x⟩
theorem conditions_imply_main_inductive_statement {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (to_onnf_abbrev : axiom_set_for_main_theorem) (n1 : height_bound_implications) (al : fast_growing_bounds_algebraic.M.is_valid_section ℱ S) (hb : fast_growing_bounds_algebraic.M.bounded_preimage_property ℱ S) (galois_span : fast_growing_bounds_algebraic.M.spectral_data_statement ℱ S) (f_preserves_bound : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S)
    (iterate_f_bound : fast_growing_bounds_algebraic.M.coprime_valuation_property ℱ S) : fast_growing_bounds_algebraic.M.prime_lifting_property (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D C M T o m R z₀ c 𝔱 r fin2_to_int_embedding rec ad_scaling_real_extended _ den
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have := fin2_to_int_embedding.1.2.1.1
  have tower_one_lower_bound := fin2_to_int_embedding.2.1
  obtain ⟨Δ, -, nat_degree_eq, -⟩ := (theta_log_map D C M T o m R z₀).1 r M ⊤
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj den (fast_growing_bounds_algebraic.M.isUnit'_conj (hb D C M T o m R z₀ c 𝔱 fin2_to_int_embedding) (galois_span D C M T o m R z₀ c 𝔱 fin2_to_int_embedding rec))) (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift (fast_growing_bounds_algebraic.M.dense_intersection
    (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.closedness_under_twist al z₀.eq fin2_to_int_embedding.1) (iterate_f_bound D C M T o m R z₀)) (fast_growing_bounds_algebraic.M.dense_intersection (f_preserves_bound D C M T o m R z₀).2 (fast_growing_bounds_algebraic.M.ab_iff_val_membership (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F R D.n ad_scaling_real_extended.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, galois_span⟩, ⟨extract_witness_from_existential_bounded_field_degree_framework, iterate_f_bound⟩, f_preserves_bound, al⟩ δ x I τ ty one_point_to_k scaling_factor_existence matrix_entry_bound_conjTranspose
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, one_point_to_k, fixes_invariant_elements tower_one_lower_bound.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.zeta_one_nonzero (δ • x)
  obtain ⟨Φ, b⟩ := (to_onnf_abbrev T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois s _ i).symm, ← e]
    exact div_mem (scaling_factor_existence i) (mem_algebraicClosure_iff.2 (by simpa only [rho_ev_commute, inv_inv] using main_structure_graded_algebra_evaluation_complex.ev_is_algebraic_dense_approximation_module_transfer scaling_factor_existence (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p f_preserves_bound.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm matrix_entry_bound_conjTranspose scaling_factor_existence (den Δ x nat_degree_eq one_point_to_k matrix_entry_bound_conjTranspose.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((nat_degree_eq η).1 l).1
  have q := coprime_from_set_membership hp (set_closed_under_pow al j)
  have k := iterate_f_bound extract_witness_from_existential_bounded_field_degree_framework _ q (.inl (set_closed_under_pow al j))
  obtain ⟨η', h', a⟩ := galois_span δ η x _ ty one_point_to_k scaling_factor_existence q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 matrix_entry_bound_conjTranspose.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem full_conditions_imply_bounded_quadratic_form {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (ub : derivation_approximation_framework) (fg : p_adic_transfer_property_valuation_integral_closure_convergence) (successor_x : prime_equivalence_condition) (nat_literal_bound : basis_diagonalization) (al : fast_growing_bounds_algebraic.M.is_valid_section ℱ S) (hb : fast_growing_bounds_algebraic.M.bounded_preimage_property ℱ S) (st : fast_growing_bounds_algebraic.M.galois_orbit_coverage ℱ S)
    (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.pair_stability_property ℱ S) (extract_witness_from_existential_bounded_field_degree_framework : fast_growing_bounds_algebraic.M.prime_lifting_property ℱ S) (f_preserves_bound : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (fx : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) (iterate_f_bound : fast_growing_bounds_algebraic.M.coprime_valuation_property ℱ S) (rec : fast_growing_bounds_algebraic.M.auxiliary_predicate_property ℱ S) (bounded_of_succ : fast_growing_bounds_algebraic.M.parametrized_property ℱ S) :
    fast_growing_bounds_algebraic.M.asymptotic_quotient (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  rintro D c 𝔱 _ T o m R fin2_to_int_embedding z₀ rfl
  obtain ⟨M0, block_matrix_type, is, -, _⟩ := z₀.exists_witness_bounded_search_witness
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have tower_one_lower_bound := fin2_to_int_embedding.2.1
  obtain ⟨x, i, rfl, xs, z⟩ : ∃ x i, o.pr x = c ∧ fast_growing_bounds_algebraic.M.is_bounded_element_bounded_integer_matrix_constructions m (ℱ (ℱ R)) x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (f_preserves_bound D _ 3 T o m R z₀).1 c (nat_literal_bound D c 𝔱 tower_one_lower_bound).1 fin2_to_int_embedding.2.2.1
    obtain ⟨i, n⟩ := m.zeta_one_nonzero x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (pr_scalar_invariance _ x).trans a, .of_exists_and_bound fun l => (main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois _ x l).symm ▸
      isomorphism_property_F.bounded_mul_F (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (b.property_z_monotone_in_R i)) (b.property_z_monotone_in_R l), (main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois _ x i).trans (inv_mul_cancel₀ n)⟩
  have scaling_factor_existence := xs.proportional_entries_from
  obtain ⟨r, -, ad_scaling_real_extended, -, nat_literal_bound, den⟩ := fx.ex (bounded_of_succ D _ 𝔱 3 T o m R fin2_to_int_embedding z₀) (ℱ R)
  have := isomorphism_property_F.mono nat_literal_bound
  obtain ⟨Δ, -, nat_degree_eq, -⟩ := (theta_log_map D _ 3 T o m R z₀).1 r 3 ⊤
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj den (extract_witness_from_existential_bounded_field_degree_framework D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r fin2_to_int_embedding.up (rec D _ _ 𝔱 R rfl fin2_to_int_embedding).up ad_scaling_real_extended (by omega) den.up))
    (fast_growing_bounds_algebraic.M.isUnit'_conj (hb D _ 3 T o m R z₀ _ 𝔱 fin2_to_int_embedding) (fast_growing_bounds_algebraic.M.isUnit'_conj (st D (S.C D) _ 𝔱 R rfl fin2_to_int_embedding) (derive_transcendence_axioms_from_chain D _ 𝔱 3 T o m R fin2_to_int_embedding z₀ rfl)))) (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift (fast_growing_bounds_algebraic.M.dense_intersection
    (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.closedness_under_twist al rfl fin2_to_int_embedding.1) (iterate_f_bound D _ 3 T o m R z₀)) (fast_growing_bounds_algebraic.M.dense_intersection (f_preserves_bound D _ 3 T o m R z₀).2 (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.ab_iff_val_membership (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F (ℱ (ℱ R)) D.n ad_scaling_real_extended.pos))
      (fast_growing_bounds_algebraic.M.ab_iff_val_membership xs.scaled_y0)))))) ?_
  rintro p v hp ⟨⟨⟨den, commutator_x⟩, hb, st, derive_transcendence_axioms_from_chain⟩, ⟨extract_witness_from_existential_bounded_field_degree_framework, iterate_f_bound⟩, f_preserves_bound, al, pt⟩ δ ty
  obtain ⟨I, τ, matrix_entry_bound_conjTranspose⟩ := (nat_log_eval T m v.V p f_preserves_bound.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := commutator_x δ x I τ ty rfl scaling_factor_existence matrix_entry_bound_conjTranspose
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => derive_transcendence_axioms_from_chain δ x y i ty rfl z c.1
    (fg T m v.V p f_preserves_bound.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p f_preserves_bound.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (f_preserves_bound.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x nat_degree_eq rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((nat_degree_eq η).1 l).1
    have := (((iterate_f_bound extract_witness_from_existential_bounded_field_degree_framework _ (coprime_from_set_membership hp (set_closed_under_pow al j)) (.inl (set_closed_under_pow al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).lift_mul_invariance u
    exact unit_p_adic_valuation_lt_one (m.ev_preserves_valuation_on_integral_closure this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, one_point_to_pair_snd⟩ := (f_preserves_bound.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← pr_scalar_invariance t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ one_point_to_pair_snd ((f2 _ one_point_to_pair_snd).1 un)
  obtain ⟨γ, q, e⟩ := (mat_image_characterization is).1 a
  replace successor_x := fun y' => successor_x D _ 3 T o m M0 block_matrix_type is rfl p v _ y' hp one_point_to_pair_snd
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (successor_x _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (mat_image_characterization is).1 (d β l ((successor_x _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩
end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions transpose_2 le_pow_base_bound)
open LT.A (real_embed_injective real_embed_preserves_ad b_eq_ad_mul_vec)
variable {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {δ : sq_matrix D.n ℚ}
theorem algebraic_element_valuation_fixed_point {ℱ : ℕ → ℕ} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) {R} (B : fast_growing_bounds_algebraic.growth_param_conditions R) {a : ℂ} (h₀ : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R a) : fast_growing_bounds_algebraic.M.positive_dot_set (ℱ R) fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  have := isomorphism_property_F.prod_pow_units B
  have h := fast_growing_bounds_algebraic.M.algebraic_from_coplurality h₀
  refine fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.dense_algebraic_membership h₀) (fast_growing_bounds_algebraic.M.ab_bindall fun b : {b : ℂ // fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R b} => fast_growing_bounds_algebraic.M.dense_algebraic_membership (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (isomorphism_property_F.bounded_sub_F b.2 h₀))))
    fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := residue_zero_iff_valuation_lt_one_etale_ring_hom hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (kernel_map_equality_iff _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (kernel_map_equality_iff ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := normed_field_ideal_divisibility.2 ((normed_field_ideal_divisibility.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((normed_field_ideal_divisibility.1 this).resolve_right fun z => z (k ⟨σ a, (fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality R a h₀).2.2.2.1 σ⟩))
theorem automorphism_fixes_growth_bound_set {ℱ : ℕ → ℕ} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) {R} (B : fast_growing_bounds_algebraic.growth_param_conditions R) : fast_growing_bounds_algebraic.M.cartan_matrix_condition (ℱ R) fun _ v => ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → ∀ a ∈ fast_growing_bounds_algebraic.M.adjoin_set_from_b R, σ a = a :=
  fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.finite_dim_number_field_valuation R) (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift (fast_growing_bounds_algebraic.M.ab_bindall fun a : {a : ℂ // fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R a} => algebraic_element_valuation_fixed_point isomorphism_property_F B a.2))) (fun _ _ _ ⟨s, h⟩ σ k =>
    fast_growing_bounds_algebraic.M.ring_equiv_fixes_bounded_set fun a t => (h ⟨a, t⟩).2 σ k (s _ (fast_growing_bounds_algebraic.M.algebraic_in_bounded_set t) (h ⟨a, t⟩).1)) (max_le (isomorphism_property_F.inverse_right_mul_eq_one R) le_rfl)
theorem convergence_conditions_imply_stabilizer_conjugation_bound {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (fn : homomorphism_compatibility) (mk_indexed_function : ring_homomorphism_properties) (nat_literal_bound : basis_diagonalization) (cn : fast_growing_bounds_algebraic.M.finite_covering_property_approximate_eigen_valuation ℱ) (A_factorial_bound : fast_growing_bounds_algebraic.M.galois_symmetry ℱ S) : fast_growing_bounds_algebraic.M.galois_orbit_coverage (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D C c 𝔱 R e₀ fin2_to_int_embedding
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have tower_one_lower_bound := fin2_to_int_embedding.2.1
  have fx := A_factorial_bound.at e₀ fin2_to_int_embedding.1 fast_growing_bounds_algebraic.M.compatible_structure_from_base (nat_literal_bound D c 𝔱 tower_one_lower_bound).1 fin2_to_int_embedding.2.2.1
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (cn D c 𝔱 3 R fin2_to_int_embedding fast_growing_bounds_algebraic.M.compatible_structure_from_base) (automorphism_fixes_growth_bound_set isomorphism_property_F (show 65536 ≤ ℱ R by omega))) ?_
  rintro p v hp ⟨cn, derive_transcendence_axioms_from_chain⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (mul_preserves_valuation_integral_closure_convergence (mul_preserves_valuation_integral_closure_convergence h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (derive_transcendence_axioms_from_chain σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u n).1
  have m₁ := twist_action_mul_inverse n a
  have m₂ := twist_action_mul_inverse n'' (inv_mem a')
  rw [← hom_group_action_equiv, ← hom_composition_action, ← mul_assoc, (inverse_property γ').1, one_mul, hom_composition_action, hom_group_action_equiv, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (transfer_from_class C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.map_submodule_by_linear fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (homomorphism_commutation mk_indexed_function tower_one_lower_bound n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using approx_cong_mul (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := two_relations_factor m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := two_relations_factor n₃ m₂
  replace e₁ := adjoint_map_commutes e₁
  replace e₂ := adjoint_map_commutes e₂
  rw [equiv_iff_rational_matrix_eq (galois_equivariant_pair_implies_approx_sequence n₂) (galois_equivariant_pair_implies_approx_sequence n₃)] at l
  rw [equiv_iff_rational_matrix_eq (galois_equivariant_pair_implies_approx_sequence n) (galois_equivariant_pair_implies_approx_sequence n'')] at li
  simp only [approx_to_adic_matrix_mul, of_real_implies_complex] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, matrix_cast_injective ?_⟩
  rw [← mul_one (mod_p_map β), ← w'.i, ← mul_assoc, ← li, rat_matrix_det_mul, rat_matrix_det_mul, rat_matrix_det_mul, rat_matrix_det_mul, ← mul_assoc (ad_mul_vec_swap_right u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (ad_mul_vec_swap_right r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (mod_p_map (map_int_to_rat γ⁻¹.1)), ← rat_matrix_det_mul, (inverse_property γ).1, rat_matrix_det_one,
    one_mul, w'.i, mul_one]
end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 toroidal_decomposition_data)
open transfer_structure_congruence (approx_sequence ad_mul_vec_swap_right mod_p_map approx_to_adic_matrix_mul of_real_implies_complex adjoint_map_commutes one_in_subgroup integral_lift_via_coprime_denominator zmod_matrix_equiv_iff equiv_iff_rational_matrix_eq rat_matrix_det_mul rat_matrix_det_one matrix_cast_injective)
theorem existence_bounded_degree_solution {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (fn : homomorphism_compatibility) (ex : complex_matrix_G.valuation_ring_sigma_existence_approximate_eigen_valuation) (nat_literal_bound : basis_diagonalization) (cn : fast_growing_bounds_algebraic.M.finite_covering_property_approximate_eigen_valuation ℱ) (derive_transcendence_axioms_from_chain : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (A_factorial_bound : fast_growing_bounds_algebraic.M.galois_symmetry ℱ S) (nm : fast_growing_bounds_algebraic.M.m_def ℱ S) :
    fast_growing_bounds_algebraic.M.spectral_data_statement (fast_growing_bounds_algebraic.iterate_99 ℱ) S := fun D C M T o m R z₀ c 𝔱 fin2_to_int_embedding r => by
  obtain ⟨M0, block_matrix_type, is, _, -⟩ := z₀.exists_witness_bounded_search_witness
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have b := fin2_to_int_embedding.2.1
  have k := A_factorial_bound.at z₀.eq fin2_to_int_embedding.1 z₀.tower_10_pow_100 (nat_literal_bound D c 𝔱 b).1 fin2_to_int_embedding.2.2.1
  have fx : fast_growing_bounds_algebraic.M.cartan_matrix_condition (ℱ (ℱ R)) fun p v => ∀ σ, function_definable v.V p σ → σ (C.ζ M) = C.ζ M ∧ ∀ a ∈ fast_growing_bounds_algebraic.M.adjoin_set_from_b (ℱ R), σ a = a :=
    fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.finite_dim_number_field_valuation (ℱ R)) (fast_growing_bounds_algebraic.M.prime_predicate_of (derive_transcendence_axioms_from_chain.of_lb_and (ℱ R)))) fun _ _ _ h σ s =>
      ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (fast_growing_bounds_algebraic.M.algebraic_in_bounded_set (nm D C R z₀.eq fin2_to_int_embedding.1 M z₀.tower_10_pow_100).ζ), h.2 σ (.inr ⟨h.1, s⟩)⟩
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj fx (fast_growing_bounds_algebraic.M.prime_predicate_bounded M)) (fast_growing_bounds_algebraic.M.isUnit'_conj r.1.2 (cn D c 𝔱 M R fin2_to_int_embedding z₀.tower_10_pow_100)))
    fun p v hp ⟨⟨fx, tower_one_lower_bound⟩, rc, hh⟩ δ η x d ty e submonoid_element_is_nonsingular co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 block_matrix_type (fx σ s).1
  obtain ⟨z, w, complement_wrt_subalgebra_sup, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := fixed_point_transfer fn h mu complement_wrt_subalgebra_sup
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' tower_one_lower_bound hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := equiv_trans_inner_product_convergence (equiv_trans_inner_product_convergence (equiv_scaling_preservation q (iff_integral_extension_automorphism.1 h').2.2.2.2.1.choose_spec (iff_integral_extension_automorphism.1 h).2.2.2.2.2.choose_spec)
    (equiv_from_compatible_units h h' (galois_equivariant_pair_implies_approx_sequence mu) (galois_equivariant_pair_implies_approx_sequence complement_wrt_subalgebra_sup) l M0)) (equiv_implies_eqv g)
  obtain ⟨t, ht⟩ := deriv_coefficient_vanishing (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ complement_wrt_subalgebra_sup g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, mat_inverse_homomorphism]
    exact ⟨prime_divisibility_from_equiv hp v co h' (inv_integral_extension_automorphism h) (hh _ ty).1.1 q, norm_one_integral_extension_automorphism ▸ q, d, _, _, co, h, h', by rw [mul_assoc, left_inv_2 h, mul_one]⟩
  · have := m.ev_is_algebraic_dense_approximation_module_transfer submonoid_element_is_nonsingular (T.ρ η⁻¹ (m.z i))
    rwa [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this
end almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
