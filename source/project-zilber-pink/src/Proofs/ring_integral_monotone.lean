import Proofs.fibonacci_growth_bounds
import Proofs.bounded_integer_conjectures

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open evaluation_subspace (matroid_isomorphism)
open Subring (inclusion)
theorem element_property_transfer {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} {R R'} (h : fast_growing_bounds_algebraic.C.bounded_by_iterated R ρ a) (l : R ≤ R') : fast_growing_bounds_algebraic.C.bounded_by_iterated R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem property_monotone_in_ring_variant {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s K N R R'} {a : tale_data_structure C s K N} (h : fast_growing_bounds_algebraic.C.valuation_matrix_data R a) (l : R ≤ R') : fast_growing_bounds_algebraic.C.valuation_matrix_data R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer p.2.2 l⟩, ⟨fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone q.1 l, q.2⟩, element_property_transfer u l, fun i => element_property_transfer (v i) l,
    fun b => ⟨(w b).1, fun i => element_property_transfer ((w b).2.1 i) l, fun i => element_property_transfer ((w b).2.2 i) l⟩⟩
theorem iterate_preserves_property_integral_extension_automorphism {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (c1 : zero_sum_existence) (c2 : main_rank_bound) (abs_le_one_cases : ring_hom_commutes) (main_result_step_three : m_def_11) (linear_bound_coefficient : functor_preserves_fn) (main_result_final : functor_preserves_tg) (main_classification_result : monomial_decomposition) (secondary_classification_result : mv_poly_subst_adjoin)
    (combined_symplectic_specialization_result : product_ideal_membership_ideal_membership_bounds) (inj : derivations_valuations_frobenius.good_point_characterization_derivations_valuations_frobenius) (shifted_finsupp_construction : fast_growing_bounds_algebraic.C.group_decomposition_property_localization_algebraic_transfer) (d_dx2 : fast_growing_bounds_algebraic.M.combined_map_def (fun R => ℱ (ℱ R)) S) : fast_growing_bounds_algebraic.M.main_statement (fast_growing_bounds_algebraic.iterate_99 ℱ) S := fun D 𝔱 T o m x R fin2_to_int_embedding z₀ xs ε li => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, sz, h1, h2, A, g, span_of_algebra_map_image, h⟩ := d_dx2 D 𝔱 T o m x R fin2_to_int_embedding z₀ xs ε li
  obtain ⟨𝒢, ok, G, pr⟩ := shifted_finsupp_construction _ _ _ _ W _ H _ A _ sz.2.2.2 g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨fast_growing_bounds_algebraic.M.predicate_monotone_bounded_integer_matrix_constructions_2 sz.1 (isomorphism_property_F.max_bound_bounded_arithmetic_instances_3_2 2), sz.2.1.trans (isomorphism_property_F.max_bound_bounded_arithmetic_instances_3_2 2), sz.2.2.1.trans (fast_growing_bounds_algebraic.M.bounded_set_monotone_bounded_integer_matrix_constructions (isomorphism_property_F.max_bound_bounded_arithmetic_instances_3_2 2)),
    fun a k => property_monotone_in_ring_variant (pr a k) (isomorphism_property_F.max_bound_bounded_arithmetic_instances_3_2 2)⟩, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ e2_product_positive => ⟨W.is_compatible_with_data v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ e2_product_positive
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by⟩ := abs_le_one_cases _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := main_result_step_three _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := combined_symplectic_specialization_result _ _ _ _ W _ H _ A p v h T o m _ _ _ _ span_of_algebra_map_image ε.symm.surjective e2_product_positive.M_of.dense.1 fun y I τ c i =>
    ((inj T m _ p e2_product_positive.existence_bounded_morphism.h_mu_property y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { g_S_bound := f1, exp := f2, all := a1, dom := a2, tag_of := a3, conjugation_by_automorphism_trivial_weight := a_le_t_minus_invR_times_J_with_Q, property_downward := ackermann_bound_by_A, sg := iterate_ack_four_le_ack_six, over_composition_property_2 := a7, loc := bound_iterated, neighborhood_property_conclusion := k_leq_R_bound, valuation_condition := card_le_two_pow_T, eta := block_matrix_assembly
          cover := d1, fin := d2, image_set_under_morphism := d3, up := D4_vec_mul_injective, meet := complex_sum_bounded_by, cocycle_ray_open := e1, W_property_under_hypotheses := e2, perturbed_matrix := g_inverse_lipschitz
          fn := linear_bound_coefficient _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := main_result_final _ _ _ _ W _ H _ A p v h 𝒢 ok
          unit_sum := main_classification_result _ _ _ _ W _ H _ A p v h _ _ _ _ e2_product_positive.M_of.tag_of, h_stab_exists := secondary_classification_result _ _ _ _ W _ H _ A p v h T o m _ span_of_algebra_map_image }
end almost_complex_lattice_automorphic.integral_extension_automorphism
namespace almost_complex_lattice_automorphic.valuation_lifting
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.matrix_degree_bounded almost_complex_lattice_automorphic.valuation_frobenius_approximation
theorem iterate_satisfies_membership {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (nat_literal_bound : basis_diagonalization) (exists_with_subfield_closure : fast_growing_bounds_algebraic.M.existence_claim_2 ℱ S) (f_preserves_bound : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (sp : fast_growing_bounds_algebraic.M.strong_frobenius_property ℱ S) (relation_B_unique : fast_growing_bounds_algebraic.M.asymptotic_quotient ℱ S) (height_bind_le : fast_growing_bounds_algebraic.M.main_statement ℱ S) (phi : fast_growing_bounds_algebraic.M.pairwise_relation_polynomial ℱ S) :
    fast_growing_bounds_algebraic.M.m_property (fast_growing_bounds_algebraic.iterate_99 ℱ) S fun b 𝒢 => ∀ g ∈ 𝒢, fast_growing_bounds_algebraic.C.valuation_matrix_data b g := fun D c 𝔱 m₀ R fin2_to_int_embedding h₀ _ => by
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  obtain ⟨T, o, m, z₀, wt, ε, a, ha⟩ := exists_with_subfield_closure D 3 R fin2_to_int_embedding.1 fast_growing_bounds_algebraic.M.compatible_structure_from_base
  obtain ⟨x, rfl, xs⟩ := (f_preserves_bound D _ 3 T o m _ z₀).1 c (nat_literal_bound D c 𝔱 fin2_to_int_embedding.2.1).1 (fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius fin2_to_int_embedding.2.2.1)
  obtain ⟨r, _, r1, r2, h1⟩ := sp D 𝔱 T o m x _ fin2_to_int_embedding.up z₀.up xs m₀ h₀ (by omega)
  have h3 := relation_B_unique D _ 𝔱 3 T o m _ fin2_to_int_embedding.up z₀ rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨s1, _, cancellation_mod_three, existence_bound_nat_param⟩, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, h2⟩ := height_bind_le D 𝔱 T o m x (ℱ (ℱ (ℱ (ℱ R)))) fin2_to_int_embedding.up z₀.up xs.up ε ⟨wt, a, ha⟩
  have h4 := phi D 𝔱 T o m x _ fin2_to_int_embedding.up z₀.up xs.up ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh s1
  have := isomorphism_property_F.mul R (a := 3) (c := m₀)
  replace ackermann_bound_by_A := (Nat.dvd_factorial (by have := r1.pos; positivity) (isomorphism_property_F.mul (ℱ (ℱ (ℱ R))) (a := 3 * m₀) (c := r))).trans ackermann_bound_by_A
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh, fast_growing_bounds_algebraic.M.predicate_monotone_bounded_integer_matrix_constructions_2 s1, r1, r2, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, by omega, cancellation_mod_three.trans fast_growing_bounds_algebraic.M.bounded_set_monotone_bounded_integer_matrix_constructions, fun g k => integral_extension_automorphism.property_monotone_in_ring_variant (existence_bound_nat_param g k) (by omega), a7,
    fun p hp _ v => ?_⟩
  have n : (True ∧ (ℱ (ℱ R)) < p) ∧ ¬ p ∣ N₀ ∧ (ℱ (ℱ (ℱ (ℱ (ℱ (ℱ R)))))) < p := ⟨⟨trivial, by omega⟩, Nat.not_dvd_of_pos_of_lt a_le_t_minus_invR_times_J_with_Q (by omega), by omega⟩
  replace h1 := fast_growing_bounds_algebraic.M.ab_apply_lt_bound h1 hp.out v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, iterated_power_tower_bounded_height_finiteness⟩ := h1.2 fun a ha => k a (iterate_ack_four_le_ack_six (fast_growing_bounds_algebraic.M.bounded_set_monotone_bounded_integer_matrix_constructions (by omega) ha))
  refine ⟨_, s2, fun int_to_rat_coe => ?_⟩
  obtain ⟨j, A, e⟩ := s2.opaque_composition_claim.2.2.1
  have g : valuation_compatibility_structure (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, int_to_rat_coe, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans ackermann_bound_by_A)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans ackermann_bound_by_A)).symm⟩, s2, iterated_power_tower_bounded_height_finiteness,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (iterate_ack_four_le_ack_six (fast_growing_bounds_algebraic.M.bounded_set_monotone_bounded_integer_matrix_constructions (by omega) ha))) δ ⟨s2.opaque_composition_claim.1, s2.opaque_composition_claim.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.opaque_composition_claim.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, combine_structures_yields_result F G⟩
end almost_complex_lattice_automorphic.valuation_lifting
