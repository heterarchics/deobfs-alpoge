import Proofs.fibonacci_growth_bounds
import Proofs.bounded_integer_conjectures
import Proofs.zeta_theta_subring

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.zeta_theta_valuation_subring
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is parabolic_automorphism_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ε : m.κ ≃ Fin (C.r 3)} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : vec_2 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} (A : W.main_axioms_valuation_subring_equivalence H N)
theorem iterated_height_preservation {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (to_witness : measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (star : measurable_bounded_measurable_bounded_integrability.equivariance_valuation_approximation) (commutator_x : measurable_bounded_measurable_bounded_integrability.main_conjunction_property_power_series_valuation_galois) (approx_norm : derivations_valuations_frobenius.cross_sum_definition) (nat_literal_bound : valuation_frobenius_approximation.basis_diagonalization) (off : valuation_compatibility_integral_extension_automorphism) (from_a : submodule_correspondence_property) (a1 : tree_edge)
    (a3 : coeff_map_ideal_image) (valuation_integral_condition_unconditional : galois_analytic_division_framework.valuation_integral_condition) (triple_y_one_one_y_inv : fast_growing_bounds_algebraic.M.m_def_4 S) (all : fast_growing_bounds_algebraic.M.is_valid_section ℱ S) (implies_prop_c_from : fast_growing_bounds_algebraic.M.prime_valuation_condition_subgroup_valuation_equivalence ℱ) (five_hypotheses_imply_coprime_valuation_property : fast_growing_bounds_algebraic.M.coprime_valuation_property ℱ S) (level3_fixes_c : fast_growing_bounds_algebraic.M.galois_symmetry ℱ S) (combine_2 : fast_growing_bounds_algebraic.M.m_def_8 ℱ) (a2 : fast_growing_bounds_algebraic.M.differential_order ℱ S)
    (nm : fast_growing_bounds_algebraic.M.m_def ℱ S) (regular_p_divisibility_factorization : fast_growing_bounds_algebraic.M.frame_existence_statement_frame_derivation_lift ℱ) (submatrix_2 : fast_growing_bounds_algebraic.M.Ab_condition_def ℱ S) (ackermann_bound_by_A : fast_growing_bounds_algebraic.C.main_existence_statement_localization_algebraic_transfer ℱ) : fast_growing_bounds_algebraic.M.combined_map_def (fun R => ℱ (ℱ R)) S := by
  intro D 𝔱 T o m x R fin2_to_int_embedding z₀ xs ε li
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have := fin2_to_int_embedding.1.2.1.1
  have tower_one_lower_bound := fin2_to_int_embedding.2.1
  have is := z₀.is
  have rat := xs.proportional_entries_from
  have h_mu_property := implies_prop_c_from T m R z₀.block_diag
  have iterate_f_bound := five_hypotheses_imply_coprime_valuation_property D _ 3 T o m R z₀
  have al := fun p hp n v => fast_growing_bounds_algebraic.M.ab_apply_lt_bound (all D D R fin2_to_int_embedding.1 fin2_to_int_embedding.1) (p := p) hp v n
  have up := combine_2 T m R z₀.block_diag.1
  replace a2 := a2 D _ 3 T o m R z₀ rfl
  have A_factorial_bound := level3_fixes_c D _ 3 R fin2_to_int_embedding.1 z₀.tower_10_pow_100 (nat_literal_bound D _ 𝔱 tower_one_lower_bound).1 fin2_to_int_embedding.2.2.1
  replace triple_y_one_one_y_inv := triple_y_one_one_y_inv D _ 3 T o m R z₀ rfl
  have delta_le_v0_times_two_pow_T : m.rational_point_def (fast_growing_bounds_algebraic.M.adjoin_set_from_b R) x := xs.bound_composed
  obtain ⟨s, l, H, ν, 𝒬, E₀, at_5, alternating_form⟩ := regular_p_divisibility_factorization D R fin2_to_int_embedding.1
  obtain ⟨R', _, N₀, coordinate_cell, _, -, dvd_map, ackermann_bound_by_A⟩ := ackermann_bound_by_A T D o _ m is _ ε (ℱ R) s l H ν 𝒬 E₀ is li (submatrix_2 D _ 3 T o m R z₀) at_5 alternating_form
    (nm D _ R rfl fin2_to_int_embedding.1 3 z₀.tower_10_pow_100).ζ
  have sh : valuation_lifting.weight_lattice_compatibility s H (-ν) := ⟨at_5.constant_direction_field.1, at_5.constant_direction_field.2.1, fun i => by rw [at_5.constant_direction_field.2.2, dotProduct_neg, neg_add_eq_sub]⟩
  have le : (fast_growing_bounds_algebraic.M.adjoin_set_from_b R ≤ fast_growing_bounds_algebraic.M.adjoin_set_from_b R' ∧ fast_growing_bounds_algebraic.M.adjoin_set_from_b (ℱ R) ≤ fast_growing_bounds_algebraic.M.adjoin_set_from_b R') ∧ fast_growing_bounds_algebraic.M.adjoin_set_from_b (ℱ R) ≤ fast_growing_bounds_algebraic.M.adjoin_set_from_b R' ∧ fast_growing_bounds_algebraic.M.adjoin_set_from_b R ≤ fast_growing_bounds_algebraic.M.adjoin_set_from_b R' := ⟨⟨fast_growing_bounds_algebraic.M.bounded_set_monotone_bounded_integer_matrix_constructions, fast_growing_bounds_algebraic.M.bounded_set_monotone_bounded_integer_matrix_constructions⟩, fast_growing_bounds_algebraic.M.bounded_set_monotone_bounded_integer_matrix_constructions, fast_growing_bounds_algebraic.M.bounded_set_monotone_bounded_integer_matrix_constructions⟩
  have k₀ : fast_growing_bounds_algebraic.M.adjoin_set_from_b R' ≤ fast_growing_bounds_algebraic.M.adjoin_set_from_b (ℱ (ℱ R)) := fast_growing_bounds_algebraic.M.bounded_set_monotone_bounded_integer_matrix_constructions
  obtain ⟨W, ψ, sz, t, un, ackermann_bound_by_A⟩ := ackermann_bound_by_A
  obtain ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero, G_property_6, G_property_7, g_satisfies_property_8⟩ := ackermann_bound_by_A id
  obtain ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain, g_ge_ten, ad_level_one_maps_to_level_two, span_of_algebra_map_image⟩ := a1 D _ s _ T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s _ ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s _ T o m ε W ψ l H N₀ t f1 f2
  have A : W.main_axioms_valuation_subring_equivalence H N₀ := ⟨f1, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain, g_ge_ten, ad_level_one_maps_to_level_two, h1, h3, f2, l_fixes_vector_c, h2, bracket_mul_vec_commute_phi, bracket_c_a_zero, G_property_6, G_property_7, g_satisfies_property_8⟩
  clear f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi bracket_c_a_zero G_property_6 G_property_7 g_satisfies_property_8 g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result existence_bound_lie_auxiliary main_hypotheses_implication_lie_lattice_entry_bounds secondary_hypotheses_implication esymm_small_valuation_identity_gaussian_sum_period_domain g_ge_ten ad_level_one_maps_to_level_two h1 h2 h3 ackermann_bound_by_A
  have b := commutator_x T D D o 1 _ m ⟨1, positive_d⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → transcendental_witness p → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ℱ R < p ∧ ℱ R < p) ∧ ℱ R < p ∧ ℱ R < p :=
    fun p hp n v => have q := not_le.1 (mt (fun h => (hp.dvd_factorial.2 h).trans dvd_map) n)
      ⟨⟨((fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F R D.n three_pos :) p hp q v.V v.lt).2 3 Nat.prime_three dvd_rfl, q, q⟩, q, q⟩
  have m_divisible_by_three : ∀ d, 0 < d → chain_threshold_structure (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, -ν, N₀, _, W, sh, ⟨fast_growing_bounds_algebraic.M.predicate_monotone_bounded_integer_matrix_constructions_2 at_5.sz.1 (isomorphism_property_F.inverse_right_mul_eq_one _), coordinate_cell, k₀, sz⟩, (Nat.factorial_dvd_factorial (by omega)).trans dvd_map, le.1.1, A, fun p hp n v d hd => ?_, span_of_algebra_map_image, fun p hp n v r m₀ δ e2_product_positive => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, two_pow_le_ack_three, pow_four_le_two_pow⟩ := nd p hp n v
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (m_divisible_by_three d hd.1).1 (m_divisible_by_three d hd.1).2
    exact ⟨a3 _ _ B (m_divisible_by_three d hd.1) (valuation_of_coprime_integer_zeta_theta_valuation_subring hp v.lt n) L (to_witness T m _ p (h_mu_property p hp p1 _ v.lt) B q (u p hp ⟨(m_divisible_by_three d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      zeta_ratio_in_subring_gen A t from_a fun g k => (iterate_f_bound p hp p2 _ v.lt v.lt (al p hp two_pow_le_ack_three v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have ad_H_is_diagonalizable : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have abs_le_one_cases := (hp.coprime_iff_not_dvd.2 ad_H_is_diagonalizable).symm
  have etale_and_subring : ∀ (M : ℕ) B, M.Coprime p → measurable_bounded_measurable_bounded_integrability.filtration_pair (D' := D) o 1 M B → m.OpSubgroupStructure B → m.frame_structure_pade_approximation_main v.V B := fun M B c L q =>
    e2_product_positive.existence_bounded_morphism.etale_and_subring M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, chain_threshold_structure M → M.Coprime p → W.frame_structure_pade_approximation_main v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (valuation_of_coprime_integer_zeta_theta_valuation_subring hp v.lt n) L (etale_and_subring M _ c L q)
  have pr : ∀ a ∈ fast_growing_bounds_algebraic.M.adjoin_set_from_b R', a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (approximation_by_integer_mod_prime hp v.lt k (e2_product_positive.one a h k)).imp fun z =>
    un p v hp n _ (sub_mem h (intCast_mem _ z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim ad_H_is_diagonalizable n, e2_product_positive.int_to_rat_coe.1, pr⟩, et', fun d c => ⟨et' _ (m_divisible_by_three d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (abs_le_one_cases.mul_left (c.pow_left 2)), zeta_ratio_in_subring_gen A t from_a fun g => e2_product_positive.existence_bounded_morphism.iso d g c⟩, p_adic_norm_formula A t from_a e2_product_positive.existence_bounded_morphism.h_mu_property,
    (al p hp two_pow_le_ack_three v).2.1, modular_product_norm_decay_bound t commutator_x from_a A v, extract_witness_from_exists_bounded_complexity_and_field_extension t commutator_x from_a A valuation_integral_condition_unconditional e2_product_positive.existence_bounded_morphism.h_mu_property (up p hp pow_four_le_two_pow _ v.lt) etale_and_subring, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' e2_product_positive.int_to_rat_coe.1, fun b _ => lift_zmod_equidistribution_approximation e2_product_positive.int_to_rat_coe.2 b⟩
  have := A.fin.1
  have fx := galois_fixed_by_valuation_condition hp.ne_zero e2_product_positive.int_to_rat_coe.1 pr i
  obtain ⟨power_p_minus_one_in_closure, ⟨u, mk⟩, -⟩ := A_factorial_bound σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := e2_product_positive.existence_bounded_morphism.commutator_x
  have cg : ∀ M : ℕ, M.Coprime p → congruent_mod_n M (u M) 1 := fun M c => ((e2_product_positive.M_of.sub_fin_succ M 0 c).2.1 algebraic_closure_Q_in_C σ _ u (fun i i' => by
    simpa only [normalize_unit_evaluation] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (valuation_implies t commutator_x pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, epsilon_lift_satisfies_predicate, frobenius_lift_degree_bound_result, co, mv⟩ := triple_y_one_one_y_inv σ _ _ u M B (fun a h => fx a (le.2.2 h)) mk lv.1 L q (cg _ (abs_le_one_cases.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => iterated_f_final_property A t from_a approx_norm e2_product_positive.existence_bounded_morphism.h_mu_property lv L q power_p_minus_one_in_closure mk (cg _ (abs_le_one_cases.mul_left c)) epsilon_lift_satisfies_predicate mv (fun f h =>
    (star T m _ p e2_product_positive.existence_bounded_morphism.h_mu_property B σ Φ x q (etale_and_subring M B c L q) epsilon_lift_satisfies_predicate (fun a k h => i a h k) frobenius_lift_degree_bound_result co pt rat (mv x x u (by rwa [normalize_unit_evaluation])
      (cg _ (abs_le_one_cases.mul_left c)) fun k => (fx _ (le.2.2 (delta_le_v0_times_two_pow_T k))).symm) f h).imp_right And.left) pt act⟩
end almost_complex_lattice_automorphic.integral_extension_automorphism.zeta_theta_valuation_subring
