import Proofs.lie_lattice_congruence
import Proofs.bounded_field_degree_2
import Proofs.bounded_prime_gap
import Proofs.bounded_field_degree_framework
import Proofs.p_adic_condition_levels
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling dvd_map)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [hp : Fact p.Prime] {e : p_adic_data_structure D C p}
variable {Y c₀ Λ} {P : triplet_structure e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : nat_le_mul_class D.n} {r₀ c c' : ℕ}
omit hp in
theorem algebraic_pair_fixed_field_existence {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds ζ).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds ζ')) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (z : ℂ) => IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  fast_growing_bounds_algebraic.bounded_field_degree_framework.filter_add_step 9 (fixed_field_element_exists h h') fun R b s => (fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2.bounded_prime_gap_conjecture_holds R _ _ b s.1 s.2).imp fun _ k => ⟨k.1, fast_growing_bounds_algebraic.bounded_field_degree_framework.integral_dependence_proof.algebraic_from_coplurality k.1, k.2⟩
omit hp in
theorem main_conclusion_1_statement : main_conclusion_1 := by
  rintro S ⟨env, rec, root, height_bound_from_derivations_weight_support_and_adic_conditions, grp, -, property_downward, base, rat, main_result_78, positive_definite_preserved_by, tor, pass, main_existence_with_rank, theta, central_element_fixed_point_property, den, ord, -, -⟩ hb exists_commute D ite_choice r₀ hr h2
  obtain ⟨g, c1, ζ, integer_matrix_one, env⟩ := env D ite_choice
  obtain ⟨nat_matrix_to_real, ζ', hR, total_scale, rec⟩ := rec D ite_choice
  obtain ⟨c_k_in_T, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, power_p_minus_one_in_closure, four_vector_interleave⟩ := algebraic_pair_fixed_field_existence integer_matrix_one total_scale
  obtain ⟨discriminant_coeff, hY, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions D _ g ite_choice
  obtain ⟨c2, -, grp⟩ := grp D _ g ite_choice
  obtain ⟨abs_le_one_cases, -, property_downward⟩ := property_downward D _ g ite_choice
  obtain ⟨main_result_step_three, -, base⟩ := base D _ g ite_choice
  obtain ⟨linear_bound_coefficient, -, rat⟩ := rat D _ g ite_choice
  obtain ⟨main_result_final, -, main_result_78⟩ := main_result_78 D _ g ite_choice
  obtain ⟨main_classification_result, -, positive_definite_preserved_by⟩ := positive_definite_preserved_by D _ g ite_choice
  obtain ⟨secondary_classification_result, -, tor⟩ := tor g.toapprox_condition_A
  obtain ⟨countable_polynomial, hP, pass⟩ := pass D _ g ite_choice
  obtain ⟨combined_symplectic_specialization_result, -, main_existence_with_rank⟩ := main_existence_with_rank D _ g ite_choice
  obtain ⟨c_in_o, -, ord⟩ := ord D _ g ite_choice
  obtain ⟨parameter_growth_conditions_hold, -, hb⟩ := hb D _ g ite_choice
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨sigma_embedding_s_component, den⟩ := den D
  have h0 : 0 < c_k_in_T * (countable_polynomial * nat_matrix_to_real) := by positivity
  obtain ⟨C_map_subtype_commutes, -, exists_commute⟩ := exists_commute r₀ _ hr.out.pos h0 D _ g ite_choice
  refine ⟨_, c1 + nat_matrix_to_real + discriminant_coeff + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + secondary_classification_result + countable_polynomial + combined_symplectic_specialization_result + c_in_o + parameter_growth_conditions_hold + C_map_subtype_commutes + r₀, z, h0, power_p_minus_one_in_closure,
    fun p v y u cp submatrix_2 cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (four_vector_interleave _ hz).1
  have G : lie_subalgebra_carrier_condition e := fun a h => ⟨((property_downward p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : right_divisibility e (3 * r₀) nat_matrix_to_real c_k_in_T := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (four_vector_interleave _ hz).2, root p⟩
  obtain ⟨Y, height_bound_from_derivations_weight_support_and_adic_conditions⟩ := height_bound_from_derivations_weight_support_and_adic_conditions p e eg (by omega)
  obtain ⟨E, b, γ, lie_subalgebra_from_embedding, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, h_eta_ne_one, choose_property_2, h_eta_4, eta_lt_quarter⟩ := (positive_definite_preserved_by p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk lie_subalgebra_from_embedding submatrix_2 cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η h_eta_ne_one choose_property_2
  obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 h_eta_4
  have wn := bs.2.2.2.2.2
  have at_5 := main_result_78 p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, sum_bounded_by_next_growth⟩ := tor p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A eg) (by omega) b {j ^ m} (element_in_G_and_condition wn).1 at_5.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem delta_x_expansion_sum m, at_5.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) delta_eq_difference), Commute.pow_left h_main_implication m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := bounded_by_power_of_p (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, embed_to_r_vector⟩ := pass p e eg (by omega) _ Y height_bound_from_derivations_weight_support_and_adic_conditions ⊤ _ b γ ϱ B bs (element_in_G_and_condition wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := embed_to_r_vector.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := main_existence_with_rank p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (embed_to_r_vector.fix _ _ pp (sum_bounded_by_next_growth _ (Finset.mem_singleton_self _))) (eta_lt_quarter.pow hm)
  have ta := ta γ (approximation_subgroup_membership_from_level3 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (countable_polynomial * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP height_bound_from_derivations_weight_support_and_adic_conditions (zero_and_trivial_conditions bs).1
    (zero_and_trivial_conditions bs).2 bs wn embed_to_r_vector ha
  obtain ⟨α, β, -, -, -, -, -, -, bounded_height_and_index_main_implication, choice_cubic_bound, mt', chain_tails_property, δ, d1, d2, d3, D4_vec_mul_injective⟩ := embed_to_r_vector.opaque_composition_claim R G (by omega) hR bs.2.2.2.1 mt ta mv (countable_polynomial * nat_matrix_to_real)
  obtain ⟨t, ht, sp⟩ := (central_element_fixed_point_property D _ x mt').2
  obtain ⟨θ, N, -, h_lift_indep, -, lift_component⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (commutes_with_span mt'.1.2.2 ((mt'.2 _).1 ht))
  have h_alg_indep_2 := lift_component 1 one_pos
  rw [pow_one] at h_alg_indep_2
  have i0 : is_toroidal_homomorphism D _ θ := ⟨h_lift_indep.2.1, (condition_implies_p_adic_valuation_galois_2 h_lift_indep).2.1, fun z hz => (h_alg_indep_2.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have derivation_expansion := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (norm_le_total_norm h_alg_indep_2.1) 1) _)
  have bounded_of_succ := fun δ N' i => den _ x θ δ N N' mt' i0 i (condition_implies_p_adic_valuation_galois_2 h_lift_indep) derivation_expansion
  have span_of_algebra_map_image := main_result_p_adic_valuation_galois_2_4 (E := (discriminant_coeff * countable_polynomial * (a + 1) * p ^ (countable_polynomial * (B + 1) + 1)) ^ c_in_o + N + (N + 2) ^ sigma_embedding_s_component * p ^ (c_k_in_T * (countable_polynomial * nat_matrix_to_real)) +
      ((N + 2) ^ sigma_embedding_s_component + (c_k_in_T * (countable_polynomial * nat_matrix_to_real) + 1) * (f * nat_matrix_to_real)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ lie_subalgebra_from_embedding lw (G.action_preserves_membership (approximation_subgroup_membership_from_level3 bs.2.2.2.1)).1
    (fun q => (modular_set_implies_condition bs.2.2.2.1 q).2) bounded_height_and_index_main_implication choice_cubic_bound mt' ((chain_tails_property γ).1 ta) i0 (condition_implies_p_adic_valuation_galois_2 h_lift_indep) (bounded_of_succ θ 1 i0).2.1 ⟨(bounded_of_succ θ 1 i0).1, derivation_expansion⟩
    (fun δ N' i => (bounded_of_succ δ N' i).2.2) d1 d2 (Nat.mul_pos embed_to_r_vector.frob.1 hR) d3 D4_vec_mul_injective
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ C_map_subtype_commutes ≤ p ^ (c1 + nat_matrix_to_real + discriminant_coeff + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + main_result_final + main_classification_result + secondary_classification_result + countable_polynomial + combined_symplectic_specialization_result + c_in_o + parameter_growth_conditions_hold + C_map_subtype_commutes + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := exists_commute p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk lie_subalgebra_from_embedding span_of_algebra_map_image
  refine ⟨_, _, x, w, _, θ, δ, span_of_algebra_map_image, ?_, fun vector_x => ?_, trivial⟩
  · rw [mul_comm c_k_in_T]
    exact ((mul_dvd_mul_right embed_to_r_vector.frob.2.2.1 nat_matrix_to_real).trans (binomial_coefficient_divisibility hR)).trans ((dvd_mul_right _ _).trans (binomial_coefficient_divisibility hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := matrix_right_inverse vector_x
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
