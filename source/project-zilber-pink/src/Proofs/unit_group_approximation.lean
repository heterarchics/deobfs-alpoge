import Proofs.regular_element_lifting
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.frobenius_lift_compatibility
import Proofs.tower_positive_condition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic MvPowerSeries
open Lie (is_good_transform)
open frobenius_lift_framework (graded_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : graded_structure n l} {μ ν : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {g u x : sq_matrix n A}
end
def unit_group_invertibility_property : Prop := local_condition_lift (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e _ => (∀ g ∈ algebraic_group_decomposition.G e.H (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) (⊤ : Subring e.W), is_good_transform e.H.L g) ∧
  (∀ g ∈ galois_fixed_set e.H e.μ e.sigma_on_W, ∃ g' ∈ galois_fixed_set e.H e.μ e.sigma_on_W, g * g' = 1) ∧ ∀ N, ∀ x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, p_adic_field_data p e.H ⊤ (2 * N) x ∧ strict_weight_vanishing e.H e.μ x
theorem relation_implies_unit_property (w : loc_global_hypotheses) (rel : algebraic_group_decomposition.graded_ring_structured_existence) : unit_group_invertibility_property := fun s => (rel _ _ s.H s.hH.1).compose_bounded_search_witness fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (isUnit_of_isUnit_mod_p_pow (option_degree_weight w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨additive_weight_support_and_adic_conditions (combined_weight_relation (dot_product_bounded_by_one e.toapprox_condition_A) q) (zero_case_weight_support_and_adic_conditions (property_z_monotone_in_R (r g m.1).1)), relation_mul_limit_integral_valuation (diagonal_satisfies_relation _) (group_membership_implies_property m.1)⟩⟩
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {α β : sq_matrix D.n ℚ} {d k M N : ℕ}
def approximation_existence_property_etale_adic_lifting : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 22)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} e _ => ∀ N, uniform_lift_property e (4 * N + 1) fun {L _ U _} I => U.data_structure_height_bounds_and_theta_series_approximation → ∀ n ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ unit_approximation_set D p 3, U.is_clearable_by_scaling {z | ∃ x' g, is_good_transform e.H.L g ∧ lifting_condition_etale_adic_lifting N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem relation_implies_approximation_property (w : loc_global_hypotheses) (lifting_with_ring_hom : unit_group_invertibility_property) (scaling_factor_existence : step7_existence_of_E0) (pair_relation_preserves_integrality : step21_universal_property) (to_onnf_abbrev : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) : approximation_existence_property_etale_adic_lifting := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two (strengthen_to_pade_approximation_main_2 lifting_with_ring_hom) <| inductive_step_combine_two scaling_factor_existence <| inductive_step_combine_two pair_relation_preserves_integrality <| inductive_step_combine_two to_onnf_abbrev <|
    base_case_30_times_one fun D C p _ e _ h3 _ to_onnf_abbrev _ pair_relation_preserves_integrality _ ⟨E₀, scaling_factor_existence⟩ _ lifting_with_ring_hom N M c a m U φ I l nb good_dim _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := lifting_with_ring_hom.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, l_fixes_vector_c⟩ := e.full_system_cond.fin M c
  obtain ⟨κ, matrix_right_inverse, matrix_left_inverse⟩ := zmod_char_group_homomorphism (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (adic_cover_finite_subcover good_dim (pair_relation_preserves_integrality _ E₀ scaling_factor_existence M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × sq_matrix D.n (ZMod (3 * M)) => {z | ∃ x' g, is_good_transform e.H.L g ∧
    lifting_condition_etale_adic_lifting N i.1.1 (κ i.2) (z.comp I.x) x' (g * (diagonal_twist p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, matrix_right_inverse i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, eventually_property_c_at_top, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := scaling_factor_existence
  obtain ⟨τ, s, hs, ⟨h, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩, v⟩ := f.ty2 N ν hν
  have k := mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 one_le_two_pow_nat (power_preserves_relation f.del.1 f.del.2 N).1) (inv_integral_extension_automorphism hb)
  obtain ⟨d', β', h_cont_diff_4, hb', preserves_mem⟩ := (to_onnf_abbrev.2.2.1 _ (alpha_construction_in_target_set k)).2
  rw [det_inv_eq_inv_det hb', ← map_preserves_multiplication_p_adic_valuation_galois_2] at preserves_mem
  replace hb' := inv_integral_extension_automorphism hb'
  generalize β'⁻¹ = β' at hb' preserves_mem
  have n0_mul_pow_three_le_no : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, left_inv_2 hb, mul_one]
  have ha : multiplier_structure D D (p ^ (2 * N)) _ := coprime_power_reduction (h_cont_diff_4.mul_left cd) (by convert mul_integral_extension_automorphism_3 hb' k using 1; ring) preserves_mem
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at n0_mul_pow_three_le_no ha preserves_mem
  obtain ⟨a', m', index_map_2, E', u'⟩ := l_fixes_vector_c _ (e.extract_witness_from_existential_bounded_field_degree_framework _ _ _ ha (convergence_from u))
  obtain ⟨i, hi⟩ := matrix_left_inverse α ha preserves_mem
  obtain ⟨x, ε₀, -, e2, -, g_inverse_lipschitz, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (inclusion_map_injective_pade_approximation_main e.toLoc)) (matrix_congruence_left_cancellation u (show matrix_to_complex e ε₀ * E = matrix_to_complex e ε * E by
    simpa only [Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation hb, Matrix.mul_one] using congrArg (fun x : symplectic_change_of_basis e => x * le_pow_base_bound β⁻¹) (g_inverse_lipschitz.trans eventually_property_c_at_top.symm)))
  obtain ⟨x', ε', rfl, f2, -, bracket_mul_vec_commute_phi, -⟩ := r M c a' (f1 m') β' index_map_2 E' ⟨d', h_cont_diff_4, hb'⟩ (invariance_under_factorization one_le_I_one n0_mul_pow_three_le_no ▸ u')
  have b := bounded_mul_F (property_z_monotone_in_R (lifting_with_ring_hom.1 _ m₀.1)) (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R I.fr.1.1) z)
  obtain ⟨g, g2, eta2_over_eta3_cubed⟩ := conj (option_degree_weight w _).2.1 (combined_weight_relation (dot_product_bounded_by_one e.toapprox_condition_A) hν) (bounded_mul_F (property_z_monotone_in_R e2) (action_inverse_id b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (bounded_det_F b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact p_adic_quotient_completion.matrix_mul_subring (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (bounded_mul_F (action_inverse_id (property_z_monotone_in_R f2)) (bounded_mul_F (property_z_monotone_in_R (lifting_with_ring_hom.1 s (Submonoid.mem_sup_left hs.1))) (property_z_monotone_in_R g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left h_cont_diff_4, mul_one β ▸ mul_integral_extension_automorphism_3 hb (norm_one_is_unit hb'.1), one_mul β' ▸ mul_integral_extension_automorphism_3 (norm_one_is_unit hb.1) hb', rfl, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (diagonal_twist p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * diagonal_twist p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (bounded_det_F b), mul_assoc s, ← mul_assoc (diagonal_twist _ _ _ _ _ _), ← eta2_over_eta3_cubed]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := torsion_element_is_diagonal ht
  obtain ⟨s, rfl⟩ := torsion_element_is_diagonal hs.1
  have cm : diagonal t * matrix_to_complex e (diagonal s * diagonal_twist p e.H e.μ N ν e.W) = matrix_to_complex e (diagonal s * diagonal_twist p e.H e.μ N ν e.W) * diagonal t := by
    rw [diagonal_twist, diagonal_mul_diagonal, show matrix_to_complex e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : matrix_to_complex e ε'⁻¹ * matrix_to_complex e ε' = 1 := by
    rw [← transform_mul_action, nonsing_inv_mul _ (is_unit_det_of_is_unit f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = matrix_to_complex e _ * E
  rw [← mul_one α, ← right_inv_2 hb, ← mul_assoc, n0_mul_pow_three_le_no, ← Matrix.one_mul E', ← i, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), bracket_mul_vec_commute_phi, Matrix.mul_assoc _ (matrix_to_complex e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, transform_mul_action _ F, ← Matrix.mul_assoc _ _ (matrix_to_complex e F), cm, Matrix.mul_assoc _ _ (matrix_to_complex e F), ← eventually_property_c_at_top, transform_mul_action ε'⁻¹, transform_mul_action _ ε₀]
  simp only [Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation hb, Matrix.mul_one])
end almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
