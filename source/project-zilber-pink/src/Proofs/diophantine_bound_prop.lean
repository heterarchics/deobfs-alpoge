import Proofs.automorphic_approximation
import Proofs.free_lattice_comm_instances
import Proofs.growth_bound_predicates_2
import Proofs.matrix_approximation_estimate
import Proofs.descent_approx_framework
import Proofs.diophantine_approx_transfer_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.Std
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure height_growth_structure isomorphism_intertwining one_step_reduction irreducibility_and_nonzero theta_functoriality root_system_parameters multiplicative_submultiplicative)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property uniformly_expressible_family)
open L (gl_int_to_matrix_R)
open L (rat_det_mul coe_matrix_one hom_equivariance_of_ad field_property_instance gl_int_to_matrix_R_inv)
open W (commutant_of_lie_element)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (galois_fixed_point_implies_condition group_action_preserves_subset bool_flag_fin4 localized_domain_carrier_is_X)
variable {D₀ D D' : data_bundle_almost_complex_lattice_automorphic} {γ : gl_int D.n} {x y : vec_2 D.n ℝ} {l t α : sq_matrix D.n ℚ} {B Z : ℕ}
theorem std_main_existence (cn : image_density_property) (tr : lie_algebra_padic_definitions) (gp : gl_n_over_l) (st : one_step_reduction) (theta_specialization : isomorphism_existence) (quarter_min : def_descent_approximation_framework_2) (proj_second_component : domain_regular_axiom) (sp : fast_growing_bounds_algebraic.growth_bounds_and_global_properties.additive_combinatorics_sieve) {η : ℝ} (eta_pos : 0 < η) :
    iterative_approximation_simplified (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 17)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.covering_condition_weight_decomposition_proximity η) fun c D _ y t => ∃ c₁ ≤ c, finset_inr_univ c₁ η D y fun i => over_morphism_component_properties (t i) := fun D₀ y₀ t₀ C n => .up (.search_step_with_A (j := 2) ((approximation_main_estimate cn tr gp st theta_specialization quarter_min.exists_witness_bounded_search_witness eta_pos D₀ y₀ t₀ C n).imp fun _ ⟨τ, h⟩ => ⟨τ, h⟩) fun R b s =>
  ⟨_, le_rfl, (), trivial, fun D ι X t a l u v => ⟨_, le_rfl, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.matrix_approximation_estimates.approximation_main_estimate proj_second_component sp quarter_min.exists_witness_bounded_search_witness eta_pos C b s D ι X t a l u v⟩⟩)
theorem std_bound_propagation (proj_second_component : domain_regular_axiom) (nm : metric_dominations_property) : bounded_existence_property_matrix_determinant_diophantine_approximation (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D => ∀ Z x y, section_data D Z y → compatible_subring_structure D 1 x y → section_data D (2 ^ c * Z) x := fun n =>
  (nm n).compose_bounded_search_witness fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (nonneg_centralizer_extension k.1 _)))
      Z.cast_nonneg
    rw [← ((proj_second_component D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show coercion_difference D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem std_conclusion (cn : image_density_property) (tr : lie_algebra_padic_definitions) (proj_second_component : domain_regular_axiom) (gp : gl_n_over_l) (nm : metric_dominations_property) (theta_specialization : isomorphism_existence) (property_downward : joint_property_prop) (bound_n_H : hypothesis_lattice_point_approximation) (trace_norm_lt_one_implies_x_small : hypothesis_eigenvalue_fixed_point) (st : one_step_reduction)
    (quarter_min : def_descent_approximation_framework_2) (sp : fast_growing_bounds_algebraic.growth_bounds_and_global_properties.additive_combinatorics_sieve) : diophantine_approximation_48 := fun η eta_pos D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, product_height⟩ := std_main_existence cn tr gp st theta_specialization quarter_min proj_second_component sp eta_pos D₀ y₀ t₀ C n
  obtain ⟨b, _, -, quarter_min⟩ := quarter_min D₀ y₀ t₀ C n
  obtain ⟨w, _, -, bound_n_H⟩ := bound_n_H D₀ y₀ t₀ C n
  obtain ⟨e, trace_norm_lt_one_implies_x_small⟩ := trace_norm_lt_one_implies_x_small n
  obtain ⟨a, -, coefficient_true_branch⟩ := std_bound_propagation proj_second_component nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l bound_iterated k_leq_R_bound Γ Y B v k Z f derivation_vanishes_on_k0 p T q => ?_⟩
  obtain ⟨c₁, c1, product_height⟩ := product_height D ι X t s l bound_iterated k_leq_R_bound
  obtain ⟨-, ⟨hy, -⟩, -, quarter_min⟩ := quarter_min D ι X t s l bound_iterated k_leq_R_bound
  replace bound_n_H := bound_n_H D ι X t s l bound_iterated k_leq_R_bound
  replace trace_norm_lt_one_implies_x_small := trace_norm_lt_one_implies_x_small D X l s bound_iterated.2.2.2.2.1
  replace coefficient_true_branch := coefficient_true_branch D l
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have ad_H_is_diagonalizable := (Nat.pow_le_pow_left pow_four_le_two_pow e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have kappa_injective : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize integrality_conditions_main ι y₀ = y at *
  have theta_log_map := fun γ (m : γ ∈ Γ) => casted_element_in_set property_downward s (v.1 m)
  obtain ⟨-, g1, g2, -, eta2_over_eta3_cubed⟩ := gp D
  have p_lifts_to_ring : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∃ α ∈ height_growth_structure D, over_morphism_component_properties l * α = α * over_morphism_component_properties (t i) ∧ α *ᵥ y ∈ symplectic_structure D (over_morphism_component_properties l) := fun i l ⟨α, m, e⟩ =>
    have e' : over_morphism_component_properties l * over_morphism_component_properties α = over_morphism_component_properties α * over_morphism_component_properties (t i) := (rat_det_mul _ _).symm.trans ((congrArg map_to_real_x e).trans (rat_det_mul _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show over_morphism_component_properties (t i) *ᵥ y = y from (quarter_min i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × sq_matrix D.n ℚ // morphism_data_spectral_diophantine_framework D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, map_int_to_rat γ.1 * q.1.2 * map_int_to_rat γ.1⁻¹), level3_conjugation_preserves gp (v.1 γ.2) (theta_log_map _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show map_int_to_rat 1 * _ * map_int_to_rat 1⁻¹ = _ by
        rw [inv_one, show map_int_to_rat 1 = 1 from L.gl_int_to_matrix_R_one, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show gl_int_to_matrix_R ℚ (γ.1 * δ.1) * _ * gl_int_to_matrix_R ℚ (γ.1 * δ.1)⁻¹ =
        gl_int_to_matrix_R ℚ γ.1 * (gl_int_to_matrix_R ℚ δ.1 * _ * gl_int_to_matrix_R ℚ δ.1⁻¹) * gl_int_to_matrix_R ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.gl_int_to_matrix_R_mul, mul_assoc])) }
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := product_height k kappa_injective.2.1 Γ {x | section_data D (2 ^ a * Z) x} {q : Fin 2 × sq_matrix D.n ℚ // morphism_data_spectral_diophantine_framework D B (t q.1) q.2} (·.1.1)
    (fun q => over_morphism_component_properties q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := p_lifts_to_ring _ _ q.2
      obtain ⟨z, -, integer_matrix_one, total_scale⟩ := (eta2_over_eta3_cubed _ a3.1).2.2.1 x m.1
      have r := (quarter_min _).2.2.2.2 B _ q.2
      have r := (involution_preservation r.1 r.2.1).1
      have cm : Commute (over_morphism_component_properties q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [total_scale _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← integer_matrix_one], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, q_bracket_bound, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := bound_n_H _ h h1 (bound_monotone_standard_approximation_transfer h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, q_bracket_bound.trans p1, a3⟩, e⟩, rfl, _, a2, (rat_det_mul _ _).symm.trans ((congrArg map_to_real_x e).trans
        (rat_det_mul _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (nonneg_centralizer_extension h2.1 _)).trans (a_le_t_minus_invR_times_J_with_Q v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q q_bracket_bound x m d => by
      have r := fun i => (quarter_min _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := trace_norm_lt_one_implies_x_small ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (bound_monotone_standard_approximation_transfer (coefficient_true_branch _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨c0_prime_bound.1, n0_times_c0_cubed_bound i⟩, ?_, c0_prime_bound.1, c0_prime_bound.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 kappa_injective.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(q_bracket_bound 0).1, (q_bracket_bound 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (q_bracket_bound i).1.subst (motive := fun z => morphism_data_spectral_diophantine_framework D B (t z) _) (q i).2) ⟨⟨bound_monotone_standard_approximation_transfer x1.1 ad_H_is_diagonalizable, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans ad_H_is_diagonalizable, z.2⟩⟩, n0_times_c0_cubed_bound, h, h1, fun i => (q_bracket_bound i).2⟩,
    fun γ m => ⟨theta_log_map γ m, fun _ => bound_preserved_under_action (v.1 m), fun x n e => congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r field_property_instance dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change map_to_real_x (map_int_to_rat γ.1 * q.1.2 * map_int_to_rat γ.1⁻¹) * _ = _
      rw [rat_det_mul, rat_det_mul, mapping_identity, mapping_identity, mul_assoc, (gl_int_to_matrix_R_inv γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := p_lifts_to_ring _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, automorphic_form_bound cn u1 double_submodule_via_product, fun x m => (double_submodule_via_product x m).1.trans (Nat.cast_le.2 kappa_injective.2.2), fun i l m x n z => triple_product_of_t_minus_one_is_zero ⟨(i, l), m⟩ x n fun _ => coefficient_true_branch _ _ _ z⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.Std
