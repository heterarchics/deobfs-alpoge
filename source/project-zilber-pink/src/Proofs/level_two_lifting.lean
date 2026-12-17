import Proofs.transcendence_bounded_freeness
import Proofs.bounded_field_degree_2
import Proofs.standard_height_graded_ring
import Proofs.p_adic_frobenius_lift
import Proofs.diophantine_valuation_props
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
open Matrix filtration_structure_filtration_weight_decomposition Polynomial
theorem level_two_lifting_main_theorem (hW : loc_global_hypotheses) (hI : algebraic_group_decomposition.group_decomposition_property_algebraic_group_decomposition) (hC : algebraic_group_decomposition.cartan_decomposition_property) (hF : diophantine_valuation_approximation.valuation_factorization_property) (hT : diophantine_valuation_approximation.polynomial_matrix_property) : level_2_lifting_property := fun s => by
  obtain ⟨c0, c, -, h0⟩ := s.hH.1.standard_height_bound
  obtain ⟨c1, -, h1⟩ := hI _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hC _ _ s.H s.hH.1
  obtain ⟨abs_le_one_cases, -, h3⟩ := hF _ _ s.H s.hH.1
  obtain ⟨main_result_step_three, -, h4⟩ := hT _ _ s.H s.hH.1
  refine ⟨c0 + c1 + c2 + abs_le_one_cases + (s.s.N * main_result_step_three + main_result_step_three), by omega, ?_⟩
  rintro p e rfl hc r Λ b
  have pp := e.v.hp.1
  have hp : ¬ IsUnit (p : e.W) := (IsLocalRing.mem_maximalIdeal _).1
    ((IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal e.W) bot_ne_top).le (twisted_discriminant r.nat_poly_bound_growth_bound_predicates.1.1))
  have ok : ∀ c, c < p → algebraic_group_decomposition.base_change_data c e.W.toSubring := fun c h => by
    obtain ⟨a, t⟩ := (factorial_unit_in_local_ring pp hp h).exists_left_inv
    exact ⟨a.1, a.2, by simpa using congrArg e.W.subtype t⟩
  have dvd_map := (hW.2 p e).1
  have hι : Function.Injective e.W.subtype := Subtype.val_injective
  have hσ : e.σ.toRingHom.comp e.W.subtype = e.W.subtype.comp e.sigma_on_W := RingHom.ext fun _ => rfl
  have p0 : (p : e.K) ≠ 0 := e.hϖ ▸ e.ϖ.ne_zero
  have std_basis_exists := h0 c0 le_rfl e.W (factorial_unit_in_local_ring pp hp (by omega))
  have γ := (std_basis_exists.map e.W.subtype).tohypothesis_structure_nonzero_weights
  have h_tow := ((std_basis_exists.map e.W.subtype).map (C : e.K →+* e.K[X])).tohypothesis_structure_nonzero_weights
  let 𝒦 := g_subgroup_of_units Λ e.W.toSubring γ
  let 𝒢 := g_subgroup_of_units Λ ⊤ γ
  let ℒ := g_subgroup_of_units Λ (mapRingHom e.W.subtype).range h_tow
  let σ := units_map_matrix (n := e.s.N) e.σ.toRingHom
  let ι := units_map_matrix (n := e.s.N) e.W.subtype
  let π := fun ν => torus_element e.H ν e.ϖ
  have log_house_bound_11 : ∀ ν, σ (π ν) = π ν := ring_hom_fixes_element e
  have sj : ∀ x, ∃ y, σ y = x := fun x => ⟨_, ring_equiv_map_roundtrip e.σ x⟩
  have extend_scalars_submodule_theta_series_lie_algebra : ∀ x, σ x ∈ 𝒦 ↔ x ∈ 𝒦 := fun x => ⟨fun h => Eq.mp (congrArg (· ∈ 𝒦) (ring_equiv_map_roundtrip e.σ.symm x))
    (G_map_ring_hom (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.symm.toRingHom γ.two (fun a h => (sigma_mem_W_iff e _).1 (Eq.mpr (congrArg (· ∈ e.W) (e.σ.apply_symm_apply a)) h)) h),
    G_map_ring_hom (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.toRingHom γ.two fun a => (sigma_mem_W_iff e a).2⟩
  have sc_from_growth : ∀ x ∈ 𝒢, σ x ∈ 𝒢 := fun x => G_map_ring_hom (A := ⊤) (A' := ⊤) e.σ.toRingHom γ.two fun _ _ => trivial
  have axiom_prime_ideal_properties : ∀ x ∈ 𝒦, x ∈ 𝒢 := fun x => G_map_ring_hom (A := e.W.toSubring) (A' := ⊤) (RingHom.id _) γ.two fun _ _ => trivial
  have g_elem : ∀ ν, π ν ∈ 𝒢 := fun ν => algebraic_group_decomposition.torus_in_group_G (A := ⊤) (algebraic_group_decomposition.unit_action_in_T ν (u := e.ϖ) trivial trivial)
  have def_index_map : ∀ x ∈ 𝒦, ∃ y, weight_condition_and_lattice_diff e.H Λ y.1 ∧ ι y = x := fun x => G_map_subring_top (A' := e.W.toSubring) hι std_basis_exists.tohypothesis_structure_nonzero_weights fun a h => ⟨⟨a, h⟩, rfl⟩
  have weighted_assignment_eval : ∀ h, e.full_theorem_hypotheses_bundle Λ e.μ b h → ∃ h' ∈ 𝒢, ∃ k ∈ 𝒦, ∃ j ∈ 𝒦, h'.1 = h ∧ (h' * (k * π e.μ * σ j) * (σ h')⁻¹).1 = b := by
    rintro h ⟨a, k, matrix_right_inverse, j, delta_x_expansion_sum, E⟩
    obtain ⟨h, rfl⟩ := (γ.G_is_in_domain a).1
    obtain ⟨k, rfl⟩ := (γ.G_is_in_domain matrix_right_inverse).1
    obtain ⟨j, rfl⟩ := (γ.G_is_in_domain delta_x_expansion_sum).1
    obtain ⟨j, rfl⟩ := sj j
    exact ⟨h, a, k, matrix_right_inverse, j, (extend_scalars_submodule_theta_series_lie_algebra j).1 delta_x_expansion_sum, rfl, conjugation_simplification_valuation_matrix_and_height_bound E⟩
  have wf : ∀ b ∈ 𝒢, ∀ h G, e.unit_congruence_pair Λ b.1 h G → ∃ h' ∈ 𝒢, ∃ g, h'.1 = h ∧ G = weight_condition_commute_frobenius p e.H e.μ e.W * g.1 ∧ ι g ∈ 𝒦 ∧
      h'⁻¹ * b * σ h' = (ι g)⁻¹ * π e.μ := by
    rintro b bound_iterated h _ ⟨a, ⟨g, g1, rfl⟩, E⟩
    obtain ⟨h, rfl⟩ := (γ.G_is_in_domain a).1
    obtain ⟨g, rfl⟩ := g1.1.1
    replace E : h⁻¹ * b * σ h = (ι g)⁻¹ * π e.μ := (equivalence_of_matrix_equations (diagonal_matrix_identity e) p0 b h g).1 E
    have : ι g ∈ 𝒢 := by
      convert mul_mem (g_elem e.μ) (inv_mem (mul_mem (mul_mem (𝒢.inv_mem a) bound_iterated) (sc_from_growth _ a))) using 1
      rw [E]; group
    exact ⟨h, a, g, rfl, rfl, (h1 Λ _ e.W (ok _ (by omega)) _ this).1 fun i j => (g.1 i j).2, E⟩
  refine ⟨fun h a => ?_, fun h G a bound_iterated => ?_, fun N h h' G₀ G₀' a w w' sz => ?_⟩
  · obtain ⟨h, a', k, matrix_right_inverse, j, delta_x_expansion_sum, rfl, rfl⟩ := weighted_assignment_eval h a
    obtain ⟨g, g1, E⟩ := def_index_map _ (inv_mem (mul_mem delta_x_expansion_sum matrix_right_inverse))
    refine ⟨j⁻¹.1, 𝒦.inv_mem delta_x_expansion_sum, _, 𝒢.mul_mem a' (axiom_prime_ideal_properties _ (inv_mem delta_x_expansion_sum)), ⟨_, g1, rfl⟩, (equivalence_of_matrix_equations (σ := e.σ.toRingHom) (diagonal_matrix_identity e) p0 _ (h * j⁻¹) g).2 ?_⟩
    show _ * σ _ = (ι g)⁻¹ * π e.μ
    rw [E, map_mul, map_inv]; group
  · obtain ⟨b, rfl⟩ := (γ.G_is_in_domain bound_iterated).1
    obtain ⟨h, a', g, rfl, -, g1, E⟩ := wf b bound_iterated h G a
    exact ⟨a', _, 𝒦.inv_mem g1, 1, one_mem _, by rw [mul_one, ← coe_units_inv]; exact congrArg Units.val E⟩
  obtain ⟨b, bound_iterated, rfl⟩ : ∃ b' ∈ 𝒢, b'.1 = b := let ⟨_, a, _, k, _, j, _, E⟩ := weighted_assignment_eval h a
    ⟨_, mul_mem (mul_mem a (mul_mem (mul_mem (axiom_prime_ideal_properties _ k) (g_elem _)) (sc_from_growth _ (axiom_prime_ideal_properties _ j)))) (inv_mem (sc_from_growth _ a)), E⟩
  obtain ⟨h, a1, g, rfl, rfl, g1, E⟩ := wf b bound_iterated _ _ w
  obtain ⟨h', a2, g', rfl, rfl, g2, E'⟩ := wf b bound_iterated _ _ w'
  have a3 := mul_mem (inv_mem a1) a2
  rw [← coe_units_inv] at sz
  obtain ⟨γ₀, hγ, up⟩ := down_lemma (p := p) (N := N) hι std_basis_exists.transpose_relation (G_is_in_domain γ a3) (γ' := of fun i j => ⟨_, sz i j⟩) rfl
  have A_succ2_E1 : (h⁻¹ * h')⁻¹ * ((ι g)⁻¹ * π e.μ) * σ (h⁻¹ * h') = (ι g')⁻¹ * π e.μ := by rw [← E, ← E', map_mul, map_inv]; group
  obtain ⟨ν, ⟨-, k₁, matrix_right_inverse, k₂, matrix_left_inverse, mu_prime_at_base⟩, -⟩ := h2 Λ _ e.W e.ϖ dvd_map (ok _ (by omega)) _ a3
  obtain ⟨k₁, rfl⟩ := (γ.G_is_in_domain matrix_right_inverse).1
  obtain ⟨k₂, rfl⟩ := (γ.G_is_in_domain matrix_left_inverse).1
  replace mu_prime_at_base : h⁻¹ * h' = k₁ * π ν * k₂ := Units.ext mu_prime_at_base
  obtain ⟨μ', k₀, k, j, -, m₀, mk, three_p_pow_j_pos, E2⟩ := h3 Λ _ e.W e.ϖ dvd_map (ok _ (by omega)) e.μ ν (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁).1 (wt_mu_dot_product_bound e.toapprox_condition_A)
    ⟨_, 𝒦.mul_mem (𝒦.inv_mem matrix_right_inverse) (inv_mem g1), _, (extend_scalars_submodule_theta_series_lie_algebra _).2 matrix_right_inverse, congrArg Units.val (show _ = k₁⁻¹ * (ι g)⁻¹ * π e.μ * σ k₁ by group)⟩
    ⟨_, 𝒦.mul_mem matrix_left_inverse (inv_mem g2), _, 𝒦.inv_mem ((extend_scalars_submodule_theta_series_lie_algebra _).2 matrix_left_inverse), congrArg Units.val
      (show (π ν)⁻¹ * (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁) * π ν = k₂ * (ι g')⁻¹ * π e.μ * (σ k₂)⁻¹ by
        rw [mul_assoc k₂, ← A_succ2_E1, mu_prime_at_base, map_mul, map_mul, log_house_bound_11]; group)⟩
  obtain ⟨k₀, rfl⟩ := (γ.G_is_in_domain m₀.1).1
  obtain ⟨k, rfl⟩ := (γ.G_is_in_domain mk.1).1
  obtain ⟨j, rfl⟩ := (γ.G_is_in_domain three_p_pow_j_pos.1).1
  obtain ⟨k, rfl⟩ := sj k
  obtain ⟨j, rfl⟩ := sj j
  have global_lift_condition : ∀ ν x, diophantine_valuation_approximation.def_null_condition e.H Λ e.W.toSubring e.ϖ ν (σ x).1 → x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 := fun ν x a =>
    ⟨(extend_scalars_submodule_theta_series_lie_algebra _).1 a.1, (extend_scalars_submodule_theta_series_lie_algebra _).1 (by rw [map_mul, map_mul, map_inv, log_house_bound_11]; exact a.2)⟩
  have matrix_entry_bound_conjTranspose : ∀ ν x, x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 → ∃ U : (sq_matrix e.s.N e.K[X])ˣ, matrix_degree_bounded main_result_step_three U.1 ∧ units_map_matrix (evalRingHom 0) U = x ∧
      units_map_matrix (evalRingHom 1) U ∈ bounded_degree_ideal_bounds e.K e.s.N ∧ U ∈ ℒ ∧ (units_map_matrix C (π ν))⁻¹ * U * units_map_matrix C (π ν) ∈ ℒ := fun ν x a => by
    obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ := h4 Λ _ e.W e.ϖ dvd_map.2.1 (ok _ (by omega)) ν x.1 a
    obtain ⟨U, rfl⟩ := (h_tow.G_is_in_domain u4).1
    exact ⟨U, u1, Units.ext double_submodule_via_product, algebraic_group_decomposition.torus_element_is_diagonal triple_product_of_t_minus_one_is_zero, u4, by rw [torus_element_commutes_with_ring_map]; exact h_snd_bound⟩
  replace m₀ : k₀ ∈ 𝒦 ∧ (π ν)⁻¹ * k₀ * π ν ∈ 𝒦 := m₀
  replace mk := global_lift_condition _ _ mk
  replace three_p_pow_j_pos := global_lift_condition _ _ three_p_pow_j_pos
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := matrix_entry_bound_conjTranspose ν (j * k₀)⁻¹ ⟨inv_mem (mul_mem three_p_pow_j_pos.1 m₀.1), by convert inv_mem (mul_mem three_p_pow_j_pos.2 m₀.2) using 1; group⟩
  obtain ⟨V, v1, v2, v3, bound_g_by_beta_J⟩ := matrix_entry_bound_conjTranspose _ _ mk
  have h_valuation_bound_2 : ∀ ν μ, π (ν + μ) = π ν * π μ := fun ν μ => torus_element_additive ν μ _
  rw [h_valuation_bound_2] at mk bound_g_by_beta_J
  obtain ⟨α, α', β, β', G, G', q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness, h_mono_bound_4, bounded_solvability, h_nonneg_product_2⟩ := index_type_constructor hι hσ hp (fun i => e.H.wt i ⬝ᵥ e.μ = 1)
    (u := fun i => (p : e.W) ^ (1 - e.H.wt i ⬝ᵥ e.μ).toNat) (fun i (t : _ = _) => by simp [t])
    (fun i (t : ¬ _ = _) => mt (isUnit_pow_iff (by have := abs_le.1 (wt_mu_dot_product_bound e.toapprox_condition_A i); omega)).1 hp) (diagonal_matrix_identity e) (mvps_hom_factors_through_univariate r.nat_poly_bound_growth_bound_predicates.1.2.2.1 r.nat_poly_bound_growth_bound_predicates.1.2.2.2)
    (weight_condition_and_lattice_diff e.H Λ) 𝒦 (bounded_degree_ideal_bounds e.K e.s.N) ℒ (fun x a => (def_index_map x a).imp fun _ a => a.2)
    (fun x a => (G_map_subring_top (φ := mapRingHom e.W.subtype) (A' := (mapRingHom e.W.subtype).range) (Polynomial.map_injective _ hι)
      (std_basis_exists.map C).tohypothesis_structure_nonzero_weights (fun _ a => a) a).imp fun _ a => ⟨map_weight_support_and_adic_conditions_3 a.1 _, a.2⟩) (fun _ a => a)
    (fun x => G_map_ring_hom (A := e.W.toSubring) (A' := (mapRingHom e.W.subtype).range) C γ.two fun a h => ⟨C ⟨a, h⟩, map_C _⟩)
    (fun x => G_map_ring_hom (A := (mapRingHom e.W.subtype).range) (A' := e.W.toSubring) (evalRingHom 1) h_tow.two
      (by rintro _ ⟨q, rfl⟩; exact Eq.mpr (congrArg (· ∈ e.W.toSubring) (eval_one_map e.W.subtype q)) (q.eval 1).2)) extend_scalars_submodule_theta_series_lie_algebra diagonal_subgroup_stable_under_sigma
    hγ ⟨log_house_bound_11 _, log_house_bound_11 _, log_house_bound_11 _⟩ (by rw [← h_valuation_bound_2, add_comm, h_valuation_bound_2]) ⟨g1, matrix_right_inverse, matrix_left_inverse⟩ m₀ mk three_p_pow_j_pos u4 bound_g_by_beta_J ⟨⟨_, rfl⟩, ⟨_, rfl⟩, triple_product_of_t_minus_one_is_zero, v3⟩ mu_prime_at_base A_succ2_E1 (Units.ext E2) double_submodule_via_product v2 u1 v1
    (map_weight_support_and_adic_conditions_4 (p := p) (H := e.H) (μ := e.μ) (MvPowerSeries.C : e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W))
  refine ⟨G, G', _, ⟨_, _, γ₀, w, w', ?_, ⟨⟨w.2.1, w'.2.1⟩, up, commute_under_fixed_vector hι hσ (diagonal_matrix_identity e) hγ (by simp) A_succ2_E1⟩,
    ⟨_, α, α', β, β', rfl, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, rfl⟩, pointwise_has_witness, h_mono_bound_4⟩, fun i j => is_poly_of_degree_le_iff_coeff_zero.1 ((bounded_solvability i j).mono ?_), fun i j => is_poly_of_degree_le_iff_coeff_zero.1 ((h_nonneg_product_2 i j).mono (by omega))⟩
  · rw [hγ, mul_smul_comm, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, inv_inv]
  · rw [add_mul, add_mul (_ * main_result_step_three)]
    exact le_add_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pp.pos) _)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
