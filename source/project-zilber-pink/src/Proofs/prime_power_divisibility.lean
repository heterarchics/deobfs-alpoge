import Proofs.orbit_index_separation_bound
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open L (parabolic_automorphism_structure)
section h_section_32
variable {Γ : Type} [Group Γ]
end h_section_32
section section_start_29
open Matrix
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
end section_start_29
section h_section_77
open Matrix
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
end h_section_77
section section_name_20
open Matrix
theorem prime_power_divisibility_bound_weight_decomposition_proximity [fast_growing_bounds_algebraic.T.Sc] (h_axiom_set : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem) (c : ℕ) : fast_growing_bounds_algebraic.T.root_system_parameters (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds c) (fast_growing_bounds_algebraic.T.tower_10_pow_100 1) fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds fun shifted_distance_log_sum_bound : ℕ => ∀ (n : ℕ) (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : degree_bound_transfer n l) (d : bounded_valuation_data L l c a β B δ w t), B → shift_le_out (p_adic_val l) ((l : ℝ) ^ (2 * a + shifted_distance_log_sum_bound * β)) t := by
  obtain ⟨shifted_distance_log_sum_bound, hG⟩ := h_axiom_set c
  refine ⟨shifted_distance_log_sum_bound, fun n L l _ a β B δ w t d hB => ?_⟩
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have norm_inv_two_complex_le_one : 2 ≤ c := by have := d.ok.1.1; omega
  have holo_deriv_eq := hG n L ℚ_[l] (p_adic_val l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : bounded_representation_data L 2 d.x := d.ty.1.level_c_preservation.2.1
  have hxc : bounded_representation_data L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) d.x := d.extract_witness_from_existential_bounded_field_degree_framework.1 d.x (by simp)
  choose π _ h_lift_injective hπ using fun i : ℤ => holo_deriv_eq d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound := by positivity
  have r_nonneg : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + shifted_distance_log_sum_bound * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound := by
    rw [← pow_mul, ← pow_add, mul_comm β shifted_distance_log_sum_bound]
  rw [d.tt.2.1 hB, e2]
  refine ⟨bounded_matrix_product L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ h_lift_injective r_nonneg hB0,
    bounded_matrix_product L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ h_lift_injective r_nonneg hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ l_ne_one (by push_cast; nlinarith)
  · intro i y hy
    exact inverse_eigenvalue (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ l_ne_one (by push_cast; nlinarith)
end section_name_20
section section_name_19
open Matrix
end section_name_19
section section_scope_14
variable {Γ : Type} [Group Γ]
end section_scope_14
section section_ctx_2
variable {Γ : Type} [Group Γ]
end section_ctx_2
section section_name_99
open Matrix
variable {n : ℕ} {l : ℕ} [Fact l.Prime]
end section_name_99
section h_section_72
open Matrix
theorem composite_result_from_step_properties [fast_growing_bounds_algebraic.T.Sc] (h_diophantine_existence : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.step_5_property) (h_inversion_conjugacy : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.inversion_conjugacy) (congruence_under_p : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.congruence_under_P) (transcendence_bounded_freeness_2 : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.galois_orbit_coverage) (h_proximity_decomp : relative_index_conjugation_identity_weight_decomposition_proximity_3) (prop_chain_b : finite_covering_gl_condition_weight_decomposition_proximity_2)
    (h_unipotent_surj : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) (h_axiom_set : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.existence_of_ideals_IJ := by
  intro c
  obtain ⟨complex_valued_graded, hD⟩ := h_diophantine_existence c
  obtain ⟨pair_zmod_function_space, hT⟩ := h_inversion_conjugacy c
  obtain ⟨matrix_entrywise_bounded_analytic, hM⟩ := congruence_under_p c
  obtain ⟨all_germs_degenerate, hS⟩ := transcendence_bounded_freeness_2 c
  obtain ⟨extend_graph_with_multiplicities, hE⟩ := h_unipotent_surj c
  obtain ⟨shifted_distance_log_sum_bound, hG⟩ := prime_power_divisibility_bound_weight_decomposition_proximity h_axiom_set c
  refine ⟨max (max complex_valued_graded pair_zmod_function_space) (max (max matrix_entrywise_bounded_analytic all_germs_degenerate) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, twisted_period_cond⟩, ⟨h_span_insert, hCS⟩, spectrum_map_comp_3⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨ht_result_2, hT'⟩ := hT C twisted_period_cond
  obtain ⟨h_witness_99, hM'⟩ := hM C h_span_insert
  obtain ⟨hs_result_2, hS'⟩ := hS C hCS
  refine ⟨shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have ring_equiv_mul_div_identity : l.Prime := Fact.out
  have h_lam_pos : 0 < l := ring_equiv_mul_div_identity.pos
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast ring_equiv_mul_div_identity.one_lt.le
  have hβ := l_eq_three_implies_beta_positive L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set h_subgroup := base_case_prop L l ⊓ monotone_sub {δ.1, w.1} with h_val_bound_def
  set definable_by_bounded_degree_polynomials := G L ℚ_[l] ⊓ monotone_sub {δ.1, w.1} with h_definable_set
  have t_le_z : t ∈ definable_by_bounded_degree_polynomials := d.tt.1
  have g_le_t : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 t_le_z).1
  obtain ⟨first_component_8, s, evaluation_property_2, hst⟩ := hT' n L l a β B δ w t d hB
  have implies_euclidean_plane := (hE n L ℚ_[l] (p_adic_val l) ((l : ℝ) ^ β) d.ok.1).2.1
  have product_valuation_bound_relation_valuation_construction := hG n L l a β B δ w t d hB
  have h_le_definable : h_subgroup ≤ definable_by_bounded_degree_polynomials := fun g hg =>
    Subgroup.mem_inf.2 ⟨(member_properties_weight_decomposition_proximity L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have h_inf_le_left : h_subgroup ≤ base_case_prop L l := inf_le_left
  have h_val_bound : ∀ g ∈ base_case_prop L l, g ∈ definable_by_bounded_degree_polynomials → g ∈ h_subgroup := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have pc_le_k_prime := P_C_le_K_prime d C spectrum_map_comp_3
  have d_valuation_bound : d.P C ≤ base_case_prop L l := pc_le_k_prime.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (member_properties_weight_decomposition_proximity L (d_valuation_bound hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ monotone_sub {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact centralizer_subset_antitone (by simp) h5
  have h_triple_in_g : ∀ x y z : degree_bound_transfer n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ definable_by_bounded_degree_polynomials, h_subgroup.relIndex (h_subgroup.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := element_satisfies_boundedness z
    obtain ⟨s', _, hs'⟩ := finite_cover_of_bounded_elements prop_chain_b L (2 * N) β hβ
    refine (relative_index_bounded_by_cover h_subgroup (base_case_prop L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨h_alg_map_mem, i_two_ge_one, inv_gamma_mul_eq_one⟩ := member_properties_weight_decomposition_proximity L (h_inf_le_left hk)
      have witness_exists_3 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (h_triple_in_g _ _ _ witness_exists_3 h_alg_map_mem ((G L ℚ_[l]).inv_mem witness_exists_3)) (conjugation_doubles_exponent hN i_two_ge_one inv_gamma_mul_eq_one)
    · intro g hg g' hg' h3
      have hle := conj_stays_in_ambient_subgroup definable_by_bounded_degree_polynomials h_subgroup h_le_definable hz
      exact h_val_bound _ h3 (definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.inv_mem (hle hg)) (hle hg'))
  have v_le_bound_expr := conjugate_q_in_K_prime d hB C spectrum_map_comp_3
  obtain ⟨sY, _, hsY⟩ := finite_cover_of_bounded_elements prop_chain_b L (2 * (2 * a + shifted_distance_log_sum_bound * β)) β hβ
  have sum_log_bound : {y : degree_bound_transfer n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') = y}.Finite := by
    refine (finite_set_covered_by_finset_is_finite _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ base_case_prop L l then
      ((h.choose * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') else ((1 : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨h_alg_map_mem, i_two_ge_one, inv_gamma_mul_eq_one⟩ := member_properties_weight_decomposition_proximity L (d_valuation_bound hk)
    have hb : shift_le_out (p_adic_val l) ((l : ℝ) ^ (2 * (2 * a + shifted_distance_log_sum_bound * β))) (t⁻¹ * k * t) := by
      have := conjugation_doubles_exponent (boundedness_invariant_under_inverse product_valuation_bound_relation_valuation_construction) i_two_ge_one inv_gamma_mul_eq_one
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (h_triple_in_g _ _ _ ((G L ℚ_[l]).inv_mem g_le_t) h_alg_map_mem g_le_t) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ base_case_prop L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨transition_matrix_existence, t_pow_bound_2⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine v_le_bound_expr _ ((d.P C).mul_mem ((d.P C).inv_mem transition_matrix_existence) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (base_case_prop L l).mul_mem ((base_case_prop L l).inv_mem t_pow_bound_2) h3
  obtain ⟨s0, const_coeff_eq, hs0⟩ := prop_chain_b n L l 0 (C * β)
  let bracket_mul_vec_commute_phi : degree_bound_transfer n l → degree_bound_transfer n l := fun a' =>
    if h : ∃ m ∈ h_subgroup, a'⁻¹ * m ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let existence_bound_nat_param := (s0.filter (fun a' => ∃ m ∈ h_subgroup, a'⁻¹ * m ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹)).image bracket_mul_vec_commute_phi
  have h_card_le_bound_2 : existence_bound_nat_param.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans const_coeff_eq
  have h_matroid_closure : ∀ a' ∈ existence_bound_nat_param, a' ∈ h_subgroup := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [bracket_mul_vec_commute_phi, dif_pos hb']
    exact hb'.choose_spec.1
  have h_coverage_by_main_chain : ∀ m ∈ h_subgroup, ∃ a' ∈ existence_bound_nat_param, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨subgroup_index_finite, i_two_ge_one, inv_gamma_mul_eq_one⟩ := member_properties_weight_decomposition_proximity L (h_inf_le_left hm)
    obtain ⟨b, hb, main_result_assembled_ultrametric_germ_davenport⟩ := hs0 m subgroup_index_finite ⟨by simpa using i_two_ge_one, by simpa using inv_gamma_mul_eq_one⟩
    have hex : ∃ m ∈ h_subgroup, b⁻¹ * m ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, main_result_assembled_ultrametric_germ_davenport⟩
    refine ⟨bracket_mul_vec_commute_phi b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [bracket_mul_vec_commute_phi, dif_pos hex]
    obtain ⟨hm0, h_choose_spec⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ h_subgroup := h_subgroup.mul_mem (h_subgroup.inv_mem hm0) hm
    have h_ker_finrank_eq : hex.choose⁻¹ * m ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (bounded_kernel_set L (p_adic_val l) _).mul_mem ((bounded_kernel_set L (p_adic_val l) _).inv_mem h_choose_spec) main_result_assembled_ultrametric_germ_davenport
    exact k_in_P_C d hB C _ (h_inf_le_left hmem) (Subgroup.mem_inf.1 hmem).2 h_ker_finrank_eq
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (degree_bound_transfer n l ⧸ d.K'), T.card ≤ l ^ ((2 * (h_witness_99 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ base_case_prop L l) →
        ((k * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, finite_cover_witness, hs1⟩ := finite_cover_of_bounded_elements prop_chain_b L (h_witness_99 * β) β hβ
    let F : degree_bound_transfer n l → degree_bound_transfer n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ base_case_prop L l then
        ((h.choose * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') else ((1 : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans finite_cover_witness, ?_⟩
    rintro k hk ⟨g, hg, independent_on_Z, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have pg_property := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := h_triple_in_g _ _ _ ((G L ℚ_[l]).inv_mem pg_property) hg pg_property
    have upper_tail_sup_bound : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : degree_bound_transfer n l) : sq_matrix n ℚ_[l]), independent_on_Z,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h_g3_fixed : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ base_case_prop L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' upper_tail_sup_bound h_g3_fixed
    have h_left_inverse : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := h_triple_in_g _ _ _ ((G L ℚ_[l]).inv_mem g_le_t) (hPG _ hq) g_le_t
    obtain ⟨a', ha', h4⟩ := hs1 _ h_left_inverse homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ base_case_prop L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨transition_matrix_existence, h_bound_78⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine v_le_bound_expr _ ((d.P C).mul_mem ((d.P C).inv_mem transition_matrix_existence) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (base_case_prop L l).mul_mem ((base_case_prop L l).inv_mem h_bound_78) h4
  have h_decreasing_seq_3 : ∀ u, submodule_extension_structure L (p_adic_val l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (hs_result_2 * β) * (base_case_prop L l).relIndex (definable_by_bounded_degree_polynomials ⊓ MulAction.stabilizer (degree_bound_transfer n l) ((u * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')) ∧
      (h_subgroup.map (MulAut.conj t).toMonoidHom).relIndex
        (definable_by_bounded_degree_polynomials ⊓ MulAction.stabilizer (degree_bound_transfer n l) ((u * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')) ≤ l ^ ((2 * (hs_result_2 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨ad_mul_stays_in_subspace_general, d_j_b_maps_join_SS_to_join_SS⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨ad_mul_stays_in_subspace_general, ?_⟩
    obtain ⟨s2, s2_bound, pfaffian_as_determinant_of_submatrix⟩ := finite_cover_of_bounded_elements prop_chain_b L (hs_result_2 * β) β hβ
    refine ((relative_index_bounded_by_cover (h_subgroup.map (MulAut.conj t).toMonoidHom) ((base_case_prop L l).map (MulAut.conj t).toMonoidHom)
      (definable_by_bounded_degree_polynomials ⊓ MulAction.stabilizer (degree_bound_transfer n l) ((u * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans s2_bound)
    · intro g hg
      have h_u_mem_2 : g ∈ definable_by_bounded_degree_polynomials := (Subgroup.mem_inf.1 hg).1
      have h_g_dominates : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_u_mem_2).1
      obtain ⟨a', ha', h4⟩ := pfaffian_as_determinant_of_submatrix _ (h_triple_in_g _ _ _ ((G L ℚ_[l]).inv_mem g_le_t) h_g_dominates g_le_t) (d_j_b_maps_join_SS_to_join_SS g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, h_k_le_g⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h_k_le_g
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← h_k_le_g]; group
      have h_k_z_eq : k ∈ definable_by_bounded_degree_polynomials := by
        rw [hk']
        exact definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.inv_mem t_le_z)
          (definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) t_le_z
      refine Subgroup.mem_map.2 ⟨k, h_val_bound k hk h_k_z_eq, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact h_k_le_g
  have exists_integer_valued_element_sharing_kernel : ∀ k ∈ d.P C, ∃ g ∈ unipotent_radical_subgroup L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (unipotent_radical_subgroup L ℚ_[l]).mul_mem first_component_8
      (conjugation_preserves_special_group L implies_euclidean_plane k (G_element_satisfies L (hPG k hk)) _ ((unipotent_radical_subgroup L ℚ_[l]).inv_mem first_component_8)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact pc_le_k_prime hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ base_case_prop L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ base_case_prop L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ base_case_prop L l := by
    rintro k _ k' _ ⟨g, hg, independent_on_Z, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [independent_on_Z]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (base_case_prop L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') = ((k' * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ base_case_prop L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, main_implication_13, fiber_count_indexed⟩ := main_counting_bound_weight_decomposition_proximity d.K' (base_case_prop L l) definable_by_bounded_degree_polynomials h_subgroup (d.P C) (unipotent_radical_subgroup L ℚ_[l]) t
    (fun u => submodule_extension_structure L (p_adic_val l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ base_case_prop L l)
    (l ^ a) (l ^ (hs_result_2 * β)) (l ^ ((2 * (hs_result_2 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (h_witness_99 * β) + β) * n ^ 2))
    (pow_pos h_lam_pos a) inf_le_left pc_le_k_prime t_le_z h_inf_le_left h_le_definable h_val_bound
    (hD' n L l a β B δ w t d)
    (fun u hu => hu_implies_membership_in_special_group L (p_adic_val l) hu)
    (fun m hm g hg => conjugation_preserves_special_group L implies_euclidean_plane m (G_element_satisfies L (member_properties_weight_decomposition_proximity L (h_inf_le_left hm)).1) g hg)
    h_decreasing_seq_3
    (fun S' h_conj h1 h2 => relIndex_conjugation_product_formula h_proximity_decomp definable_by_bounded_degree_polynomials h_subgroup S' t s t_le_z evaluation_property_2 hst h_le_definable h_conj hcomm h1 h2)
    sum_log_bound.toFinset (fun y => sum_log_bound.mem_toFinset)
    existence_bound_nat_param h_card_le_bound_2 h_matroid_closure h_coverage_by_main_chain
    hrefl hsymm hsep hN1 exists_integer_valued_element_sharing_kernel
  have h_obtained_16 : shifted_distance_log_sum_bound ≤ shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, d_valuation_bound, l_pow_m_inv_le_K_prime d _ (by omega), g_le_t,
    boundedness_monotone_in_bound_weight_decomposition_proximity product_valuation_bound_relation_valuation_construction (pow_le_pow_right₀ l_ne_one (Nat.add_le_add_left (Nat.mul_le_mul h_obtained_16 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(main_implication_13 k hk).1, (main_implication_13 k hk).2.1,
      fun k' hk' g hg independent_on_Z h3 => (main_implication_13 k hk).2.2 k' hk' ⟨g, hg, independent_on_Z, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (hs_result_2 * β) + β) * n ^ 2 ≤ (2 * hs_result_2 + 1) * c ^ 2 * β := by
    calc (2 * (hs_result_2 * β) + β) * n ^ 2 = ((2 * hs_result_2 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * hs_result_2 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * hs_result_2 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (h_witness_99 * β) + β) * n ^ 2 ≤ (2 * h_witness_99 + 1) * c ^ 2 * β := by
    calc (2 * (h_witness_99 * β) + β) * n ^ 2 = ((2 * h_witness_99 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_witness_99 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_witness_99 + 1) * c ^ 2 * β := by ring
  have exp_nilpotent_intertiner : hs_result_2 * β + (2 * (hs_result_2 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (h_witness_99 * β) + β) * n ^ 2 ≤
      (shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2) * β := by
    have e : (shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2) * β =
        shifted_distance_log_sum_bound * β + (hs_result_2 * β + (2 * hs_result_2 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * h_witness_99 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have house_pow_le_pow_house : l ^ (hs_result_2 * β) * l ^ ((2 * (hs_result_2 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (h_witness_99 * β) + β) * n ^ 2) ≤
      l ^ ((shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right h_lam_pos exp_nilpotent_intertiner
  calc V.card * l ^ a ≤ l ^ (hs_result_2 * β) * l ^ ((2 * (hs_result_2 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (h_witness_99 * β) + β) * n ^ 2) * S.card := fiber_count_indexed
    _ ≤ _ := Nat.mul_le_mul_right _ house_pow_le_pow_house
end h_section_72
end almost_complex_lattice_automorphic.weight_decomposition_proximity
