import Proofs.gauss_sum_multiplicativity
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.R
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym main_result_3_2 transcendence_flatness_framework product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action upper_to_real_block)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (IC over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence lattice_reindexing_linear_maps T_structure)
variable {g M m n : ℕ}

theorem asymptotic_condition_implies (sum_type_cardinality_bound : inductive_hypothesis) (term_mul : diophantine_approximation_property_matrix_quadratic_form_bounds_3) {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (lv : filtration_pair g M 𝒯) {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} (hT : T ∈ 𝒯)
    (hc : T.card = 4 ^ g) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {β : ℂ → upper_triangle_function g} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ᶠ t : ℝ in atTop, sym (β (t * I)) ∈ symm_implies g ∧ rational_theta_series M (sym (β (t * I))) c₀ ≠ 0 ∧
      (∀ c, ‖boltzmann_factor M c₀ (sym (β (t * I))) c‖ ≤ B) ∧ ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ T, boltzmann_factor M c₀ (sym (β (t * I))) c = 1) :
    grid_or_option_type β := by
  obtain ⟨c, C, -, H⟩ := term_mul g M 𝒯 lv
  have hp : 1 ≤ B ^ 4 ^ g * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hB
  refine ⟨C * (1 + Real.log (B ^ 4 ^ g * B)), (h.mono fun t ⟨h1, h2, h3, x, h4, h5⟩ => ?_).frequently⟩
  obtain ⟨γ, -, -, e⟩ := H _ h1 T hT _ (Real.log_nonneg hp) (by
    generalize sym (β (t * I)) = τ at *
    have a1 : ‖rational_theta_series M τ‖ ≤ B * ‖rational_theta_series M τ c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      have := h3 c
      rwa [boltzmann_factor, norm_div, div_le_iff₀ (norm_pos_iff.2 h2)] at this
    have a2 : ‖rational_theta_series M τ c₀‖ ^ 4 ^ g ≤ B * ‖chi_extended M T τ‖ := by
      simp only [boltzmann_factor, Finset.prod_div_distrib, Finset.prod_const, hc] at h5
      rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h5
      rw [← norm_pow, ← h5, norm_mul]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 _).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left a2 (by positivity))
  refine ⟨γ, fun i j => ?_⟩
  rw [upper_to_real_block, extend_action, sym_is_symm_inv (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation sum_type_cardinality_bound γ h1).1.1]; exact e i j
theorem limit_of_nonvanishing_sym (theta_norm_determinant_power_holds_unconditionally : analytic_on_symmetric_domain_number_theoretic_transfer) {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} {c' : ℝ} (indexing_structure : Base g M c' 𝒯) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M}
    {β : ℂ → upper_triangle_function g} {b : upper_triangle_function g} (hb : structure_good_function β b) {x : ℝ → extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ} {a : extended_index_type_sieve_bilinear_intersection_axioms g M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c)))
    (h : ∀ᶠ t : ℝ in atTop, rational_theta_series M (sym (β (t * I))) c₀ ≠ 0 ∧ ∀ c, x t c = boltzmann_factor M c₀ (sym (β (t * I))) c) :
    rational_theta_series M (sym b) c₀ ≠ 0 ∧ ∀ c, rational_theta_series M (sym b) c = rational_theta_series M (sym b) c₀ * a c := by
  have h1 : ∀ c, rational_theta_series M (sym b) c = rational_theta_series M (sym b) c₀ * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (sym_tendsto_eval theta_norm_determinant_power_holds_unconditionally hb _) ((sym_tendsto_eval theta_norm_determinant_power_holds_unconditionally hb _).mul (hx c)) (h.mono fun t ht => by
      change rational_theta_series M _ c = rational_theta_series M _ c₀ * x t c
      rw [ht.2, boltzmann_factor, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨T, hT, e⟩ := indexing_structure.chi_extended _ hb.1
  obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [indexing_structure.card T hT]; positivity)
  exact Finset.prod_ne_zero_iff.1 e i hi (by rw [h1, h0, zero_mul])
theorem existence_of_equivariant_element (sum_type_cardinality_bound : inductive_hypothesis) {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} {c' : ℝ} (indexing_structure : Base g M c' 𝒯) {τ τ' : valuation_ring_structure g}
    (h : τ ∈ symm_implies g) (h' : τ' ∈ symm_implies g) (e : sieve_parameter_conditions (rational_theta_series M τ) (rational_theta_series M τ')) :
    ∃ κ ∈ stab_u g M, approx_mod_integer (2 * M) κ.1 1 ∧ τ' = H_det_one κ.1 τ := by
  obtain ⟨γ, hγ, e⟩ := indexing_structure.sep _ h _ h' e
  rcases indexing_structure.poly_congruent_mod_uniformizer_implies_divisibility γ hγ with c | c
  · exact ⟨γ, hγ, c, e⟩
  let ε : multiplicative_submultiplicative g := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : int_to_rat_matrix ε.1 = -1 := by ext i j; simp [ε, int_to_rat_matrix, one_apply]
  have a : ∀ x, mobius_transform_matrix_quadratic_form_bounds (int_to_rat_matrix ε.1) x = x := fun x => by rw [q]; exact ((sum_type_cardinality_bound g).2.2.1 x).2
  refine ⟨γ * ε, mul_mem hγ (Subgroup.subset_closure fun x _ => ⟨1, one_ne_zero, by rw [(sum_type_cardinality_bound g).1, a, one_smul]⟩),
    torus_fourier_theta_series.congruent_mod_iff_zmod_eq.2 ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, torus_fourier_theta_series.congruent_mod_iff_zmod_eq.1 c, ← map_mul]; simp [ε]
  · rw [e, (sum_type_cardinality_bound g).1, (sum_type_cardinality_bound g).1, Submonoid.coe_mul, torus_fourier_theta_series.int_to_rat_mul,
      (((sum_type_cardinality_bound g).2.2.2 _ ((sum_type_cardinality_bound g).2.1 ε).1).2 τ h).2.2 _ ((sum_type_cardinality_bound g).2.1 γ).1, a]

theorem limsup_ratio (sum_type_cardinality_bound : inductive_hypothesis) (H : transcendence_basis_derivation_transfer) (theta_norm_determinant_power_holds_unconditionally : analytic_on_symmetric_domain_number_theoretic_transfer) (term_mul : diophantine_approximation_property_matrix_quadratic_form_bounds_3) (pu : analytic_growth_rate_existence) (single_element : transcendence_basis_coefficient_relations) : pair_containment_implies := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ r y k β affine_transform R D C P i ⟨s, hs, hz⟩
  have hξ : ∀ i, ξ i ∈ integral_closure_with_rationals T := fun i => mem_of_int_mul D.mod.pos (D.mod.hs i).1
  choose a ha using fun j => pred_tendsto_exists pu ((single_element g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y _ D.mod.basis hξ C (P.single_element i)).1 j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (decay_positive_tendsto_zero hz hs)
  have pt : ∀ᶠ x : ℝ in atTop, tale_point_data I c₀ (analytic_one (β i (x * Complex.I))) (two_nat_definable (β i (x * Complex.I))) (β i (x * Complex.I)).2 ∧
      Is I X (β i (x * Complex.I)).2 t := (pigeonhole_large_coordinate.eventually eventually_in_set_gauss_sum_identities).mono fun x hx => by
    obtain ⟨a1, φ, -, a2⟩ := C.matrix_factorization_consequence _ ((P.single_element i).2 _ hx)
    exact ⟨a1, (funext a2 : (β i (x * Complex.I)).2 = _) ▸ is_relation_preserved_under_ring_hom φ hξ D.ty⟩
  obtain ⟨pow_k_eq_16, ⟨𝒯, fin_prod_embedding, hq⟩, -⟩ := lv
  have ⟨hM, h4, _, c', _, _, _, _, _, _, indexing_structure⟩ := fin_prod_embedding
  have r1 : ∀ b, structure_good_function (fun u => extract_bool_block false (β i u).1) b → _ := fun b hb =>
    limit_of_nonvanishing_sym theta_norm_determinant_power_holds_unconditionally indexing_structure hb (fun c => ha (I.u c)) (pt.mono fun x hx => ⟨hx.1.2.2.1, fun c => (hx.1.2.2.2.2.2 c).1⟩)
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine ⟨fun _ => ?_, by simp⟩
    have mollified_bound : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have hB : 1 ≤ ‖a‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨b, hb⟩ := P.lim i false (P.one_point_determinant_nonzero i false (asymptotic_condition_implies sum_type_cardinality_bound term_mul fin_prod_embedding ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and mollified_bound).mono fun x ⟨⟨⟨p1, _, p2, _, _, main_composite_result_height_bounds⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (main_composite_result_height_bounds c).1 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (main_composite_result_height_bounds c).1.symm)).trans q.2.1⟩)))
    obtain ⟨b', hb'⟩ := P.lim i true (P.one_point_determinant_nonzero i true (asymptotic_condition_implies sum_type_cardinality_bound term_mul fin_prod_embedding ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and mollified_bound).mono fun x ⟨⟨⟨_, p1, _, p2, _, main_composite_result_height_bounds⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (main_composite_result_height_bounds c).2 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (main_composite_result_height_bounds c).2.symm)).trans q.2.2.1⟩)))
    obtain ⟨e1, e2⟩ := r1 b hb
    obtain ⟨f1, f2⟩ := limit_of_nonvanishing_sym theta_norm_determinant_power_holds_unconditionally indexing_structure hb' (fun c => ha (I.u' c))
      (pt.mono fun x hx => ⟨hx.1.2.2.2.1, fun c => (hx.1.2.2.2.2.2 c).2⟩)
    have phi_preserves_sum_condition : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (pt.mono fun x hx => hx.2.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := existence_of_equivariant_element sum_type_cardinality_bound indexing_structure hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, phi_preserves_sum_condition, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    refine ⟨κ, nat_index_eq, torus_fourier_theta_series.analytic_group_data.val_aeval_dvd pair_two_eq_add (Nat.mul_dvd_mul_left 2 pow_k_eq_16), b, e1, hb, ?_⟩
    rwa [extend_action, ← pair_three_eq_mul, sym_inv_x]
  · refine ⟨by simp, fun _ h1 => ?_⟩
    obtain ⟨b, hb⟩ := P.lim i false h1
    obtain ⟨-, one_le_I1, -, -, -, -, -, -, b₀, hb₀⟩ := D.ty
    obtain ⟨S₁, nz⟩ := gauss_sum_multiplicative_and_nonvanishing H one_pos hb.1
    obtain ⟨w, hw⟩ := nz b₀
    obtain ⟨c, b₁, k, e, hc⟩ := exists_decomposition_with_divisibility hM h4 (b₀ + (2 * ((1 : ℕ) : ℤ)) • w)
    obtain ⟨j, hj⟩ := shifted_function_scales_by_root_of_unity S₁ b₁ k
    have e0 : a (I.u c) = 0 := by
      by_cases morphism_evaluation_at_points : c ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds
          (pt.mono fun x hx => hx.2.2.2.2.2.2.1 c morphism_evaluation_at_points)
      have h0 := (hb₀ c fun x => ⟨w x - 2 * k x, by
        have := congrFun e x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at this
        linear_combination hc x - M * this⟩).resolve_left morphism_evaluation_at_points
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).pow (o c₁)) (((ha I.z).pow (o c)).mul (ha (I.ρ c)))
        (pt.mono fun x hx => (hx.2.2.2.2.2.2.2.1 c morphism_evaluation_at_points).1)
      rwa [z0, zero_pow h0.ne', zero_mul, pow_eq_zero_iff one_le_I1.ne'] at this
    rw [gauss_sum_identity_gauss_sum_identities hM one_pos hc, (r1 b hb).2 c, e0, mul_zero, mul_zero, ← e] at hj
    exact hw (by simpa using hj)

end matrix_quadratic_form_bounds.number_theoretic_transfer.R
