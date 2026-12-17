import Proofs.valuation_order_scaling
import Proofs.lie_algebra_group_action
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (iff_analytic_integral pred_tendsto_exists decay_positive_tendsto_zero imaginary_axis_tendsto_imag eventually_in_set_gauss_sum_identities)

theorem compact_set_uniform_bound_on_functional (l : symplectic_orbit_axioms_bundle) {K : Set (triplet_structure (g + r))} (h : K ⊆ extended_siegel_domain g r) (hK : IsCompact K) : ∃ B, ∀ T ∈ K, shift_le_out B (to_onnf_abbrev T) := by
  have c1 : ∀ a j, Continuous fun T : triplet_structure (g + r) => extract_row_from_torus T a j := by
    rintro (a | a) j
    exacts [continuous_apply_apply a j, continuous_const]
  have c2 : Continuous (lifted_char_poly_eval (g := g) (r := r)) := continuous_matrix (by
    rintro a (j | j)
    · exact c1 a j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [lifted_char_poly_eval, fromCols_apply_inr, of_apply, Fin.addCases_left]; exact (c1 _ _).star
      · simp only [lifted_char_poly_eval, fromCols_apply_inr, of_apply, Fin.addCases_right]; exact continuous_const)
  have abs_le_one_cases : ContinuousOn (to_onnf_abbrev (g := g) (r := r)) K := fun T hT => ((c2.continuousAt.mul continuousAt_const).mul
    (ContinuousAt.comp (f := lifted_char_poly_eval) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (l.complex_conjugation_axioms_2 g r T (h hT)).1)) c2.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (E := fin_g_coproduct (g + r) → fin_g_coproduct (g + r) → ℂ) (f := fun T => to_onnf_abbrev T) abs_le_one_cases
  exact ⟨B, fun T hT i j => ((norm_le_pi_norm (to_onnf_abbrev T i) j).trans
    (norm_le_pi_norm (G := fun _ => fin_g_coproduct (g + r) → ℂ) (to_onnf_abbrev T) i)).trans (hB T hT)⟩
theorem asymptotic_nonvanishing_and_root_of_unity (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (hq : ∀ U, U ∈ 𝒯 ↔ covering_set_property U)
    {U : Finset (coefficient_sum_type g r M)} (hU : is_valid_cover U) {c₀ : separating_model_data g M} {β : ℂ → triplet_structure (g + r)} {B : ℝ}
    (h : ∀ᶠ t : ℝ in atTop, β (t * I) ∈ extended_siegel_domain g r ∧ (∀ c, ‖F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) (β (t * I)) c‖ ≤ B) ∧
      ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ U, F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) (β (t * I)) c = 1) : bounded_growth_condition_height_bounds_and_theta_series_approximation β := by
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := graded_alg_hom_iterated.proper (closedBall 0 B ∩ {x | 1 ≤ B * ‖∏ c ∈ U, x c‖})
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun x hx => by
      have : ∀ c ∈ U, x c ≠ 0 := Finset.prod_ne_zero_iff.1 fun e => by
        have := hx.2
        rw [Set.mem_setOf_eq, e, norm_zero, mul_zero] at this
        linarith
      obtain ⟨⟨U₀, u1, double_submodule_via_product⟩, triple_product_of_t_minus_one_is_zero⟩ := hU
      exact ⟨⟨U₀, (hq _).2 u1, Finset.prod_ne_zero_iff.2 fun c hc => this _ (double_submodule_via_product c hc)⟩,
        fun o => (triple_product_of_t_minus_one_is_zero o).imp fun c hc => this _ hc⟩
  obtain ⟨B', hB⟩ := compact_set_uniform_bound_on_functional l matrix_right_inverse matrix_left_inverse
  refine ⟨B', (h.mono fun t ⟨h1, h2, x, h3, h4⟩ => ?_).frequently⟩
  have e : (theta_series_lie_algebra.co M (β (t * I)) (none, c₀))⁻¹ • theta_series_lie_algebra.co M (β (t * I)) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) (β (t * I)) :=
    funext fun c => (div_eq_inv_mul _ _).symm
  obtain ⟨γ, g1, T', g2, eta2_over_eta3_cubed⟩ := unit_shift_lemma _ h1 (theta_series_lie_algebra.co M (β (t * I)) (none, c₀))⁻¹ (by
    rw [e]
    exact ⟨mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h3)).2 h2), by
      rw [Set.mem_setOf_eq, ← norm_one (α := ℂ), ← h4, norm_mul]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)⟩)
  refine ⟨γ⁻¹, units_inv l (bounded_element_satisfies_condition l g1), ?_⟩
  rw [eta2_over_eta3_cubed, action_inv_right dominates_via l (bounded_element_satisfies_condition l g1) (matrix_right_inverse g2)]
  exact hB _ g2
theorem tendsto_evaluation_functional (bound_iterated : germ_valuation_axioms) {β : ℂ → triplet_structure (g + r)} {b : triplet_structure (g + r)} (h : has_limit_in_set β b) (y : fin_g_coproduct (g + r) → ℚ) :
    Tendsto (fun t : ℝ => filtration_matroid (β (t * I)) y) atTop (𝓝 (filtration_matroid b y)) :=
  (((bound_iterated g r).1 _ h.1).2.2.1 y).continuousAt.tendsto.comp h.2
theorem coefficient_ratio_limit (bound_iterated : germ_valuation_axioms) {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {c₀ : separating_model_data g M} {β : ℂ → triplet_structure (g + r)}
    {b : triplet_structure (g + r)} (hb : has_limit_in_set β b) {x : ℝ → coefficient_sum_type g r M → ℂ} {a : coefficient_sum_type g r M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c))) (h : ∀ᶠ t : ℝ in atTop, theta_series_lie_algebra.co M (β (t * I)) (none, c₀) ≠ 0 ∧
      ∀ c, x t c = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) (β (t * I)) c) :
    theta_series_lie_algebra.co M b (none, c₀) ≠ 0 ∧ ∀ c, theta_series_lie_algebra.co M b c = theta_series_lie_algebra.co M b (none, c₀) * a c := by
  have h1 : ∀ c, theta_series_lie_algebra.co M b c = theta_series_lie_algebra.co M b (none, c₀) * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_evaluation_functional bound_iterated hb _) ((tendsto_evaluation_functional bound_iterated hb _).mul (hx c)) (h.mono fun t ht => by
      change theta_series_lie_algebra.co M _ c = theta_series_lie_algebra.co M _ (none, c₀) * x t c
      rw [ht.2, F.proportional_entries_from, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨c, hc⟩ := (graded_alg_hom_iterated.off _ hb.1).2 none
  exact hc (by rw [h1, h0, zero_mul])
theorem equivalent_elements_related_by_group_action (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (h_size_bound : 64 ∣ M) {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {T T' : triplet_structure (g + r)}
    (h : T ∈ extended_siegel_domain g r) (h' : T' ∈ extended_siegel_domain g r) (e : valid_params_probabilistic_independence_bounds (theta_series_lie_algebra.co M T) (theta_series_lie_algebra.co M T')) : ∃ κ, good_tuple_structure_polynomial_representation_and_determinant_solvers M κ ∧ T' = multiplicative_action_instance κ.1 T := by
  obtain ⟨γ, hγ, e⟩ := graded_alg_hom_iterated.sep _ h _ h' e
  have d : 32 ∣ 2 * M := Dvd.dvd.mul_left (Dvd.dvd.trans (by norm_num) h_size_bound) 2
  rcases (graded_alg_hom_iterated.gamma_component_divisibility γ hγ).1 with c | ⟨rfl, c⟩
  · exact ⟨γ, ⟨hγ, torus_fourier_theta_series.congruent_mod_n.congruent_mod_divisor c d⟩, e⟩
  let ε : multiplicative_submultiplicative (g + 0) := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : omega_is_good ε.1 = -1 := by ext i j; simp [ε, omega_is_good, one_apply]
  have a : ∀ x, multiplicative_action_instance ε.1 x = x := fun x => by rw [(dominates_via.f.gram_det_bounds _).1, q]; exact ((dominates_via.f.gram_det_bounds _).2.2.1 x).2
  have i : fixes_low_vectors ε := fun j => j.elim0
  refine ⟨γ * ε, ⟨mul_mem hγ ((graded_alg_hom_iterated.mem ε).2 ⟨i, fun x _ => ⟨1, one_ne_zero, by rw [a, one_smul]⟩⟩), ?_⟩,
    by rw [action_composition_group_action_height_bounds_2 dominates_via l i (bounded_element_satisfies_condition l hγ) h, a, e]⟩
  have : submatrix_top_left_sum_type (γ * ε).1 = -submatrix_top_left_sum_type γ.1 := by rw [Submonoid.coe_mul, show ε.1 = -1 from rfl, mul_neg, mul_one]; rfl
  rw [this]
  exact torus_fourier_theta_series.zmod_matrix_equiv_iff.2 (by rw [map_neg, torus_fourier_theta_series.zmod_matrix_equiv_iff.1 (torus_fourier_theta_series.congruent_mod_n.congruent_mod_divisor c d), map_neg, neg_neg])

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : extended_configuration_data g r M m} {c₀ : separating_model_data g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {is_isomorphism_data : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))}
  {ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)} {C' X Z N : ℕ} {t : padic_matrix_convergence g r M} {S : Fin m → ℂ} {ev : integral_closure_with_rationals T →+* ℂ} {s : ℝ} {y : Fin n → ℂ}
  {β : ℂ → approximation_structure_probabilistic_independence_bounds (exists_renaming_subgroup g r) (Fin m)}
theorem componentwise_property (D : data_bundle_almost_complex_lattice_automorphic I C' t S X Z T ξ ev N) (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (B : analytic_section_into_set 𝒮 s y β) (i : Fin m) :
    analytic_function_algebraic_dependence s y fun u => (β u).2 i :=
  iff_analytic_integral.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => (ideal_membership_and_aeval D C (B.2 u hu)).2.1 i⟩
theorem componentwise_limit_and_coefficient_structure (bound_iterated : germ_valuation_axioms) (pu : matrix_quadratic_form_bounds.number_theoretic_transfer.analytic_growth_rate_existence) {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (D : data_bundle_almost_complex_lattice_automorphic I C' t S X Z T ξ ev N)
    (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (B : analytic_section_into_set 𝒮 s y β) : ∃ a : Fin m → ℂ,
    (∀ i, Tendsto (fun x : ℝ => (β (x * Complex.I)).2 i) atTop (𝓝 (a i))) ∧ ∀ j b, has_limit_in_set (fun u => coordinate_growth_bound j (β u).1) b →
      theta_series_lie_algebra.co M b (none, c₀) ≠ 0 ∧ ∀ k, theta_series_lie_algebra.co M b k = theta_series_lie_algebra.co M b (none, c₀) * a (cond j (I.u' k) (I.u k)) := by
  choose a ha using fun j => pred_tendsto_exists pu (componentwise_property D C B j)
  exact ⟨a, ha, fun j b hb => coefficient_ratio_limit bound_iterated graded_alg_hom_iterated hb (fun k => ha _)
    ((imaginary_axis_tendsto_imag.eventually eventually_in_set_gauss_sum_identities).mono fun x hx => (membership_and_nonvanishing_from_structure C j (B.2 _ hx)).2)⟩
end

theorem composite_prop_bundle_main_asymptotic_result (dominates_via : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) (hM : measurable_bounded_measurable_bounded_integrability) (pu : matrix_quadratic_form_bounds.number_theoretic_transfer.analytic_growth_rate_existence) : index_and_valuation_conditions := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y is_isomorphism_data 𝒮 Γ ρ s y k β affine_transform R D C P i
  refine ⟨componentwise_property D C (P.commutator_x i), fun ⟨q, hq, hz⟩ => ?_⟩
  obtain ⟨c', 𝒯, h_mu_property, hT⟩ := lw.2.1 g (.inl rfl)
  have graded_alg_hom_iterated := hM g r M c' 𝒯 h_mu_property
  obtain ⟨a, ha, lc⟩ := componentwise_limit_and_coefficient_structure bound_iterated pu graded_alg_hom_iterated D C (P.commutator_x i)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (decay_positive_tendsto_zero hz hq)
  have pt : ∀ᶠ x : ℝ in atTop, (zero_t s y (x * Complex.I), β i (x * Complex.I)) ∈ 𝒮 :=
    (imaginary_axis_tendsto_imag.eventually eventually_in_set_gauss_sum_identities).mono fun x hx => (P.commutator_x i).2 _ hx
  have ty : ∀ᶠ x : ℝ in atTop, Is I C' X (β i (x * Complex.I)).2 t := pt.mono fun x hx => (ideal_membership_and_aeval D C hx).1
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · have extract_witness_from_existential_bounded_field_degree_framework : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have ex : ∀ j, ∃ b, has_limit_in_set (fun u => coordinate_growth_bound j (β i u).1) b := fun j => (P.lim i j).1 (asymptotic_nonvanishing_and_root_of_unity dominates_via l graded_alg_hom_iterated hT D.ty.1 (c₀ := c₀)
      (((pt.and ty).and extract_witness_from_existential_bounded_field_degree_framework).mono fun x ⟨⟨p, q⟩, w⟩ => by
        obtain ⟨p1, -, two_pow_le_ack_three⟩ := membership_and_nonvanishing_from_structure C j p
        refine ⟨p1, fun c => (congrArg norm (two_pow_le_ack_three c)).symm.trans_le (w _), _, w (cond j I.χ' I.χ),
          (congrArg _ (Finset.prod_congr rfl fun c _ => (two_pow_le_ack_three c).symm)).trans ?_⟩
        cases j
        exacts [q.2.1, q.2.2.1]))
    obtain ⟨b, hb⟩ := ex false
    obtain ⟨b', hb'⟩ := ex true
    obtain ⟨e1, e2⟩ := lc _ b hb
    obtain ⟨f1, f2⟩ := lc _ b' hb'
    have g_inverse_lipschitz : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (ty.mono fun x hx => hx.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, matrix_right_inverse, matrix_left_inverse⟩ := equivalent_elements_related_by_group_action dominates_via l lw.1 graded_alg_hom_iterated hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, cond_false, cond_true, g_inverse_lipschitz, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    exact ⟨κ, matrix_right_inverse, b, hb, matrix_left_inverse ▸ hb'⟩
  · refine ⟨1, fun h1 => ?_⟩
    obtain ⟨b, hb, tb⟩ := (P.lim i true).2 h1
    obtain ⟨-, one_le_I_one, -, -, -, -, -, -, ⟨b₀, hb₀⟩, -⟩ := D.ty
    obtain ⟨U, u1, double_submodule_via_product⟩ := h_mu_property.base.Z_F_family b hb
    obtain ⟨c, triple_product_of_t_minus_one_is_zero, u4⟩ := ((hT U).1 u1).2 b₀
    have e0 : a (I.u (none, c)) = 0 := by
      by_cases one_point_weighted_sum_probabilistic_independence_bounds : (none, c) ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds (ty.mono fun x hx => hx.2.2.2.2.2.1 _ one_point_weighted_sum_probabilistic_independence_bounds)
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u (none, c))).pow (o (none, c₁)))
        (((ha I.z).pow (o (none, c))).mul (ha (I.ρ (none, c)))) (ty.mono fun x hx => (hx.2.2.2.2.2.2.1 _ one_point_weighted_sum_probabilistic_independence_bounds).1)
      rwa [z0, zero_pow ((hb₀ c u4).resolve_left one_point_weighted_sum_probabilistic_independence_bounds).ne', zero_mul, pow_eq_zero_iff one_le_I_one.ne'] at this
    have coordinate_cell : ∀ c, Tendsto (fun x : ℝ => rational_theta_series M (delta_i (coordinate_growth_bound true (β i (x * Complex.I)).1)) c) atTop (𝓝 (rational_theta_series M b c)) := fun c =>
      ((h_mu_property.base.jet_implies c).continuousOn b hb).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tb, pt.mono fun x hx => (membership_and_nonvanishing_from_structure C true hx).1.2⟩)
    have := tendsto_nhds_unique_of_eventuallyEq (coordinate_cell c) ((coordinate_cell c₀).mul (ha (I.u (none, c)))) ((pt.and ty).mono fun x hx => by
      obtain ⟨p1, p2, two_pow_le_ack_three⟩ := membership_and_nonvanishing_from_structure C true hx.1
      have e := fun c => (((bound_iterated g r).1 _ p1).2.2.2 M (none, c)).2
      change rational_theta_series M _ c = rational_theta_series M _ c₀ * _
      rw [← hx.2.2.2.2.2.1, show (β i (x * Complex.I)).2 (I.u' (none, c)) = _ from two_pow_le_ack_three _, ← e c, ← e c₀, F.proportional_entries_from,
        mul_div_cancel₀ _ p2])
    rw [e0, mul_zero] at this
    exact Finset.prod_ne_zero_iff.1 double_submodule_via_product c triple_product_of_t_minus_one_is_zero this
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
