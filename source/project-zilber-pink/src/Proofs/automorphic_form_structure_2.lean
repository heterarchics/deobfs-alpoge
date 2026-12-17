import Proofs.linear_combination_lift

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace automorphic_transfer_framework.theta_operator_algebra
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S automorphic_transfer_framework.analytic_coordinate_subalgebra
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J symm_implies cast_to_complex inverse_sq_list tau_matrix extract_row_from_torus)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (restrict_upper sym)
open theta_series_lie_algebra (submodule_of_sub make_tuple seminorm_axioms orbit_decomposition_axioms complex_conjugation_axioms real_cast_bound_at_level delta_i abs_ev at_5 extended_siegel_domain is_product_function neighborhood_structure g_inverse_lipschitz)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {χ χ' : vec_2 n ℚ} {φ φ' : vec_2 n ℂ → ℂ}
abbrev weight_function_sieve_bilinear_intersection_axioms (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (a : {a // preserves_structure D μ₀ a}) : ℝ := ∑ i, ∑ j, |a.1 i j|
structure hypothesis_structure_nonzero_weights (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (χ : vec_2 n ℚ) (φ : vec_2 n ℂ → ℂ) : Prop where
  ho : ∃ f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ, ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  eqv_scaling : ∀ μ ∈ affine_set D μ₀, (fun a => φ (real_cast_bound_at_level a.1⁻¹ *ᵥ μ)) ∈ rho_structure (weight_function_sieve_bilinear_intersection_axioms D μ₀)
  fintype_index : ∀ s ∈ G D ℂ 2, ∀ μ ∈ affine_set D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = theta_series_lie_algebra.exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s) * φ μ
theorem trivial_character_gives_one (s : vec_2 n ℂ) : theta_series_lie_algebra.exp_decay_factor (bounded_of_le ℂ 0 ⬝ᵥ s) = 1 := by simp [theta_series_lie_algebra.exp_decay_factor, bounded_of_le, dotProduct]
theorem hypothesis_structure_nonzero_weights.c (c : ℂ) : hypothesis_structure_nonzero_weights D μ₀ 0 fun _ => c :=
  ⟨⟨fun _ => c, fun _ _ _ => ⟨analyticAt_const, rfl⟩⟩, fun _ _ => (rho_structure _).algebraMap_mem c, fun _ _ _ _ => by rw [trivial_character_gives_one, one_mul]⟩
theorem hypothesis_structure_nonzero_weights.mul (h : hypothesis_structure_nonzero_weights D μ₀ χ φ) (h' : hypothesis_structure_nonzero_weights D μ₀ χ' φ') : hypothesis_structure_nonzero_weights D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩,
    fun μ m => mul_mem (h.eqv_scaling μ m) (h'.eqv_scaling μ m), fun s a μ m => by
      rw [h.fintype_index s a μ m, h'.fintype_index s a μ m, show bounded_of_le ℂ (χ + χ') = bounded_of_le ℂ χ + bounded_of_le ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        theta_series_lie_algebra.exp_decay_factor, theta_series_lie_algebra.exp_decay_factor, theta_series_lie_algebra.exp_decay_factor, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
theorem hypothesis_structure_nonzero_weights.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (t : Finset ι) {φ : ι → vec_2 n ℂ → ℂ} (h : ∀ i ∈ t, hypothesis_structure_nonzero_weights D μ₀ χ (φ i)) : hypothesis_structure_nonzero_weights D μ₀ χ fun μ => ∑ i ∈ t, φ i μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (hypothesis_structure_nonzero_weights D μ₀ χ) (fun _ _ h h' => ⟨h.ho.elim fun f p => h'.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩, fun μ m => add_mem (h.eqv_scaling μ m) (h'.eqv_scaling μ m),
      fun s a μ m => by rw [Pi.add_apply, h.fintype_index s a μ m, h'.fintype_index s a μ m, Pi.add_apply, mul_add]⟩)
    ⟨(hypothesis_structure_nonzero_weights.c 0).ho, (hypothesis_structure_nonzero_weights.c 0).eqv_scaling, fun _ _ _ _ => (mul_zero _).symm⟩ h
theorem hypothesis_structure_nonzero_weights.monomial_two_var {ι : Type} {χ : ι → vec_2 n ℚ} {φ : ι → vec_2 n ℂ → ℂ} (h : ∀ i, hypothesis_structure_nonzero_weights D μ₀ (χ i) (φ i)) (β : ι → ℕ) (t : Finset ι) :
    hypothesis_structure_nonzero_weights D μ₀ (∑ i ∈ t, β i • χ i) fun μ => ∏ i ∈ t, φ i μ ^ β i := by
  induction t using Finset.cons_induction with
  | empty => exact .c 1
  | cons i t _ ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    refine .mul ?_ ih
    induction β i with
    | zero => simpa using hypothesis_structure_nonzero_weights.c 1
    | succ k integrable_fderiv_smul => simpa only [pow_succ, succ_nsmul] using integrable_fderiv_smul.mul (h i)
variable (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D)
include property_N h₀
theorem inverse_action_preserves_mu_set (a : {a // preserves_structure D μ₀ a}) {μ} (m : μ ∈ affine_set D μ₀) : real_cast_bound_at_level a.1⁻¹ *ᵥ μ ∈ affine_set D μ₀ :=
  ((property_N n D μ₀ h₀).1 _ _ a.2 a.2).2.2.2.2.le ⟨μ, m, rfl⟩
theorem hypothesis_structure_nonzero_weights.ring_hom_agreement_mod_J (h : hypothesis_structure_nonzero_weights D μ₀ χ φ) : ∃ f, automorphic_form_data_automorphic_transfer_framework D μ₀ 0 χ f ∧ ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → f F = φ μ := by
  obtain ⟨f, p⟩ := h.ho
  refine ⟨f, ⟨fun F ⟨μ, m⟩ => (p μ F m).1.analyticWithinAt, fun μ F m u d => ?_, fun s a μ F m => ?_, fun μ F m => ?_⟩, fun μ F m => (p μ F m).2⟩
  · rw [pow_zero, mul_one, (p μ F m).2]
    refine (p μ (of F * u :) ⟨m.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans m.2.2⟩).2
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, m.2.1, Matrix.neg_mul]
  · rw [(p μ F m).2, ← h.fintype_index s a μ m.1]
    exact (p _ _ (apply_group_element_at_index (exponential_inverse_for_level_two a) m (((property_N n D μ₀ h₀).2.1 μ m.1).1 _ ((G D ℂ 2).neg_mem a)))).2
  · obtain ⟨C, N, b⟩ := h.eqv_scaling μ m.1
    refine ⟨C, N, fun a ha => (congrArg _ (p _ _ (apply_group_element_at_index (unitary_inverse_product ha) m (inverse_action_preserves_mu_set property_N h₀ ⟨a, ha⟩ m.1))).2).trans_le ((b ⟨a, ha⟩).trans_eq ?_)⟩
    rw [abs_of_nonneg (by positivity)]
theorem well_defined_inverse_action_map {μ} (m : μ ∈ affine_set D μ₀) : weakly_in_subalgebra (rho_structure (weight_function_sieve_bilinear_intersection_axioms D μ₀)) fun a => real_cast_bound_at_level a.1⁻¹ *ᵥ μ := by
  obtain ⟨C, N, b⟩ := ((property_N n D μ₀ h₀).2.1 μ m).2.2
  have k : algebraic_structure_data_centralizer_adjoin_approximation (rho_structure (weight_function_sieve_bilinear_intersection_axioms D μ₀)) fun a => real_cast_bound_at_level a.1 := fun i j => ⟨1, 1, fun a => (norm_real _).trans_le (by
    rw [one_mul, pow_one, Real.norm_eq_abs]; linarith [trace_bound_entries (fun i j => abs_nonneg (a.1 i j)) i j, le_abs_self (weight_function_sieve_bilinear_intersection_axioms D μ₀ a)])⟩
  have p := ((approx_const 1).add (approx_norm fun i => k.int_to_real_add_hom.bilinear_deriv_lift (.const μ) toLin'.toLinearMap (LinearMap.proj i))).nat_poly_bound_growth_bound_predicates C N
  exact (algebraic_structure_data_centralizer_adjoin_approximation.int_to_real_add_hom (F := fun a : {a // preserves_structure D μ₀ a} => real_cast_bound_at_level a.1⁻¹) fun i j => p.le fun a => (norm_real _).trans_le
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (b a.1 a.2 i j))).bilinear_deriv_lift (.const μ) toLin'.toLinearMap
omit property_N h₀ in
theorem jet_implies {κ : Type} [Fintype κ] {p : vec_2 n ℂ → κ → ℂ} (h : ∀ k, (fun z => p z.1 k) ∈
    proportional_entries_from {z : vec_2 n ℂ × period_domain_seminorm_axiom_bundle D μ₀ | matrix_factorization_of_submodule D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2) {ψ : (κ → ℂ) → ℂ}
    (a : ∀ μ ∈ affine_set D μ₀, AnalyticAt ℂ ψ (p μ) ∧ ψ (p μ) = φ μ) : ∃ f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ, ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ := by
  obtain ⟨ω, q⟩ := analytic_extension_from_subalgebra h
  exact ⟨fun F => ψ (ω fun p => F p.1 p.2), fun μ F m => ⟨(a μ m.1).1.comp_of_eq' ((q (μ, F) m).1.comp_of_eq'
    ((ContinuousLinearMap.pi fun p : _ × _ => (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ => vec_2 (good_dim D μ₀) ℂ) p.1)).analyticAt F) rfl) (q (μ, F) m).2, (congrArg ψ (q (μ, F) m).2).trans (a μ m.1).2⟩⟩
variable {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses)
def property_R_monotone_with_params (v : vec_2 r ℚ) (i : Fin n) : ℚ := -(v ⬝ᵥ block_extract_lower_right (e.ρ (Pi.single i 1)) *ᵥ v) / 2
omit property_N h₀ in
theorem quadratic_form_scalar_extension_identity {R : Type} [Field R] [CharZero R] (v : vec_2 r ℚ) (s : vec_2 n R) :
    bounded_of_le R (property_R_monotone_with_params e v) ⬝ᵥ s = -(bounded_of_le R v ⬝ᵥ block_extract_lower_right (first_coord_increases e R s) *ᵥ bounded_of_le R v) / 2 := by
  rw [show block_extract_lower_right (first_coord_increases e R s) = ∑ i, s i • map_int_poly_to_rat R (block_extract_lower_right (e.ρ (Pi.single i 1))) by
    ext; simp [block_extract_lower_right, first_coord_increases, map_int_poly_to_rat, Fintype.linearCombination_apply, Matrix.sum_apply], sum_mulVec, dotProduct_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, map_rational_matrix_mulVec]
  simp only [bounded_of_le, property_R_monotone_with_params, dotProduct, smul_eq_mul]
  push_cast; ring
include a x
theorem coefficient_satisfies_relation (M : ℕ) (k) : hypothesis_structure_nonzero_weights D μ₀ (property_R_monotone_with_params e (theta_series_lie_algebra.fin_enum_to_poly_ring k.1)) fun μ => theta_series_lie_algebra.co M (e.σ μ).1 k := by
  obtain ⟨-, -, 𝓗, h1, -, -, h2, -⟩ := a.max_bound_bounded_arithmetic_instances_3_2 g r
  have monomial_to_poly := (h1 _).1 (h2 M k)
  have c := fun μ m => scaled_matrix (scaled_y0 e (μ := μ) m).1.1
  refine ⟨jet_implies (p := fun μ => restrict_upper (e.σ μ).1) (fun p => (construction_under_conditions e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 property_N h₀ x.ch x.aut).1 _ _) fun μ m =>
    ⟨monomial_to_poly.1 _ ((c μ m).symm ▸ (scaled_y0 e m).1 :), by rw [c μ m]⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · have := grow_function a.l.seminorm_axioms_2 a.l.orbit_decomposition_axioms_2 a.l.complex_conjugation_axioms_2 (fun b => (scaled_y0 e (inverse_action_preserves_mu_set property_N h₀ b m)).1) (by
      simp only [fun b => (scaled_y0 e (inverse_action_preserves_mu_set property_N h₀ b m)).2.2.2]
      exact max_bound_bounded_arithmetic_instances_3_2 ((well_defined_inverse_action_map property_N h₀ m).linear_combination_of_evaluations ((2 * I) • first_coord_increases e ℂ)))
      (fun b => imaginary_part_invariance e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 ((property_N n D μ₀ h₀).1 _ _ b.2 b.2).2 m) monomial_to_poly
    simpa only [fun b => c _ (inverse_action_preserves_mu_set property_N h₀ b m)] using this
  · have h' := (G D ℂ 2).neg_mem h
    obtain ⟨-, p1, p2, two_pow_le_ack_three⟩ := shift e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 property_N h₀ m h'
    rw [(((a.b.hB1 g r).1 _ (scaled_y0 e (((property_N n D μ₀ h₀).2.1 μ m).1 _ h')).1).2.2.2 M k).1, (((a.b.hB1 g r).1 _ (scaled_y0 e m).1).2.2.2 M k).1,
      p1, p2, two_pow_le_ack_three, quadratic_form_scalar_extension_identity, map_neg, show ∀ X : matrix_over (g + r) ℂ, block_extract_lower_right (-X) = -block_extract_lower_right X from fun _ => rfl, add_mulVec, neg_mulVec, dotProduct_add,
      dotProduct_neg, add_div, matrix_quadratic_form_bounds.ex, mul_add, Complex.exp_add, ← mul_assoc, mul_comm]
    rfl
theorem theta_in_B_satisfies_relation {θ} (h : θ ∈ B.D.tempered_analytic_functions) : hypothesis_structure_nonzero_weights D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.frame_topology_imply_algebra_automorphic_forms_approximation_3 B.D).2.1 θ h.1).2.1
  obtain ⟨C, N, b⟩ := h.2
  refine ⟨jet_implies (fun k => (construction_under_conditions e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 property_N h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (scaled_y0 e m).2.1, rfl⟩, (q _ (scaled_y0 e m).2.1).symm⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · refine (((approx_const 1).add (approx_norm fun i => (well_defined_inverse_action_map property_N h₀ m).linear_combination_of_evaluations (I • (map_int_poly_to_rat ℂ e.α).mulVecLin) (LinearMap.proj i))).nat_poly_bound_growth_bound_predicates C N).le fun t =>
      (b _ (scaled_y0 e (inverse_action_preserves_mu_set property_N h₀ t m)).2.1).trans_eq ?_
    congr 3
    exact Eq.trans (by simp [Pi.norm_def, unit_conjugate]) (congrArg _ (scaled_y0 e (inverse_action_preserves_mu_set property_N h₀ t m)).2.2.1)
  · rw [(shift e a.G.f.complexification_tensor_lift a.l.seminorm_axioms_2 a.l.complex_conjugation_axioms_2 property_N h₀ m ((G D ℂ 2).neg_mem h)).1, trivial_character_gives_one, one_mul]
theorem exists_analytic_for_coefficient (M : ℕ) (k) : ∃ χ f, automorphic_form_data_automorphic_transfer_framework D μ₀ 0 χ f ∧ ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → f F = theta_series_lie_algebra.co M (e.σ μ).1 k :=
  ⟨_, (coefficient_satisfies_relation property_N h₀ e a x M k).ring_hom_agreement_mod_J property_N h₀⟩
theorem exists_analytic_for_theta {θ} (h : θ ∈ B.D.tempered_analytic_functions) : ∃ f, automorphic_form_data_automorphic_transfer_framework D μ₀ 0 0 f ∧ ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → f F = θ (e.σ μ).2 :=
  (theta_in_B_satisfies_relation property_N h₀ e a x h).ring_hom_agreement_mod_J property_N h₀
omit h₀ in
theorem measurable_set_inclusion_from_theta_theta_operator_algebra_3 : theta_function_space_inclusion := fun g => ⟨1, one_pos, fun M _ _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, h_finset_exists⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → vec_2 n ℚ, (∀ i, hypothesis_structure_nonzero_weights D μ₀ (χ i) fun μ => augmented_filter_structure.slice_by_index 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (hypothesis_structure_nonzero_weights.monomial_two_var (coefficient_satisfies_relation property_N h₀ e a x M) (𝒟.α i.1) _).mul (theta_in_B_satisfies_relation property_N h₀ e a x (b.jet_implies i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.seminorm_axioms_2 g r).2.2.1 𝔲 _).1 ((e.witt_trunc_lift.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => quadratic_form_scalar_extension_identity e v y
    simp only [vec_map_rat_cast_rat, lift_agrees_with_rho_on_rationals, q, block_extract_lower_right_recovers_original] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (hypothesis_structure_nonzero_weights.height_sum_le_bounded_arithmetic_instances_3 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, augmented_filter_structure.slice_by_index 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (hypothesis_structure_nonzero_weights.c _).mul (hypothesis_structure_nonzero_weights.monomial_two_var G β β.support)).ring_hom_agreement_mod_J property_N h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], h_finset_exists⟩⟩
end automorphic_transfer_framework.theta_operator_algebra
