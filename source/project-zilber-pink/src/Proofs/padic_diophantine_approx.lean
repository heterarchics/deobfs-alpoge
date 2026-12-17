import Proofs.adic_norm_module_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module Filter NumberField
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open A (ball_norm_equivalence contraction_matrix_vector_bound unit_iff_two_sided_inverse_norm_one lift_matrix_invariance mem_ad_stabilizer_iff mem_proj_second_iff norm_sub_le_max norm_add_le_of_norm_le)
open B (fixing_subgroup_membership product_sum_eval)
variable {n l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y : vec_2 D.n ℝ} {R : galois_representation_structure_valuation_integrality_spectral C k y} {σ : bounded_chart_structure k}

theorem nat_plus_one_le_pow_of_two_le {g : sq_matrix n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖) (j : ℕ) : ‖g ^ l ^ j - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have p := ih.trans (pow_le_of_le_one height_zero_real.le height_one_real.le j.succ_ne_zero)
    obtain ⟨c, d, e⟩ := nat_pow_le_exp (p.trans height_one_real.le) l
    rw [add_sub_cancel] at e
    rw [pow_succ l, pow_mul, e, add_assoc, add_sub_cancel_left, pow_succ', ← Nat.cast_smul_eq_nsmul ℚ_[l]]
    exact norm_add_le_of_norm_le ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left ih height_zero_real.le))
      ((norm_mul_le _ _).trans (mul_le_mul (d.trans p) ih (norm_nonneg _) height_zero_real.le))
theorem element_power_divisibility {P N j : ℕ} (h : σ ∈ B.K R P) (o : 0 < N) (d : N ∣ P ^ j) : σ ^ N ∈ B.K R N := fun l _ => by
  obtain ⟨i, m, a, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd o.ne' l (Fact.out : l.Prime).ne_one
  rw [map_one, Nat.cast_mul, norm_mul, p_adic_norm_of_coprime_nat a, mul_one, Nat.cast_pow, norm_pow, ball_norm_equivalence (by positivity)]
  rcases i with _ | i
  · exact norm_sub_le_max (integral_element_norm_le_one_form_preservation_diophantine (B.preserves_mem R l _)).1 sum_cubic_bound
  · have := (nat_plus_one_le_pow_of_two_le (((ball_norm_equivalence (norm_nonneg _)).1 (map_one (R.ϱ l) ▸ h l)).trans (norm_le_of_dvd_form_preservation_diophantine ((Fact.out : l.Prime).dvd_of_dvd_pow
      (((dvd_pow_self l i.succ_ne_zero).mul_right _).trans d)))) (i + 1)).trans (pow_le_pow_of_le_one height_zero_real.le height_one_real.le (Nat.le_succ _))
    rw [map_pow, pow_mul]
    exact (power_near_one_norm_bound (this.trans (pow_le_one₀ height_zero_real.le height_one_real.le)) m).trans this
theorem ultralimit_unique {u} {g : sq_matrix D.n ℚ_[l]} (m : C.is_Galois_equivariant_pair σ.1 y y u) (h : structure_good_function u g) : g = R.ϱ l σ :=
  tendsto_nhds_unique h (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => by
    rw [norm_sub_rev, show (u (l ^ j)).map Int.cast = theta_linear_map (map_int_to_rat (u (l ^ j))) from (rat_cast_int_matrix_compat _).symm]
    exact ((ball_norm_equivalence (norm_nonneg _)).1 ((R.lim σ u m l).2 _ (pow_pos (Fact.out : l.Prime).pos j))).trans (norm_le_pow_of_pow_dvd dvd_rfl)) scaling_factor_existence))
theorem c_vertex_element {V : is_symplectic_form n ℚ_[l]} {A : sq_matrix n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := Submodule.map_le_iff_le_comap.2 s
  obtain ⟨E, hE⟩ : ∃ E : V.map A.mulVecLin ≃ₗ[ℚ_[l]] V.map A.mulVecLin, ∀ x, (E x).1 = A *ᵥ x.1 := ⟨.ofInjectiveEndo
    (A.mulVecLin.restrict fun x m => ⟨x, le m, rfl⟩) ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, x, m, rfl⟩ e; exact Subtype.ext (h x m (congrArg Subtype.val e)))), fun _ => rfl⟩
  let Z := (E.symm.toLinearMap ∘ₗ E.symm.toLinearMap ∘ₗ A.mulVecLin.restrict (p := V) fun x m => ⟨x, m, rfl⟩).toContinuousLinearMap
  refine ⟨max 1 ‖Z‖, le_max_left _ _, fun x m => ⟨Z ⟨x, m⟩, le (Subtype.mem _), (Z.le_opNorm ⟨x, m⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), ?_⟩⟩
  rw [mulVec_sub, ← hE, ← hE, sub_eq_zero]
  exact (congrArg Subtype.val ((congrArg E (E.apply_symm_apply _)).trans (E.apply_symm_apply ⟨_, x, m, rfl⟩))).symm
variable (R) in
def diophantine_approximation_condition_form_preservation_diophantine (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (e : sq_matrix D.n ℂ) (K : vector_field_and_frame_conditions) (𝔰 : is_symplectic_form D.n ℂ) (N : ℕ) (s : bounded_chart_structure k) (ω : sq_matrix D.n ℂ) : Prop :=
  ∀ p (v : rule_entry p) (σ : bounded_chart_structure k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → good_data_existence C y U t v E x w 𝔱 δ₀ → OpSubgroupStructure p M → N ∣ M →
    good_element_condition_valuation_integrality_spectral_2 D.L e (map_ofReal_formula (map_int_to_rat (w M).1))⁻¹ ∧ ∃ τ ∈ bounded_chart_structure K, ∃ g ∈ admissible_automorphism D.L e, galois_action_condition_valuation_integrality_spectral D.L e 𝔰 (etale_and_subring e 𝔱) τ ω ((map_ofReal_formula (map_int_to_rat (w M).1))⁻¹ * g * 1)
theorem one_2 (iterated_power_tower_bounded_height_finiteness : p_adic_approximation_property_valuation_integrality_spectral) (ap : heat_kernel_expansion) (h_computable : main_existence_statement_valuation_integrality_spectral_3) (twisted_coeval_term : gaussian_lipschitz_bound) (span_of_algebra_map_image : existence_of_l_adic_element) (combined_gauge_map : adjoin_closure_property) (st : refinement_existence) (ta : bounded_growth_subalgebra) (sl : step_2_commutator_property) {U t B₀ e 𝔰 ω} {K K' : vector_field_and_frame_conditions}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, option_elim_nat x ∈ p_adic_span_submodule l C k y) (G : height_growth_structure D y U t B₀) (over_morphism_component_properties : transfer_relation_at_N D (closure_transfer_across_spans D U)) (F : circuit_element D U e) (action_preserves_C : finite_type_cartan_matrix D.L e 𝔰)
    (m : ω ∈ def_root_group_frobenius D.L e 𝔰) (fd : FiniteDimensional ℚ K') (ceil_t_pow : K ≤ K') (eK : ∀ i j, e i j ∈ K') (extend_scalars_submodule_theta_series_lie_algebra : ∀ ν ∈ e_is_idempotent D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (rho_preserves_integral_subring : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (bounded_chart_structure k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, diophantine_approximation_condition_form_preservation_diophantine R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨submatrix_2, -, -, sc, t_is_divisible_by_p, -⟩ := (st D U y G.energy_minus_max_def.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, s1_2, left_right_mul, norm_le_of_product_norm_le, col_dot_symm, m₀, z₀, g₀, i₀, t₀⟩ := (iterated_power_tower_bounded_height_finiteness D.n).choose_spec D.L e 𝔰 (M_nonsingular D.mem) submatrix_2 action_preserves_C ω m K' r fd rho_preserves_integral_subring eK extend_scalars_submodule_theta_series_lie_algebra
  obtain ⟨a, le_add_dup, m₁, z₁⟩ : ∃ a : vec_2 D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ s1_2 ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ s1_2 := by
    obtain ⟨j, hj⟩ := (reversed_projection (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, kappa_commutes_with_scalar_mult (κ := ν.κ) _ a₀ ▸ s1_2.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [kappa_commutes_with_scalar_mult, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ p_adic_prime_nonzero))
  choose e' he using fun i j => norm_le_of_product_norm_le _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, range_e_mulvec_iff_fixed⟩ : ∃ V : is_symplectic_form D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← ring_hom_matrix_vector_compat]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have complex_coeq_id : ∀ b, π *ᵥ b ∈ V := fun b => by rw [range_e_mulvec_iff_fixed, ring_hom_matrix_vector_compat, mulVec_mulVec, submatrix_2.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [range_e_mulvec_iff_fixed, Lie.commutator_x, ring_hom_adjoint_compat, mulVec_mulVec, ← submatrix_2.2.2.1 _ ((range_e_mulvec_iff_fixed a).1 p), ← mulVec_mulVec, (range_e_mulvec_iff_fixed b).1 q]
  have A₀ := group_member_preserves_form i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have binomial_transform_element : a ∈ V := by rw [range_e_mulvec_iff_fixed, ← e₀]; exact preserves_form_e_action A₀ ((action_preserves_C.1 _).1 p₀).1
  have h_floor_bounds : ∀ b ∈ V ⊓ proj_second_component D.L a, ν.κ ∘ b ∈ s1_2 := fun b q => z₁ _ ((range_e_mulvec_iff_fixed b).1 q.1) ((ring_hom_adjoint_compat _ _).symm.trans (kappa_injective.2 q.2))
  obtain ⟨β, bound_iterated, hβ⟩ := c_vertex_element (sV a binomial_transform_element) fun x p q => by
    have i := preserves_form_inv A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (scaled_sequence_is_cauchy A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, preserves_form_e_action i ((range_e_mulvec_iff_fixed x).1 p), ring_hom_adjoint_compat, preserves_form_adjoint_identity i ((range_e_mulvec_iff_fixed a).1 binomial_transform_element) ((range_e_mulvec_iff_fixed x).1 p), j]
    have := nilpotent_index_one_from_separable_minpoly (action_preserves_C.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a binomial_transform_element x p), kappa_injective.2 q, mulVec_zero])
    exact kappa_injective.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, max_bound_bounded_arithmetic_instances_3_2, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, auxiliary_structure_hypotheses_transcendence_flatness_framework D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.span_descent (B := ℂ) (eigenvalue_bound_le_submodule (U := U) (fun b q => ?_) (t_is_divisible_by_p.ge ⟨_, (range_e_mulvec_iff_fixed a).1 binomial_transform_element⟩))
    rw [← real_inner_product_compatibility (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (kappa_preserves_span_membership _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, log_cubed_bound, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, ring_hom_matrix_vector_compat, B.rational_matrix_embedding_compatibility, mulVec_mulVec, hz, smul_mulVec, ← ring_hom_matrix_vector_compat]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, fixing_subgroup_membership.2 f⟩,
      ultralimit_unique (R := R) (σ := ⟨ρ, fixing_subgroup_membership.2 f⟩) mk lm ▸ log_cubed_bound⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, left_right_mul, fun G₀ fintype_index => ?_⟩
  have := height_zero_real (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.preserves_mem R l) fintype_index x₀ max_bound_bounded_arithmetic_instances_3_2 (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := ((reversed_projection (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M e2_matrix_product cn h lv matrix_fderiv => ?_⟩
  obtain ⟨W, -, w_of_WEx_identity, -, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩ := unit_avoidance_subset span_of_algebra_map_image st combined_gauge_map R G over_morphism_component_properties F e2_matrix_product h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans matrix_fderiv) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.energy_minus_max_def.1.1 F T le
  obtain ⟨a', c, log_cubed_bound, c0, h_fixed_field_alg⟩ := hs _ (B.preserves_mem R l σ) fun i i' => ((B.congruence_iff_in_kernel.2 cn l i i').trans (norm_le_pow_of_pow_dvd dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := h_computable _ D.L l ⟨_, D.mem⟩ V β a binomial_transform_element _ (complex_coeq_id a') sV bound_iterated le_add_dup (fun b q b' q' => kappa_injective.1 (by
    obtain ⟨u, u1, double_submodule_via_product⟩ := t₀.1.ge (h_floor_bounds b q)
    obtain ⟨u', triple_product_of_t_minus_one_is_zero, u4⟩ := t₀.1.ge (h_floor_bounds b' q')
    refine (ring_hom_adjoint_compat (κ := ν.κ) _ _).trans ?_
    rw [← double_submodule_via_product, ← u4]
    exact (preserves_form_adjoint_identity A₀ ((action_preserves_C.1 _).1 u1).1 ((action_preserves_C.1 _).1 triple_product_of_t_minus_one_is_zero).1).symm.trans (by rw [((action_preserves_C.1 _).1 triple_product_of_t_minus_one_is_zero).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at h_fixed_field_alg
    nlinarith [mul_le_mul_of_nonneg_left (A.matrix_vector_norm_submultiplicative π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have e2_product_positive := fun g (g1 : close_to_one_condition D.L V g) => ad_in_commutant_implies_good (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    map_ad_map ν.κ b ▸ submatrix_2.2.2.1 _ ((range_e_mulvec_iff_fixed b).1 q)
  obtain ⟨x1, c0_prime_bound⟩ := h_val_eq_max M lv
  have ring_homomorphism_composition_special_vectors_and_weights := scaled_sequence_is_cauchy w_of_WEx_identity.1.1.1
  rw [← B.rational_matrix_embedding_compatibility ν.κ]
  refine ⟨preserves_form_inv x1.recursive_sequence_def, τ, fixing_subgroup_membership.2 fun b q => let ⟨c, u⟩ := norm_le_of_product_norm_le b (ceil_t_pow q); u ▸ col_dot_symm c, _, mul_mem (mul_mem (x1.property_downward twisted_coeval_term w_of_WEx_identity (norm_sub_rev W _ ▸
    c0_prime_bound ((pow_dvd_pow _ delta_eq_difference).trans matrix_fderiv))) ((e2_product_positive g g1).property_downward twisted_coeval_term (e2_product_positive 1 A.one_satisfies_unit_property) (A.unit_approx_one_bound g1))) i₀, ?_⟩
  convert good_element_conjugation_bound col_dot_symm action_preserves_C ca' A₀ t₀ (w_of_WEx_identity.action_preserves_membership.mul (e2_product_positive g g1)) (eigenvalue_bound_le_submodule fun b q => ?_) using 1
  · rw [← inv_map_ring_hom x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (scaled_sequence_is_cauchy x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, ring_homomorphism_composition_special_vectors_and_weights.1, one_mulVec]⟩
  have u1 : a'' ∈ global_lift_condition l 𝔱 := (eval_eq_identity_under_condition T).le (mem_proj_second_iff.2 (by
    have := ad_annihilates_fixed_vector log_cubed_bound (W_Ex_zero_if_EE_eigen _ ((T.ker _).1.2 (ad_self_zero _)))
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_eq_zero_iff_right c0, ← parabolic_automorphism_structure.commutator_x w_of_WEx_identity.1.1.2] at this
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 w_of_WEx_identity.1.1.1).ne_zero this, neg_zero]))
  have double_submodule_via_product : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [ring_hom_matrix_vector_compat, ring_hom_matrix_vector_compat, mulVec_mulVec, mulVec_mulVec, w_of_WEx_identity.recursive_sequence_def.2.1]
  have triple_product_of_t_minus_one_is_zero := fun b (q : b ∈ global_lift_condition l 𝔱) => (ca'.1 _).1 ⟨_, kappa_maps_rational_form_into (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨complex_coeq_id (W *ᵥ option_elim_nat b), kappa_injective.1 ((ring_hom_adjoint_compat (κ := ν.κ) _ _).trans (by
    rw [double_submodule_via_product, double_submodule_via_product]
    exact (preserves_form_adjoint_identity w_of_WEx_identity.recursive_sequence_def (triple_product_of_t_minus_one_is_zero _ u1).1 (triple_product_of_t_minus_one_is_zero _ (embedding_maps_into_rational_form q)).1).symm.trans ((congrArg _ ((triple_product_of_t_minus_one_is_zero _ (embedding_maps_into_rational_form q)).2 _ ⟨_, kappa_maps_rational_form_into u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, h_floor_bounds c' i, ?_⟩
  rw [mulVecLin_apply, ← ring_hom_matrix_vector_compat, ← mulVec_mulVec, show g *ᵥ c' = _ from j', ring_hom_matrix_vector_compat, double_submodule_via_product, mulVec_mulVec, inv_map_ring_hom w_of_WEx_identity.1.1.1, (scaled_sequence_is_cauchy w_of_WEx_identity.recursive_sequence_def.1).2,
    one_mulVec, real_inner_product_compatibility]

theorem diophantine_property_transfer (iterated_power_tower_bounded_height_finiteness : arc_relation_property → p_adic_approximation_property_valuation_integrality_spectral) (ap : heat_kernel_expansion) (h_computable : main_existence_statement_valuation_integrality_spectral_3) (twisted_coeval_term : gaussian_lipschitz_bound) (integrated_counting_function : galois_transfer_property) (wf : problem_valid) (span_of_algebra_map_image : existence_of_l_adic_element) (combined_gauge_map : adjoin_closure_property) (st : refinement_existence) (ta : bounded_growth_subalgebra) (sl : step_2_commutator_property)
    (S : zeta_measure_structure) : hypothesis_implies_e S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ integrable_fderiv_smul G e K G₀ F fd fintype_index => ?_⟩
  by_cases h : ∃ p, ∃ v : rule_entry p, ∃ E x w 𝔱 δ₀, good_data_existence (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, action_preserves_C, -, -, lift_upper_half_plane, sF⟩ := sl D U y e 𝔱 _ z f d G.energy_minus_max_def.1.1 F T le
  have submatrix_2 := ((st D U y G.energy_minus_max_def.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, one_le_I_one, block_to_move_alt⟩, -⟩ := (wf D.n).choose_spec D.L e _ (M_nonsingular D.mem) submatrix_2 action_preserves_C
  haveI := (pair_action_identity T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (bounded_chart_structure k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, diophantine_approximation_condition_form_preservation_diophantine R U t e K (etale_and_subring e 𝔱) N s ω := by
    clear block_to_move_alt
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r height_zero_real
      obtain ⟨l, lp, left_right_mul, a⟩ := one_2 (R := R) (iterated_power_tower_bounded_height_finiteness ch) ap h_computable twisted_coeval_term span_of_algebra_map_image combined_gauge_map st ta sl (rk D y k U integrable_fderiv_smul G.energy_minus_max_def.1) G (ty D U y G.energy_minus_max_def.1).1 F action_preserves_C (one_le_I_one (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (lift_upper_half_plane i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) height_zero_real
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => one_le_I_one (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos height_zero_real lp.pos)
      have Q_nonneg_diagonal := Nat.mul_pos lp.pos P0
      refine ⟨l * P, Q_nonneg_diagonal, (lp.coprime_iff_not_dvd.2 left_right_mul).mul_left cp.coprime_mul_right_right, fun G₀ fintype_index => ?_⟩
      obtain ⟨j, g, entropy_bound_m, hg⟩ := a _ (Subgroup.index_inf_ne_zero fintype_index (B.K_R_index_bound R Q_nonneg_diagonal).1)
      obtain ⟨N, i, diagonal_twist, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero fintype_index (B.K_R_index_bound R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left diagonal_twist)
      have p1 := zpow_mem (element_power_divisibility entropy_bound_m.2 (Nat.pos_of_dvd_of_pos diagonal_twist (pow_pos P0 i)) (diagonal_twist.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (element_power_divisibility entropy_bound_m.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have two_pow_le_ack_three : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (diagonal_twist.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem entropy_bound_m.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv matrix_fderiv => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans matrix_fderiv)
        rw [two_pow_le_ack_three]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.lower_monotone_in_level (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.lower_monotone_in_level (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans matrix_fderiv)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, diagonal_twist, s, ms, hs⟩ := a G₀ fintype_index
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos diagonal_twist (pow_pos P0 j), fun p v σ E x w hecke_witness δ₀ q n c h => fin integrated_counting_function submatrix_2 action_preserves_C block_to_move_alt fun ω m =>
    ⟨one_preserves_form, hs ω m p v σ E x w hecke_witness δ₀ _ q (B.congruence_iff_in_kernel.1 c) h (compatible_structure_from_base v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
