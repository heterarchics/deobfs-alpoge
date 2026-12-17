import Proofs.valuation_order_scaling
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym full_point approximation_structure_probabilistic_independence_bounds good_set_conditions bounded_coefficient_condition_bounded_growth_radical fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational covering_set_property p_adic_valuation_bound_spectral_decomposition_core shift_le_out size_bound_class int_to_complex_polynomial rename_polynomial_with_factor matrix_to_complex finite_covering_number analytic_section_into_set zero_t fraction_ring_embedding lift_zmod_equidistribution_approximation analytic_function_algebraic_dependence exponential_growth_rate integrated fin_succ_equiv_apply mem_of_int_mul)
variable {g r M m n : ℕ}

theorem coefficient_congruence_under_action (hA : special_element_action_statement) (lw : Lw g M) {c₀ : separating_model_data g M} {γ : multiplicative_submultiplicative (g + r)} (hγ : good_tuple_structure_polynomial_representation_and_determinant_solvers M γ) {l : ℕ} (hl : 0 < l)
    {T T' : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) (h' : T' ∈ extended_siegel_domain g r)
    (k_nonneg : theta_series_lie_algebra.co M T' (none, c₀) ≠ 0) (e : ∀ a, bounded_strip_region l a → units_map_matrix l c₀ T a = units_map_matrix l c₀ T' a) (b : lie_algebra_basis_structure (g + r)) (hb : bounded_strip_region l b) :
    units_map_matrix l c₀ (multiplicative_action_instance γ.1 T) b = units_map_matrix l c₀ (multiplicative_action_instance γ.1 T') b := by
  obtain ⟨-, -, k, hk⟩ := hA g r M lw c₀ γ hγ.1 fun a b => dvd_trans (by norm_num) (hγ.2 a b)
  have e0 : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := (hk T h h0 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := (hk T' h' k_nonneg l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [e _ ((scalar_mult_preserves_order hA lw hγ).1 (by rwa [e0])), a2, e0] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : extended_configuration_data g r M m} {c₀ : separating_model_data g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {is_isomorphism_data : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (multiplicative_submultiplicative (exists_renaming_subgroup g r))}
  {ρ : Bool → Γ →* multiplicative_submultiplicative (g + r)} {G : TransferData g r 𝕃} {l k : ℕ} {w : Option (Fin n) → ℂ} {q : Fin k → approximation_structure_probabilistic_independence_bounds (exists_renaming_subgroup g r) (Fin m)}
  {σ : Fin k → Γ → 𝕃 ≃ₐ[kernel_sub T] 𝕃}
theorem cardinality_bound_intersection_union (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (weight_div_mul_left : pair_product_compatibility_axioms) (hA : special_element_action_statement) (h_bound_17 : matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_via_normal_subgroup) (h_param_16 : matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_union_of_parts_number_theoretic_transfer) (lw : Lw g M)
    (C : SolutionBundle I c₀ T ξ c Y is_isomorphism_data 𝒮 Γ ρ) (hl : 0 < l) [FiniteDimensional (kernel_sub T) (G.K l T ξ)] (hq : ∀ i, (w, q i) ∈ 𝒮)
    (smul_linear_map : ∀ i γ, NonnegMulHom G c₀ ξ l (σ i γ) (fiber_action_on_point γ.1 (q i))) (B : Set (G.K l T ξ →ₐ[kernel_sub T] 𝕃)) {K c' : ℕ}
    (hB : ∀ i, fraction_ring_embedding K c' fun γ => lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i γ) ∈ B) :
    (B ∩ ⋃ i, Set.range fun γ => lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i γ)).ncard * K ≤
      c' * (⋃ i, Set.range fun γ => lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i γ)).ncard := by
  have M0 := lw_implies_positive_valuation_height_approximation lw
  have mem : ∀ i (γ : Γ), (w, fiber_action_on_point γ.1 (q i)) ∈ 𝒮 := fun i γ => C.matrix_map_subtype.block_to_move_alt.u_range_countable _ γ.2 _ (hq i)
  have mul : ∀ i (x a : Γ) j, coordinate_growth_bound j (fiber_action_on_point (x * a).1 (q i)).1 = multiplicative_action_instance (ρ j x).1 (coordinate_growth_bound j (fiber_action_on_point a.1 (q i)).1) := fun i x a j =>
    (congrArg (fun y : approximation_structure_probabilistic_independence_bounds (exists_renaming_subgroup g r) (Fin m) => coordinate_growth_bound j y.1) (transform_mul_action group_action_cocycle C x a (hq i))).trans (eval_index_commute group_action_cocycle weight_div_mul_left C x (mem i a) j)
  have eqv : ∀ i i' (a b x : Γ), lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i a) = lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i' b) →
      lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i (x * a)) = lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [kernel_map_equality_iff (smul_linear_map _ _) (smul_linear_map _ _)] at e ⊢
    refine ⟨e.1, fun j y hy => ?_⟩
    rw [mul, mul]
    exact coefficient_congruence_under_action hA lw (C.st j x) hl (membership_and_nonvanishing_from_structure C j (mem i a)).1 (membership_and_nonvanishing_from_structure C j (mem i a)).2.1 (membership_and_nonvanishing_from_structure C j (mem i' b)).1
      (membership_and_nonvanishing_from_structure C j (mem i' b)).2.1 (e.2 j) y hy
  obtain ⟨H, H1, H2, ideal_generation_bounds⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.exists_normal_finite_index_subgroup ρ (32 * l ^ 2 * M ^ 2) (by positivity)
  refine h_param_16 _ k K c' (fun i => Set.range fun γ => lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i γ)) B (fun i i' => ?_) fun i =>
    h_bound_17 Γ _ (fun γ => lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i γ)) _ B K c' H (eqv i i) (fun a h hh => ?_) (fun _ h => h) (hB i)
  · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨_, ⟨a, rfl⟩, b, e⟩
    ext ι
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
  · refine (kernel_map_equality_iff (smul_linear_map _ _) (smul_linear_map _ _)).2 ⟨rfl, fun j y _ => ?_⟩
    obtain ⟨-, -, _, a1⟩ := hA g r M lw c₀ _ (C.st j h).1 (norm_bound_four C j h)
    rw [mul]
    exact congrFun ((a1 _ (membership_and_nonvanishing_from_structure C j (mem i a)).1 (membership_and_nonvanishing_from_structure C j (mem i a)).2.1 l hl).2 (ideal_generation_bounds h hh j)) y
end

set_option maxHeartbeats 800000 in
theorem main_implication_chain_under_opaque_hypotheses (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (weight_div_mul_left : pair_product_compatibility_axioms) (monotone_growth_cond : good_uniformization_hypotheses.galois_module_decomposition) : main_implication_chain_1_height_bounds_and_theta_series_approximation := by
  intro h_intro_115 h_intro_var_42 h_param_15 h_intro_132 h_intro_var_2 deg_preserving_emb h_param_11 hA intro_hypothesis_4 h_intro_var_52 intro_var_2 h_bound_17 h_param_16 g r M m n lw
  classical
  have M0 := lw_implies_positive_valuation_height_approximation lw
  obtain ⟨C', c1, h_intro_var_42⟩ := h_intro_var_42 g r M m n lw
  obtain ⟨abs_le_one_cases, h_intro_115⟩ := h_intro_115 g r M c1 (Fin n)
  obtain ⟨cH, h_param_15⟩ := h_param_15 g r M m n lw
  refine ⟨C', (c1 + 1) * abs_le_one_cases + 1 + (c1 + 1) + M + abs_le_one_cases + 1, fun X => ?_⟩
  by_cases span_of_pair : 2 ≤ X
  swap
  · exact ⟨0, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (span_of_pair hD.two).elim⟩
  have nat_poly_bound_growth_bound_predicates : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h_le_self_pow_4 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, h_intro_115⟩ := h_intro_115 (X ^ (c1 + 1)) (span_of_pair.trans h_le_self_pow_4)
  refine ⟨B₀, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD h_extra_24 one_point_weighted_sum_probabilistic_independence_bounds hu hrk => ?_⟩
  obtain ⟨is_isomorphism_data, 𝒮, Γ, ρ, hC, s, hs, s1, rfl, rfl, existence_bound_nat_param⟩ :=
    h_intro_var_42 𝕃 I c₀ t T₁ T₂ S X Z T ξ ev N hD h_extra_24 ((nat_poly_bound_growth_bound_predicates (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds)
  replace hC := bound_monotone_in_Y_main hC (nat_poly_bound_growth_bound_predicates (Nat.le_add_right c1 1))
  obtain ⟨s₀, y, k, β, affine_transform, R, hP, hG⟩ := h_intro_115 (Fin m) (rename_polynomial_with_factor is_isomorphism_data) 𝒮 Γ ρ
    ⟨MvPolynomial.rename (finSuccEquiv n) is_isomorphism_data, by simp [rename_polynomial_with_factor]⟩ hC.matrix_map_subtype
  have hL := deg_preserving_emb g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ is_isomorphism_data 𝒮 Γ ρ s₀ y k β affine_transform R hD hC hP
  have hκ : ∀ i, ∃ κ, (∃ q, 0 < q ∧ exponential_growth_rate (fun u => (β i u).2 I.z) q) → special_point_condition ρ (fun u => (β i u).1) κ (R i) t := fun i => by
    by_cases h : ∃ q, 0 < q ∧ exponential_growth_rate (fun u => (β i u).2 I.z) q
    · exact ((hL i).2 h).imp fun _ h _ => h
    · exact ⟨1, fun a => (h a).elim⟩
  choose κ hκ using hκ
  obtain ⟨sc_reaches_class, h_class_reach, h_weight_3, hG⟩ := hG K κ t
  rcases hG s hs 𝔲 hu hrk with ho | hl
  · refine .inl (bound_monotone_in_Y_valuation_equivalence_asymptotics ho ?_)
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  have corrected_q_module_map : is_isomorphism_data.totalDegree ≤ X ^ (c1 + 1) := (total_degree_bound_without_X0 hC.nd).trans (by exact_mod_cast hC.matrix_map_subtype.size.1)
  refine .inr ⟨is_isomorphism_data, sc_reaches_class, hC.nd, corrected_q_module_map.trans (nat_poly_bound_growth_bound_predicates (by omega)), h_class_reach, (matrix_quadratic_form_bounds.number_theoretic_transfer.exp_bound_polynomial span_of_pair h_weight_3).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp lam_eq box_dim => ?_⟩
  obtain ⟨n₀, n0, hF⟩ := hl l lp lam_eq
  have is_linear_in_slot : M + X ^ (c1 + 1) < l := by
    have a := (Nat.lt_pow_self (n := M) (by omega : 1 < X)).le.trans (nat_poly_bound_growth_bound_predicates (Nat.le_add_right M (c1 + 1)))
    have b := nat_poly_bound_growth_bound_predicates (Nat.le_add_left (c1 + 1) M)
    have d := nat_poly_bound_growth_bound_predicates (show M + (c1 + 1) + 1 ≤ (c1 + 1) * abs_le_one_cases + 1 + (c1 + 1) + M + abs_le_one_cases + 1 by omega)
    rw [pow_succ] at d
    nlinarith
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lw.1; omega)
  have covering_condition_weight_decomposition_proximity : Odd (l ^ n₀) := lo.pow
  have hb := hD.mod.basis
  have spec_condition_a : T 0 ≠ 0 := hb.1.linearIndependent.ne_zero 0
  obtain ⟨u₀, scaled_sequence_is_cauchy, forall_D_C_R, h_open_prop, witness_exists_2⟩ := intro_var_2 n s₀ y hP.pos hP.ind
  have uH := witness_exists_2.1
  obtain ⟨q₀, hq₀⟩ := monotone_growth_cond _ _ _ _ 𝒮 Γ hC.matrix_map_subtype.block_to_move_alt hC.matrix_map_subtype.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, e₀, ok, -, -, span_p_equals_under_integers, exists_integer_valued_element_sharing_kernel⟩ := h_intro_var_2 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ is_isomorphism_data 𝒮 Γ ρ hD hC _ hq₀ scaled_sequence_is_cauchy
  obtain ⟨hφ, hσ, hst⟩ := exists_integer_valued_element_sharing_kernel _ covering_condition_weight_decomposition_proximity (e₀ + X ^ cH) (Nat.le_add_right _ _)
  obtain ⟨eval2_vanishing_specialized, e1⟩ := hφ s hs
  have eT : (fun j => val eval2_vanishing_specialized (T j)) = fun j => val ev (T j) := funext fun j =>
    (fin_succ_equiv_apply (fun j => val eval2_vanishing_specialized (T j)) j).symm.trans (by rw [← e1.1, s1, fin_succ_equiv_apply])
  obtain ⟨-, iU, fL, -, sub, -⟩ := h_param_15 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD covering_condition_weight_decomposition_proximity ok
  obtain ⟨-, -, fl, -⟩ := h_param_15 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD lo ok
  replace sub := sub l (dvd_pow_self l n0.ne')
  have matrix_compatibility_under_map : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) (forall_D_C_R.comap G.j) := fun x => by
    have e : G.j (eval_ring_hom_transcendence_valuation_bounds_3 T x) = eval_ring_hom_transcendence_valuation_bounds_3 (fun i => zero_t s₀ y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_ring_hom_transcendence_valuation_bounds_3 T) = eval_ring_hom_transcendence_valuation_bounds_3 fun i => zero_t s₀ y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_p_equals_under_integers (finSuccEquiv n i)
        rw [fin_succ_equiv_apply] at this
        simpa [eval_ring_hom_transcendence_valuation_bounds_3] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (h_open_prop x).1), ?_⟩
    rw [← (h_open_prop x).2, ← e]
    exact (valuations_are_equivalent (RingHom.id 𝕃) G.j (O := forall_D_C_R.comap G.j) fun _ => Iff.rfl).lt_one_iff_lt_one
  have hq : ∀ i, (zero_t s₀ y u₀, β i u₀) ∈ 𝒮 := fun i => (hP.commutator_x i).2 u₀ uH
  choose σ σa h_sigma_5 using fun i (γ : Γ) => hσ _ (hC.matrix_map_subtype.block_to_move_alt.u_range_countable _ γ.2 _ (hq i)) rfl
  have down : ∀ {s' : 𝕃 ≃ₐ[kernel_sub T] 𝕃} {q}, NonnegMulHom G c₀ ξ (l ^ n₀) s' q → NonnegMulHom G c₀ ξ l s' q := fun h =>
    compatibility_odd_multiple_reduction (k := l ^ (n₀ - 1)) ok lo lo.pow (by rwa [← pow_succ', Nat.sub_add_cancel n0])
  have matrix_to_pair_linear_map : ∀ i γ, NonnegMulHom G c₀ ξ (l ^ n₀) (σ i γ) (fiber_action_on_point γ.1 (β i u₀)) := fun i γ => compatibility_from_extension spec_condition_a (h_sigma_5 i γ)
  have jet_universe_contains_special_set : ∀ s' : 𝕃 ≃ₐ[kernel_sub T] 𝕃, (∀ a, IsAlgebraic ℚ a → s' a = a) →
      ∃ i, ∃ γ : Γ, NonnegMulHom G c₀ ξ (l ^ n₀) s' (fiber_action_on_point γ.1 (β i u₀)) := fun s' h1 => by
    obtain ⟨⟨w, q⟩, hp, up⟩ := hst s' h1
    obtain rfl : zero_t s₀ y u₀ = w := span_p_equals_under_integers.trans (by simpa only [linear_recurrence_and_polynomial_bounds.alg_equiv_fixes_T] using up.1.symm)
    obtain ⟨β', bound_iterated, rfl⟩ := hP.bounded_iff_threshold u₀ uH q hp
    obtain ⟨i, γ, hγ, e⟩ := hP.all β' bound_iterated
    exact ⟨i, ⟨γ, hγ⟩, e u₀ uH ▸ compatibility_from_extension spec_condition_a up⟩
  have commutator_x : ∀ i, forall_D_C_R.valuation ((β i u₀).2 I.z) < 1 → special_point_condition ρ (fun u => (β i u).1) (κ i) (R i) t := fun i h => hκ i (by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have inverse_map_roundtrip := (hL i).1 I.z
    obtain ⟨s, -, h2⟩ := h_intro_var_52 _ s₀ y _ inverse_map_roundtrip ⟨u₀, uH, fun e => leading_coeff_nonzero_valuation_equivalence_asymptotics hC (hq i) (by
      rw [(ideal_membership_and_aeval hD hC (hq i)).2.2 Q hQ]; exact mul_eq_zero_of_left e _)⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (witness_exists_2.2.2 _ _ _ _ (matrix_quadratic_form_bounds.number_theoretic_transfer.constant_function_satisfies_analytic_and_growth s₀ y).1 inverse_map_roundtrip (matrix_quadratic_form_bounds.number_theoretic_transfer.constant_function_satisfies_analytic_and_growth s₀ y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this))
  have main_conclusion_gauss_sum_identities := fun i (γ : Γ) n₁ 𝓗 (h : forall_D_C_R.valuation ((β i u₀).2 I.z) < 1) =>
    h_param_11 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ is_isomorphism_data 𝒮 Γ ρ s₀ y k β affine_transform R i γ (κ i) u₀ forall_D_C_R l n₁ 𝓗 hD hC hP witness_exists_2 h
      (commutator_x i h) lp is_linear_in_slot
  have h_gauss_sum_id := fun i γ => main_conclusion_gauss_sum_identities i γ 1
  simp only [pow_one] at h_gauss_sum_id
  let 𝓗 : Fin k → matrix_over (g + r) ℤ → Prop := fun i a => forall_D_C_R.valuation ((β i u₀).2 I.z) < 1 ∧ ∃ γ', same_charpoly_under_rep l t.isLeft a
    (volume_bound_measure ρ (κ i) (R i) γ' t) ∧ theta_submodule (l ^ n₀) 𝔲 (coordinate_growth_bound false s.2.1) (coordinate_growth_bound true s.2.1) t (volume_bound_measure ρ (κ i) (R i) γ' t)
  have h_approx_conv : ∀ i a b, same_charpoly_under_rep l t.isLeft a b → 𝓗 i b → 𝓗 i a := fun i a b h ⟨h1, γ', h2, h3⟩ => ⟨h1, γ', equiv_mod_trans h h2, h3⟩
  choose 𝓑 h_cover_7 using fun i => matrix_quadratic_form_bounds.number_theoretic_transfer.holonomic_decomposition fun ι : G.K l T ξ →ₐ[kernel_sub T] 𝕃 => ∃ s' : 𝕃 ≃ₐ[kernel_sub T] 𝕃,
    (∀ a : G.K l T ξ, s' a ∈ forall_D_C_R.comap G.j ↔ ι a ∈ forall_D_C_R.comap G.j) ∧ (forall_D_C_R.comap G.j).valuation (s' (ξ I.z)) < 1 ∧
      matroid_structure_entropy_decomposition_determinant_4 l (𝓗 i) (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step (forall_D_C_R.comap G.j) s') t
  have sat : ∀ i, truncation_cone_approximation (forall_D_C_R.comap G.j) (𝓑 i) := fun i ι h ι' h2 => by
    obtain ⟨s', a1, a2⟩ := (h_cover_7 i ι).1 h
    exact (h_cover_7 i ι').2 ⟨s', fun a => (a1 a).trans (h2 a), a2⟩
  obtain ⟨I₀, hI⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.holonomic_decomposition fun ι : G.K l T ξ →ₐ[kernel_sub T] 𝕃 =>
    ∃ σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = lift_zmod_equidistribution_approximation _ σ
  have hI' : (⋃ i, Set.range fun γ => lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨i, γ, v⟩ := jet_universe_contains_special_set s' h1
      exact ⟨i, γ, (kernel_map_equality_iff (down (matrix_to_pair_linear_map i γ)) (down v)).2 ⟨rfl, fun _ _ _ => rfl⟩⟩
  have finsupp_of_tuple : ∀ i, (𝓑 i).card * K ≤ abs_le_one_cases * Module.finrank (kernel_sub T) (G.K l T ξ) := fun i => by
    have one_minus_e_in_b : ∀ i' γ, lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i' γ) ∈ (𝓑 i : Set _) → 𝓗 i (volume_bound_measure ρ (κ i') (R i') γ t) := fun i' γ h => by
      obtain ⟨s', a1, a2, a3⟩ := (h_cover_7 i _).1 h
      have b := valuation_transfer_to_quotient hA lw I (down (matrix_to_pair_linear_map i' γ)) a1
      exact (h_gauss_sum_id i' γ _ (b.1.1 a2) (h_approx_conv i)).1 ((b.2 _ _).1 a3)
    have u := cardinality_bound_intersection_union (K := K) (c' := abs_le_one_cases) group_action_cocycle weight_div_mul_left hA h_bound_17 h_param_16 lw hC lp.pos hq (fun i γ => down (matrix_to_pair_linear_map i γ)) (𝓑 i) fun i' => by
      by_cases h : ∃ a, lift_zmod_equidistribution_approximation (G.K l T ξ) (σ i' a) ∈ (𝓑 i : Set _)
      · obtain ⟨a, ha⟩ := h
        obtain ⟨a1, b, a2, -⟩ := one_minus_e_in_b i' a ha
        refine predicate_transfer_by_translation (hF i (commutator_x i a1)) (a⁻¹ * b) fun γ hγ => ?_
        obtain ⟨-, γ', k_leq_R_bound, card_le_two_pow_T⟩ := one_minus_e_in_b i' γ hγ
        obtain ⟨A₁, A₂, e⟩ := factorization_through_product ρ t (γ * a⁻¹)
        have := equiv_mod_mul_compat a2 A₁ A₂
        rw [← e, ← e, inv_mul_cancel_right, mul_assoc] at this
        exact ⟨γ', equiv_mod_trans (equiv_mod_symm this) k_leq_R_bound, card_le_two_pow_T⟩
      · exact ⟨fun _ => 1, fun γ => (Set.ncard_le_ncard (t := ∅) fun j hj => h ⟨_, hj⟩).trans (by simp)⟩
    rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
    have f := (intro_hypothesis_4 n 𝕃 T hb (G.K l T ξ) _ I₀ matrix_compatibility_under_map hI).2 _ (sat i)
    have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (𝓑 i).card * K * I₀.card = (𝓑 i).card * I₀.card * K := by ring
      _ = (𝓑 i ∩ I₀).card * K * Module.finrank (kernel_sub T) (G.K l T ξ) := by rw [f]; ring
      _ ≤ abs_le_one_cases * I₀.card * Module.finrank (kernel_sub T) (G.K l T ξ) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨n₀, _, G, eval2_vanishing_specialized, forall_D_C_R.comap G.j, Finset.univ.biUnion 𝓑, n0, { hD with mod := { hD.mod with
      eval_linear_map_equals_eval := fun i => by rw [← e1.2.1 i, existence_bound_nat_param]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2, fun a ha => ?_,
    h_intro_132 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ is_isomorphism_data 𝒮 Γ ρ G l hD hC lo ok, matrix_compatibility_under_map, ?_, fun ι h ι' h2 => ?_,
    fun s' h => ?_⟩
  · have := iU a ha _ (.inr (Nat.le_add_left _ e₀))
    have p0 : 0 < (2 * N) ^ X ^ cH := pow_pos (mul_pos two_pos hD.mod.pos) _
    exact ⟨mem_of_int_mul p0 (by push_cast; rw [← mul_assoc]; exact this.1),
      mem_of_int_mul p0 (by push_cast; rw [← mul_assoc]; exact this.2)⟩
  · have kY : k ≤ X ^ (c1 + 1) := by exact_mod_cast hP.card
    refine (Nat.mul_le_mul_right K Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => finsupp_of_tuple i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul kY (Nat.lt_pow_self (by omega : 1 < X)).le).trans ?_)
    rw [← pow_add]; exact nat_poly_bound_growth_bound_predicates (by omega)
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, sat i ι hi ι' h2⟩
  · obtain ⟨I₁, hI₁⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.holonomic_decomposition fun ι : G.K (l ^ n₀) T ξ →ₐ[kernel_sub T] 𝕃 =>
      ∃ σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = lift_zmod_equidistribution_approximation _ σ
    obtain ⟨ι, h1, h2⟩ := (intro_hypothesis_4 n 𝕃 T hb (G.K (l ^ n₀) T ξ) _ I₁ matrix_compatibility_under_map hI₁).1 (lift_zmod_equidistribution_approximation _ s')
    obtain ⟨s₁, h3, rfl⟩ := (hI₁ _).1 h1
    obtain ⟨i, γ, v⟩ := jet_universe_contains_special_set s₁ h3
    have b := valuation_transfer_to_quotient hA lw I v h2
    have b' := valuation_transfer_to_quotient (σ' := s') hA lw I (down v) fun a => h2 ⟨a, sub a.2⟩
    have ac := b.1.1 h
    refine ⟨fun drop_prefix_x => ?_, fun p => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (h_cover_7 i _).2 ⟨s', fun _ => Iff.rfl, h,
      (b'.2 _ _).2 ((h_gauss_sum_id i γ _ ac (h_approx_conv i)).2 ⟨ac, γ, equiv_mod_refl, (main_conclusion_gauss_sum_identities i γ n₀ _ ac isLeft_substitution).1 ((b.2 _ _).1 p)⟩)⟩⟩⟩
    have := (b.2 _ _).2 ((main_conclusion_gauss_sum_identities i γ n₀ (fun _ => True) ac fun _ _ _ _ => trivial).2 trivial)
    obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 drop_prefix_x
    exact this.imp fun _ h => ⟨h.1, h.2.1⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.form_preservation_diophantine
