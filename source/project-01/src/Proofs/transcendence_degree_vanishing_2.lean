import Proofs.filtration_approximation_properties
import Proofs.derivation_wronskian_filtration
import Proofs.elementary_extension_estimates

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.transcendence_degree_vanishing
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (dual_basis_structure_galois_valuation_descent p_basis_structure approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass d_minus)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem theorem_transcendence_degree_vanishing : derivation_approximation_framework.main_implication_chain_derivation_approximation_framework_4 := by
  intro main_result_6_2 height_function_diameter_properties_from_analyticity fin differential_ideal_condition_holds_algebraic_independence_transfer_4 derivation_filter_condition_holds main_result_composition_height_quotient_p_adic_specialization filtration_property_from_hypotheses main_result_148 main_result_186 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ tangent_struct tb fin_rank_congruence holds_commutation_under_algebra_map sys W hW
  have := mv_poly_zero_coeff dual_algebraic_closure_Q Ω
  obtain ⟨m₀, m0, n, s, s0, hs, log2_color_count⟩ := rational_point_extension differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence sys.sigma_tendsto_at_top
  obtain ⟨M, a, c, x, θ, yx, top, theta_nonvanishing_teichmuller_lift_congruence, a0, c0, hx, ld⟩ := main_result_composition_height_quotient_p_adic_specialization Ω R τ κ t y D μ tangent_struct tb fin_rank_congruence holds_commutation_under_algebra_map sys W hW m₀ m0 n s s0 (fun i => (hs i).2) log2_color_count
  obtain ⟨epsilon_fn, wK⟩ := scale_factor differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence height_function_diameter_properties_from_analyticity m0 hs hx yx
  replace epsilon_fn := epsilon_fn a
  have m1 : 1 < m₀ * (c * a + 1) := (Nat.succ_lt_succ (Nat.mul_pos c0 a0)).trans_le (Nat.le_mul_of_pos_left _ m0)
  generalize m₀ * (c * a + 1) = m at ld epsilon_fn m1
  obtain ⟨iterate_99, x', hx'⟩ := sys.fin
  obtain ⟨V, perm_invariant_family_pointwise, hV⟩ := finite_gen_submodule_characterization differential_ideal_condition_holds_algebraic_independence_transfer_4 fin_rank_congruence fin hx' m
  have rel_n_e_definable := tangent_struct.trans fin_rank_congruence.fg
  obtain ⟨D₀, f₀, -⟩ := (main_result_6_2 dual_algebraic_closure_Q Ω tangent_struct τ t tb).1
  obtain ⟨D', f', -⟩ := (main_result_6_2 dual_algebraic_closure_Q R rel_n_e_definable _ _ (transcendence_basis_glue tb fin_rank_congruence.tb)).1
  obtain ⟨c', d, d0, hc⟩ := derivation_filter_condition_holds Ω R M x θ theta_nonvanishing_teichmuller_lift_congruence (yx (.inl rfl)) top τ (fun a => (D' (.inl a)).restrictScalars ℤ) V (Module.finrank Ω V + 1) (fun a c => ⟨_, ((f₀.lift_to_extended_index f' c).1 a).symm⟩) perm_invariant_family_pointwise
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hc ρV
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Fintype.card κ * ρ + c' + 1 := ⟨_, rfl⟩
  obtain ⟨K, ch, hK, iterated_shift_composition⟩ := hc (m * q)
  replace ld := ld q d d0 (K 0) iterated_shift_composition
  have kronecker_delta_index : ∀ i, 0 < m * (m₀ * c * q + i) := fun i => Nat.mul_pos (by omega) ((Nat.mul_pos (Nat.mul_pos m0 c0) (by omega)).trans_le (Nat.le_add_right _ _))
  have h_ceil_t_pow : ∀ i ≤ ρ, ∀ g ∈ K i, type_g D μ.one_2 (m * (m₀ * c * q + i)) (fun _ => 1) g ∧ uniform_derivation_bound D (m * (m₀ * c * q + i)) g := fun i h g p =>
    wK (m * q) c' (m * i) _ (by
      rw [hq, mul_add, mul_add, mul_left_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_right _ _)) (by ring) (kronecker_delta_index i) g (hK i h p)
  generalize m₀ * c * q = N at ld kronecker_delta_index h_ceil_t_pow
  have exponential_growth_bound_height_bound_thue_siegel : ∀ i ≤ ρ, (K i).FG := fun i h => ((fg_span_singleton _).mul ((finite_index_family_fg x).pow _)).of_le (hK i h)
  have orbit_set_is_closed := filtration_property_from_hypotheses Ω R τ κ t y D μ tangent_struct tb fin_rank_congruence holds_commutation_under_algebra_map sys W hW m m1 N ρ V K perm_invariant_family_pointwise hV fun i h => ⟨exponential_growth_bound_height_bound_thue_siegel i h, fun g p => (h_ceil_t_pow i h g p).1⟩
  have init : ∀ w > 0, ∀ U : Submodule Ω R, U.FG → (∀ g ∈ U, type_g D μ.one_2 w (fun _ => 1) g ∧ uniform_derivation_bound D w g) → ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), card_product_bound_T Ω g = U ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, universal_embedding_property dual_algebraic_closure_Q Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι w c b (∏ i, ι i (g (J i))) := fun w h U f p => by
    obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 f
    obtain ⟨l, b, r⟩ := sys.leading_exponent w h n g fun i => p _ (e.le (Submodule.subset_span ⟨i, rfl⟩))
    exact ⟨l, b, n, g, e, r⟩
  obtain ⟨l₀, b₀, n₀, g₀, s₀, h₀⟩ := init m (by omega) _ (((fg_span_singleton _).mul (finite_index_family_fg s)).mul ((finite_index_family_fg x).pow _)) epsilon_fn
  choose def_index_map witt_frobenius_correction_poly abs_norm_prod_eq_one unit_inverse_in_group extend_scalars_submodule_theta_series_lie_algebra hK' using fun i : Fin (ρ + 1) => init _ (kronecker_delta_index i) _ (exponential_growth_bound_height_bound_thue_siegel i i.is_le) (h_ceil_t_pow i i.is_le)
  have x_i_in_e : ∀ g ∈ range s, θ ^ a * g ∈ span Ω {θ ^ a} * card_product_bound_T Ω s * card_product_bound_T Ω x ^ a := fun g h => by
    simpa only [one_pow, mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ a)) (show g ∈ card_product_bound_T Ω s from Submodule.subset_span h))
      (Submodule.pow_mem_pow _ (show 1 ∈ card_product_bound_T Ω x from Submodule.subset_span (yx (.inl rfl))) a)
  generalize span Ω {θ ^ a} * card_product_bound_T Ω s * card_product_bound_T Ω x ^ a = E at ld s₀ epsilon_fn x_i_in_e
  have height_estimates : E ≤ V := fun g p => (hV g).2 (epsilon_fn g p).1
  have mu_prime_at_base : E ≠ ⊥ := fun z => s0 (funext fun i => (mul_eq_zero.1 ((Submodule.mem_bot Ω).1 (z.le (x_i_in_e _ ⟨i, rfl⟩)))).resolve_left (pow_ne_zero a theta_nonvanishing_teichmuller_lift_congruence))
  have weighted_finsupp_sum_def : quotients_generate_top Ω (E : Set R) := top_unique (log2_color_count.ge.trans (IntermediateField.adjoin.mono _ _ _ fun _ ⟨g, p, g', p', e⟩ =>
    ⟨_, x_i_in_e g p, _, x_i_in_e g' p', e.trans (mul_div_mul_left _ _ (pow_ne_zero a theta_nonvanishing_teichmuller_lift_congruence)).symm⟩))
  have ev := main_result_148 Ω R τ κ t y D μ tangent_struct tb fin_rank_congruence holds_commutation_under_algebra_map sys W hW m m1 N ρ E V K D' f' perm_invariant_family_pointwise ρV height_estimates ch orbit_set_is_closed ld
  obtain ⟨lb, b, -, hb⟩ := (((finite_range t).union (finite_range b₀)).union (finite_iUnion fun i => finite_range (witt_frobenius_correction_poly i))).fin_param
  have := tangent_struct.m_theorem
  have := rel_n_e_definable.m_theorem
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, compatible_norm_map_structure W t y m N ρ E V K p G) → compatible_norm_map_structure W t y m N ρ E V K p G) := fun p => by
    by_cases h : ∃ G, compatible_norm_map_structure W t y m N ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨height_estimates a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨height_estimates a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG iterated_power_tower_bounded_height_finiteness using key
  have ex : ∀ᶠ p in approximation_transfer_3, p % m = 1 → compatible_norm_map_structure W t y m N ρ E V K p (G p) := by
    filter_upwards [ev, (transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W hW Ω R).1, (transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, (transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D' f'.adjugate_matrix_from_b, transcendence_bounded_freeness.char_zero_reduction_valuation.theta_nonvanishing_bound.eventually_prime_reduction_valuation_finite_generation,
      (eventually_ge_atTop (m * N + 1)).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp r_log_bound h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.existence_of_constant_main p (lattice_structure (W dual_algebraic_closure_Q p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : N ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (r_log_bound.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact iterated_power_tower_bounded_height_finiteness p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, perm_invariant_family_pointwise, mu_prime_at_base, height_estimates, weighted_finsupp_sum_def, fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι power_sum_product_bound => ?_⟩
  have main_theorem_chain_3_main_implication_chains := main_result_186 Ω R τ κ t y D μ tangent_struct tb fin_rank_congruence holds_commutation_under_algebra_map sys W hW I L ι power_sum_product_bound V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule dual_algebraic_closure_Q L, U.FG ∧ span Ω U = ∏ i, (card_product_bound_T Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (span_product_of_algebra_maps ι g), fun f q => span_closure_x differential_ideal_condition_holds_algebraic_independence_transfer_4 (forall_mem_range.2 fun J => monotone_params_transcendence_degree_vanishing (h J) le_rfl r) q⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_right.trans subset_union_left) (h₀ L ι power_sum_product_bound)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule dual_algebraic_closure_Q L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι (m * (N + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (witt_frobenius_correction_poly i)) _).trans subset_union_right) (q L ι power_sum_product_bound)
      exact ⟨U, fun _ => ⟨exponential_growth_bound_height_bound_thue_siegel i h, u1, by rw [primrec_snd_unpair, extend_scalars_submodule_theta_series_lie_algebra], c, witt_vector_generator_root_height_bounds_3_2⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 cone_indep_bounds using this
  have it : ∀ a, ∃ M : Submodule dual_algebraic_closure_Q L, M.FG ∧ (∀ g ∈ M, derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      set_indicator_representation W t y m N fun p _ C J => ∀ F n, degree_bound_structure W y ρ E V K p C J F n → bounded_rational_submodule W ι p (submodule_filter_set W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨monotone_params_transcendence_degree_vanishing (a3 g q) (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono height_estimates) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(main_theorem_chain_3_main_implication_chains M₀ perm_invariant_family_pointwise a1).1 E height_estimates a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (main_theorem_chain_3_main_implication_chains M perm_invariant_family_pointwise u1).2 m m1 N ρ _ lb b K 𝒦 (hb ▸ subset_union_left.trans subset_union_left) orbit_set_is_closed cone_indep_bounds primrec_snd_unpair
      refine ⟨M', v1, fun g q => ⟨monotone_params_transcendence_degree_vanishing (v2 g q).1 (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [witt_vector_generator_root_height_bounds_3_2, v3] with p h h' _ C j J c1 c2 matrix_divisibility_implies_subspace_preservation F n q
      exact h' C j J c1 c2 matrix_divisibility_implies_subspace_preservation _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 matrix_divisibility_implies_subspace_preservation F n q)
  obtain ⟨M, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨monotone_params_transcendence_degree_vanishing (primrec_snd_unpair g q).1 (by omega) subset_rfl, (primrec_snd_unpair g q).2⟩, ?_⟩
  filter_upwards [witt_vector_generator_root_height_bounds_3_2, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, matrix_divisibility_implies_subspace_preservation, q, gb_result⟩ := h' pm
  rw [gb_result, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 matrix_divisibility_implies_subspace_preservation F n q
end derivation_approximation_framework.transcendence_degree_vanishing
