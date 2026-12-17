import Proofs.bounded_degree_family_2
import Proofs.derivation_wronskian_filtration
import Proofs.height_bound_tower_transfer
set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.delta_integrality_discriminant.V
open IntermediateField GT reduction_valuation_roth Submodule Set Filter derivation_approximation_framework
open transcendence_main_conjectures.V (over_of_apply ValuationDivisibilityCondition)
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 reduction_mod_W CompatibleResidueMapClass map_stab)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem verification_result_combined (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (tag_of : derivation_approximation_framework.uniform_bounded_property) (cert : derivation_approximation_framework.uniform_approximation_bound_derivation_approximation_framework) (init : derivation_approximation_framework.factorization_with_degree_bound) (fin : derivation_approximation_framework.inductive_step_over_Q) (existence_filtered_submodule_chain : derivation_approximation_framework.frequently_rank_product_bound) (main_result_assembly_reduction_mod_ideal_transfer : derivation_approximation_framework.main_conclusion_one) (limit_result_composition_covering_transfer_prime_ideals : derivation_approximation_framework.main_conclusion_two) (fixed_point_consequence : derivation_approximation_framework.main_conclusion_three) (main_theorem : derivation_approximation_framework.main_conclusion_four) : transcendence_main_conjectures.V.ideal_family_existence := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW M x θ e N half_dim_intersection m
  have := char_zero_extension dual_algebraic_closure_Q Ω
  have hm : m = e * (Fintype.card κ + 2) + 1 := rfl
  clear_value m
  have relative_trdeg_of_embeddings : range (over_of_apply t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (adjoin dual_algebraic_closure_Q (range (over_of_apply t))) Ω := relative_trdeg_of_embeddings ▸ tb.isAlgebraic_field
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos half_dim_intersection.pos (Nat.succ_pos _))
  have norm_ratio_bound_special := (cert Ω R successor_x.fg κ y D successor_x M x θ e N half_dim_intersection).2
  obtain ⟨V, eval_at_point_derivation_wronskian_galois_invariance, hV⟩ : ∃ V : Submodule Ω R, cubic_rational_function_identity D m = V ∧ ∀ g, g ∈ V ↔ full_diophantine_data D m (fun _ => 1) g := ⟨_, rfl, fun _ => pred_intersection_iff⟩
  have perm_invariant_family_pointwise : V.FG := by
    obtain ⟨δ, d0, c, n, μ, h⟩ := fin Ω R successor_x.fg κ y D successor_x Empty Empty.elim
    refine ((((fg_span ((finite_range y).insert 1)).pow (c * (m + 0 + 1))).mul (finite_index_family_fg μ)).map (LinearMap.mulLeft Ω (δ ^ (m + 0 + 1))⁻¹)).of_le fun g p =>
      ⟨_, h m 0 g (by simpa only [pow_zero] using (hV g).1 p), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩
  have cubic_polynomial_derivation_existence_localization := tangent_struct.trans successor_x.fg
  obtain ⟨D₀, f₀, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q Ω tangent_struct τ t tb).1
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q R cubic_polynomial_derivation_existence_localization _ _ (transcendence_basis_glue tb successor_x.tb)).1
  obtain ⟨l, K, hl, ch, hK, d, quotient_finite_rank, d0, kaehler_d⟩ := existence_filtered_submodule_chain Ω R successor_x.fg κ y D successor_x M x θ e N half_dim_intersection τ (fun a => (D' (.inl a)).restrictScalars ℤ) V m (Module.finrank Ω V + 1)
    (fun a c => ⟨_, ((f₀.pair_def f' c).1 a).symm⟩) perm_invariant_family_pointwise (zero_lt_one.trans m1)
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hl ch hK ρV
  have wt : ∀ i, e * (m * l) + i * m = m * (e * l + i) := fun i => by ring
  have sd : ∀ i ≤ ρ, i * m * (Fintype.card κ + 1) ≤ m * l := fun i h => by
    rw [mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans hl)
  have exponential_growth_bound_height_bound_thue_siegel : ∀ i ≤ ρ, (K i).FG := fun i h => (fg_of_derivation_expression _ x θ _ _).of_le (hK i h)
  have finite_vanishing_set_exists := limit_result_composition_covering_transfer_prime_ideals Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW m m1 (e * l) ρ V K perm_invariant_family_pointwise hV fun i h => ⟨exponential_growth_bound_height_bound_thue_siegel i h, fun g p => wt i ▸ norm_ratio_bound_special _ _ (sd i h) g (hK i h p)⟩
  have ld := main_result_assembly_reduction_mod_ideal_transfer Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW M x θ e N l (K 0) half_dim_intersection m hm d quotient_finite_rank d0 kaehler_d
  obtain ⟨l₀, b₀, n₀, g₀, s₀, t₀, h₀⟩ := init dual_algebraic_closure_Q Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt M x θ e N half_dim_intersection (Fintype.card κ + 2) 1 (by omega) _ le_rfl
  choose def_index_map witt_frobenius_correction_poly abs_norm_prod_eq_one unit_inverse_in_group extend_scalars_submodule_theta_series_lie_algebra _ hK' using fun i : Fin (ρ + 1) =>
    init dual_algebraic_closure_Q Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt M x θ e N half_dim_intersection _ _ (sd i i.is_le) _ (hK i i.is_le)
  have bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo : multiplicative_submultiplicative Ω (D ·) x θ (Fintype.card κ + 2) 1 ≤ V := fun g p => (hV g).2 (hm ▸ norm_ratio_bound_special _ 1 (by omega) g p)
  have x_i_in_e : ∀ a ∈ range x, θ ^ (Fintype.card κ + 2) * a ∈ multiplicative_submultiplicative Ω (D ·) x θ (Fintype.card κ + 2) 1 := fun a h => by
    choose J left_kernel_of_one_minus_eps using fun o : Option κ => half_dim_intersection.mem (show o.elim 1 y ∈ insert 1 (range y) by
      cases o
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    rw [multiplicative_submultiplicative, show Fintype.card κ + 2 - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one, pow_one]
    have w : (1 : R) ∈ bounded_growth_witness Ω (D ·) x := Submodule.subset_span ⟨J, (congrArg _ (funext left_kernel_of_one_minus_eps)).trans (derivation_wronskian_normalization successor_x)⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ (Fintype.card κ + 2))) w) (show a ∈ span_of_images Ω x from Submodule.subset_span h)
  rw [← hm] at h₀
  generalize multiplicative_submultiplicative Ω (D ·) x θ (Fintype.card κ + 2) 1 = E at ld s₀ bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo x_i_in_e
  have ev := fixed_point_consequence Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW m m1 (e * l) ρ E V K D' f' perm_invariant_family_pointwise ρV bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo ch finite_vanishing_set_exists ld
  have := tangent_struct.m_theorem
  have := cubic_polynomial_derivation_existence_localization.m_theorem
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, diagram_energy_bounds W t y m (e * l) ρ E V K p G) → diagram_energy_bounds W t y m (e * l) ρ E V K p G) := fun p => by
    by_cases h : ∃ G, diagram_energy_bounds W t y m (e * l) ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG predicate_closed_under_iterate using key
  have ex : ∀ᶠ p in approximation_transfer_3, p % m = 1 → diagram_energy_bounds W t y m (e * l) ρ E V K p (G p) := by
    filter_upwards [ev, (transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W hW Ω R).1, (transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, (transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D' f'.derivation_wronskian_property_transfer, transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule.eventually_prime_reduction_valuation_finite_generation,
      (eventually_ge_atTop (m * (e * l) + 1)).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp log_cubed_bound h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := transcendence_bounded_freeness.dual_pair_separation.existence_of_constant_main p (transcendence_bounded_freeness.dual_pair_separation.residue_field_of_W (W dual_algebraic_closure_Q p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (log_cubed_bound.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact predicate_closed_under_iterate p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨G, ?_, fun p g q => (hG p g).1 ((span_mul_span Ω _ _).trans_le (span_le.2 ?_) q)⟩
  swap
  · rintro _ ⟨_, rfl, a, h, rfl⟩
    exact x_i_in_e a h
  rw [ValuationDivisibilityCondition, eval_at_point_derivation_wronskian_galois_invariance]
  refine ⟨fun p g => (hG p g).2, fun I _ _ L _ _ _ _ ι power_2 => ?_⟩
  have main_theorem_chain_3_main_implication_chains := main_theorem Ω R τ κ t y D tangent_struct tb successor_x property_transfer_to_module gt W hW I L ι power_2 V
  obtain ⟨c₁, h₀⟩ := h₀ I
  obtain ⟨M₀, c₀, a1, a2, a3⟩ := support_constraint tag_of (over_of_apply t) al (h₀ L ι power_2)
  rw [span_product_of_algebra_maps, s₀] at a2
  have : ∀ i, ∃ U : Submodule dual_algebraic_closure_Q L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι (m * (e * l + i)) c' (over_of_apply t) g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, c', u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := support_constraint tag_of (over_of_apply t) al (q L ι power_2)
      exact ⟨U, fun _ => ⟨exponential_growth_bound_height_bound_thue_siegel i h, u1, by rw [primrec_snd_unpair, span_product_of_algebra_maps, extend_scalars_submodule_theta_series_lie_algebra], c', wt i ▸ witt_vector_generator_root_height_bounds_3_2⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 cone_indep_bounds using this
  have it : ∀ a, ∃ M : Submodule dual_algebraic_closure_Q L, M.FG ∧ (∀ g ∈ M, good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) (over_of_apply t) g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      derivation_approximation_framework.set_indicator_representation W t y m (e * l) fun p _ C J => ∀ F n, degree_bound_structure W y ρ E V K p C J F n → valuation_determinant_bounds W ι p (submodule_filter_set W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(main_theorem_chain_3_main_implication_chains M₀ perm_invariant_family_pointwise a1).1 E bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (main_theorem_chain_3_main_implication_chains M perm_invariant_family_pointwise u1).2 m m1 (e * l) ρ _ _ (over_of_apply t) K 𝒦 relative_trdeg_of_embeddings.ge finite_vanishing_set_exists cone_indep_bounds primrec_snd_unpair
      refine ⟨M', v1, fun g q => ⟨(v2 g q).1.mono (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [witt_vector_generator_root_height_bounds_3_2, v3] with p h h' _ C j J c1 c2 matrix_divisibility_implies_subspace_preservation F n q
      exact h' C j J c1 c2 matrix_divisibility_implies_subspace_preservation _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 matrix_divisibility_implies_subspace_preservation F n q)
  obtain ⟨M, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨(primrec_snd_unpair g q).1.mono (by omega) subset_rfl, (primrec_snd_unpair g q).2⟩, ?_⟩
  filter_upwards [witt_vector_generator_root_height_bounds_3_2, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, matrix_divisibility_implies_subspace_preservation, q, gb_result⟩ := h' pm
  change valuation_determinant_bounds W ι p (G p) M
  rw [gb_result, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 matrix_divisibility_implies_subspace_preservation F n q
end transcendence_main_conjectures.delta_integrality_discriminant.V
