import Proofs.diophantine_height_bounds_4
import Proofs.number_field_valuation_bounds
import Proofs.galois_extension_covering_bounds
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.R.pushforward_x
open Matrix Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.Z.spectral_gap_data IntermediateField NumberField
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation ht scaling_factor_existence p_adic_condition flat_instance_indexed_norm_entropy_fiber inner_derivation_mod valuation_ring_contraction compatible_data)
open Module (finrank)
open fast_growing_bounds_algebraic (A vanishing_ideal_cone_geometry)
open fast_growing_bounds_algebraic.Z (nat_poly_bound_growth_bound_predicates tower_additivity)

theorem prime_base_case_bound (hc : diophantine_approximation_bounds_7.bounded_height_prop_diophantine_approximation_bounds_8_3) (wt : flat_instance_indexed_norm_entropy_fiber) (f1 : bilinear_form_shift_operator.solve_linear_system) : ∀ (K : vector_field_and_frame_conditions) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → p_adic_condition K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → valuation_ring_contraction O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : vector_field_and_frame_conditions) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      normalized_log_discriminant_height_bounds_and_theta_series_approximation k ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation K + 2 * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  intro K _ κ _ ξ S n Q l hn hS hQ h
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI product_sum_eval : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ compatible_data K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => wt_monotone wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, product_sum_eval, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add le_rfl ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (valuation_bound_nonneg_number_field_bounds_and_valuation_estimates hQ)

attribute [local irreducible] A
theorem existence_bounded_degree_extension (wt : flat_instance_indexed_norm_entropy_fiber) (f1 : bilinear_form_shift_operator.solve_linear_system) (r2 : ramified_prime_divides_discriminant) (ga : torus_fourier_theta_series) (fl : fast_growing_bounds_algebraic.K.bounded_set_finiteness) (fr : fast_growing_bounds_algebraic.Z.valuation_transfer_property_independence_tower) (col_dot_symm : diophantine_approximation_bounds_7.bounded_height_prop_diophantine_approximation_bounds_8_3) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility}
    {b M a : ℕ} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ} (B : fast_growing_bounds_algebraic.growth_param_conditions b) (structure_factorization_bound : fast_growing_bounds_algebraic.Z.algebraic_independence_data_independence_tower C b M 𝒜) {y} {k : vector_field_and_frame_conditions} [NumberField k] {t : ℝ}
    (I : C.monotone_predicate_le k y) (option_condition : p_adic_condition k (diophantine_triple_conditions C y) t) {x} (m : x ∈ D.X) (p : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (C.θ 3 y) (C.θ 3 x)) : ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k'),
      (∀ c₀ j, inv_sq C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, vanishing_ideal_cone_geometry b z → z ∈ k') ∧
        normalized_log_discriminant_height_bounds_and_theta_series_approximation k' + finrank ℚ k' ≤ A 32 b * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have L := structure_factorization_bound.lv.1
  have block_matrix_type := scaled_cardinality L
  have hN := fr D C b M a 𝒜 B structure_factorization_bound
  have z := structure_factorization_bound.sz.1
  obtain ⟨Δ, h_continuous_eval, hΔ⟩ := exists_small_covering_set_valuation_ratios_and_galois_families D L.1
  replace h_continuous_eval : Δ.card ≤ A 31 b := h_continuous_eval.trans (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 30) B (fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 29) B (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by omega)) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by omega)))
    (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by omega)))
  have hc := prime_base_case_bound col_dot_symm wt f1
  obtain ⟨-, -, ζ, ⟨P, P0, weight_condition_commute_frobenius, -, hP⟩, int_seq_to_bounded_denom, e, -, ax_schining_main⟩ := fl b {z | vanishing_ideal_cone_geometry b z} B fun _ => id
  rw [← e] at ax_schining_main
  haveI := adjoin.finiteDimensional (int_seq_to_bounded_denom.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace ax_schining_main : (discr ℚ⟮ζ⟯).natAbs ≤ A 31 b := fast_growing_bounds_algebraic.gl_scaling_invariance.up (j := 1) (Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le ax_schining_main.2))
  obtain ⟨S, cS, hS⟩ : ∃ S : Finset (Unit → ℂ), S.card ≤ A 31 b ∧ ∀ σ : ℂ ≃+* ℂ, (fun _ => σ ζ) ∈ S :=
    ⟨(P.aroots ℂ).toFinset.image fun z _ => z, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (fast_growing_bounds_algebraic.gl_scaling_invariance.up weight_condition_commute_frobenius)))), fun σ => Finset.mem_image.2
        ⟨σ ζ, Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom _ P).trans
          (by rw [hP, map_zero])⟩), rfl⟩⟩
  have vanishing_propagation := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮ζ⟯)
  have theta_log_map : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  obtain ⟨k₁, _, l1, integer_matrix_one, d1, bound_iterated⟩ := hc k Unit (fun _ => ζ) S _ _ _ cS (fun σ _ => hS σ) ((wt k).2.1 _ vanishing_propagation)
    fun O q σ τ qp v iterated_f_final_property _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v iterated_f_final_property ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  have submatrix_2 : ∀ z : ℂ, vanishing_ideal_cone_geometry b z → z ∈ k₁ := fun z h => adjoin_simple_le_iff.2 (integer_matrix_one ()) (e.ge (subset_adjoin _ _ h))
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((card_le_two_pow_T C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.tag_of 3,
      matrix_quadratic_form_bounds.F.filtered_module_data D.X (C.θ M) σ x (multiplicative_action_instance γ x) ∧ ∀ c₀ j, σ (inv_sq C M 𝒜 c₀ x j) = inv_sq C M 𝒜 c₀ (multiplicative_action_instance γ x) j := fun σ s => by
    have modular_filter_def := s _ (submatrix_2 _ structure_factorization_bound.sz.2.1)
    have power_p_minus_one_in_closure := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := existence_of_gamma_and_u_for_zeta3 C L.1 block_matrix_type power_p_minus_one_in_closure modular_filter_def m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (normalize_proportional p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 block_matrix_type modular_filter_def).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L power_p_minus_one_in_closure modular_filter_def a1 a2⟩
  obtain ⟨k₂, product_sum_eval, choice_q_H_pi_bound, total_scale, d2, k_leq_R_bound⟩ := hc k₁ _ (fun j : _ × _ => inv_sq C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => inv_sq C M 𝒜 j.1 (multiplicative_action_instance δ x) j.2) _ _ _ (Finset.card_image_le.trans h_continuous_eval)
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← evaluation_invariance_under_gamma C L d3 (scaled_sum_in_lattice d2 m), ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel_right])
    (valuation_subring_additive wt (((wt k).2.2.2 k₁ _ t 0 l1).1 option_condition) ((wt k₁).2.1 _ (A 30 b).factorial_pos)) fun O q σ τ qp v iterated_f_final_property al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := finite_family_valuation_bounded O ((C.base M L.1 block_matrix_type).1.model.ne x m)
      have ceil_ratio_k := hN q qp (not_le.1 fun l => h' (.inr ((v1 O _).lt_of_ne fun z =>
        v.ne (valuation_one_of_divisor O (Nat.dvd_factorial qp.pos l) z)))) O v x m γ g s
        (fun ⟨t, t1, t2, sum_bounded_by_next_growth⟩ => h' (.inl ⟨t, by simpa only [normalize_proportional p] using t1, (nonzero_equivalence p t).1 t2,
          by simpa only [normalize_proportional p] using sum_bounded_by_next_growth⟩)) s1 ((theta_nonzero_equiv_under_relation j s).2 s1) fun i => ⟨s2 i, by
            rw [← sigma_preserves j, show τ (proportional_entries_from (C.θ M) s x i) = σ (proportional_entries_from (C.θ M) s x i) from e (s, .inl i)]
            exact iterated_f_final_property _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (evaluation_invariance_under_gamma C L ceil_ratio_k m i.1) i.2)
  have schwarz_form_and_metric_smoothness : (0 : ℝ) ≤ A 31 b := Nat.cast_nonneg _
  have height_of_nat_inv_le_two : ∀ {q : ℕ}, q ≤ A 31 b → A 31 b * Real.log q ≤ A 31 b * A 31 b := fun h =>
    mul_le_mul_of_nonneg_left ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 h)) schwarz_form_and_metric_smoothness
  refine ⟨k₂, product_sum_eval, fun c₀ j => total_scale (c₀, j), fun z h => choice_q_H_pi_bound (submatrix_2 z h), (linear_combination_of_evaluations zero_le_two schwarz_form_and_metric_smoothness (theta_log_map _) schwarz_form_and_metric_smoothness (theta_log_map _) (log_height_nonneg_height_bounds_and_convergence_limits k) (valuation_bound_nonneg_number_field_bounds_and_valuation_estimates option_condition) (big_o_degree_bound k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 bound_iterated k_leq_R_bound).trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (add_nonneg (log_height_nonneg_height_bounds_and_convergence_limits k) (valuation_bound_nonneg_number_field_bounds_and_valuation_estimates option_condition)) (sq_nonneg _)))⟩
  have a1 := height_of_nat_inv_le_two ax_schining_main
  have a2 := height_of_nat_inv_le_two (fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound (j := 30) B le_rfl)
  have a3 : ((A 31 b + 3 : ℕ) : ℝ) ^ 5 ≤ A 32 b := by
    exact_mod_cast (nat_poly_bound_growth_bound_predicates le_rfl (le_add_right (fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))).trans_eq (tower_additivity 1 31 b)
  push_cast at a3
  generalize (A 31 b : ℝ) = X at schwarz_form_and_metric_smoothness a1 a2 a3 ⊢
  nlinarith [pow_nonneg schwarz_form_and_metric_smoothness 2, pow_nonneg schwarz_form_and_metric_smoothness 3, pow_nonneg schwarz_form_and_metric_smoothness 4, pow_nonneg schwarz_form_and_metric_smoothness 5]
end automorphic_transfer_framework.R.pushforward_x
