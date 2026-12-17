import Proofs.conjugate_height_bound
import Proofs.field_height_discriminant
import Proofs.matrix_cover_decomp

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField
open good_triples_height (OpSubgroupStructure size_bound_condition_good_triples_height parameter_size_constraints_complexity_degree_bounds universal_property_scheme_good_triples_height is_compatible_galois_descent_and_valuation_bounds valuation_matrix_data approximation_structure_probabilistic_independence_bounds main_theorem_implication_chain_good_triples_height)
open good_triples_height.P (h_lift_zmod cyclic_vector_property_cartan_subalgebra_spectral height_bound_condition_valuation_equivalence_asymptotics bounded_pred_decompose bounded_pred_scaled height_bounded_conjugates factorization_exponent_stability_result good_set_preservation bound_monotone_in_R theta_ratio_equality)
open approximation_growth_bounds (E growth_param_conditions Le approximate_function le_one_of_le_enum E_geq_R_monotone_lower_bound up E_add_cancel)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def bounded_coefficient_degree_property : Prop := universal_property_scheme_good_triples_height 6 fun g r M 𝔲 D R => ∀ p ∈ extended_siegel_domain g r, ∃ T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p, seminorm_structure M 𝔲 T ∧
  ∀ (k : vector_field_and_frame_conditions) [NumberField k], height_bounds_and_theta_series_approximation.epsilon_M M ∈ k → (∀ i, scaling_factor_existence (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (scaling_factor_existence (theta_series_lie_algebra.co M T) i)) ∧ (compatible_data k (scaling_factor_existence (theta_series_lie_algebra.co M T))).ncard ≤ E 9 R
def lie_ideal_nilpotent_extension : Prop := ∀ g r (𝔲 : Sub r) R, bounded_rational_submodule 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, is_block_upper_triangular A) → spectral_gap_data 𝔩 N →
  spectral_gap_data (pair_well_formed g 𝔲 ⊔ 𝔩) (N + R)

lemma differential_operator_bound_monotone {g r M R R' : ℕ} {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲} (h : parameter_size_constraints_complexity_degree_bounds D R) (l : R ≤ R') : parameter_size_constraints_complexity_degree_bounds D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
lemma tower_bound_estimates_height_bounds_and_theta_series_approximation {R c : ℕ} (h_block_diag_support : growth_param_conditions R) (h : c ≤ E 130 R) : 2 * (c + 1) ≤ E 131 R ∧ E 130 R ≤ E 30 (E 131 R) ∧
    E 170 (E 1 (E 30 (E 131 R))) + R ≤ E 350 R ∧ E 1 (E 1 (E 30 (E 131 R))) ≤ E 350 R := by
  simp only [E_add_cancel, Nat.reduceAdd]
  exact ⟨approximate_function h_block_diag_support (Le.mul Le.rational_num_bound (Le.add (Le.le_of_le_R h) Le.rational_num_bound)), up le_rfl,
    up (approximate_function h_block_diag_support (Le.add (Le.le_of_le_R le_rfl) (Le.le_of_le_R (E_geq_R_monotone_lower_bound _ _)))), up le_rfl⟩
lemma polynomial_tower_bound_estimates {U c M μ n B : ℕ} (h_shift_le_out : growth_param_conditions U) (h1 : c ≤ U) (h2 : M ≤ U) (h3 : μ ≤ U) (h4 : n ≤ U)
    (hB : B = 2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U)) : B ^ 2 ≤ E 1 U ∧ 8 * M ^ 2 ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧
      μ + n * n ≤ E 1 U ∧ U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ E 1 U := by
  subst hB
  have h5 := le_refl U
  refine ⟨le_one_of_le_enum h_shift_le_out ?_, le_one_of_le_enum h_shift_le_out ?_, le_one_of_le_enum h_shift_le_out ?_, le_one_of_le_enum h_shift_le_out ?_, le_one_of_le_enum h_shift_le_out ?_⟩ <;>
  repeat' first | exact Le.le_of_le_R (by assumption) | (apply Le.self_2; decide) | apply Le.add | apply Le.mul | apply Le.pow

set_option maxHeartbeats 600000 in
attribute [local irreducible] approximation_growth_bounds.E in
theorem main_result_height_bounds_and_theta_series_approximation_3 (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (gc : galois_equivariance_prop) (wt : flat_instance_indexed_norm_entropy_fiber) (h0 : quotient_ker_one_minus_sigma_mod_range) (go : existence_of_cover 8) (al : spectral_and_dimension_conditions 8) (mod_witness : condition_constant_order_vanishing 8)
    (li : bounded_coefficient_degree_property) (growth_bound_from_function : lie_ideal_nilpotent_extension) : main_theorem_implication_chain_good_triples_height := by
  classical
  intro auxiliary_result_J hb max_distance g M lv r 𝔲 D R amf_construction μ hμ 𝒢 pr a d H t p hp A1 A2 excluded_index
  have M0 := lv.1
  have choice_b_le_T : OpSubgroupStructure 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  have transfer_relation_at_N : M ≤ R := (E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1.1
  have h_block_diag_support : growth_param_conditions R := lv.product_with_multiplier.mono transfer_relation_at_N
  have A := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift G.f.subfield_automorphism_ext
  have hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲 := D.symm
  have cut := good_set_preservation (extended_siegel_domain g r) D.θ pr (E_geq_R_monotone_lower_bound 131 R) (a := a) (K := ⊤) fun _ => trivial
  have hV' : F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) := cut.root_map_closed_map (Set.subset_univ _)
  let a' : Option (Fin μ) → ℂ := fun o => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) a
  have h_sigma_fixes_ex : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => by
    rw [ex_power_identity M0, map_zpow₀]; exact congrArg (· ^ (4 : ℤ)) (h none)
  have cf : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → ∀ q q', F.filtered_module_data (extended_siegel_domain g r) D.θ σ q q' → q ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a →
      ¬ D.level_relation (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) q → q' ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a ∧ D.good_dim (D.closure_transfer_across_spans q') = D.good_dim (D.closure_transfer_across_spans q) ∧
        ¬ D.level_relation (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) q' := fun σ s q q' c m n => by
    obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := ((G.f.gaussian_sum_period_domain_2 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al g M lv r 𝔲 D).1).2.2 σ (h_sigma_fixes_ex σ s)).2 q q' c
    obtain ⟨h_main_implication, commutator_prop_imp⟩ := (delta_eq_difference ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
      ((good_set_preservation _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun i => s (some i)).root_map_closed_map subset_rfl)
    exact ⟨h_main_implication.1 m, delta_x_expansion_sum, fun k => n (commutator_prop_imp k)⟩
  obtain ⟨c, c_i_in_E, max_distance⟩ := max_distance g M lv r R amf_construction.1
  obtain ⟨f_i_nonzero, f1, f2, l_fixes_vector_c⟩ := tower_bound_estimates_height_bounds_and_theta_series_approximation h_block_diag_support c_i_in_E
  have auxiliary_result_J := auxiliary_result_J g M choice_b_le_T r 𝔲 D _ (differential_operator_bound_monotone amf_construction (E_geq_R_monotone_lower_bound 131 R)) g r (2 * (c + 1)) _ le_rfl le_rfl (by omega) f_i_nonzero cut
  have hb := hb g M choice_b_le_T r 𝔲 D _ (differential_operator_bound_monotone amf_construction (E_geq_R_monotone_lower_bound 131 R)) μ (hμ.trans (E_geq_R_monotone_lower_bound 131 R)) 𝒢
    fun F h => ⟨bound_monotone_in_R (pr F h).1 (E_geq_R_monotone_lower_bound 131 R) (E_geq_R_monotone_lower_bound 131 R), (pr F h).2⟩
  have pm : p ∈ extended_siegel_domain g r := hp.1
  obtain ⟨T, structure_equiv_lift, nm, hn⟩ := li g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R amf_construction p pm
  have base_u_squared : E 9 R ≤ E 30 (E 131 R) := (up le_rfl).trans f1
  have dense_approximation_module_transfer := (E_geq_R_monotone_lower_bound 130 R).trans f1
  have param_bound := c_i_in_E.trans f1
  clear f_i_nonzero f1 c_i_in_E cut
  generalize E 30 (E 131 R) = U at *
  have h_shift_le_out := h_block_diag_support.mono dense_approximation_module_transfer
  obtain ⟨q0, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := polynomial_tower_bound_estimates h_shift_le_out param_bound (transfer_relation_at_N.trans dense_approximation_module_transfer) (hμ.trans dense_approximation_module_transfer) (amf_construction.2.1.trans dense_approximation_module_transfer) rfl
  have pair_to_lie_eval := dense_approximation_module_transfer.trans (E_geq_R_monotone_lower_bound 1 U)
  have bQ := h_shift_le_out.E 1
  generalize E 1 U = Q at *
  obtain ⟨B, etale_lifting, hB, q0, four_arg_typed_product⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |(U : ℝ)| * (U ^ 3 * (1 + 4 * |(U : ℝ)|) + U) ≤ B ∧ (B * 2 ^ 0) ^ 2 ≤ Q ∧
      U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ Q :=
    ⟨2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U), le_add_of_nonneg_right (by positivity), by rw [Nat.abs_cast]; linarith,
      by rw [pow_zero, mul_one]; exact_mod_cast q0, by exact_mod_cast four_arg_typed_product⟩
  have b_pow_lower : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  have h_max_distance_bound := max_distance _ (b_pow_lower 0).2 Q pair_to_lie_eval q0
  refine or_iff_not_imp_right.2 fun h_not_excluded => ?_
  have hT := structure_equiv_lift.1
  have prime_ideal : valid_params_probabilistic_independence_bounds (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (element_in_closure _ structure_equiv_lift)
  obtain ⟨conjecture_implies_weak_conjecture, -, componentwise_lift⟩ := cf (RingEquiv.refl ℂ) (fun _ => rfl) p T ⟨pm, hT, prime_ideal⟩ hp excluded_index
  obtain ⟨dg, -, -⟩ := bounded_pred_decompose h0 A2
  obtain ⟨-, Ha, H0⟩ := bounded_pred_decompose h0 A1
  rw [← conj_implies_same_norm prime_ideal] at dg ⊢
  have matrix_int_to_zmod := factorization_exponent_stability_result h0 (n := 8 * M ^ 2) (by positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = height_bounds_and_theta_series_approximation.epsilon_M M by rw [height_bounds_and_theta_series_approximation.epsilon_M]; push_cast; rfl] at matrix_int_to_zmod
  have place_product_bound : ∀ o, h_lift_zmod (a' o) ≤ H := by
    rintro (_ | i)
    exacts [matrix_int_to_zmod.2.trans_le H0, Ha i]
  let ξ := Sum.elim a' (scaling_factor_existence (D.θ T))
  let η := scaling_factor_existence (theta_series_lie_algebra.co M T)
  have nb : NumberField (⊥ : vector_field_and_frame_conditions) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, seminorm_vanishes_on_j⟩ : ∃ (k : vector_field_and_frame_conditions) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
      Module.finrank ℚ k ≤ Q * d := by
    obtain ⟨k₀, _, d0, m0⟩ := matrix_int_to_zmod.1.elim dg
    have h_k_witness_3 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, adjoin_preserves_number_field ⊥ fun i => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k₀ (h_k_witness_3 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_k_witness_3)))).trans (d0.trans (Nat.mul_le_mul_right d q_bracket_bound))⟩
  have galois_fixes_number_field_elements : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → valuation_ring_contraction O σ → ∀ a ∈ (⊥ : vector_field_and_frame_conditions), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ eta_in_adjoin_extension ⊥ ξ i
  have conditional_vector_map : height_bounds_and_theta_series_approximation.epsilon_M M ∈ k := mk (.inl none)
  obtain ⟨h_lie_preserved, eta_natAdd_one⟩ := hn k conditional_vector_map fun i => mk (.inr i)
  replace eta_natAdd_one := eta_natAdd_one.trans base_u_squared
  obtain ⟨k₁, _, h_k_one_le, h_eta_in_o, cylinder_in_k1⟩ : ∃ (k₁ : vector_field_and_frame_conditions) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ U * Module.finrank ℚ k := ⟨_, adjoin_preserves_number_field k h_lie_preserved, le_sup_left, eta_in_adjoin_extension k η, adjoin_finrank_bounded_by_conjugate_count A k h_lie_preserved eta_natAdd_one⟩
  obtain ⟨y, special_mu_set⟩ : ∃ y, family_of_points M T k₁ y := ⟨fun i => ⟨η i, h_eta_in_o i⟩, hT, h_k_one_le conditional_vector_map, fun _ => rfl⟩
  have h_frobenius_approx : ∀ (σ : ℂ ≃+* ℂ) T', (∀ o, σ (a' o) = a' o) → F.filtered_module_data (extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ T T' → ¬ exists_nontrivial_section_with_bound 𝔲 (E 170 Q) T' := by
    rintro σ T' hσ matrix_conjugate ⟨𝔫, n1, shift_two, degree_triple, square_cubic_bound⟩
    obtain ⟨s1, s2, cancellation_mod_three⟩ := join_preserves_isotropic_and_rank_bound l hu n1 shift_two
    refine h_not_excluded ⟨σ, T', _, fun i => hσ (some i), h_sigma_fixes_ex σ hσ, ⟨pm, matrix_conjugate.2.1, same_norm_implies_conj (fun z => D.spectrum_ncard pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, cancellation_mod_three degree_triple, counting_function_monotone_in_k (growth_bound_from_function g r 𝔲 R amf_construction.2.2.2 𝔫 _ n1.2.1 square_cubic_bound) f2⟩
    rw [frobenius_twist_norm (frobenius_extension_to_submodule D matrix_conjugate), conj_implies_same_norm prime_ideal]; ext i; simp [scaling_factor_existence]
  obtain ⟨f_pair, h_conj_bound⟩ := conjugates_finite_bounded_by_finrank ⊥ k mk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Module.finrank ℚ k := ⟨_, rfl⟩
  have intermediate_field_witness : 1 ≤ δ := hδ ▸ Module.finrank_pos
  let 𝒮 := (f_pair.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (f_pair.diff (t := {ξ})), hδ]; exact (Set.ncard_le_ncard Set.diff_subset f_pair).trans h_conj_bound
  let I := Nat.log 2 δ + 1
  have full_sum_bounds_and_degree_inequality : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have doubled_fin : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := lam_and_j_bounds_eventually 𝒮 (fun i index_map_2 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧
      F.filtered_module_data (extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ T T') ∧ Sum.elim a' (scaling_factor_existence (D.θ T')) = index_map_2 ∧ lie_algebra_approximation_property 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |(U : ℝ)| B I
    (by linarith) (abs_nonneg _) (fun i S _ hS => by
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun x hx x' hx' e => by
        obtain ⟨_, -, rfl, -⟩ := hS x hx
        obtain ⟨_, -, rfl, -⟩ := hS x' hx'
        exact congrArg _ e]
      refine finsupp_of_tuple D hT (b_pow_lower i).1 (fun s hs k N S a b c d => auxiliary_result_J s hs k N S a b c (by rwa [one_div])) _
        (Finset.forall_mem_image.2 fun x hx => ?_)
      obtain ⟨T', ⟨σ, hσ, matrix_conjugate⟩, rfl, nb⟩ := hS x hx
      obtain ⟨v1, v2, v3⟩ := cf σ hσ T T' (frobenius_extension_to_submodule D matrix_conjugate) conjecture_implies_weak_conjecture componentwise_lift
      exact ⟨T', v1, v2, v3, rfl, nb⟩)
    ((Nat.cast_le.2 cS).trans (full_sum_bounds_and_degree_inequality.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have k_nonneg := ht_nonneg_height_degree_bounds_3 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ Y := by rw [hY]; positivity
  have valuation_gauss_sum_transcendence : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(b_pow_lower i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  obtain ⟨lam_eq, hl⟩ : ∃ lam_eq, lam_eq = 3 * H + 1 := ⟨_, rfl⟩
  have e1 := uniformizer_structure.number_field_height_bound_galois_valuation_ramification G.f.subfield_automorphism_ext ⊥ 1 one_pos galois_fixes_number_field_elements _ ξ k 𝒮 (fun t => lam_eq + U ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk
    (Set.Finite.coe_toFinset _) fun index_map_2 h' k' _ ceil_t_pow h_witness_69 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := hj fun a => σ₀ (ξ a)
      show p_adic_condition k' _ (lam_eq + U ^ 3 * (ht y * (1 / (B * 2 ^ j fun a => σ₀ (ξ a)) ^ 2) + Y))
      generalize j _ = i at delta_x_expansion_sum delta_eq_difference ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (conjugate_orbit_bound wt h0 k' (ceil_t_pow (mk (.inl o))) (h_witness_69 (.inl o)) ho (place_product_bound o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (height_bound_main_lemma A wt ⊥ k k' hk one_pos galois_fixes_number_field_elements h_lie_preserved eta_natAdd_one s0 ceil_t_pow h_witness_69 (t := ht y * (1 / (B * 2 ^ i) ^ 2) + Y) (by positivity)
        fun σ _ s2 k₃ _ m_divisible_by_three double_poly_map ad_J_is_idempotent_cubed => ?_).mono (fun _ x => x) (add_le_add (by rw [Nat.cast_one, Real.log_one]; linarith) le_rfl)
      have s1 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      obtain ⟨T', -, -, matrix_conjugate⟩ := gc g r M M0 hg.p_adic_main_theorem _ (h_sigma_fixes_ex _ s1) T hT
      have e' : Sum.elim a' (scaling_factor_existence (D.θ T')) = fun a => σ₀ (ξ a) := funext (by
        rintro (o | i)
        exacts [(fx o).symm, (congrFun (frobenius_twist_norm (frobenius_extension_to_submodule D matrix_conjugate)) i).trans (s2 (.inr i))])
      have e'' : scaling_factor_existence (theta_series_lie_algebra.co M T') = fun a => σ (η a) := frobenius_twist_norm matrix_conjugate
      have p1 : family_of_points M T k₃ fun a => ⟨η a, double_poly_map a⟩ := ⟨hT, m_divisible_by_three conditional_vector_map, fun _ => rfl⟩
      have p2 : family_of_points M T' k₃ fun a => ⟨_, ad_J_is_idempotent_cubed a⟩ := ⟨matrix_conjugate.2.1, m_divisible_by_three conditional_vector_map, fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, double_poly_map a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (ht_eq_sum h0 fun i => (special_mu_set.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, double_poly_map a⟩) = ht y)]
        exact add_le_add le_rfl (valuation_gauss_sum_transcendence i delta_x_expansion_sum)
      rw [← e'']
      rcases delta_eq_difference with rfl | evaluation_norm_bound
      · exact ((h_max_distance_bound 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (h_frobenius_approx _ _ s1 matrix_conjugate)).mono (fun O x => ⟨x,
          .inl fun o => ne (e'.symm.trans (congrArg _ (conj_implies_same_norm ((D.sep T hT T' matrix_conjugate.2.1).2 o))))⟩) le
      · exact ((max_distance _ (b_pow_lower i).2 (R + ⌈(B * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2
          (Nat.le_add_left _ _))) 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => evaluation_norm_bound ⟨T', ⟨_, s1, matrix_conjugate⟩, e', x⟩).mono
          (fun O x => x) le
  have e_base_sequence : 0 < B := by linarith
  have e2 : p_adic_condition k (toroidal_decomposition_data M 𝔲 T) (U * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ U h_k_one_le).2 cylinder_in_k1
    (((h_max_distance_bound 𝔲 T T k₁ y y hu special_mu_set special_mu_set).2.resolve_right (h_frobenius_approx (RingEquiv.refl ℂ) T (fun _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left k_nonneg e_base_sequence (by rw [pow_zero, mul_one]; nlinarith)) (valuation_gauss_sum_transcendence 0 (Nat.zero_le _))))
  have g_inverse_lipschitz := hb k k₁ (fun i => ⟨a i, mk (.inl (some i))⟩) T conjecture_implies_weak_conjecture y _ conditional_vector_map (fun i => mk (.inr i)) special_mu_set nm (fun Φ a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => by
    by_contra! x
    have := mod_witness g M lv r 𝔲 D _ Φ hV' a1 a3 a_le_t_minus_invR_times_J_with_Q (by rwa [a2])
    exact componentwise_lift (by rwa [a2] at this)) e2
  have ha : ht (k := k) (fun i => ⟨a i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (ht_eq_sum h0 fun i => (b i).symm).trans_le c
  have left_right_mul : 0 ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY, ← hδ] at e1 g_inverse_lipschitz
  have h_delta_ge_one : (1 : ℝ) ≤ δ := Nat.one_le_cast.2 intermediate_field_witness
  have bounded_height_and_index_main_implication := rational_num_bound (L := normalized_log_discriminant_height_bounds_and_theta_series_approximation k + H) (sigma_embedding_s_component := Real.log 4 + Real.log (1 : ℕ) + H) (W := ((2 * B) ^ 2) ^ c) (c := c) (lam_eq := lam_eq) k_nonneg
    (add_nonneg left_right_mul H0) (Nat.cast_nonneg U) e_base_sequence h_delta_ge_one (by linarith) (by positivity) (Nat.cast_le.2 cS) sj hB
    (by rw [add_mul _ H, add_right_comm]; exact add_le_add e1 (le_mul_of_one_le_right H0 (one_le_pow₀ h_delta_ge_one)))
    (g_inverse_lipschitz.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg U)))
  rw [hl] at bounded_height_and_index_main_implication
  have nonzero_weight_existence_main_implication_chains_2 := main_inequality_bound_quadratic_form_packing_bounds H0 (by positivity) four_arg_typed_product (hδ ▸ seminorm_vanishes_on_j) pm_identity bounded_height_and_index_main_implication
  have span_of_pair : (2 : ℝ) ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have evaluation_structure_derivation_wronskian_galois_invariance : H ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  generalize d + H + 2 = X at span_of_pair evaluation_structure_derivation_wronskian_galois_invariance nonzero_weight_existence_main_implication_chains_2 ⊢
  have bad_prime_condition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have shifted_pair_proper : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith) bad_prime_condition).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le bad_prime_condition (by linarith)) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨m1, double_poly_map⟩ := polynomial_substitution_degree_bound h0 D.α (x := F.proportional_entries_from (theta_series_lie_algebra.co M) (none, cc none) T) ⟨k₁, inferInstance, le_rfl, fun i => h_eta_in_o (i, _)⟩
    (fun i => ((bounded_pred_decompose h0 ⟨k₁, inferInstance, y, le_rfl, special_mu_set.2.2, nonzero_weight_existence_main_implication_chains_2⟩).2.1 (i, _) :)) (by linarith)
    fun i => (amf_construction.2.2.1 i).trans pair_to_lie_eval
  have ad_J_is_idempotent_cubed := height_bounded_conjugates h0 m1 double_poly_map
  rw [evaluation_invariance_under_equivalence D (theta_ratio_equality n0)] at ad_J_is_idempotent_cubed
  obtain ⟨k₂, n₂, z, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := bounded_pred_scaled h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    exacts [(Ha i).trans (by nlinarith), ad_J_is_idempotent_cubed i]) (by positivity) (by simpa using ev_negation_identity)
  exact ⟨k₂, n₂, z, bound_iterated, k_leq_R_bound, card_le_two_pow_T.trans ((good_triples_height.P.rational_num_bound bQ span_of_pair (by linarith)).trans (pow_le_pow_right₀ (by linarith) l_fixes_vector_c))⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
