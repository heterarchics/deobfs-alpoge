import Proofs.lie_module_polynomial_annihilation
import Proofs.parameter_relation_monotone

set_option autoImplicit false

noncomputable section
namespace good_triples_height.P
open matrix_quadratic_form_bounds theta_series_lie_algebra Matrix Complex MvPolynomial
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht scaling_factor_existence minimal_height_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] approximation_growth_bounds.E
variable {g r M R : ℕ}

structure good_element_structure_graded_factorization_step : Prop where
  G : composite_prop_bundle
  l : symplectic_orbit_axioms_bundle
  rk : vanishing_limit_property
  graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability
  weighted_matrix_sum : transcendence_rank_stratification_properties
  h0 : quotient_ker_one_minus_sigma_mod_range
  good : main_prop_statement_good_triples_height
  alg : ∀ g M, OpSubgroupStructure 9 g M → ∀ r 𝔲 (D : cell_lifting_data g r M 𝔲), D.polynomial_data_structure
  pair : ∀ g M, OpSubgroupStructure 9 g M → ∀ r (𝔮 𝔟 h_lie_subalgebra : Lie (g + r)) theta_series_sub (a a' : triplet_structure (g + r)), lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub → theta_series_lie_algebra.good_sequence_properties 𝔮 a →
    a' ∈ theta_series_lie_algebra.shifted_set 𝔟 a → theta_series_lie_algebra.good_sequence_properties h_lie_subalgebra a' → ∀ 𝔲 (D : cell_lifting_data g r M 𝔲) (D₁ : cell_lifting_data g r M theta_series_sub), pair_well_formed g 𝔲 ≤ 𝔟 → algebraic_dependence_over_subfield_theta_series_lie_algebra F.algebraic_closure_Q_in_C (D.θ a) (D₁.θ a')

theorem monotone_in_matrix_rank_bound {R' : ℕ} (h : size_bound_condition_good_triples_height g r M R) (l : R ≤ R') : size_bound_condition_good_triples_height g r M R' := ⟨h.1.trans l, h.2.trans l⟩
theorem differential_operator_bound_monotone {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲} {R' : ℕ} (h : parameter_size_constraints_complexity_degree_bounds D R) (l : R ≤ R') : parameter_size_constraints_complexity_degree_bounds D R' :=
  ⟨monotone_in_matrix_rank_bound h.1 l, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, le_trans h.2.2.2 (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 l), c⟩)⟩
theorem bound_implies_positive_and_le {k : ℕ} (lv : OpSubgroupStructure k g M) (h : size_bound_condition_good_triples_height g r M R) : growth_param_conditions R ∧ M ≤ R :=
  ⟨((OpSubgroupStructure.tower_one_lower_bound g).E k).mono (lv.le.trans ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans h.1)), (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans h.1⟩

theorem card_bound_finite_set (h1 : M ≤ R) (h2 : g + r ≤ R) : Le 4 R (Fintype.card (coefficient_sum_type g r M)) := by
  have a : Le 0 R r := Le.le_of_le_R (by omega)
  have b : Le 0 R g := Le.le_of_le_R (by omega)
  refine Le.Le_antitone (b := (r * r + 1) * M ^ (g + g)) ?_ (((a.mul a).add Le.rational_num_bound).mono.mul ((Le.le_of_le_R h1).pow (b.add b)))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem galois_equivariance_of_nonvanishing (G : composite_prop_bundle) {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲} (al : D.polynomial_data_structure) {μ : ℕ}
    {𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)} (h : valuation_matrix_data R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ} (s1 : ∀ i, σ (a i) = a i)
    (s2 : σ (epsilon_M M) = epsilon_M M) {p p' : triplet_structure (g + r)} (c : F.filtered_module_data (extended_siegel_domain g r) D.θ σ p p') (m : p ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a)
    (excluded_index : ¬ D.level_relation (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) p) : D.good_dim (D.closure_transfer_across_spans p') = D.good_dim (D.closure_transfer_across_spans p) ∧ p' ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a ∧
      ¬ D.level_relation (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) p' ∧ scaling_factor_existence (D.θ p') = fun i => σ (scaling_factor_existence (D.θ p) i) := by
  obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := ((G.f.gaussian_sum_period_domain_2 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.2 σ s2).2 p p' c
  obtain ⟨h_main_implication, commutator_prop_imp⟩ := (delta_eq_difference ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((good_set_preservation _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).root_map_closed_map subset_rfl)
  exact ⟨delta_x_expansion_sum, h_main_implication.1 m, fun k => excluded_index (commutator_prop_imp k), (conj_implies_same_norm c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem nat_poly_bound_growth_bound_predicates {U e : ℕ} {y X : ℝ} (hU : growth_param_conditions U) (hX : 2 ≤ X) (y0_in_domain_X : 0 ≤ y) (h : y ≤ U * X) (he : e ≤ U) :
    y ^ e ≤ (U * X) ^ U := (pow_le_pow_left₀ y0_in_domain_X h e).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.2 (le_trans (by norm_num) hU)) (by linarith)) he)

theorem iterated_bound_simplification {U : ℕ} (hU : growth_param_conditions U) {X x : ℝ} (hX : 2 ≤ X) (h : x ≤ U * (U * X) ^ U) : x ≤ X ^ E 1 U := by
  have u1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hU)
  have w : 0 ≤ U * (U * X) ^ U := by positivity
  exact rational_num_bound hU hX (by nlinarith [mul_le_mul_of_nonneg_right u1 w])

def submodule_weight_bounds (g r M s : ℕ) : Prop := ∀ 𝔲 (D : cell_lifting_data g r M 𝔲) R, parameter_size_constraints_complexity_degree_bounds D R → ∀ μ ≤ R,
  ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), valuation_matrix_data R 𝒢 → ∀ a (d : ℕ) (t : ℝ), ∀ p ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a, 0 ≤ t →
    height_bound_condition_valuation_equivalence_asymptotics a t → cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim a (scaling_factor_existence (D.θ p))) d → ¬ D.level_relation (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 a) p → D.good_dim (D.closure_transfer_across_spans p) < s →
    height_bound_condition_valuation_equivalence_asymptotics (scaling_factor_existence (D.θ p)) ((d + t + 2) ^ E (600 * s) R)

theorem approximate_function (H : good_element_structure_graded_factorization_step) (h_mu_property : ideal_extension_sum) (iso : def_conjecture_hypothesis_coercions_4) (finite_ideal_generator_completeness_group_representation_bounds : finite_ideal_generator_completeness_good_triples_height) (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension : main_statement_part2) (main_result_bounded_integer_lifts_and_rational_submodules_3 : lie_subalgebra_decomposition_existence) (h_conclusion : bilinear_ideal_membership_condition) (lv : OpSubgroupStructure 9 g M) {s : ℕ}
    (ih : submodule_weight_bounds g r M s) : submodule_weight_bounds g r M (s + 1) := by
  intro 𝔲 D R nilpotent_vector_in_span μ hμ 𝒢 h𝒢 a d t p hp t0 ha dg excluded_index sd
  obtain ⟨tower_one_lower_bound, transfer_relation_at_N⟩ := bound_implies_positive_and_le lv nilpotent_vector_in_span.1
  have h_mono_bound_5 := lv.mono (show 6 ≤ 9 by norm_num) le_rfl
  have go := (H.good g M h_mono_bound_5).good
  have al := H.alg g M lv r
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have span_of_pair : (2 : ℝ) ≤ d + t + 2 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = E 190 (E 20 (E 350 R)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = E (600 * s) (E 6 b) := ⟨_, rfl⟩
  have fin : (d + t + 2) ^ E 1 U ≤ (d + t + 2) ^ E (600 * (s + 1)) R := pow_le_pow_right₀ (by linarith) (by
    simp only [hU, hb, approximation_growth_bounds.E_add_cancel]
    exact approximation_growth_bounds.E_mono_left (by omega) R)
  have l1 : E 20 (E 350 R) ≤ b := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 190 _).trans_eq hb.symm
  have p_adic_prime_nonzero : E 350 R ≤ b := (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _).trans l1
  have lR : R ≤ b := (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _).trans p_adic_prime_nonzero
  have sign_form := tower_one_lower_bound.mono lR
  have scaled_composite_construction : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (approximation_growth_bounds.le_R_implies_le_E _ h).trans_eq hU.symm
  have h_shift_le_out : b ≤ U := scaled_composite_construction (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _)
  have h_eq_4 : (b : ℝ) ≤ U := Nat.cast_le.2 h_shift_le_out
  have prob_ind_bounds := sign_form.mono h_shift_le_out
  have double_submodule_via_product : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) prob_ind_bounds
  rcases arithmetic_condition_from_level_orbit_closure_and_subspace_codimension g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R nilpotent_vector_in_span μ hμ 𝒢 h𝒢 a d (U * t) _ p hp
    (bounded_pred_scaled H.h0 (dg.of_exists_and_bound le_rfl fun k h i => h (.inl i)) ha t0 (by rw [Fintype.card_fin]; omega)) (bounded_pred_from_number_field H.h0 dg) excluded_index with
    h | ⟨σ, p', 𝔫, s1, s2, matrix_conjugate, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩
  · refine fun i => (((bounded_pred_decompose H.h0 h).2.1 (.inr i)).trans (iterated_bound_simplification prob_ind_bounds span_of_pair ?_)).trans fin
    exact (nat_poly_bound_growth_bound_predicates prob_ind_bounds span_of_pair (by positivity) (by nlinarith) (p_adic_prime_nonzero.trans h_shift_le_out)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication, h_galois_result⟩ := galois_equivariance_of_nonvanishing H.G (al 𝔲 D) h𝒢 s1 s2 matrix_conjugate hp excluded_index
  have height_bound_transfer_abstract : cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim a (scaling_factor_existence (D.θ p'))) d := (dg.map σ).of_exists_and_bound le_rfl fun k h => by
    rintro (i | i)
    · have : σ (a i) ∈ k := h (.inl i)
      rwa [s1] at this
    · rw [h_galois_result]
      exact h (.inr i)
  obtain ⟨𝔮, 𝔟, h_lie_subalgebra, theta_series_sub, D₁, γ, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness, h_mono_bound_4⟩ := main_result_bounded_integer_lifts_and_rational_submodules_3 g M h_mono_bound_5 r _ (monotone_in_matrix_rank_bound nilpotent_vector_in_span.1 (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _)) 𝔲 𝔫 p' n1 shift_two triple_product_cubic_bound
  obtain ⟨q, w, val_in_ring_of_int, -⟩ := four_arg_typed_product.ex p' q_bracket_bound
  obtain ⟨ν, hν, ρ, 𝒬, projection_recovery, cross_projection_vanishes, h_last⟩ := h_conclusion g M lv r _ field_extension_rational_function_closure.1 𝔮 𝔟 h_lie_subalgebra theta_series_sub γ p' four_arg_typed_product q_bracket_bound pointwise_has_witness h_mono_bound_4
  rw [← hb] at hν projection_recovery cross_projection_vanishes
  obtain ⟨product_triple_le, rho_eq_s_on_G2, -⟩ := bounded_pred_decompose H.h0 cross_projection_vanishes
  obtain ⟨integer_matrix_one, total_scale⟩ := factorization_exponent_stability_result H.h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = height_bounds_and_theta_series_approximation.epsilon_M M by rw [height_bounds_and_theta_series_approximation.epsilon_M]; push_cast; rfl] at integer_matrix_one total_scale
  obtain ⟨m', hm, a', e₁, e₂, e₃, rfl, rfl, int_weight_to_lie, block_to_move_alt⟩ : ∃ m' ≤ μ + ν + 1, ∃ (a' : Fin m' → ℂ) (e₁ : Fin μ → Fin m')
      (e₂ : Fin ν → Fin m') (e₃ : Fin m'), a = a' ∘ e₁ ∧ ρ = a' ∘ e₂ ∧ a' e₃ = height_bounds_and_theta_series_approximation.epsilon_M M ∧ ∀ P : ℂ → Prop,
        (∀ i, P (a i)) → (∀ i, P (ρ i)) → P (height_bounds_and_theta_series_approximation.epsilon_M M) → ∀ i, P (a' i) :=
    ⟨_, le_rfl, Fin.cons (height_bounds_and_theta_series_approximation.epsilon_M M) (Fin.append a ρ), fun i => (Fin.castAdd ν i).succ, fun i => (Fin.natAdd μ i).succ, 0,
      funext fun i => by simp, funext fun i => by simp, rfl, fun P h1 h2 h3 i => Fin.cases h3 (fun i =>
        Fin.addCases (fun i => by simpa using h1 i) (fun i => by simpa using h2 i) i) i⟩
  have off := (H.graded_alg_hom_iterated g r M _ _ go).off
  obtain ⟨c, hc⟩ := (off p' q_bracket_bound.1).2 none
  obtain ⟨c', hc'⟩ := (off q val_in_ring_of_int.1).2 none
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (D.spectrum_ncard q_bracket_bound.1)
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (D₁.spectrum_ncard val_in_ring_of_int.1)
  have nb : theta_series_lie_algebra.compatible_tau_lie 𝔟 p' := (((H.l.orbit_stabilizer_axioms_2 g r).2.2 p' q_bracket_bound.1).2.2.2.1 𝔟 fun A h => q_bracket_bound.2.1 A (four_arg_typed_product.le.1 h)).2
    ((q_bracket_bound.point_stabilizer_le_submodule H.l).trans four_arg_typed_product.le.2.1)
  have full := weight_meet_inequality H.l nb ((((H.l.orbit_stabilizer_axioms_2 g r).2.2 p' q_bracket_bound.1).2.2.2.2.2 𝔲 D.symm).1.top_divides_y0 H.l) (ev_negation_identity.subset.trans degree_triple)
  have pos := (weight_meet_inequality H.l n1 nb ev_negation_identity.superset).trans (lie_ideal_monotone inf_le_right p')
  have cyclic_shift_option : Le 0 b b := Le.le_of_le_R le_rfl
  have f1 := differential_operator_bound_monotone nilpotent_vector_in_span lR
  have f2 := differential_operator_bound_monotone field_extension_rational_function_closure l1
  have block_matrix_assembly : 4 * b ≤ E 1 b := approximation_growth_bounds.le_one_of_le_enum sign_form (Le.mul Le.rational_num_bound cyclic_shift_option).mono
  have h_lower_bound_13 : 65536 ≤ b := sign_form
  have n0 := f1.2.1
  have h_nonzero_cond := f2.2.1
  have scalar_coefficient_map : Fintype.card (coefficient_sum_type g r M ⊕ coefficient_sum_type g r M) + b ≤ E 1 b := by
    have k := card_bound_finite_set (transfer_relation_at_N.trans lR) f1.1.2
    rw [Fintype.card_sum]
    exact approximation_growth_bounds.le_one_of_le_enum sign_form ((k.add k).add (Le.le_of_le_R le_rfl)).mono
  let S : full_setup_structure g r M (E 1 b) :=
    { 𝔲 := 𝔲, theta_series_sub := theta_series_sub, D := D, D₁ := D₁, 𝔮 := 𝔮, 𝔟 := 𝔟, h_lie_subalgebra := h_lie_subalgebra, p := p', q := q, m := μ, n := ν, m' := m', b := b
      𝒢 := 𝒢, 𝒬 := 𝒬, a := a', e₁ := e₁, e₂ := e₂, e₃ := e₃, c := (none, c), c' := (none, c'), i := i, i' := i'
      G := H.G, l := H.l, rk := H.rk
      eq := fun c₀ => (finite_ideal_generator_completeness_group_representation_bounds g M h_mono_bound_5 r R nilpotent_vector_in_span.1 c₀).imp fun _ h => ⟨fun f hf =>
        have : E 9 R ≤ E 1 b := approximation_growth_bounds.le_R_implies_le_E 1 ((approximation_growth_bounds.E_mono_left (by norm_num) R).trans p_adic_prime_nonzero)
        ⟨bound_monotone_in_R (h.1 f hf).1 this this, (h.1 f hf).2⟩, h.2⟩
      off := off
      al := ⟨al _ _, al _ _⟩
      height_of_evaluation := fun T h => ⟨(((H.weighted_matrix_sum g r M _ _ go 𝔲 D).2.1 F.algebraic_closure_Q_in_C).2.2 T h).2.2.1 inferInstance,
        (((H.weighted_matrix_sum g r M _ _ go theta_series_sub D₁).2.1 F.algebraic_closure_Q_in_C).2.2 T h).2.2.1 inferInstance⟩
      matrix_compatibility_under_map := fun T T' x y z => H.pair g M lv r _ _ _ _ T T' four_arg_typed_product x y z 𝔲 D D₁ pm_identity
      dg := ⟨fun j => by have := f1.2.2.1 j; omega, fun j => by have := f2.2.2.1 j; omega⟩
      sl := four_arg_typed_product, hu := pm_identity, hp := q_bracket_bound, hq := val_in_ring_of_int, of_symm_c := w, full := full, hb := by omega
      h𝒢 := fun P h => ⟨bound_monotone_in_R (h𝒢 P h).1 lR lR, (h𝒢 P h).2⟩
      valuation_matrix := projection_recovery, pair := h_last
      alg := block_to_move_alt (· ∈ F.algebraic_closure_Q_in_C) (fun j => dg.integrality_transfer_through_injective_map (.inl j)) product_triple_le.integrality_transfer_through_injective_map (integer_matrix_one.integrality_transfer_through_injective_map ())
      epsilon_M := int_weight_to_lie, mem := delta_eq_difference, excluded_index := h_main_implication, ne := ⟨hc, hc', hi, hi'⟩ }
  have h_block_diag_support := sign_form.E 1
  have c1 : Fintype.card (Fin m' ⊕ Fin D.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have c2 : Fintype.card (Fin m' ⊕ Fin D₁.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have abs_le_one_cases : ∀ n ≤ b, Fintype.card ((coefficient_sum_type g r M ⊕ coefficient_sum_type g r M) ⊕ Fin n) ≤ E 1 b := fun n h => by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have D1 : cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim a' S.y) (d * b * (8 * M ^ 2)) := ((height_bound_transfer_abstract.elim product_triple_le).elim integer_matrix_one).of_exists_and_bound le_rfl fun k h => by
    rintro (j | j)
    exacts [block_to_move_alt (· ∈ k) (fun j => h (.inl (.inl (.inl j)))) (fun j => h (.inl (.inr j))) (h (.inr ())) j,
      h (.inl (.inl (.inr (j, i))))]
  have bounded_height_and_index_main_implication : E 4 (E 1 b) = E 5 b := approximation_growth_bounds.E_add_cancel 4 1 b
  have D2 : cyclic_vector_property_cartan_subalgebra_spectral (Sum.elim a' S.y') (U * d) := (bounded_pred_decompose H.h0 (iso _ _ _ _ h_block_diag_support c1 (abs_le_one_cases _ h_nonzero_cond)
    (by rw [Fintype.card_fin]; omega) (Sum.elim a' S.y) (Sum.elim (Sum.elim S.x S.x') S.y') Sum.inr _ _ (bounded_pred_from_number_field H.h0 D1)
    fun I hI ring_hom_agreement_on_vanishing_elements j => S.ideal_membership_inr_alt (fun j => D1.integrality_transfer_through_injective_map (.inr j)) hI ring_hom_agreement_on_vanishing_elements j)).1.of_exists_and_bound (by
      have : E 5 b * (b * (8 * M ^ 2)) ≤ U := scaled_composite_construction (approximation_growth_bounds.approximate_function sign_form (Le.mono (j := 5) (Le.mul (Le.le_of_le_R le_rfl)
        (Le.mul (Le.le_of_le_R (approximation_growth_bounds.E_geq_R_monotone_lower_bound 5 b)) (Le.mul Le.rational_num_bound (Le.pow (Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 5 (transfer_relation_at_N.trans lR))) Le.rational_num_bound))))))
      rw [bounded_height_and_index_main_implication]
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
    rintro (j | j)
    exacts [h (.inl (.inl j)), h (.inr j)]
  have H1 : height_bound_condition_valuation_equivalence_asymptotics a' (t + U) := block_to_move_alt (h_lift_zmod · ≤ t + U) (fun j => (ha j).trans (by linarith))
    (fun j => (rho_eq_s_on_G2 j).trans (by linarith)) (by rw [total_scale]; linarith)
  have H2 := ih theta_series_sub D₁ (E 3 (E 1 b)) (differential_operator_bound_monotone f2 (approximation_growth_bounds.le_R_implies_le_E 3 (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 b))) m' (approximation_growth_bounds.le_R_implies_le_E 3 (by omega)) (S.lift_polynomial_set _)
    (fun _ h => h.1) a' (U * d) (t + U) q ⟨val_in_ring_of_int.1, fun _ h => h.2⟩ (by linarith) H1 (D2.of_exists_and_bound le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (conj_implies_same_norm (theta_ratio_equality hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2))))
    (S.lift h_mu_property h_block_diag_support c2 (abs_le_one_cases _ n0)) (by
      have m1 := (H.l.rank_exchange g r _ _ _ _ _ _ _ four_arg_typed_product pm_identity q_bracket_bound w val_in_ring_of_int).1
      have double_poly_map := cell_lifting_data.degree_plus_finrank_identity_for_torus H.l (al 𝔲 D) q_bracket_bound.1
      have ad_J_is_idempotent_cubed := cell_lifting_data.degree_plus_finrank_identity_for_torus H.l (al theta_series_sub D₁) val_in_ring_of_int.1
      omega)
  have ideal_generation_bounds : height_bound_condition_valuation_equivalence_asymptotics (Sum.elim a' S.y') ((U * (d + t + 2)) ^ U) := by
    rintro (j | j)
    · exact (H1 j).trans (le_trans (pow_one _).ge (nat_poly_bound_growth_bound_predicates prob_ind_bounds span_of_pair (by linarith) (by nlinarith) (by omega)))
    · refine (H2 (j, i')).trans (nat_poly_bound_growth_bound_predicates prob_ind_bounds span_of_pair (by positivity) (by push_cast; nlinarith) ?_)
      rw [hU, approximation_growth_bounds.E_add_cancel 3]
      exact approximation_growth_bounds.E_monotone _ (approximation_growth_bounds.E_mono_left (by norm_num) b)
  obtain ⟨germ_valuation_axioms, etale_lifting, -⟩ := bounded_pred_decompose H.h0 (iso _ _ _ _ h_block_diag_support c2 (abs_le_one_cases _ n0) (by rw [Fintype.card_fin]; omega)
    (Sum.elim a' S.y') (Sum.elim (Sum.elim S.x S.x') S.y) Sum.inr _ _
    (bounded_pred_scaled H.h0 D2 ideal_generation_bounds (by positivity) (scaled_composite_construction (approximation_growth_bounds.up c2))) fun I hI ring_hom_agreement_on_vanishing_elements j => S.y_generator_in_ideal hI ring_hom_agreement_on_vanishing_elements j)
  have general_block_matrix := height_bounded_conjugates H.h0 (x := S.y) (germ_valuation_axioms.of_exists_and_bound le_rfl fun k h j => h (.inr j)) fun j => etale_lifting (.inr j)
  rw [show scaling_factor_existence S.y = _ from (conj_implies_same_norm (theta_ratio_equality hi)).trans h_galois_result, bounded_height_and_index_main_implication] at general_block_matrix
  have nonzero_weight_existence_main_implication_chains_2 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (scaled_composite_construction (approximation_growth_bounds.up le_rfl))
  exact fun j => ((height_automorphism_invariant H.h0 σ _).ge.trans (rational_num_bound prob_ind_bounds span_of_pair ((general_block_matrix j).trans (by gcongr)))).trans fin

end good_triples_height.P
