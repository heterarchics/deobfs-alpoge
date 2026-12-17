import Proofs.derivation_height_bounds
import Proofs.definable_valuation_fields
import Proofs.bounded_degree_varieties

noncomputable section

open MvPolynomial NumberField IsDedekindDomain derivation_frame_existence IntermediateField

namespace ideal_saturation_main_theorems.B

def finiteness_of_family_statement : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)), existence_of_contracting_extension K → T.Finite →
  Finite (R ≃ₐ[Ω] R) → (∀ W ∈ 𝓕, derivation_approximation_framework.field_extension_finitely_generated K W ∧ derivation_approximation_framework.algebraic_elements_in_bottom K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    galois_ramification_condition O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.Finite

def kahler_metric_condition {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (π : O) (J : Ideal (exponential_map_posdef N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := IsDiscreteValuationRing V ∧ derivation_approximation_framework.proper_analytic_action_data V (algebraMap K R π) ∧
  (∀ (f : exponential_map_posdef N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ saturation_2 (J ⊔ Ideal.span {C π}))) ∧
  ∀ w ∈ V, ∃ (f g : exponential_map_posdef N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ saturation_2 (J ⊔ Ideal.span {C π}) ∧
    w = aeval x (map O.subtype f) / aeval x (map O.subtype g)

def induction_scheme_ambient_hypotheses_valuation_transfer_3 (Q : ∀ (N _n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (_ : O)
    (_ : Ideal (exponential_map_posdef N O)) (_ : Fin N → R), Prop) : Prop := ∀ (N n d : ℕ) (K R : Type) [Field K] [CharZero K] [Field R]
  [Algebra K R] (O : ValuationSubring K) (π : O) (I : Ideal (exponential_map_posdef N K)) (x : Fin N → R), IsDiscreteValuationRing O →
    Irreducible π → entropy_axioms_full n d 0 0 I → good_ideal_structure_2.good_ideal_structure n (I.comap (map O.subtype)) → bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity I x →
      Q N n K R O π (I.comap (map O.subtype)) x

def gauss_norm_2 : Prop := induction_scheme_ambient_hypotheses_valuation_transfer_3 fun _ _ _ _ _ _ _ _ π J x => ∃ V, kahler_metric_condition π J x V

def derivation_bound_condition {n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (V : ValuationSubring R)
    (D : Fin n → Derivation K R R) : Prop := ∃ ρ : R, ρ ≠ 0 ∧
  (∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D u) ≤ V.valuation ρ) ∧ ∀ m g, derivation_approximation_framework.full_data_transcendence_bounded_freeness D m (fun _ => 1) g →
    V.valuation g ≤ V.valuation ρ ^ m → ∀ V' : ValuationSubring R, (∀ c ∈ O, algebraMap K R c ∈ V') → derivation_approximation_framework.tale_point_data D V' m g 1

def derivation_bound_statement : Prop := induction_scheme_ambient_hypotheses_valuation_transfer_3 fun _ n K R _ _ _ O π J x => ∀ V (y : Fin n → R) (D : Fin n → Derivation K R R),
  kahler_metric_condition π J x V → derivation_approximation_framework.tangent_space_structure y D → derivation_bound_condition O V D

def uniqueness_of_good_valuation : Prop := induction_scheme_ambient_hypotheses_valuation_transfer_3 fun N n K R _ _ _ O π J x => ∀ (d' : ℕ) (I' : Ideal (exponential_map_posdef N K)) (x' : Fin N → R) V V',
  entropy_axioms_full n d' 0 0 I' → good_ideal_structure_2.good_ideal_structure n (I'.comap (map O.subtype)) → bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity I' x' →
  Algebra.trdeg K R = n → GT.transcendence_basis_derivation_property K R → kahler_metric_condition π J x V → kahler_metric_condition π (I'.comap (map O.subtype)) x' V' → V = V'

def automorphism_triviality_ambient_hypotheses_valuation_transfer : Prop := ∀ (R : Type) [Field R] (V : ValuationSubring R) (π : R) (γ : R ≃+* R) (e : ℕ),
  IsDiscreteValuationRing V → derivation_approximation_framework.proper_analytic_action_data V π → γ π = π → galois_ramification_condition V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def ring_hom_equality_on_ratios : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (S : Finset (HeightOneSpectrum (𝓞 K))) (I I' : Ideal (exponential_map_posdef N K))
  (x x' : Fin N → R) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I →
  bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I' → bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K Ω))) x →
  bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (I'.map (map (algebraMap K Ω))) x' →
  O.valuation ((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : Ω) = 1 → galois_ramification_condition O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

structure ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer : Prop extends auxiliary_data_spectral_sl2_analytic, irreducibility_data where
  c_prime_is_valid : structure_differentiable_at_zero
  rings : finite_set_extension_ideal_saturation_main_theorems
  product : scalar_tower_divisibility
  root : local_solution_data_group_action_analytic_solution
  valuation_transfer_6 : smooth_implies_integrally_closed_ideal_saturation_main_theorems_3
  fraction_ring_smooth : fraction_ring_smooth_existence
  local_ring_unit_property_2 : local_ring_unit_property
  resolve : coordinate_ratio_extension
  cone_finite_set_vanishing : coeff_in_support_range
  root_sep_bounds : root_separation_integral_bounds
  field_gen_discriminant : field_generation_and_discriminant_condition
  covering_basic_props : derivation_extension_property_ideal_saturation_main_theorems
  choose_subfamily : triviality_implies_triviality
  bounded : bounded_height_number_field_conditions
  derivation_valuation_main_2 : derivation_valuation_main
  finite_witness : finite_witness_bound
  scaling_pres_cond : matrix_bound_from_derivative_estimate
  valuation_mem_alg_closed : valuation_membership_alg_closed
  specialization_extension_property_valuation_independence_properties : residue_map_valuation_subring
  dvr_characterization_of_range : discrete_val_ring_membership
  noetherian_prop : noetherian_property_ideal_saturation_main_theorems
  derivation_preserves_integral_2 : derivation_preserves_integral
  valuation_descent : prop_descent_to_base_field
  h_subalgebra_smooth : ratio_subalgebra_smooth
  base_change_property : property_base_change_ideal_saturation_main_theorems_2
  glue : derivation_frame_existence.field_structure_main_convergence
  prop_fg_over_q : derivation_frame_existence.property_from_finitely_generated_over_q
  f_is_additive : W.entropy_admissibility
  cut : W.main_sieve_estimate
  discrete_val_span : W.discrete_valuation_span_property
  order : W.Order
  inductive_step_prop : W.inductive_step_property_ideal_theory_main
  eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework
  galois_fixed_matrix_entries : derivation_approximation_framework.valuation_ring_special_element_existence
  shift_deriv : derivation_approximation_framework.analytic_divisor_factorization
  implies_valuation_bound_transcendence_basis_replacement : derivation_approximation_framework.valuation_over_or_comap
  sub : derivation_approximation_framework.subgroup_from_local_data
  down : derivation_approximation_framework.approximation_descent
  top_derivation_valuation_main_theorems_12 : derivation_approximation_framework.field_data.transfer_property_property
  h_subst_to_finite_stab : ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], GT.transcendence_basis_derivation_property k K →
    Finite (K ≃ₐ[k] K)

structure main_axiom_structure : Prop where
  valuation_bound_adjoin : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → valuation_bound_under_adjoin
  main_inductive_statement : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → valuation_bound_under_adjoin → main_inductive_statement_ambient_hypotheses_valuation_transfer
  complex_reduction : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → complex_reduction_statement
  descent_conclusion_2 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → descent_conclusion
  nonzero_condition_2 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → bounded_valuation_condition_prop
  valuation_transfer_implies : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → bounded_valuation_with_parameters_prop
  dom : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → bounded_integral_family_bilinear_form_shift_operator
  main_axiom_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → bounded_integral_family_bilinear_form_shift_operator → conditional_bounded_valuation_property_prop
  axiom_structure_exists_2 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → axiom_structure_exists
  inductive_step_4 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → inductive_step_bound_ambient_hypotheses_valuation_transfer
  main_axiom_field : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → inductive_step_bound_ambient_hypotheses_valuation_transfer → integrality_condition_ambient_hypotheses_valuation_transfer
  axiom_chain : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → global_presentation_existence_conjecture → main_inductive_statement_ambient_hypotheses_valuation_transfer → complex_reduction_statement → descent_conclusion → bounded_valuation_condition_prop → bounded_valuation_with_parameters_prop → conditional_bounded_valuation_property_prop → axiom_structure_exists → inductive_step_bound_ambient_hypotheses_valuation_transfer → main_approximation_property_ambient_hypotheses_valuation_transfer
  valuation_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → axiom_structure_exists → integrality_condition_ambient_hypotheses_valuation_transfer → main_approximation_property_ambient_hypotheses_valuation_transfer → nonvanishing_with_valuation_control
  spec : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → Spec
  drop : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → Spec → transfer_of_degree_bound
  descend : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → ramification_height
  fixed_field_of_equivariance : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → transfer_of_degree_bound → ramification_height → ratio_bounded_by_infimum
  transfer_to_alg_closed : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → transfer_of_degree_bound → transfer_to_algebraically_closed
  valuation_bound_derivations : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → axiom_structure_exists → nonvanishing_with_valuation_control → transfer_to_algebraically_closed → valuation_bound_with_derivations_ambient_hypotheses_valuation_transfer
  adapt : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → transcendence_basis_valuation_condition
  core_K_indexed : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → transcendence_basis_valuation_condition → descent_data_frobenius_lifting
  separable_integral_fixed_by_galois : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → descent_data_frobenius_lifting → scaled_increment_density
  dual_algebraic_independence_valuation_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → dual_valuation_transfer_consequence
  valuation_transfer_5 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → axiom_structure_exists → Spec → transfer_of_degree_bound → ramification_height → ratio_bounded_by_infimum → valuation_bound_with_derivations_ambient_hypotheses_valuation_transfer → scaled_increment_density → finite_adjoin_valuation_covering → dual_valuation_transfer_consequence → transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer
  frame_ratio : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → derivation_log_divisor_existence → derivation_decomposition_with_jacobian_ambient_hypotheses_valuation_transfer
  height_bound_inequality : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → height_bound_and_finite_place_inequality
  valuation_divisibility_axioms : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change
  good_point_exists : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → existence_good_point_prime_generates
  generic_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → existence_good_point_prime_generates → generic_transfer_property
  spec_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → generic_transfer_property → specialization_property_ambient_hypotheses_valuation_transfer_3
  exists_derivation_on_quotient_by_principal_ideal : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → mordell_heights_and_laurent_derivatives
  uniform_spec_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → uniform_specialization_over_algebraically_closed
  height_bound_prop : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → mordell_heights_and_laurent_derivatives → uniform_specialization_over_algebraically_closed → height_bound_property_ambient_hypotheses_valuation_transfer
  height_bound_nf_transfer : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → axiom_structure_exists → transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer → height_bound_via_auxiliary_polynomial → good_point_uniqueness_and_base_change → specialization_property_ambient_hypotheses_valuation_transfer_3 → height_bound_property_ambient_hypotheses_valuation_transfer → height_bound_over_number_fields_ambient_hypotheses_valuation_transfer
  ideal_gen_bound : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → ideal_generation_bound
  ideal_generation_with_spectrum_2 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → existence_good_point_prime_generates → ideal_generation_bound → ideal_generation_with_spectrum
  explicit_height_bound_theorem : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → height_bound_over_number_fields_ambient_hypotheses_valuation_transfer → ideal_generation_with_spectrum → bounded_degree_ideal_equigenericity.height_bound_theorem
  galois_group_fixing_set : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → existence_good_point_prime_generates → bounded_degree_ideal_equigenericity.height_bound_theorem → bounded_degree_ideal_equigenericity.algebraic_elements_in_bottom
  finiteness_statement_2 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → finiteness_of_family_statement
  dual_frame_valuation_extension_dual_height_bound_instances : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → gauss_norm_2
  derivation_bound_3 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → valuation_bound_under_adjoin → derivation_bound_statement
  uniqueness_x : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → derivation_bound_statement → uniqueness_of_good_valuation
  valuation_transfer_implies_triviality : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → automorphism_triviality_ambient_hypotheses_valuation_transfer
  ring_hom_eq_ratios : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → existence_good_point_prime_generates → gauss_norm_2 → uniqueness_of_good_valuation → automorphism_triviality_ambient_hypotheses_valuation_transfer → ring_hom_equality_on_ratios
  finite_set_covers_transformed_polynomials : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → existence_good_point_prime_generates → finiteness_of_family_statement → ring_hom_equality_on_ratios → bounded_degree_ideal_equigenericity.algebraic_elements_in_bottom → bounded_degree_ideal_equigenericity.computable_enumeration_number_fields

theorem main_result_derivation_frame_existence (o : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer) (q : main_axiom_structure) (h_global_pres : global_presentation_existence_conjecture) (h_finite_cover : finite_adjoin_valuation_covering) : transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer :=
  have h_q_apply_19 := q.valuation_bound_adjoin o
  have composed_map := q.main_inductive_statement o h_q_apply_19
  have q_apply_7 := q.complex_reduction o
  have q_applied_7 := q.descent_conclusion_2 o
  have h_q_9 := q.nonzero_condition_2 o
  have h_q_apply_4 := q.valuation_transfer_implies o
  have gaussian_summability_bound := q.dom o
  have h_applied_12 := q.main_axiom_transfer o gaussian_summability_bound
  have h_q_prop_2 := q.axiom_structure_exists_2 o
  have q_o_2 := q.inductive_step_4 o
  have h_q_bound_6 := q.main_axiom_field o q_o_2
  have h_q_result2 := q.axiom_chain o h_global_pres composed_map q_apply_7 q_applied_7 h_q_9 h_q_apply_4 h_applied_12 h_q_prop_2 q_o_2
  have h_q_apply_7 := q.valuation_transfer o h_q_prop_2 h_q_bound_6 h_q_result2
  have q_spec := q.spec o
  have q_drop_result := q.drop o q_spec
  have h_descend := q.descend o
  have h_fixed_field := q.fixed_field_of_equivariance o q_drop_result h_descend
  have h_q_apply_8 := q.transfer_to_alg_closed o q_drop_result
  have q_composed_eval := q.valuation_bound_derivations o h_q_prop_2 h_q_apply_7 h_q_apply_8
  have q_adapted := q.adapt o
  have h_core_indexed := q.core_K_indexed o q_adapted
  have separable_integral_fixed := q.separable_integral_fixed_by_galois o h_core_indexed
  have h_alg_indep_transfer := q.dual_algebraic_independence_valuation_transfer o
  have valuation_transfer_2 := q.valuation_transfer_5 o h_q_prop_2 q_spec q_drop_result h_descend h_fixed_field q_composed_eval separable_integral_fixed h_finite_cover h_alg_indep_transfer
  valuation_transfer_2

theorem main_composite_bound (o : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer) (q : main_axiom_structure) (valuation_transfer_2 : transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer) (h_height_bound_45 : height_bound_via_auxiliary_polynomial) :
    bounded_degree_ideal_equigenericity.height_bound_theorem ∧ bounded_degree_ideal_equigenericity.algebraic_elements_in_bottom ∧ bounded_degree_ideal_equigenericity.computable_enumeration_number_fields :=
  have h_q_apply_19 := q.valuation_bound_adjoin o
  have h_q_prop_2 := q.axiom_structure_exists_2 o
  have h_q_prop_4 := q.valuation_divisibility_axioms o
  have h_q_prop_3 := q.good_point_exists o
  have h_q_applied_13 := q.generic_transfer o h_q_prop_4 h_q_prop_3
  have q_applied_6 := q.spec_transfer o h_q_prop_4 h_q_applied_13
  have exists_derivation := q.exists_derivation_on_quotient_by_principal_ideal o
  have h_q_11 := q.uniform_spec_transfer o
  have q_apply_2 := q.height_bound_prop o h_q_prop_4 exists_derivation h_q_11
  have h_result_29 := q.height_bound_nf_transfer o h_q_prop_2 valuation_transfer_2 h_height_bound_45 h_q_prop_4 q_applied_6 q_apply_2
  have term_jjscum := q.ideal_gen_bound o
  have h_q_witness := q.ideal_generation_with_spectrum_2 o h_q_prop_4 h_q_prop_3 term_jjscum
  have h_genus_bound := q.explicit_height_bound_theorem o h_result_29 h_q_witness
  have h_galois_fix := q.galois_group_fixing_set o h_q_prop_4 h_q_prop_3
  have q_field := q.finiteness_statement_2 o
  have h_28 := q.dual_frame_valuation_extension_dual_height_bound_instances o
  have h_q_apply_20 := q.derivation_bound_3 o h_q_apply_19
  have q_applied_11 := q.uniqueness_x o h_q_apply_20
  have q_eval_5 := q.valuation_transfer_implies_triviality o
  have h_q_apply_27 := q.ring_hom_eq_ratios o h_q_prop_4 h_q_prop_3 h_28 q_applied_11 q_eval_5
  have finite_cover_transformed := q.finite_set_covers_transformed_polynomials o h_q_prop_4 h_q_prop_3 q_field h_q_apply_27
  ⟨h_genus_bound, h_galois_fix h_genus_bound, finite_cover_transformed (h_galois_fix h_genus_bound)⟩

end ideal_saturation_main_theorems.B
