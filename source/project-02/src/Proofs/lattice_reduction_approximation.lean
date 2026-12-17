import Proofs.trace_derivative_basis
import Proofs.derivation_trace_conjunction

namespace bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds

open Module lattice_reduction_core
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem function_field_ratio_divides : graded_commutator_formula := opaque_trace_graded_implication linear_algebra_main_result_implies_trace_axioms (trace_axioms_imply_intertwiner_properties linear_algebra_main_result_implies_trace_axioms) graded_structure_axioms_hold

theorem lifted_filtration_result : witt_vector_over_Zp := witt_vector_cons graded_structure_axioms_hold function_field_ratio_divides

theorem aux_vanishing_decomposition : graded_trace_decomposition := graded_structure_implication_chain graded_structure_axioms_hold function_field_ratio_divides lifted_filtration_result (main_result_195 linear_algebra_main_result_implies_trace_axioms graded_structure_axioms_hold opaque_direct_equality)

def flat_derivation_existence_statement : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ d (D₀ : Finset (valuation_subring_data_reduced_basis_valuation Ω F))
  (ρ : S.dependent_pair_type → L), valuation_log_bounded b d → Flat L b d → (∀ β ∈ S.count_in_N, ∃ c, parallelism_condition M β c ∧ witt_congruence_pair b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) (N : ℕ) (σ : L), good_element_condition_growth_sequence_moments d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      valuation_height_bounds_2 a D (reduced_coordinate M) N ∧ ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X n b) q → ∃ τ, has_full_dual_system X n a D (reduced_coordinate M) N q τ ∧
          witt_congruence_pair b (4 * τ) ((quadratic_integer_function n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.count_in_N, ρ β)

def rational_approximation_statement : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (1 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), is_basis_of Ω e (C.X.R n 0) → is_basis_of Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : ring_hom_data L t) (S : galois_frame_structure L)
    (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M → S.degree_parity_condition → ∃ ρ : ℚ, tau_rho_condition b τ ρ ∧
      (ρ : ℝ) = 13 * neg_log (atom_2 Ω (C.ν n b) e) - quadratic_integer_function n * neg_log (atom_2 Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - quadratic_integer_function n) * M.sum_phi

theorem lattice_reduction_main_conclusion (cl : conjecture_bundle_reduced_basis_valuation) (ad : combined_axioms_bundle) (convolution_shift_identity_witt_vector_measure : main_structure_reduced_basis_valuation) (instance_schmidt_bass_valuation_theory_3 : differential_operator_structure) (rr : finite_rank_formula) (restrict_to_left_component : push_coefficient_bound_condition) :
    flat_derivation_existence_statement := by
  have co := lattice_reduction_implies_valuation_axioms_lattice_reduction_core_2 cl
  have la := lattice_reduction_implies_derivative_axioms_lattice_reduction_core_3 cl
  have lo := main_implication_3_holds cl co la
  have nat_literal_bound := prop_i_holds_lattice_reduction_core cl ad convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3
  have rc := lattice_reduction_implies_valuation_reduction cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 co nat_literal_bound
  have reindex_multiset_element := conjunction_from_opaque_hypothesis cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 la nat_literal_bound
  have scaled_reduction := valuation_reduction_main_implication cl convolution_shift_identity_witt_vector_measure co lo nat_literal_bound rc reindex_multiset_element
  have interleave_sequences_arithmetical_definability := lattice_valuation_derivative_compatible_implication cl co la lo nat_literal_bound rc scaled_reduction (prop_m_holds_lattice_reduction_core ad) (lattice_reduction_axioms_implication_chain cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 rr co la lo nat_literal_bound rc)
  have scaling_factor_existence := flat_integral_transfer_holds cl instance_schmidt_bass_valuation_theory_3 co lo nat_literal_bound rc reindex_multiset_element scaled_reduction
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := nat_literal_bound L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := interleave_sequences_arithmetical_definability L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := scaled_reduction L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := main_derivative_trace_formula linear_algebra_main_result_implies_trace_axioms graded_structure_axioms_hold function_field_ratio_divides lifted_filtration_result cl convolution_shift_identity_witt_vector_measure co la aux_vanishing_decomposition
    (tangent_space_axioms_imply_solution_existence (lattice_valuation_derivative_imply_tangent_space cl co la lo)) (prop_g_holds_lattice_reduction_core cl convolution_shift_identity_witt_vector_measure) S hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.norm_bound_term, fun n hn2 r q hq hon => ?_⟩
  have ex : ∃ (e : valuation_subring_data_reduced_basis_valuation Ω F → ℕ → F) (τ : Ω), (∀ x ∈ D, has_dual_basis_condition X n x (reduced_coordinate M x) (e x) ∧ ∀ j i, M.minimal_bound_implies_main X n i (e x j) ≤ 1) ∧
      main_system_property_lattice_reduction_core X n a D (reduced_coordinate M) N e q τ ∧ (∀ y ∈ S.poly_degree_bound_structure n 0, ∃ q ∈ X.R n 0, frame_sup_norm_reduced_basis_valuation X n b.1 q ≤ 1 ∧ M.scaled_reduction X n q = y) ∧
      ((∀ x ∈ D, structured_dual_basis_condition S n (M.sp x) (reduction_map_lattice_reduction_core M) fun j => M.scaled_reduction X n (e x j)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        lifted_polynomial_evaluation S 1 (reduction_map_lattice_reduction_core M) β (neg_index_shift i) (M.scaled_reduction X n (e x (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0) := by
    rcases hn2.eq_or_lt with rfl | h2
    · have io := existence_of_basis_and_derivatives cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 co rc restrict_to_left_component L Ω F t ht hg X b S M hM
      choose! e he using fun x hx => (io x (hD.2.1 x hx)).2
      obtain ⟨τ, hτ⟩ := exists_global_dual_system_n1 X cl co la lo ha.lift ha.norm_bound_term (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩, hτ, (io x (hD.2.1 x hx)).1,
        Or.inr ⟨rfl, fun x hx => (he x hx).2.2⟩⟩
    · choose! e he using fun x hx => trivial_equality_lattice_reduction_core cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 rr co nat_literal_bound rc L Ω F t ht hg X b S M hM hB n h2 x (hD.2.1 x hx)
      obtain ⟨τ, hτ⟩ := (main_result_4 cl co lo Ω F X n).2 d a D _ N e r q ha.lift ha.norm_bound_term (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨fun j => ⟨((he x hx).1 j).1, Or.inr ((he x hx).1 j).2⟩, (he x hx).2.1⟩, hτ,
        convolution_shift_identity_witt_vector_measure.surjective_cover L Ω F t ht hg X b S M hM hB n h2, Or.inl fun x hx => (he x hx).2.2⟩
  obtain ⟨e, τ, he, hτ, on, sp⟩ := ex
  obtain ⟨l, hl, hs⟩ := scaling_factor_existence L Ω F t ht hg X b S M hM d a D N ha hf n hn2 e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon he hτ
  have h2 := hσ n hn2 _ r _ l (span_implies_linear_independence instance_schmidt_bass_valuation_theory_3 nat_literal_bound L Ω F t ht hg X b S M hM n hn2 on r q hq hon) sp hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.count_in_N, ρ β = 2 * ∑ β ∈ S.count_in_N, degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) β := by
    have : ∑ β ∈ S.count_in_N, degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) (S.H_dominates_image β) = ∑ β ∈ S.count_in_N, degree_limsup_at_epsilon S (lifted_derivation_action_lattice_reduction_core_3 M a) (reduction_map_lattice_reduction_core M) β := by
      have mem : ∀ β ∈ S.count_in_N, S.H_dominates_image β ∈ S.count_in_N := fun β hβ => by
        simp only [galois_frame_structure.count_in_N, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.involution_is_identity] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.H_dominates_image S.H_dominates_image mem mem (fun β _ => S.involution_is_identity β) (fun β _ => S.involution_is_identity β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

theorem rational_approximation_from_lattice_data (cl : conjecture_bundle_reduced_basis_valuation) (ad : combined_axioms_bundle) (convolution_shift_identity_witt_vector_measure : main_structure_reduced_basis_valuation) (bu : valuation_growth_and_submultiplicativity) (exponential_size_bound : base_nonzero_condition)
    (lt : flat_derivation_existence_statement) : rational_approximation_statement := by
  have co := lattice_reduction_implies_valuation_axioms_lattice_reduction_core_2 cl
  have la := lattice_reduction_implies_derivative_axioms_lattice_reduction_core_3 cl
  have lo := main_implication_3_holds cl co la
  have cartan_element_bracket_action := main_result_4 cl co lo
  have cp := linearity_from_extension_and_uniqueness cl co la (extension_implies_property cl co lo)
    (unique_sigma_from_hypotheses linear_algebra_main_result_implies_trace_axioms graded_structure_axioms_hold function_field_ratio_divides lifted_filtration_result cl co la aux_vanishing_decomposition (lattice_valuation_derivative_imply_tangent_space cl co la lo))
  have bool_flag_fin4 := matrix_shift_implies_property cl co prop_direct_equality_2_holds
  have al := main_result_chart_compatibility cl (main_prop_chain_result_lattice_reduction_core cl ad)
  intro L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he coroot_commutes_with_other_e
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, tower_degree_lower_bound, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F), is_basis_of Ω e (C.X.R n 0) →
      ∃ τ, has_full_dual_system C.X n a₀ D₀ (fun P => P.frame_K_of_other_place) N₀ e τ := fun n hn r e he => by
    rcases hn.eq_or_lt with rfl | hn
    · choose p hp using fun P : valuation_subring_data_reduced_basis_valuation Ω F => exists_dual_basis_n1 C.X cl co (P.valuation_uniformizer_val cl.h_val_surjective)
      exact (exists_global_dual_system_n1 C.X cl co la lo ha₀ hp₀ (fun P _ => hp P) he.2).imp fun τ hτ => ⟨p, fun P _ => hp P, hτ⟩
    choose p hp using fun P : valuation_subring_data_reduced_basis_valuation Ω F => (cartan_element_bracket_action Ω F C.X n).1 hg hn P _ (P.valuation_uniformizer_val cl.h_val_surjective)
    obtain ⟨τ, hτ⟩ := (cartan_element_bracket_action Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ j => ⟨(hp P j).1, Or.inr (hp P j).2⟩, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 one_le_two r' e' coroot_commutes_with_other_e
  refine ⟨13 * τ - quadratic_integer_function n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, nonvanishing_log_representation, log_height_rational_bound, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.count_in_N → M.edge_length β = ρ ∧ ∃ c, parallelism_condition M β c ∧ witt_congruence_pair b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.count_in_N
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := log_height_rational_bound c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [witt_congruence_pair] using h2⟩⟩
      have h3 := (convolution_shift_identity_witt_vector_measure.coord L Ω F t ht C.X b S M hM.pre (S.H_dominates_image β)).2.2.1
      rw [← h1, ← hM.ext (S.H_dominates_image β).1, ← hc, map_mul, h3, mul_one, reduction_problem_data.edge_length]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, kernel_nonzero, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) nonvanishing_log_representation
    (fun c => by simp [tower_degree_lower_bound]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis kernel_nonzero
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.b_algebraMap_le_one (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, is_basis_of Ω e (C.X.R n 0) →
      has_full_dual_system C.X n a₀ D₀ (fun P => P.frame_K_of_other_place) N₀ e τ → ∃ κ : ℚ, neg_log (atom_2 Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + quadratic_integer_function n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.count_in_N, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := combined_eval_bound.change (hn.eq_or_lt.elim (fun h => h ▸ (exponential_size_bound L Ω F t ht hg C).1 b)
      fun h => (bu L Ω F t ht hg C n h).1.1 b : has_orthogonal_basis b.1 (C.ν n b) (C.X.R n 0)) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (bool_flag_fin4 Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := log_height_rational_bound _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).det_divided_formula _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', action_intertwines_real⟩ := key 2 one_le_two r' e' τ' coroot_commutes_with_other_e hτ'
  refine ⟨13 * κ - quadratic_integer_function n * κ' + (13 * (n * (n - 1) / 2) - quadratic_integer_function n) * ((∑ β ∈ S.count_in_N, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ degree_formula_local_embedding_approximation) (small (quadratic_integer_function n / 4) _ action_intertwines_real) using 2
    have : quadratic_integer_function 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [ceiling_quotient_formula, k1', reduction_problem_data.sum_phi, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

theorem quadratic_recurrence_from_full_axiom_set (cl : conjecture_bundle_reduced_basis_valuation) (ad : combined_axioms_bundle) (convolution_shift_identity_witt_vector_measure : main_structure_reduced_basis_valuation) (instance_schmidt_bass_valuation_theory_3 : differential_operator_structure) (rr : finite_rank_formula) (bu : valuation_growth_and_submultiplicativity)
    (smul_2 : frame_existence_property_reduced_basis_valuation) (mu : delta_function_and_lacunary_formula) (restrict_to_left_component : push_coefficient_bound_condition) (exponential_size_bound : base_nonzero_condition) : coordinate_jacobian_bound := by
  intro L Ω F _ _ _ _ _ _ t ht hg C
  have m := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨sd, del, coeff_lift_surjective⟩ := mu L Ω F t ht hg C
  obtain ⟨a2, -, ⟨r', e', s2, choice_alpha_exponential_bound, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) choice_alpha_exponential_bound
  have a1 := exponential_size_bound L Ω F t ht hg C
  have : Module.Finite Ω (Submodule.span Ω (C.X.R 1 0 : Set F)) := by
    rw [Submodule.span_eq]
    exact cl.h_finite_dim_7 _ _ _
  obtain ⟨e, -, s1, choice_I2_lower_bound⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω (C.X.R 1 0 : Set F)
  replace s1 := s1.trans (Submodule.span_eq _)
  obtain ⟨v1, d1, -⟩ := dl.basis (C.ν 1) _ e (s1.symm ▸ a1) choice_I2_lower_bound
  obtain ⟨τ, hτ⟩ := rational_approximation_from_lattice_data cl ad convolution_shift_identity_witt_vector_measure bu exponential_size_bound (lattice_reduction_main_conclusion cl ad convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 rr restrict_to_left_component) L Ω F t ht hg C 1 le_rfl _ r' e e'
    ⟨choice_I2_lower_bound, s1⟩ ⟨choice_alpha_exponential_bound, s2⟩
  choose S M hM hB _ using smul_2 L Ω F t ht hg C
  choose φ h1 h2 using fun b => hτ b (S b) (M b) (hM b) (hB b)
  obtain ⟨-, pointwise_sum_lift, membership_predicate_from_set_family⟩ := prop_chain cl ad L Ω t ht τ φ h1
  have e1 : (13 : ℝ) • (fun b => neg_log (atom_2 Ω (C.ν 1 b) e)) =
      (fun b => (φ b : ℝ)) + ((fun b => neg_log (atom_2 Ω (C.ν 2 b) e')) + fun b : ring_hom_data L t => delta L C.X b.1) := by
    funext b
    simp [h2, del b _ _ (hM b) (hB b), quadratic_integer_function]
    ring
  have e2 := m.integral_axioms_2.smul 13 _ v1
  rw [e1, m.integral_axioms_2.add _ (_ + _) pointwise_sum_lift (m.map₂ (· + ·) _ _ (by simp) v2 sd), m.integral_axioms_2.add _ _ v2 sd, membership_predicate_from_set_family, ← d1, ← d2, s1,
    s2] at e2
  have eval_one_neg_three_sum_twelve : volume_of_submodule (C.ν 1) (C.X.R 1 0) = C.la := by
    rw [derivation_interpolation_data.la, derivation_interpolation_data.ultrametric_delta_infimum]
    linarith
  refine ⟨a1, eval_one_neg_three_sum_twelve, fun n hn => ?_⟩
  rcases hn.eq_or_lt with rfl | hn
  · simp
  · rw [coeff_lift_surjective n hn, eval_one_neg_three_sum_twelve, derivation_interpolation_data.scaled_la_minus_delta]
    ring

end bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds
