import Proofs.inductive_fiber_predicates
import Proofs.neighborhood_counting_approximation

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace automorphic_transfer_framework.J
open almost_complex_lattice_automorphic automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Matrix Metric MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds is_algebraically_dependent)
open theta_series_lie_algebra (pair_well_formed fixes_low_vectors hom_preserves_smul)
open theta_series_lie_algebra.N (subset_X F_equivalence_transfer frac_ring_poly_relation_is_symmetric eval_monomial_eq)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {κ κ' S : Type} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (h3 : 3 ∣ M)
include a x₀ trace_nonneg_from_posdef l1 h3
omit trace_nonneg_from_posdef l1 h3
theorem _root_.diophantine_height_bound.property_from_lb {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (y₀ : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (placeholder_lie_algebra_identities_and_trace_bounds_3 : finite_epsilon_approximation_property) (placeholder_lie_algebra_identities_and_trace_bounds_2 : approximation_transfer_property_automorphic_transfer_framework) : diophantine_height_bound.final_conclusion_conjunction infinite_place_coefficient_data := fun am trace_nonneg_from_posdef _ l1 m_divisible_by_three monomial_to_poly weighted_matrix_sum al two ju cn => by
  have key : ∀ g, good_triples_height.holds_for_all_matrices infinite_place_coefficient_data g fun M => ∀ r 𝔲 (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲), 3 ∣ M → ∀ (B : augmented_filter_structure g) (κ : Type) [Fintype κ] (θ : vec_2 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (good_triples_height.holds_for_all_matrices.tower_le_prod (lb.good g) (al g)) (good_triples_height.holds_for_all_matrices.tower_le_prod (good_triples_height.holds_for_all_matrices.tower_le_prod (monomial_to_poly g) (weighted_matrix_sum g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨monomial_to_poly, weighted_matrix_sum⟩, ju⟩ r 𝔲 D h3 B κ _ θ hl_bound hb => show (∀ V (ε : ℝ), ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (theta_specialization (slice_by_index D.θ θ)) (closure_transfer_across_spans M 𝔲 p) = k ∧
          theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lie_algebra_approximation_property 𝔲 N s.1 p.1 ∧ sc_reaches_class B.E N (B.shifted_value p) (B.shifted_value s)) → (∀ p ∈ F, ∀ q ∈ F, valid_params_probabilistic_independence_bounds (slice_by_index D.θ θ p) (slice_by_index D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, level_relation (B.X r) (slice_by_index D.θ θ) (closure_transfer_across_spans M 𝔲) V p) ∧ orbit_height_growth (B.X r) (slice_by_index D.θ θ) (closure_transfer_across_spans M 𝔲) (bound_predicate M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 3, divisibility_structure PP (min c₀ c₁) (map_submodule_by_linear γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => theta_series_lie_algebra.N.shrinking_constant_preserves_property c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.sl2_det_approx _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, q_bracket_bound, pm_identity⟩ := weighted_matrix_sum r 𝔲 D h3 B κ θ hl_bound hb
    have top_level_sigma_equals_base := fun S Q => top (S := S) (Q := Q) a x₀ trace_nonneg_from_posdef l1 h3 hg D hb.model.ne M0 (monomial_to_poly r 𝔲 D h3 B κ θ hl_bound hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ hl_bound hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((q_bracket_bound ⊤).1 W).1 h).1) pm_identity (ju r 𝔲 D h3 B κ θ hl_bound hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := mul_comm_le_mul_pow_add a l1 D.symm x₀ y₀ trace_nonneg_from_posdef two q
      refine (top_level_sigma_equals_base _ _ (main_approximation_theorem_integrality_and_diophantine_approximation a x₀ l1 D.symm q y₀ two (a.b.ps_val_galois g r M _ _ hg) hb fun β _ δ ε hε => counting_bound_product_set a x₀ l1 choice_q_H_pi_bound c0 hε placeholder_lie_algebra_identities_and_trace_bounds_3 placeholder_lie_algebra_identities_and_trace_bounds_2 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, bound_g_by_beta_J, height_one_spectrum_at_five, v6, colon_bound_2⟩ := hF p m
      exact (nb _ s hs p (subset_X hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, bound_g_by_beta_J, height_one_spectrum_at_five, Nat.cast_le.2 (Nat.le_floor v6), colon_bound_2⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, and_le_E6 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (top_level_sigma_equals_base _ _ (approximation_property_from_uniform_estimate a l1 D.symm fun β _ δ ε hε => base_modular_form_count_bound c0 hε placeholder_lie_algebra_identities_and_trace_bounds_3 cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, bound_g_by_beta_J⟩ := hF p m
    obtain ⟨integer_matrix_one, total_scale, -⟩ := transfer_property_under_alpha a l1 D.symm (subset_X hV v) u
    rw [closure_transfer_across_spans, ← total_scale] at bound_g_by_beta_J
    obtain ⟨γ₀, g1, δ₀, g2, w, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := bound_g_by_beta_J.le (element_in_closure ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z integer_matrix_one).1).1).1)
    obtain ⟨w_of_EE_identity, w_of_WEx_identity, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w eta2_over_eta3_cubed
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((trace_nonneg_from_posdef g r B).1 γ₀ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l g1) δ₀ (set_antitone_in_M x₀.lv _ h3 g2)) ((trace_nonneg_from_posdef g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, sum_bounded_by_next_growth, opaque_implication_3⟩ := t' l'
    obtain ⟨implies_four_properties, implies_conjunction_of_properties, roundtrip, -⟩ := t2 w w_of_EE_identity
    rw [← show z = map_submodule_by_linear γ₀ δ₀ w from analytic_zeta_polynomial_dependence_result] at implies_four_properties implies_conjunction_of_properties roundtrip
    obtain ⟨-, t8, t9, -⟩ := opaque_implication_3 z implies_four_properties
    refine ⟨l'', t8 (implies_conjunction_of_properties ((((L _ _).1 v2).2 w).1 eta2_over_eta3_cubed)), and_le_E6 (sum_bounded_by_next_growth _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (box_sum_over_finite_set a x₀ trace_nonneg_from_posdef l1 h3 choice_q_H_pi_bound m_divisible_by_three D.symm implies_four_properties (roundtrip.ge.trans ?_))).trans (transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 D.symm i d integer_matrix_one).2.1.le)⟩
    rintro _ ⟨o, one_le_I_one, rfl⟩
    exact bound_g_by_beta_J.ge ⟨γ₀, g1, δ₀, g2, o, w_of_WEx_identity.le one_le_I_one, rfl⟩
  exact ⟨fun g => good_triples_height.holds_for_all_matrices.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => good_triples_height.holds_for_all_matrices.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩
end automorphic_transfer_framework.J
end
