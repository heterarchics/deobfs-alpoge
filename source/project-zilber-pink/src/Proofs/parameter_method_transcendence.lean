import Proofs.diophantine_approximation_props
import Proofs.neighborhood_counting_approximation
import Proofs.poly_separation_growth_bounds

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.J
open almost_complex_lattice_automorphic automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Matrix Metric MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds is_algebraically_dependent)
open theta_series_lie_algebra (pair_well_formed fixes_low_vectors)
open theta_series_lie_algebra.N (subset_X F_equivalence_transfer frac_ring_poly_relation_is_symmetric)
open approximation_growth_bounds (complex_structure_matrix)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {κ κ' S : Type}
def bounded_matrix_approximation_condition (d : ℕ) (p : B.P r) : Prop := good_triples_height.is_bounded_matrix p.1 ∧ fast_growing_bounds_algebraic.divisibility_structure B.D d p.2
theorem bounded_matrix_approximation_condition.lift_zero_mem {d} {p : B.P r} (h : bounded_matrix_approximation_condition d p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
def SolutionBundle (Θ : B.P r → κ → ℂ) (𝔲 : theta_series_lie_algebra.Sub r) (Q : S → ℕ → B.P r → Prop) (d C : ℕ) : Prop :=
  ∀ (e : ℕ) (β : Type) (f : β → MvPolynomial κ ℂ), 0 < e → e ≤ d → (∀ i, complex_structure_matrix Set.univ d (f i)) → ∀ s (k N : ℕ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, bounded_matrix_approximation_condition d p ∧ (∀ i, eval (Θ p) (f i) = 0) ∧ product_height (combined_lie_algebra 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ (1 / (e : ℝ)) < F.card →
    ∃ x : ℂ → B.P r, is_good_embedding_p_adic_galois_framework x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (Θ (x t)) (f i) = 0) ∧
      ∀ l, compatible_tau_lie l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set l (x 0)) → is_algebraically_dependent (1 + product_height (l ⊓ combined_lie_algebra 𝔲 (x 0)) (x 0)) fun t => to_lex_ordering (x t)
theorem ad_scaling_real_extended {N c e : ℕ} {Y : ℝ} (e0 : 0 < e) (eigenvalue_condition_pullback : 1 ≤ Y) (h_lie_bracket : N ≤ Y) :
    (((N + 2) ^ (c + 1) : ℕ) : ℝ) ^ (1 / (((c + 1) * e : ℕ) : ℝ)) ≤ 3 * Y ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (c + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), one_div]
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (show _ ≤ 3 * Y by push_cast; linarith) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 e0))).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg (by linarith) _)
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) {Φ : ℕ → ℕ} {𝒮 : zeta_measure_structure} {𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲} {d : ℕ}
include a l1
theorem parameter_method_main_application (h : diophantine_approximation_bounds_7.analytic_continuation_at_level_six Φ 𝒮) (lv : good_triples_height.OpSubgroupStructure 6 g M) (φ : pair_nb_condition 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (amf_construction : diophantine_approximation_bounds_7.size_bound_condition_good_triples_height ⟨r, 𝔲, 𝒟, B⟩ d) : SolutionBundle (slice_by_index (theta_series_lie_algebra.co M) ((𝒮.C B.D).θ M)) 𝔲
    (fun (_ : Unit) N p => ∃ l, good_sequence_properties l p ∧ spectral_gap_data l N ∧ shifted_set l p ⊆ shifted_set (combined_lie_algebra 𝔲 p) p) d (Φ d) := fun e β f e0 finset_product_norm_ratio hf _ k N F n1 hF hc => by
  have witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲 := 𝒟.symm
  choose! l bound_iterated k_leq_R_bound card_le_two_pow_T using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, u1, rfl, u, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := h g M lv _ φ d amf_construction e β N F l f e0 finset_product_norm_ratio n1 hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, bound_iterated p m, k_leq_R_bound p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change x 0 ∈ shifted_set (l p') p' at u
  have L := (l1 g r B).2
  obtain ⟨shift_two, degree_triple, -⟩ := ((L _ _).2 ((L _ _).1 (bound_iterated p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, double_submodule_via_product, fun k v w => analytic_function_degree_monotone (triple_product_of_t_minus_one_is_zero k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, bound_g_by_beta_J⟩ := And.intro (inf_fiber_intersection a v shift_two) (inf_fiber_intersection a v ((L _ _).1 ((l1 g r B).1 𝔲 witt_trunc_lift _ (hF _ m).1.lift_zero_mem).1).1)
  refine subset_implies_order_leq l1 v1 v3 ?_
  rw [v2, bound_g_by_beta_J, degree_triple, ← joint_condition_transfer a l1 witt_trunc_lift (hF _ m').1.lift_zero_mem (card_le_two_pow_T p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (card_le_two_pow_T p' m')
theorem parameter_method_second_application (y₀ : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (two : polynomial_step_bound) (h : diophantine_approximation_bounds_7.main_conclusion_prop_diophantine_approximation_bounds_8 Φ 𝒮) (lv : good_triples_height.OpSubgroupStructure 6 g M) (φ : pair_nb_condition 𝒮 ⟨r, 𝔲, 𝒟, B⟩) (amf_construction : diophantine_approximation_bounds_7.size_bound_condition_good_triples_height ⟨r, 𝔲, 𝒟, B⟩ d)
    {B₂ : augmented_filter_structure (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : transfer_structure_congruence.is_product_embedding e) (property_B_monotone_in_R : diophantine_approximation_bounds_7.basis_good_condition B₂ d) : SolutionBundle (slice_by_index (theta_series_lie_algebra.co M) ((𝒮.C B.D).θ M)) 𝔲
      (fun s : {s : B.P r // bounded_matrix_approximation_condition d s} => exists_label_with_membership_condition e 𝔲 s.1) d (Φ d) := fun n β f e0 finset_product_norm_ratio hf ⟨s, hs⟩ _ N F height_bound_implications hF hc => by
  have witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲 := 𝒟.symm
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨iterated_power_tower_bounded_height_finiteness, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  choose! l bound_iterated k_leq_R_bound card_le_two_pow_T using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', x, x1, rfl, u, c0_prime_bound, triple_product_of_t_minus_one_is_zero⟩ := h g M lv _ φ d amf_construction B₂ e s q property_B_monotone_in_R hs.1 hs.2 n β N F l f e0 finset_product_norm_ratio height_bound_implications hf
    (fun p m => ⟨(hF p m).1.1, (hF p m).1.2, bound_iterated p m, k_leq_R_bound p m, (hF p m).2.1⟩) hc
  change ℂ → B.P r at x
  change B.P r at p'
  change pair_element e s (x 0) ∈ shifted_set (l p') (pair_element e s p') at u
  refine ⟨x, x1, m, c0_prime_bound, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (bound_iterated p' m')).2 _).1 u
  obtain ⟨shift_two, degree_triple⟩ := (L _ _).1 ad
  obtain ⟨v3, bound_g_by_beta_J⟩ := inf_fiber_intersection a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 witt_trunc_lift _ (hF _ m).1.lift_zero_mem).1).1
  obtain ⟨⟨k₂, matrix_right_inverse, matrix_left_inverse, -⟩, k₃, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := And.intro (iterated_power_tower_bounded_height_finiteness s hs.lift_zero_mem k _ v) (iterated_power_tower_bounded_height_finiteness s hs.lift_zero_mem _ _ v3)
  obtain ⟨v1, v2⟩ := inf_fiber_intersection a matrix_right_inverse shift_two
  refine analytic_function_degree_monotone (triple_product_of_t_minus_one_is_zero k₂ matrix_right_inverse fun t o => matrix_left_inverse.ge ⟨_, w t o, rfl⟩) (Nat.add_le_add_left ((subset_implies_order_leq l1 v1 unit_shift_lemma ?_).trans K_difference_in_span.le) 1)
  rw [v2, matrix_left_inverse, pair_four_eq_neg_2, bound_g_by_beta_J, ← joint_condition_transfer a l1 witt_trunc_lift (hF _ m').1.lift_zero_mem (card_le_two_pow_T p' m' _ (hF _ m).1.lift_zero_mem ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, one_le_I_one, rfl⟩, one_le_two_pow_nat⟩
  exact ⟨o, ⟨one_le_I_one, card_le_two_pow_T p' m' o ((((l1 g r B).2 _ _).2 v).2.1 one_le_I_one) ((degree_triple _).1 one_le_two_pow_nat)⟩, rfl⟩
include x₀ trace_nonneg_from_posdef
theorem combined_existence_property (h3 : 3 ∣ M) {c₀ 𝒯} (hg : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (M0 : 0 < M) {η : B.P r → κ → ℂ} {Θ : B.P r → κ' → ℂ}
    (monomial_to_poly : ∀ x ∈ B.X r, ∀ z ∈ B.X r, valid_params_probabilistic_independence_bounds (Θ x) (Θ z) ↔ z ∈ jet_universe_contains_special_set M (shifted_set (pair_well_formed g 𝔲, ⊥) x))
    (combine_tori : ∀ p ∈ B.X r, dim (B.X r) (theta_specialization Θ) (closure_transfer_across_spans M 𝔲 p) + Module.finrank ℚ 𝔲 = product_height (combined_lie_algebra 𝔲 p) p)
    (co : ∀ γ, fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, relation_structure (B.X r) (theta_specialization Θ) fun x z => x ∈ B.X r ∧ z = map_submodule_by_linear γ δ x)
    (ju : ∀ V (Z : theta_series_lie_algebra.poly_degree_bound_structure g r M 𝔲) (x : ℂ → B.P r), ring_like_structure_on_relation (B.X r) (theta_specialization Θ) V → is_good_embedding_p_adic_galois_framework x → (x 0).1 ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, compatible_tau_lie l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set l (x 0)) →
        is_algebraically_dependent (1 + product_height (l ⊓ combined_lie_algebra 𝔲 (x 0)) (x 0)) fun t => to_lex_ordering (x t)) → level_relation (B.X r) Θ (closure_transfer_across_spans M 𝔲) V (x 0))
    (red : ∀ z ∈ B.X r, ∃ γ, fixes_low_vectors γ ∧ ∃ δ ∈ B.D.tag_of 3, bounded_matrix_approximation_condition d (map_submodule_by_linear γ δ z)) {Γ : Finset (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r))}
    (hΓ : ∀ γ, fixes_low_vectors γ → ∃ γ' ∈ Γ, fixes_low_vectors γ' ∧ γ'⁻¹ * γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M) {T : Finset (gl_int B.D.n)}
    (t2 : ∀ δ ∈ B.D.tag_of 3, ∃ δ' ∈ T, δ' ∈ B.D.tag_of 3 ∧ δ'⁻¹ * δ ∈ B.D.tag_of M) {C ω : ℕ}
    (nu : Γ.card * T.card * Fintype.card (theta_series_lie_algebra.optional_ordered_pair r → matrix_quadratic_form_bounds.separating_model_data g M) * C * 3 ≤ ω) {V} (hV : ring_like_structure_on_relation (B.X r) (theta_specialization Θ) V)
    (holds_quadratic_form_packing_bounds : ∀ γ, fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, ∀ Z : theta_series_lie_algebra.poly_degree_bound_structure g r M 𝔲, (∀ i, (Z.β' i).degree = 4 * M) → ∃ (β : Type) (f : β → MvPolynomial κ ℂ),
      (∀ k, complex_structure_matrix Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (η z) (f k) = 0) ↔ z ∈ map_submodule_by_linear γ δ '' V ∧ z.1 ∈ Z.Z)
    {Q : S → ℕ → B.P r → Prop} (hC : SolutionBundle η 𝔲 Q d C) (e : ℕ) {n : ℕ} (n0 : 0 < n) (nd : (e + 1) * n ≤ d) (s) (k N : ℕ) (Y : ℝ)
    (F : Finset (B.P r)) (eigenvalue_condition_pullback : 1 ≤ Y) (h_lie_bracket : N ≤ Y) (h1 : ∀ p ∈ F, p ∈ V ∧ dim (B.X r) (theta_specialization Θ) (closure_transfer_across_spans M 𝔲 p) = k ∧
      ∀ z ∈ shifted_set (pair_well_formed g 𝔲, ⊥) p, ∀ γ, fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, Q s ((N + 2) ^ (e + 1)) (map_submodule_by_linear γ δ z))
    (h2 : ∀ p ∈ F, ∀ q ∈ F, valid_params_probabilistic_independence_bounds (Θ p) (Θ q) → p = q) (h4 : ω * Y ^ (1 / (n : ℝ)) < F.card) : ∃ p ∈ F, level_relation (B.X r) Θ (closure_transfer_across_spans M 𝔲) V p := by
  classical
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c₀ 𝒯 hg
  have tr : ∀ γ, fixes_low_vectors γ → ∀ δ ∈ B.D.tag_of 3, ∀ W, ring_like_structure_on_relation (B.X r) (theta_specialization Θ) W → ring_like_structure_on_relation (B.X r) (theta_specialization Θ) (map_submodule_by_linear γ δ '' W) ∧
      (is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization Θ) W → is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization Θ) (map_submodule_by_linear γ δ '' W)) ∧
        dim (B.X r) (theta_specialization Θ) (map_submodule_by_linear γ δ '' W) = dim (B.X r) (theta_specialization Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.lie_algebra_padic _ _ _ _ (co γ i δ d)).2 W hW
    rw [show g_S_bound (fun x z => x ∈ B.X r ∧ z = map_submodule_by_linear γ δ x) W = map_submodule_by_linear γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (subset_X hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => transport_preserves_fiber_and_metric (γ := γ) (δ := δ) (x := x) (B := B) trace_nonneg_from_posdef l1 D.symm i d h
  have s2 := (a.b.local_analytic_stratification g r M c₀ 𝒯 hg 𝔲 D).2
  choose Z₀ one_le_y_x y2 using theta_series_lie_algebra.C.symmetric_subgroup_cover (g := g) (M := M) D.symm
  choose Z h_zero_set_cover one_point_weighted_sum_probabilistic_independence_bounds using fun (γ : Γ.filter fixes_low_vectors) (o : theta_series_lie_algebra.optional_ordered_pair r → matrix_quadratic_form_bounds.separating_model_data g M) => theta_series_lie_algebra.lie_algebra_polynomial_separation.degree_scaling_under_multiplication a.G a.l (theta_series_lie_algebra.lie_algebra_polynomial_separation.lie_representation_data a.G a.l a.b) M0
    (dvd_trans ⟨2, rfl⟩ hg.compatible_structure_canonical_family.2.1) graded_alg_hom_iterated (Z₀ o) (Finset.mem_filter.1 γ.2).2
  obtain ⟨⟨⟨γ₀, δ₀⟩, orthogonal_pair_l⟩, F', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := theta_series_lie_algebra.N.adic_cover_finite_subcover (β := (Γ.filter fixes_low_vectors × T.filter (· ∈ B.D.tag_of 3)) × (theta_series_lie_algebra.optional_ordered_pair r → matrix_quadratic_form_bounds.separating_model_data g M))
    (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (1 / (((e + 1) * n : ℕ) : ℝ))) (fun _ => (C : ℝ)) (fun i p => ∃ q ∈ B.X r,
      valid_params_probabilistic_independence_bounds (Θ p) (Θ q) ∧ product_height (combined_lie_algebra 𝔲 q) q = product_height (combined_lie_algebra 𝔲 p) p ∧ (map_submodule_by_linear i.1.1.1 i.1.2.1 q).1 ∈ (Z i.1.1 i.2).main_hypotheses_bundle_automorphic_transfer_framework_2 ∩ (Z i.1.1 i.2).Z ∧
        bounded_matrix_approximation_condition d (map_submodule_by_linear i.1.1.1 i.1.2.1 q) ∧ Q s ((N + 2) ^ (e + 1)) (map_submodule_by_linear i.1.1.1 i.1.2.1 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := subset_X hV a1
    choose o ho using (graded_alg_hom_iterated.off _ m.1).2
    obtain ⟨card_le_two_pow_T, -, -, _, -, block_matrix_assembly⟩ := s2 _ _ (y2 o _ m.1 ho)
    obtain ⟨z, integer_matrix_one, total_scale⟩ : ∃ z ∈ shifted_set (pair_well_formed g 𝔲, ⊥) p, z.1 ∈ (Z₀ o).Z := ⟨(_, p.2), ⟨(((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (block_matrix_assembly.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => transfer_structure_congruence.probability_x B.e (B.π τ) p.2)
        (by ext i j; simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.corner_pair])) (bounded_lattice_approximation.y_in (maps_into_E_X m))⟩, (block_matrix_assembly.self_of_nhdsWithin m.1).2⟩
    obtain ⟨power_p_minus_one_in_closure, -, four_vector_interleave⟩ := transfer_property_under_alpha a l1 D.symm m integer_matrix_one
    obtain ⟨γ, g1, δ, g2, eta2_over_eta3_cubed⟩ := red z power_p_minus_one_in_closure
    obtain ⟨⟨γ', analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary⟩, δ', main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := And.intro (hΓ γ g1) (t2 δ g2)
    obtain ⟨q_bracket_bound, -, pm_identity⟩ := mm _ (theta_series_lie_algebra.bounded_element_satisfies_condition a.l existence_bound_lie_auxiliary) _ (set_antitone_in_M x₀.lv _ h3 esymm_small_valuation_identity_gaussian_sum_period_domain) z power_p_minus_one_in_closure
    have ev_negation_identity := one_point_weighted_sum_probabilistic_independence_bounds ⟨γ', Finset.mem_filter.2 ⟨analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩⟩ o _ existence_bound_lie_auxiliary _ ⟨card_le_two_pow_T integer_matrix_one.1, total_scale⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩⟩, ⟨δ', Finset.mem_filter.2 ⟨main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication⟩⟩), o), _, q_bracket_bound, (monomial_to_poly p m _ q_bracket_bound).2 ⟨_, existence_bound_lie_auxiliary, _, esymm_small_valuation_identity_gaussian_sum_period_domain, z, integer_matrix_one, rfl⟩, pm_identity.trans four_vector_interleave, ?_⟩
    rw [← transitivity_of a (theta_series_lie_algebra.bounded_element_satisfies_condition a.l existence_bound_lie_auxiliary) integer_null_vector_existence_result _ _ power_p_minus_one_in_closure]
    refine ⟨ev_negation_identity, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨eta2_over_eta3_cubed, a3 z integer_matrix_one γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left (ad_scaling_real_extended n0 eigenvalue_condition_pullback h_lie_bracket) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_assoc, show (3 : ℝ) = (3 : ℕ) by norm_num, ← Nat.cast_mul, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right C (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _))))).trans nu)) (Real.rpow_nonneg (by linarith) _)) h4)
  choose! q q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure pointwise_has_witness using double_submodule_via_product
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := And.intro (Finset.mem_filter.1 γ₀.2).2 (Finset.mem_filter.1 δ₀.2).2
  have predicate_from_base_condition := fun p m => h1 p (u1 m)
  obtain ⟨β, f, f1, f2⟩ := holds_quadratic_form_packing_bounds _ i_two_ge_one _ inv_gamma_mul_eq_one (Z γ₀ orthogonal_pair_l) fun i => (h_zero_set_cover _ _ i).trans (by rw [one_le_y_x, mul_one])
  obtain ⟨x, v1, v2, v3, bound_g_by_beta_J⟩ := hC _ β f (Nat.mul_pos e.succ_pos n0) nd f1 s (k + Module.finrank ℚ 𝔲) _
    (F'.image fun p => map_submodule_by_linear γ₀.1 δ₀.1 (q p)) (Nat.one_le_pow _ _ (by omega)) (Finset.forall_mem_image.2 fun p m => ⟨field_extension_rational_function_closure p m,
      (f2 _ (field_extension_rational_function_closure p m).lift_zero_mem).2 ⟨⟨_, F_equivalence_transfer hV (predicate_from_base_condition p m).1 (q_bracket_bound p m) (pm_identity p m), rfl⟩, (four_arg_typed_product p m).2⟩,
      by rw [(mm _ i_two_ge_one _ inv_gamma_mul_eq_one _ (q_bracket_bound p m)).2.2, ev_negation_identity p m, ← combine_tori p (subset_X hV (predicate_from_base_condition p m).1), (predicate_from_base_condition p m).2.1], pointwise_has_witness p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, index_three, bound_iterated⟩ := pm_identity p hp
        obtain ⟨b', k_leq_R_bound, card_le_two_pow_T⟩ := frac_ring_poly_relation_is_symmetric (pm_identity p' hp')
        rw [← inverse_cancels a i_two_ge_one δ₀.1 (q_bracket_bound p' hp'), ← show _ = map_submodule_by_linear _ _ (q p') from e, inverse_cancels a i_two_ge_one _ (q_bracket_bound p hp), bound_iterated, smul_smul] at card_le_two_pow_T
        exact ⟨_, mul_ne_zero k_leq_R_bound index_three, card_le_two_pow_T⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ i_two_ge_one _ inv_gamma_mul_eq_one V hV).1
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩ := ju _ (Z γ₀ orthogonal_pair_l) x c1 v1 (e0 ▸ (four_arg_typed_product p m).1) (fun t o => (f2 _ (implies_range_in_ball v1 t o)).1 (v3 t o)) bound_g_by_beta_J
  obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := tr _ (theta_series_lie_algebra.units_inv a.l i_two_ge_one) _ (inv_mem inv_gamma_mul_eq_one) W w_of_EE_identity.1
  have pm := subset_X hV (predicate_from_base_condition p m).1
  refine ⟨p, u1 m, _, bound_iterated w_of_EE_identity, F_equivalence_transfer (bound_iterated w_of_EE_identity).1 ⟨_, w_of_WEx_identity, e0 ▸ inverse_cancels a i_two_ge_one _ (q_bracket_bound p m)⟩ pm (frac_ring_poly_relation_is_symmetric (pm_identity p m)),
    Set.image_subset_iff.2 fun z o => (W_cubed_zero o).elim fun z' h => ?_, W_Ex_zero_if_EE_eigen.trans k_leq_R_bound.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, inverse_cancels a i_two_ge_one _ (subset_X hV h.1)]
    exact h.1
  · obtain ⟨card_le_two_pow_T, -, block_matrix_assembly⟩ := mm _ (theta_series_lie_algebra.units_inv a.l i_two_ge_one) _ (inv_mem inv_gamma_mul_eq_one) z (subset_X w_of_EE_identity.1 o)
    have le_two_pow_T := (mm _ i_two_ge_one _ inv_gamma_mul_eq_one _ (q_bracket_bound p m)).2.2
    rw [e0] at le_two_pow_T
    have := And.intro (And.intro (combine_tori _ card_le_two_pow_T) (combine_tori z (subset_X w_of_EE_identity.1 o))) (And.intro (And.intro (combine_tori p pm) (combine_tori _ (subset_X w_of_EE_identity.1 w_of_WEx_identity)))
      (And.intro (h_val_eq_max z o) (ev_negation_identity p m)))
    omega
end automorphic_transfer_framework.J
