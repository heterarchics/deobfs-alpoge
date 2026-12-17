import Proofs.coordinate_height_bound
import Proofs.tower_bound_height_approximation
import Proofs.iterative_parameter_bounds

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.weight_space_embedding
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.is_compatible_galois_descent_and_valuation_bounds
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (filtered_module_data theta_specialization level_relation)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation inner_derivation_mod p_adic_condition family_of_points lie_algebra_approximation_property exists_nontrivial_section_with_bound toroidal_decomposition_data compatible_data valuation_ring_contraction epsilon_M conj_implies_same_norm same_norm_implies_conj frobenius_twist_norm ht_nonneg_height_degree_bounds_3 ht_eq_sum eta_in_adjoin_extension adjoin_preserves_number_field)
open good_triples_height (is_compatible_galois_descent_and_valuation_bounds valuation_matrix_data approximation_structure_probabilistic_independence_bounds)
open good_triples_height.P (h_lift_zmod bounded_pred_decompose bounded_pred_scaled height_bounded_conjugates matrix_block_inverse_formula)
open approximation_growth_bounds (E Le le_one_of_le_enum)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {B : augmented_filter_structure g} (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) (C : B.D.galois_descent_data_approximation_admissibility) (C' : B.E.galois_descent_data_approximation_admissibility)

structure chart_growth_conditions (U c c1 commute_p_n_p_l : ℕ) {μ : ℕ} (α : Fin μ → ℂ) (ρ : ℂ) (V : Set (B.P r)) : Prop where
  tower_one_lower_bound : approximation_growth_bounds.growth_param_conditions U
  le : c1 ≤ c ∧ c ≤ U ∧ Real.log commute_p_n_p_l ≤ U ∧ 0 < commute_p_n_p_l ∧ (∀ i, (𝒟.α i).degree ≤ U) ∧
    Fintype.card (Fin μ ⊕ (Fin 𝒟.n × Fin (C.r M)) × (Fin 𝒟.n × Fin (C.r M))) ≤ U
  fd : ∃ K : vector_field_and_frame_conditions, (∀ k : vector_field_and_frame_conditions, ρ ∈ k → K ≤ k) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ t ∈ K, σ t = t) ∧ field_containment_structure 𝒟 C C' K
  ar : is_compatible_galois_descent_and_valuation_bounds (fun _ : Unit => ρ) U U
  ne : ∀ p ∈ V, p ∈ B.X r ∧ (slice_by_index 𝒟.θ (C.θ M)) p ≠ 0
  cf : ∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → (∀ i, σ (α i) = α i) → ∀ q q', filtered_module_data (B.X r) (slice_by_index 𝒟.θ (C.θ M)) σ q q' → q ∈ V → ¬ level_relation (B.X r) (slice_by_index 𝒟.θ (C.θ M)) (closure_transfer_across_spans M 𝔲) V q →
    q' ∈ V ∧ matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization (slice_by_index 𝒟.θ (C.θ M))) (closure_transfer_across_spans M 𝔲 q') = matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization (slice_by_index 𝒟.θ (C.θ M))) (closure_transfer_across_spans M 𝔲 q) ∧ ¬ level_relation (B.X r) (slice_by_index 𝒟.θ (C.θ M)) (closure_transfer_across_spans M 𝔲) V q'
  li : ∀ p ∈ theta_series_lie_algebra.extended_siegel_domain g r, ∃ T ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) p, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.seminorm_structure M 𝔲 T ∧ ∀ (k : vector_field_and_frame_conditions) [NumberField k], epsilon_M M ∈ k → (∀ i, scaling_factor_existence (𝒟.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (scaling_factor_existence (theta_series_lie_algebra.co M T) i)) ∧ (compatible_data k (scaling_factor_existence (theta_series_lie_algebra.co M T))).ncard ≤ U
  max_distance : ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, U ≤ R' → A ≤ R' → ∀ (T T' : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y y', family_of_points M T k y → family_of_points M T' k y' →
    (p_adic_condition k (inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T'))) (ht y / A + A ^ c1) ∨ lie_algebra_approximation_property 𝔲 (A ^ c1) T T') ∧
    (p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧
      (T' ∉ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) T) ∨ toroidal_decomposition_data M 𝔲 T' O)) (ht y / A + A ^ c1) ∨ exists_nontrivial_section_with_bound 𝔲 (E 170 R') T')
  placeholder_lie_algebra_identities_and_trace_bounds_4 : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : vector_field_and_frame_conditions) [NumberField k] ξ, conjugate_root_condition C y k ξ → C.monotone_predicate_le k y' → almost_complex_lattice_automorphic.H.choice_admissibility B.D y (A ^ c) ∨
    p_adic_condition k (fun O => almost_complex_lattice_automorphic.H.diophantine_triple_conditions C y O ∨ (inner_derivation_mod (scaling_factor_existence (C.θ 3 y)) (scaling_factor_existence (C.θ 3 y')) O ∧ y' ∉ almost_complex_lattice_automorphic.jet_universe_contains_special_set (B.D.tag_of 3) {y})) (ht ξ / A + A ^ c)
  universal_implication_with_extra_hypotheses : ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : vector_field_and_frame_conditions) [NumberField k₀] [NumberField k], C'.monotone_predicate_le k₀ y → k₀ ≤ k → C'.monotone_predicate_le k y' →
    sc_reaches_class B.E (A ^ c) y y' ∨ p_adic_condition k (inner_derivation_mod (scaling_factor_existence (C'.θ 3 y)) (scaling_factor_existence (C'.θ 3 y'))) (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀ / A + (A + finrank ℚ k) ^ c)
  main_result_without_limit : ∀ y (k : vector_field_and_frame_conditions) [NumberField k] ξ (t : ℝ), conjugate_root_condition C y k ξ → p_adic_condition k (almost_complex_lattice_automorphic.H.diophantine_triple_conditions C y) t → ht ξ ≤ c * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + (finrank ℚ k : ℝ) ^ 2)
  divisor_monotone_value : ∀ y ∈ B.D.X, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k →
    (∀ i, (η i : ℂ) = scaling_factor_existence (C.θ M y) i) → (∃ ξ, conjugate_root_condition C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ B.D.X, ∀ O : ValuationSubring ℂ,
      O.valuation (commute_p_n_p_l : ℂ) = 1 → inner_derivation_mod (scaling_factor_existence (C.θ M y)) (scaling_factor_existence (C.θ M y')) O → inner_derivation_mod (scaling_factor_existence (C.θ 3 y)) (scaling_factor_existence (C.θ 3 y')) O ∧
        (¬ almost_complex_lattice_automorphic.H.diophantine_triple_conditions C y O → y' ∈ almost_complex_lattice_automorphic.jet_universe_contains_special_set (B.D.tag_of 3) {y} → y' ∈ almost_complex_lattice_automorphic.jet_universe_contains_special_set (B.D.tag_of M) {y})
  auxiliary_result_J : ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (T : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization (slice_by_index 𝒟.θ (C.θ M))) (closure_transfer_across_spans M 𝔲 p) = k ∧ lie_algebra_approximation_property 𝔲 N s.1 p.1 ∧ sc_reaches_class B.E N (B.shifted_value p) (B.shifted_value s)) →
    (∀ p ∈ T, ∀ q ∈ T, valid_params_probabilistic_independence_bounds ((slice_by_index 𝒟.θ (C.θ M)) p) ((slice_by_index 𝒟.θ (C.θ M)) q) → p = q) → U * N ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < T.card →
      ∃ p ∈ T, level_relation (B.X r) (slice_by_index 𝒟.θ (C.θ M)) (closure_transfer_across_spans M 𝔲) V p
  hb : ∀ x ∈ V, ¬ level_relation (B.X r) (slice_by_index 𝒟.θ (C.θ M)) (closure_transfer_across_spans M 𝔲) V x → ∀ (k k₁ : vector_field_and_frame_conditions) [NumberField k] [NumberField k₁] (α' : Fin μ → k)
    (ω : Fin (C.r M) × Fin (C.r M) → k), (∀ i, (α' i : ℂ) = α i) → (∀ i, (ω i : ℂ) = scaling_factor_existence (C.θ M x.2) i) → ∀ y (t : ℝ), 0 ≤ t → epsilon_M M ∈ k →
      (∀ i, scaling_factor_existence (𝒟.θ x.1) i ∈ k) → family_of_points M x.1 k₁ y → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.seminorm_structure M 𝔲 x.1 → p_adic_condition k (toroidal_decomposition_data M 𝔲 x.1) t →
        ht y ≤ U * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + finrank ℚ k + (ht α' + ht ω))

theorem tag_of {U c β : ℕ} (h_shift_le_out : approximation_growth_bounds.growth_param_conditions U) (h1 : c ≤ U) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) : β ^ 2 ≤ E 1 U ∧
    (β ^ 2) ^ c ≤ E 1 U ∧ 2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧ U + 1 ≤ E 1 U := by
  subst hβ
  have h5 := le_refl U
  refine ⟨le_one_of_le_enum h_shift_le_out ?_, le_one_of_le_enum h_shift_le_out ?_, le_one_of_le_enum h_shift_le_out ?_, le_one_of_le_enum h_shift_le_out ?_, le_one_of_le_enum h_shift_le_out ?_⟩ <;>
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (apply Le.self_2; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

theorem diag_conjugator_mul_inv (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) {k : vector_field_and_frame_conditions} [NumberField k] {x y : ℂ} (a : x ∈ k) (b : y ∈ k) : h_lift_zmod (x * y) ≤ h_lift_zmod x + h_lift_zmod y := by
  have e := matrix_block_inverse_formula h0 k (⟨x, a⟩ * ⟨y, b⟩)
  rw [show h_lift_zmod (x * y) = _ from e, show h_lift_zmod x = _ from matrix_block_inverse_formula h0 k ⟨x, a⟩, show h_lift_zmod y = _ from matrix_block_inverse_formula h0 k ⟨y, b⟩, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

theorem height_nonneg_diophantine_height_equidistribution (k : vector_field_and_frame_conditions) [NumberField k] : 0 ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)

variable {𝒟 C C'}
set_option maxHeartbeats 800000 in
attribute [local irreducible] approximation_growth_bounds.E in
theorem index_type_constructor (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {U c c1 commute_p_n_p_l μ d : ℕ} {α : Fin μ → ℂ} {ρ : ℂ} {V : Set (B.P r)} (J : chart_growth_conditions 𝒟 C C' U c c1 commute_p_n_p_l α ρ V) {H t : ℝ} {p : B.P r}
    (hp : p ∈ V) (A1 : is_compatible_galois_descent_and_valuation_bounds α d H) (A2 : is_compatible_galois_descent_and_valuation_bounds (Sum.elim α (scaling_factor_existence ((slice_by_index 𝒟.θ (C.θ M)) p))) d t) (excluded_index : ¬ level_relation (B.X r) (slice_by_index 𝒟.θ (C.θ M)) (closure_transfer_across_spans M 𝔲) V p) :
    is_compatible_galois_descent_and_valuation_bounds (Sum.elim α (scaling_factor_existence ((slice_by_index 𝒟.θ (C.θ M)) p))) d ((d + H + 2) ^ E 1 (E 1 U)) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ i, σ (α i) = α i) ∧
      filtered_module_data (B.X r) (slice_by_index 𝒟.θ (C.θ M)) σ p p' ∧ (exists_nontrivial_section_with_bound 𝔲 (E 170 (E 1 U)) p'.1 ∨ almost_complex_lattice_automorphic.H.choice_admissibility B.D p'.2 (E 1 U : ℕ)) := by
  classical
  obtain ⟨h_shift_le_out, ⟨l1, param_bound, h_extended_model, h_zero_smul, entrywise_differentiability_quadratic_form_factorization, field_extension_rational_function_closure⟩, ⟨K, kappa_abs_sum, vanishing_set_function_family, F⟩, h_delta_4, ne, cf, li, max_distance, placeholder_lie_algebra_identities_and_trace_bounds_4, universal_implication_with_extra_hypotheses, main_result_without_limit, divisor_monotone_value, auxiliary_result_J, hb⟩ := J
  have A := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift a.G.f.subfield_automorphism_ext
  have h0 := a.h0
  obtain ⟨q0, pointwise_has_witness, q_bracket_bound, pm_identity, ev_negation_identity⟩ := tag_of h_shift_le_out param_bound rfl
  have bQ := h_shift_le_out.E 1
  generalize E 1 U = Q at *
  have beta_representation_prop : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) h_shift_le_out)
  obtain ⟨β, hβ, q0, pointwise_has_witness, q_bracket_bound⟩ : ∃ β : ℝ, β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4 ∧ (β * 2 ^ 0) ^ 2 ≤ Q ∧ ((β * 2 ^ 0) ^ 2) ^ c ≤ Q ∧
      2 * U * β * (6 + U ^ 3 * (1 + (4 * β ^ 2 + 1) ^ c)) ≤ Q :=
    ⟨_, rfl, by rw [pow_zero, mul_one]; exact_mod_cast q0, by rw [pow_zero, mul_one]; exact_mod_cast pointwise_has_witness, by exact_mod_cast q_bracket_bound⟩
  have etale_lifting : 2 ≤ β := by
    linarith [one_le_pow₀ (show (1 : ℝ) ≤ 1 + U + U ^ 3 * (1 + 4 * U) by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) (n := 4)]
  have mem_A_zero_iff : 2 ≤ (β * 2 ^ 0) ^ 2 := by nlinarith only [etale_lifting]
  have h_max_distance_bound := max_distance _ mem_A_zero_iff Q (by omega) q0
  have lL := Real.log_natCast_nonneg commute_p_n_p_l
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (4 * β ^ 2 + 1) ^ c := ⟨_, rfl⟩
  have vanishing_propagation : 0 ≤ W := by rw [hW]; positivity
  rw [← hW] at q_bracket_bound
  refine or_iff_not_imp_right.2 fun h_not_excluded => ?_
  obtain ⟨pm, p0⟩ := ne p hp
  obtain ⟨T, structure_equiv_lift, nm, hn⟩ := li p.1 pm.1
  obtain ⟨x, rfl, ex⟩ : ∃ x : B.P r, x.1 = T ∧ x.2 = p.2 := ⟨(T, p.2), rfl, rfl⟩
  have witt_index_inl : x ∈ B.X r := ⟨structure_equiv_lift.1, ex ▸ pm.2⟩
  have zeta_norm_bounds : ∀ {κ : Type} (v : κ → ℂ), valid_params_probabilistic_independence_bounds v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have prime_ideal : valid_params_probabilistic_independence_bounds ((slice_by_index 𝒟.θ (C.θ M)) p) ((slice_by_index 𝒟.θ (C.θ M)) x) := matrix_kronecker_sigma ((𝒟.sep _ pm.1 _ structure_equiv_lift.1).2 (theta_series_lie_algebra.element_in_closure _ structure_equiv_lift)) (ex ▸ zeta_norm_bounds _)
  obtain ⟨conjecture_implies_weak_conjecture, -, componentwise_lift⟩ := cf (RingEquiv.refl ℂ) rfl (fun _ => rfl) p x ⟨pm, witt_index_inl, prime_ideal⟩ hp excluded_index
  let a' : Option (Fin μ) → ℂ := fun o => o.elim ρ α
  have h_frobenius_approx : ∀ (σ : ℂ ≃+* ℂ) x', (∀ o, σ (a' o) = a' o) → filtered_module_data (B.X r) (slice_by_index 𝒟.θ (C.θ M)) σ x x' →
      ¬ exists_nontrivial_section_with_bound 𝔲 (E 170 Q) x'.1 ∧ ¬ almost_complex_lattice_automorphic.H.choice_admissibility B.D x'.2 (((β * 2 ^ 0) ^ 2) ^ c) := fun σ x' s matrix_conjugate => not_or.1 fun u =>
    h_not_excluded ⟨σ, x', fun i => s (some i), ⟨pm, matrix_conjugate.2.1, same_norm_implies_conj (fun z => p0 (funext fun i => by simpa using congrFun z i))
      (by rw [frobenius_twist_norm matrix_conjugate, conj_implies_same_norm prime_ideal]; ext i; simp [scaling_factor_existence])⟩, u.imp_right fun ⟨U, Y, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ => ⟨U, Y, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound.trans pointwise_has_witness⟩⟩
  obtain ⟨upper_triangular_forces_zero_column, subgroup_finiteness_property_base⟩ := h_frobenius_approx (RingEquiv.refl ℂ) x (fun _ => rfl) ⟨witt_index_inl, witt_index_inl, zeta_norm_bounds _⟩
  clear h_not_excluded
  obtain ⟨dg, -, -⟩ := bounded_pred_decompose h0 A2
  obtain ⟨-, Ha, H0⟩ := bounded_pred_decompose h0 A1
  obtain ⟨m_mu_map, h_bounded_pred, -⟩ := bounded_pred_decompose h0 h_delta_4
  rw [← conj_implies_same_norm prime_ideal] at dg ⊢
  have place_product_bound : ∀ o, h_lift_zmod (a' o) ≤ H + U := by
    rintro (_ | i)
    exacts [(h_bounded_pred ()).trans (le_add_of_nonneg_left H0), (Ha i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))]
  let ξ := Sum.elim a' (scaling_factor_existence ((slice_by_index 𝒟.θ (C.θ M)) x))
  have nb : NumberField (⊥ : vector_field_and_frame_conditions) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, seminorm_vanishes_on_j⟩ : ∃ (k : vector_field_and_frame_conditions) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧ finrank ℚ k ≤ U * d := by
    obtain ⟨k₀, _, d0, m0⟩ := m_mu_map.elim dg
    have h_k_witness_3 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, adjoin_preserves_number_field ⊥ fun i => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k₀ (h_k_witness_3 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_k_witness_3)))).trans d0⟩
  have galois_fixes_number_field_elements : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → valuation_ring_contraction O σ → ∀ a ∈ (⊥ : vector_field_and_frame_conditions), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ eta_in_adjoin_extension ⊥ ξ i
  replace kappa_abs_sum := kappa_abs_sum k (mk (.inl none))
  obtain ⟨m1, double_poly_map⟩ := F.lift_zero_mem a witt_index_inl kappa_abs_sum fun i => mk (.inr i)
  obtain ⟨h_lie_preserved, eta_natAdd_one⟩ := hn k (kappa_abs_sum F.z) m1
  replace h_lie_preserved : ∀ i, IsAlgebraic ℚ (etale_and_subring 𝒟 C C' x i) := Sum.rec h_lie_preserved fun i =>
    IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, double_poly_map i⟩ : k))
  obtain ⟨k₁, _, h_k_one_le, h_eta_in_o, eta_natAdd_one, cylinder_in_k1⟩ : ∃ (k₁ : vector_field_and_frame_conditions) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, etale_and_subring 𝒟 C C' x i ∈ k₁) ∧
      (compatible_data k (etale_and_subring 𝒟 C C' x)).ncard ≤ U ∧ finrank ℚ k₁ ≤ U * finrank ℚ k := by
    have := adjoin_preserves_number_field k h_lie_preserved
    have u : (compatible_data k (etale_and_subring 𝒟 C C' x)).ncard ≤ U := (Set.ncard_le_ncard_of_injOn (· ∘ Sum.inl)
      (by rintro _ ⟨σ, s, rfl⟩; exact ⟨σ, s, rfl⟩) (by
        rintro _ ⟨σ, s, rfl⟩ _ ⟨σ', s', rfl⟩ e
        exact funext (Sum.rec (congrFun e) fun i => (s _ (double_poly_map i)).trans (s' _ (double_poly_map i)).symm))
      (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.conjugates_finite_bounded_by_finrank k _ fun i => eta_in_adjoin_extension k (etale_and_subring 𝒟 C C' x) (Sum.inl i)).1).trans eta_natAdd_one
    exact ⟨_, this, le_sup_left, eta_in_adjoin_extension k _, u, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.adjoin_finrank_bounded_by_conjugate_count A k h_lie_preserved u⟩
  obtain ⟨y, special_mu_set⟩ : ∃ y, family_of_points M x.1 k₁ y := ⟨_, (F.special_mu_set witt_index_inl (kappa_abs_sum.trans h_k_one_le) h_eta_in_o).1⟩
  obtain ⟨ω, hω⟩ : ∃ ω : _ → k, ∀ i, (ω i : ℂ) = scaling_factor_existence (C.θ M x.2) i := ⟨fun i => ⟨_, double_poly_map (.inr (.inl i))⟩, fun _ => rfl⟩
  obtain ⟨⟨z, smul_zero_is_zero, eventually_property_c_at_top⟩, lv⟩ := divisor_monotone_value _ witt_index_inl.2 k ω (kappa_abs_sum F.power_p_minus_one_in_closure) (kappa_abs_sum F.modular_filter_def) hω
  obtain ⟨f_pair, h_conj_bound⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.conjugates_finite_bounded_by_finrank ⊥ k mk
  obtain ⟨𝒮, h_reversed_hasse, cS⟩ : ∃ 𝒮 : Finset _, ↑𝒮 = compatible_data ⊥ ξ \ {ξ} ∧ 𝒮.card ≤ finrank ℚ k := ⟨f_pair.diff.toFinset, Set.Finite.coe_toFinset _, by
    rw [← Set.ncard_eq_toFinset_card _ f_pair.diff]; exact (Set.ncard_le_ncard Set.diff_subset f_pair).trans h_conj_bound⟩
  have intermediate_field_witness : 1 ≤ finrank ℚ k := Module.finrank_pos
  obtain ⟨I, full_sum_bounds_and_degree_inequality, doubled_fin⟩ : ∃ I : ℕ, (finrank ℚ k : ℝ) ≤ 2 ^ I ∧ (2 : ℝ) ^ I ≤ 2 * finrank ℚ k := ⟨Nat.log 2 (finrank ℚ k) + 1,
    by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two _).le,
    by rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))⟩
  obtain ⟨j, hj, sj⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lam_and_j_bounds_eventually 𝒮 (fun i index_map_2 => ∃ x', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧ filtered_module_data (B.X r) (slice_by_index 𝒟.θ (C.θ M)) σ x x') ∧
      Sum.elim a' (scaling_factor_existence ((slice_by_index 𝒟.θ (C.θ M)) x')) = index_map_2 ∧
      lie_algebra_approximation_property 𝔲 (((β * 2 ^ i) ^ 2) ^ c) x.1 x'.1 ∧ sc_reaches_class B.E (((β * 2 ^ i) ^ 2) ^ c) (B.shifted_value x') (B.shifted_value x)) |(U : ℝ)| β I (by linarith)
    (abs_nonneg _) (fun i s _ hS => by
      have span_of_pair : 2 ≤ β * 2 ^ i := etale_lifting.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two))
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun u hu u' hu' e => by
        obtain ⟨_, -, rfl, -⟩ := hS u hu
        obtain ⟨_, -, rfl, -⟩ := hS u' hu'
        exact congrArg _ e]
      refine few_optimal_unfold span_of_pair (fun f => auxiliary_result_J x witt_index_inl (matrix_quadratic_form_bounds.F.dim (B.X r) (theta_specialization (slice_by_index 𝒟.θ (C.θ M))) (closure_transfer_across_spans M 𝔲 x)) _ f
        (one_le_pow₀ (one_le_pow₀ (one_le_two.trans span_of_pair)))) _ (Finset.forall_mem_image.2 fun t ht => ?_)
      obtain ⟨x', ⟨σ, hσ, matrix_conjugate⟩, rfl, nb⟩ := hS t ht
      obtain ⟨v1, v2, v3⟩ := cf σ (hσ none) (fun i => hσ (some i)) x x' matrix_conjugate conjecture_implies_weak_conjecture componentwise_lift
      exact ⟨x', ⟨v1, v2, nb⟩, v3, rfl⟩)
    ((Nat.cast_le.2 cS).trans (full_sum_bounds_and_degree_inequality.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  rw [Nat.abs_cast] at sj
  have y0_in_domain_X := ht_nonneg_height_degree_bounds_3 y
  have z0 := ht_nonneg_height_degree_bounds_3 z
  have left_right_mul := height_nonneg_diophantine_height_equidistribution k
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (finrank ℚ k : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ Y := by rw [hY]; positivity
  have le : ∀ i ≤ I, ∀ c' ≤ c, ∀ u s : ℝ, u ≤ ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k → 0 ≤ s → s ≤ finrank ℚ k ^ 2 → u / (β * 2 ^ i) ^ 2 +
      ((β * 2 ^ i) ^ 2 + s) ^ c' ≤ (ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k) * (1 / (β * 2 ^ i) ^ 2) + Y := fun i u c' v w s w_of_EE_identity w_of_WEx_identity W_cubed_zero => by
    rw [mul_one_div, hY, hW]
    exact add_le_add (div_le_div_of_nonneg_right w_of_EE_identity (sq_nonneg _)) ((scaled_matrix etale_lifting doubled_fin u v).2.2.2 s w_of_WEx_identity W_cubed_zero)
  have weight_le_of_val_zero_le := fun i u c' v w w_of_EE_identity => le i u c' v w 0 w_of_EE_identity le_rfl (sq_nonneg _)
  simp only [add_zero] at weight_le_of_val_zero_le
  obtain ⟨lam_eq, hl⟩ : ∃ lam_eq, lam_eq = 3 * (H + U) + 1 := ⟨_, rfl⟩
  have e1 := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.uniformizer_structure.number_field_height_bound_galois_valuation_ramification a.G.f.subfield_automorphism_ext ⊥ 1 one_pos galois_fixes_number_field_elements _ ξ k 𝒮
    (fun t => lam_eq + U ^ 3 * ((ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k) * (1 / (β * 2 ^ j t) ^ 2) + (Real.log commute_p_n_p_l + Y))) hk h_reversed_hasse fun index_map_2 h' k' _ ceil_t_pow h_witness_69 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := h_reversed_hasse.le h'
      obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := hj fun i => σ₀ (ξ i)
      show p_adic_condition k' _ (lam_eq + U ^ 3 * ((ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k) * (1 / (β * 2 ^ j fun i => σ₀ (ξ i)) ^ 2) + (Real.log commute_p_n_p_l + Y)))
      generalize j _ = i at delta_x_expansion_sum delta_eq_difference ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.conjugate_orbit_bound a.wt h0 k' (ceil_t_pow (mk (.inl o))) (h_witness_69 (.inl o)) ho (place_product_bound o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.height_bound_main_lemma A a.wt ⊥ k k' hk one_pos galois_fixes_number_field_elements h_lie_preserved eta_natAdd_one s0 ceil_t_pow h_witness_69
        (t := (ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k) * (1 / (β * 2 ^ i) ^ 2) + (Real.log commute_p_n_p_l + Y)) (by positivity) fun σ cancellation_mod_three s2 k₃ _ hp_result ad_J_is_idempotent_cubed galois_division_valuation => ?_).mono
        (fun _ u => u) (add_le_add (by rw [Nat.cast_one, Real.log_one, hl]; positivity) le_rfl)
      have existence_bound_nat_param : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      have s1 := vanishing_set_function_family σ (existence_bound_nat_param none)
      obtain ⟨x', matrix_conjugate, e⟩ := F.matrix_conjugate a s1 witt_index_inl
      have e' : Sum.elim a' (scaling_factor_existence ((slice_by_index 𝒟.θ (C.θ M)) x')) = fun i => σ₀ (ξ i) :=
        funext (Sum.rec (fun o => (fx o).symm) fun i => (congrFun (frobenius_twist_norm matrix_conjugate) i).trans (s2 (.inr i)))
      obtain ⟨p1, r1⟩ := F.special_mu_set witt_index_inl (kappa_abs_sum.trans hp_result) ad_J_is_idempotent_cubed
      obtain ⟨p2, r2⟩ := F.special_mu_set matrix_conjugate.2.1 (kappa_abs_sum.trans hp_result) (e ▸ galois_division_valuation)
      have hy := (ht_eq_sum h0 fun i => (p1.2.2 i).trans (special_mu_set.2.2 i).symm).trans_le (show ht y ≤ ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k by linarith only [z0, left_right_mul])
      have hz := (ht_eq_sum h0 fun i => (r1.2 i).trans (smul_zero_is_zero.2 i).symm).trans_le (show ht z ≤ ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k by linarith only [y0_in_domain_X, left_right_mul])
      have A2 := (scaled_matrix etale_lifting doubled_fin delta_x_expansion_sum l1).2.1.trans' etale_lifting
      rw [← e]
      rcases delta_eq_difference with rfl | evaluation_norm_bound
      · by_cases o : x'.1 ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (theta_series_lie_algebra.star_preserves_lie_bracket g r M) (theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) x.1)
        · refine theta_series_lie_algebra.height_bounds_and_theta_series_approximation.p_adic_condition.mono (ad_h_eigenvalue_two a.wt h_zero_smul ((placeholder_lie_algebra_identities_and_trace_bounds_4 _ mem_A_zero_iff _ _ k₃ _ r1 r2.1).resolve_left subgroup_finiteness_property_base) ?_) (fun _ u => u) ?_
          · exact fun O v m => or_iff_not_imp_left.2 fun nb => ⟨relation_preserved_under_index_map_height_bound_number_field m (.inr ∘ .inr ∘ .inr ∘ .inl), fun u =>
              F.tail_span witt_index_inl matrix_conjugate.2.1 (fun w => ne (e'.symm.trans (congrArg (Sum.elim a') w))) o
                ((lv _ matrix_conjugate.2.1.2 O v (relation_preserved_under_index_map_height_bound_number_field m (.inr ∘ .inr ∘ .inl))).2 nb u)⟩
          linarith only [weight_le_of_val_zero_le 0 delta_x_expansion_sum _ le_rfl _ hz]
        · exact ((h_max_distance_bound _ _ k₃ _ _ p1 p2).2.resolve_right (h_frobenius_approx _ _ existence_bound_nat_param matrix_conjugate).1).mono (fun O m => ⟨relation_preserved_under_index_map_height_bound_number_field m .inl, .inl o⟩)
            (by linarith only [lL, weight_le_of_val_zero_le 0 delta_x_expansion_sum _ l1 _ hy])
      rcases (max_distance _ A2 (U + ⌈(β * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_left _ _)))
        _ _ k₃ _ _ p1 p2).1 with w | ⟨𝔮, N₁, w_of_EE_identity, w⟩
      · exact w.mono (fun O m => relation_preserved_under_index_map_height_bound_number_field m .inl) (by linarith only [lL, weight_le_of_val_zero_le i delta_x_expansion_sum _ l1 _ hy])
      obtain ⟨k₀, _, _, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := number_field_embedding_degree_bound σ hk (k₃ := k₃) (fun t u => (cancellation_mod_three t u).symm ▸ bot_le (a := k₃) u)
        (Sum.rec (fun o => Set.mem_of_eq_of_mem (existence_bound_nat_param o) (hp_result (mk (.inl o)))) fun i => galois_division_valuation (.inr (.inl i)))
      rcases universal_implication_with_extra_hypotheses _ A2 _ _ k₀ (k ⊔ k₀) ⟨projection_maps_to_base matrix_conjugate.2.1, inferInstance, s1 _ F.h_z_mem_e ▸ l_fixes_vector_c _ (kappa_abs_sum F.h_z_mem_e), fun s t => Set.mem_of_eq_of_mem
        (congrFun (F.c_i_in_E s1 matrix_conjugate) (s, t)) (l_fixes_vector_c _ (double_poly_map (.inr (.inr (.inr (s, t))))))⟩ le_sup_right ⟨projection_maps_to_base witt_index_inl, inferInstance,
          le_sup_left (a := k) (kappa_abs_sum F.h_z_mem_e), fun s t => le_sup_left (a := k) (double_poly_map (.inr (.inr (.inr (s, t)))))⟩ with v | v
      · exact (evaluation_norm_bound ⟨x', ⟨σ, existence_bound_nat_param, matrix_conjugate⟩, e', ⟨𝔮, N₁, w_of_EE_identity.trans (scaled_matrix etale_lifting doubled_fin delta_x_expansion_sum l1).2.2.1, w⟩, v⟩).elim
      · exact (((a.wt _).2.2.2 k₃ _ _ 1 (sup_le hp_result bracket_mul_vec_commute_phi)).1 v).mono (fun O m => relation_symmetry_height_bound_number_field (relation_preserved_under_index_map_height_bound_number_field m (.inr ∘ .inr ∘ .inr ∘ .inr)))
          (by linarith only [lL, le i delta_x_expansion_sum _ le_rfl (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀) _ (by linarith only [f1, y0_in_domain_X, z0]) (Nat.cast_nonneg _) f2])
  have r_le_f_r : ∀ c' ≤ c, ∀ u ≤ ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k, u / (β * 2 ^ 0) ^ 2 + ((β * 2 ^ 0) ^ 2) ^ c' ≤ (ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k) / β + Y :=
    fun c' v u w => (weight_le_of_val_zero_le 0 (Nat.zero_le _) c' v u w).trans (add_le_add (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (two_pos.trans_le etale_lifting) (scaled_matrix etale_lifting doubled_fin (Nat.zero_le _) v).2.1) le_rfl)
  have h_beta_3 := two_pos.trans_le etale_lifting
  have e2 := (main_result_without_limit _ k z _ smul_zero_is_zero (((placeholder_lie_algebra_identities_and_trace_bounds_4 _ mem_A_zero_iff _ _ k z smul_zero_is_zero smul_zero_is_zero.1).resolve_left subgroup_finiteness_property_base).mono (fun _ => .inl)
    (r_le_f_r _ le_rfl _ (by linarith only [y0_in_domain_X, left_right_mul])))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 param_bound) (by positivity))
  have g_inverse_lipschitz := hb x conjecture_implies_weak_conjecture componentwise_lift k k₁ (fun i => ⟨α i, mk (.inl (some i))⟩) ω (fun _ => rfl) hω y (U * ((ht y + ht z + normalized_log_discriminant_height_bounds_and_theta_series_approximation k) / β + Y)) (by positivity) (kappa_abs_sum F.z) m1 special_mu_set nm
    (((a.wt k).2.2.2 k₁ _ _ U h_k_one_le).2 cylinder_in_k1 (((h_max_distance_bound _ _ k₁ y y special_mu_set special_mu_set).2.resolve_right upper_triangular_forces_zero_column).mono
      (fun O u => ⟨⟨RingEquiv.refl ℂ, fun t _ _ => by simp, rfl⟩, .inr u⟩) (r_le_f_r _ l1 _ (by linarith only [z0, left_right_mul]))))
  have ha : ht (k := k) (fun i => ⟨α i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (ht_eq_sum h0 fun i => (b i).symm).trans_le c
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_add (𝒮.card : ℝ)] at e1
  rw [hl] at e1
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have h_q_prime_2 : (U : ℝ) + 1 ≤ Q := by exact_mod_cast ev_negation_identity
  obtain ⟨bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := rational_num_bound (X := d + H + 2) y0_in_domain_X z0 left_right_mul beta_representation_prop vanishing_propagation H0 (Nat.cast_nonneg _) (Nat.cast_le.2 cS) (Nat.one_le_cast.2 intermediate_field_witness)
    (le_trans (by exact_mod_cast seminorm_vanishes_on_j) (mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ _ by linarith only [H0]) (Nat.cast_nonneg U)))
    (by linarith only [d0]) h_extended_model (by
      rw [Nat.cast_one, Real.log_one, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      exact mul_le_of_le_one_right zero_le_two (Real.log_two_lt_d9.le.trans (by norm_num))) ha hY hβ sj q_bracket_bound pm_identity h_q_prime_2 e1 e2
    (eventually_property_c_at_top.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 param_bound) (by positivity))) g_inverse_lipschitz
  have span_of_pair : (2 : ℝ) ≤ d + H + 2 := by linarith only [d0, H0]
  have evaluation_structure_derivation_wronskian_galois_invariance : H ≤ d + H + 2 := by linarith only [d0]
  generalize d + H + 2 = X at span_of_pair evaluation_structure_derivation_wronskian_galois_invariance bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 ⊢
  have bad_prime_condition : (1 : ℝ) ≤ Q := by linarith only [h_q_prime_2, beta_representation_prop]
  have shifted_pair_proper : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith only [span_of_pair]) bad_prime_condition).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le bad_prime_condition (by linarith only [span_of_pair])) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨n1, shift_two⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.polynomial_substitution_degree_bound h0 𝒟.α (x := matrix_quadratic_form_bounds.F.proportional_entries_from (theta_series_lie_algebra.co M) (none, cc none) x.1) ⟨k₁, inferInstance, le_rfl, fun i => h_eta_in_o (.inl (i, _))⟩
    (fun i => ((bounded_pred_decompose h0 ⟨k₁, inferInstance, y, le_rfl, special_mu_set.2.2, bounded_height_and_index_main_implication⟩).2.1 (i, _) :)) (y0_in_domain_X.trans bounded_height_and_index_main_implication) entrywise_differentiability_quadratic_form_factorization
  have degree_triple := height_bounded_conjugates h0 n1 shift_two
  rw [theta_series_lie_algebra.height_bounds_and_theta_series_approximation.evaluation_invariance_under_equivalence 𝒟 (good_triples_height.P.theta_ratio_equality n0)] at degree_triple
  have square_cubic_bound := (bounded_pred_decompose h0 ⟨k, inferInstance, ω, le_rfl, hω, nonzero_weight_existence_main_implication_chains_2⟩).2.1
  have edge_valuation_dichotomy := y0_in_domain_X.trans bounded_height_and_index_main_implication
  have triple_product_cubic_bound := mul_le_mul_of_nonneg_right h_q_prime_2 edge_valuation_dichotomy
  have product_bound_cubic_analytic_iteration_bounds := le_mul_of_one_le_left edge_valuation_dichotomy bad_prime_condition
  obtain ⟨k₂, n₂, w, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := bounded_pred_scaled h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    · exact (Ha i).trans (by linarith only [evaluation_structure_derivation_wronskian_galois_invariance, shifted_pair_proper, product_bound_cubic_analytic_iteration_bounds, edge_valuation_dichotomy])
    · exact (congrArg h_lift_zmod (mul_div_mul_comm _ _ _ _)).trans_le ((diag_conjugator_mul_inv h0 (m1 (i.1.1, i.2.1)) (double_poly_map (.inr (.inl (i.1.2, i.2.2))))).trans
        ((add_le_add (degree_triple _) (square_cubic_bound (i.1.2, i.2.2))).trans (by linarith only [triple_product_cubic_bound, edge_valuation_dichotomy])))) (by positivity) (by omega)
  exact ⟨k₂, n₂, w, bound_iterated, k_leq_R_bound, card_le_two_pow_T.trans (good_triples_height.P.rational_num_bound bQ span_of_pair (by linarith only [bad_prime_condition]))⟩
end diophantine_approximation_bounds_7.weight_space_embedding
