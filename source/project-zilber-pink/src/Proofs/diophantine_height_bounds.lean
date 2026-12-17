import Proofs.diophantine_height_bounds_4
import Proofs.ackermann_growth_bound_2
import Proofs.equidistribution_height_bound
import Proofs.automorphic_transfer_hypotheses_3
import Proofs.cohomology_galois_orbit_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
open Matrix Module almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition inner_derivation_mod valuation_ring_contraction compatible_data flat_instance_indexed_norm_entropy_fiber quotient_ker_one_minus_sigma_mod_range)
open p_adic_density_averaging (sum_bounded_by_pow pow_le_pow_of_le_pow)
section
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)
def diophantine_approximation_property_c (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : vector_field_and_frame_conditions) [NumberField k] ξ, conjugate_root_condition C y k ξ → C.monotone_predicate_le k y' → H.choice_admissibility D y (A ^ c) ∨
  p_adic_condition k (fun O => H.diophantine_triple_conditions C y O ∨ (inner_derivation_mod (scaling_factor_existence (C.θ 3 y)) (scaling_factor_existence (C.θ 3 y')) O ∧ y' ∉ jet_universe_contains_special_set (D.tag_of 3) {y})) (ht ξ / A + A ^ c)
def height_bound_property_c (c : ℝ) : Prop := ∀ y (k : vector_field_and_frame_conditions) [NumberField k] ξ (t : ℝ), conjugate_root_condition C y k ξ → p_adic_condition k (H.diophantine_triple_conditions C y) t →
  ht ξ ≤ c * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + (finrank ℚ k : ℝ) ^ 2)
def field_comparison_property_c (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : vector_field_and_frame_conditions) [NumberField k₀] [NumberField k], C.monotone_predicate_le k₀ y → k₀ ≤ k → C.monotone_predicate_le k y' →
  sc_reaches_class D (A ^ c) y y' ∨ p_adic_condition k (inner_derivation_mod (scaling_factor_existence (C.θ 3 y)) (scaling_factor_existence (C.θ 3 y'))) (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀ / A + (A + finrank ℚ k) ^ c)
theorem field_comparison_property_c.up {c c' : ℕ} (h : field_comparison_property_c C c) (l : c ≤ c') : field_comparison_property_c C c' := fun A A2 y y' k₀ k _ _ a b d => (h A A2 y y' k₀ k a b d).imp
  (fun ⟨V, M, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ⟨V, M, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q.trans (pow_le_pow_right₀ (by linarith) l), ackermann_bound_by_A⟩)
  fun h => wt_monotone h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _)) l))
end
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.tower_exp_and_integral_bounds in
theorem existence_of_nice_integer {R : ℕ} (f_preserves_bound : growth_param_conditions R) {ζ : ℂ} (h : vanishing_ideal_cone_geometry R ζ) : ∃ N, 0 < N ∧ N ≤ A 4 R ∧ ∀ O σ, valuation_ring_contraction O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ := by
  refine ⟨R.factorial * (A 2 R).factorial, by positivity, gl_scaling_invariance.filter_mul_step f_preserves_bound (gl_scaling_invariance.A_factorial_bound f_preserves_bound (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (gl_scaling_invariance.A_factorial_bound f_preserves_bound le_rfl),
    fun O σ a => or_iff_not_imp_right.2 fun n => ?_⟩
  have b : 65536 ≤ R := f_preserves_bound
  have i : ∀ x : ℂ, IsIntegral ℤ x → O.valuation x ≤ 1 := fun x u => (Valuation.integer.integers O.valuation).mem_of_integral u.tower_top
  have h1 : vanishing_ideal_cone_geometry (A 1 R) (((-1 : ℤ) : ℂ) * ζ) := denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer (by simp; omega) (by omega)) h (by omega)) ((K.sc_from_ack_two f_preserves_bound).approx_star 0 4)
  have h2 : vanishing_ideal_cone_geometry (A 2 R) (σ ζ + ((-1 : ℤ) : ℂ) * ζ) := denominator_monotone (bounded_add_tower_exp_and_integral_bounds (denominator_monotone ((K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality R ζ h).2.2.2.1 σ) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) h1
    (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide))) ((K.sc_from_ack_two f_preserves_bound).approx_star 1 4)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h2
  have u := (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality R ζ h).2.2.2.2.1
  have v := a _ (u.tower_top (A := ℚ)).isAlgebraic ((O.valuation_le_one_iff _).1 (i _ u))
  have w := i _ (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (property_preserved_under_inverse h2)).2.2.2.2.1
  generalize (A 2 R).factorial = m at w ⊢
  rw [map_mul σ, map_natCast, ← mul_sub] at v
  rw [Nat.cast_mul, show (R.factorial : ℂ) * m = R.factorial * (σ ζ - ζ) * (m * (σ ζ - ζ)⁻¹) by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (sub_ne_zero.2 n), mul_one], map_mul]
  exact (mul_le_of_le_one_right' w).trans_lt v
theorem construct_submodule_family {a κ W c₁ B c g q e : ℕ} (matrix_right_inverse : κ ≤ B) (w_of_EE_identity : W ≤ B) (l1 : c₁ ≤ B) (bound_iterated : 1 ≤ B) (g1 : 0 < g) (hq : q = (a + 1 + 1) * κ + 0 + 1)
    (he : e = W + q * 3 + 1) (hc : c ≤ (a + e * c₁ + 2) * g) :
    c + a + (W + q * 3 + (2 + e * c₁ + 1)) ≤ (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) := by
  have h1 : e ≤ (a + 2) * (4 * B + 4) := by nlinarith [Nat.mul_le_mul_left (a + 2) matrix_right_inverse, Nat.zero_le (a * B)]
  have h2 := Nat.mul_le_mul h1 l1
  have h3 : a + e * c₁ + 2 ≤ (a + 2) * (2 * B + 1) ^ 2 := by nlinarith
  have h4 : e ≤ (a + 2) * (2 * B + 1) ^ 2 := h1.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have h5 := hc.trans (Nat.mul_le_mul_right g h3)
  have reduction_coordinate_height_dichotomy := Nat.le_mul_of_pos_right ((a + 2) * (2 * B + 1) ^ 2) g1
  rw [show (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) = 3 * ((a + 2) * (2 * B + 1) ^ 2 * g) by ring]
  omega
attribute [local irreducible] fast_growing_bounds_algebraic.A
theorem existence_bounded_exponent_ackermann (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (M_of : step_2_commutator_property) (m0 : galois_analytic_division_framework) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)
    {A : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions A) (s : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D A) (gamma_existence_2 : fast_growing_bounds_algebraic.bounded_approximation_properties_2.polynomial_set_property D A) (pt : fast_growing_bounds_algebraic.bounded_approximation_properties_2.bounded_integer_vector_property_bounded_approximation_properties_2 D A) :
    ∃ κ ≤ fast_growing_bounds_algebraic.A 99 A, ∃ R : Set (vec_2 D.n ℝ), (∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, multiplicative_action_instance γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.stewart_theorem_identity U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U X →
      ∃ x ∈ D.shifted_set U y, ∃ t, root_data_structure D U t x ∧ ∃ Q : Finset (vec_2 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.is_Galois_equivariant_pair σ y y u → ∃ x' ∈ Q, ∃ v, C.is_Galois_equivariant_pair σ x x' v := by
  classical
  obtain ⟨t, tb, pt⟩ := pt
  obtain ⟨c, PP, ⟨c0, re⟩, _, monomial_inverse_map⟩ := gamma_existence_2
  have sum_bounded_by_next_growth := fun P a P' b => bounded_approximation_properties.combined_approximation_implies_main f_preserves_bound lv le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 action_preserves_subspace_and_rank M_of s (monomial_inverse_map P a).1 (monomial_inverse_map P' b).1 ((monomial_inverse_map P a).2 P' b) ((monomial_inverse_map P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := p_adic_density_averaging.quadratic_form_bound_algebraic_bounds_and_galois_orbit_estimates_3 f_preserves_bound s tb
  have : A ≤ A := le_rfl
  have : fast_growing_bounds_algebraic.A 50 A ≤ fast_growing_bounds_algebraic.A 50 A := le_rfl
  have l : PP.card + (B * A ^ 2 + 4 + 1) * fast_growing_bounds_algebraic.A 50 A ≤ fast_growing_bounds_algebraic.A 99 A := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  generalize fast_growing_bounds_algebraic.A 50 A = K at *
  refine ⟨_, l, {y | ∃ P ∈ PP, D.approximable_by_witness P c y}, re, fun y ⟨P, hP, hr⟩ U X sc_inv_lam_pow_c de => ?_⟩
  obtain ⟨v, boolean_component_weight, predicate_from_base_condition⟩ := (monomial_inverse_map P hP).1 U y X hr sc_inv_lam_pow_c.1 de
  obtain ⟨y₁, w, linear_form_in_ideal⟩ := t1 D t U y X v pt sc_inv_lam_pow_c.1 ⟨de.1, predicate_from_base_condition⟩
  choose! Q box_theta_transform hQ using fun P' b => sum_bounded_by_next_growth P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr sc_inv_lam_pow_c de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast boolean_component_weight p q
  refine ⟨y₁, w, _, linear_form_in_ideal, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ box_theta_transform).trans (p_adic_density_averaging.nat_exp_growth_bound le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := t2 D _ σ y u U _ y₁ mk sc_inv_lam_pow_c w linear_form_in_ideal
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (a_le_t_minus_invR_times_J_with_Q ▸ tr) r'⟩, _, ((m0 D (transfer_from_class C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem main_diophantine_dichotomy_diophantine_height_equidistribution (wt : flat_instance_indexed_norm_entropy_fiber) (h0 : quotient_ker_one_minus_sigma_mod_range) (f1 : bilinear_form_shift_operator.solve_linear_system) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (m0 : galois_analytic_division_framework) (hK : K) (mk_indexed_function : relation_preservation_under_U) (inverse_determinant_scalar : diophantine_approximation_bounds_7.bounded_height_prop_diophantine_approximation_bounds_8_3) {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic}
    {c₂ : ℝ} {N W : ℕ} (sz : height_bound_property_c (S.C D) c₂) (triangular_action_conditions : 0 < N) (un : ∀ O σ, valuation_ring_contraction O σ → O.valuation (N : ℂ) < 1 ∨ σ ((S.C D).ζ 3) = (S.C D).ζ 3)
    (hW : 2 * (Fintype.card (Fin ((S.C D).r 3)) : ℝ) ^ 2 * |c₂| + 2 + |(2 : ℝ)| + Real.log N ≤ W) : ∀ y y' x (k₀ k : vector_field_and_frame_conditions) [NumberField k₀] [NumberField k] b (Q : Finset (vec_2 D.n ℝ))
      (A A' B q : ℝ), (S.C D).monotone_predicate_le k₀ y → k₀ ≤ k → (S.C D).monotone_predicate_le k y' → D.stewart_theorem_identity b x → y ∈ D.shifted_set b x →
      (∀ σ u, (S.C D).is_Galois_equivariant_pair σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).is_Galois_equivariant_pair σ x x' v) →
      (∀ x' (k : vector_field_and_frame_conditions) [NumberField k] ξ, conjugate_root_condition (S.C D) x k ξ → (S.C D).monotone_predicate_le k x' → p_adic_condition k (fun O => H.diophantine_triple_conditions (S.C D) x O ∨
        (inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 x)) (scaling_factor_existence ((S.C D).θ 3 x')) O ∧ x' ∉ jet_universe_contains_special_set (D.tag_of 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set b x) ∨
        p_adic_condition k (inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 y)) (scaling_factor_existence ((S.C D).θ 3 y'))) (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  have iterate_f_bound := @valuation_comap_le D
  set C := S.C D with hC
  obtain ⟨cartan_matrix_condition, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have height_zero_real : 0 ≤ r := by rw [hr]; positivity
  rw [← hr] at hW
  intro y y' x k₀ k _ _ b Q A A' B q i₀ ceil_t_pow i' commutator_defect_with_ab hy hQ max_distance A1 mem_A_zero_iff e_base_sequence hq hA
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := commutator_defect_with_ab.1.1
  let ρ := fun z => scaling_factor_existence (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := fixed_element_existence m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, theta3_sigma_compatibility h m'⟩
  have germ_at_zero : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have h_main_conjunction : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((germ_at_zero σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ h_main_conjunction
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, vec_val_fin_to_nat_valued⟩ := subfield_degree_bound (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : vector_field_and_frame_conditions) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.monotone_predicate_le E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg height_zero_real (height_of_finite_family_nonneg _)) mem_A_zero_iff) e_base_sequence
  have R : ∀ (E : vector_field_and_frame_conditions) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      p_adic_condition E (fun O => H.diophantine_triple_conditions C x O ∨ inner_derivation_mod (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine wt_monotone (max_distance z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((theta3_eq_iff_orbit hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (cartan_matrix_condition.model.ne x hx) fun _ => rfl).2.trans ?_) mem_A_zero_iff) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (cartan_matrix_condition.model.ne x hx) fun _ => rfl).1 height_zero_real
  have int_to_rat_coe : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast vec_val_fin_to_nat_valued.trans d₁) (mul_le_mul (Nat.cast_le.2 (subfield_degree_bound ceil_t_pow).2) ((le_add_of_nonneg_right zero_le_one).trans int_to_rat_coe)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := inverse_determinant_scalar k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ compatible_data k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ h_main_conjunction σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := germ_at_zero σ a
    rw [← e] at h ne ⊢
    exact wt_monotone (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (wt_monotone (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have g_inverse_lipschitz : ht ξ ≤ |c₂| * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀ + (|(2 : ℝ)| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg height_nonneg_diophantine_height_equidistribution t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self (2 : ℝ)) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ compatible_data k₀ (ρ x) \ {ρ x}))) le_rfl).trans int_to_rat_coe) t0
    linarith
  let pure_shimura_bounds_composite_structure : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, c_k_in_T, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, pure_shimura_bounds_composite_structure σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, pure_shimura_bounds_composite_structure σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨integer_matrix_one, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (integer_matrix_one.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have eventually_property_c_at_top := (wt k).1 _ (T.filter fun η => ∃ σ, pure_shimura_bounds_composite_structure σ ∧ η = fun i => σ (ρ x i)) (fun η => inner_derivation_mod (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, valuation_ring_contraction O σ ∧ pure_shimura_bounds_composite_structure σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := theta3_sigma_compatibility s.1 m
      obtain ⟨E, _, l, lifted_point_value, E_in_algebra⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨h_main_conjunction τ fun a ha => h a (ceil_t_pow ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (lifted_point_value.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le c_k_in_T)))))) (wt_monotone (R E (ceil_t_pow.trans l)
          (fun i => E_in_algebra (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => E_in_algebra (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := fixed_element_existence m0 s.1 hx hx (o.symm.trans e)
      exact iterate_f_bound matrix_conjugate m0 hK mk_indexed_function commutator_defect_with_ab hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine wt_monotone (valuation_subring_additive wt eventually_property_c_at_top ((wt k).2.1 N triangular_action_conditions) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (rational_num_bound height_zero_real (abs_nonneg _) (abs_nonneg _) (by linarith) A1 e_base_sequence height_nonneg_diophantine_height_equidistribution t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) hW hA ht' g_inverse_lipschitz))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans c_k_in_T)).trans_eq (by ring)

theorem existence_of_comparison_exponent (wt : flat_instance_indexed_norm_entropy_fiber) (h0 : quotient_ker_one_minus_sigma_mod_range) (f1 : bilinear_form_shift_operator.solve_linear_system) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (M_of : step_2_commutator_property) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds)
    (m0 : galois_analytic_division_framework) (hK : K) (t1 : analytic_diophantine_approximation) (t2 : iterated_tower_bounds) (opaque_implication_3 : diophantine_approximation_and_covering) (mk_indexed_function : relation_preservation_under_U) (inverse_determinant_scalar : diophantine_approximation_bounds_7.bounded_height_prop_diophantine_approximation_bounds_8_3) {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {β c₁ c₂ : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions β)
    (s : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D β) (gamma_existence_2 : fast_growing_bounds_algebraic.bounded_approximation_properties_2.polynomial_set_property D β) (pt : fast_growing_bounds_algebraic.bounded_approximation_properties_2.bounded_integer_vector_property_bounded_approximation_properties_2 D β) (az : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry β ((S.C D).ζ 3)) (r1 : (S.C D).r 3 ≤ β) (l1 : c₁ ≤ β)
    (choice_q_H_pi_bound : c₂ ≤ β) (max_distance : diophantine_approximation_property_c (S.C D) c₁) (sz : height_bound_property_c (S.C D) c₂) : ∃ c ≤ fast_growing_bounds_algebraic.A 120 β, field_comparison_property_c (S.C D) c := by
  obtain ⟨κ, matrix_right_inverse, R, hR, sum_of_coefficients⟩ := existence_bounded_exponent_ackermann lv le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 action_preserves_subspace_and_rank M_of m0 t1 t2 (S.C D) f_preserves_bound s gamma_existence_2 pt
  obtain ⟨M, M0, good_point_struct, un⟩ := existence_of_nice_integer f_preserves_bound az
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (S.C D).r 3 ^ 2 * c₂ + 4 + M := ⟨_, rfl⟩
  have w_of_EE_identity : W ≤ fast_growing_bounds_algebraic.A 99 β := hW.trans_le (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
  have la := main_diophantine_dichotomy_diophantine_height_equidistribution wt h0 f1 matrix_conjugate m0 hK mk_indexed_function inverse_determinant_scalar (W := W) sz M0 un (by
    rw [hW, Fintype.card_fin, Nat.abs_cast, abs_two]
    push_cast
    linarith [Real.log_le_self M.cast_nonneg])
  have := s.1
  have : fast_growing_bounds_algebraic.A 99 β ≤ fast_growing_bounds_algebraic.A 99 β := le_rfl
  have g1 : (0 + 2) * (3 * (2 * fast_growing_bounds_algebraic.A 99 β + 1) ^ 2) ^ (D.n + 1) ≤ fast_growing_bounds_algebraic.A 120 β := by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  replace l1 : c₁ ≤ fast_growing_bounds_algebraic.A 99 β := fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l1
  have bound_iterated : 1 ≤ fast_growing_bounds_algebraic.A 99 β := fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)
  generalize fast_growing_bounds_algebraic.A 99 β = B at *
  clear hW
  have key : ∀ j a : ℕ, ∃ c ≤ (a + 2) * (3 * (2 * B + 1) ^ 2) ^ j, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : vector_field_and_frame_conditions) [NumberField k₀] [NumberField k],
      (S.C D).monotone_predicate_le k₀ y → k₀ ≤ k → (S.C D).monotone_predicate_le k y' → ∀ b (N : ℕ), D.stewart_theorem_identity b y → b ≤ D.minimal_sub_object y → D.valuation_divisibility_property_bounded_integer_matrix_constructions b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (vec_2 D.n ℚ) < finrank ℚ b + j → sc_reaches_class D (A ^ c) y y' ∨
        p_adic_condition k (inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 y)) (scaling_factor_existence ((S.C D).θ 3 y'))) (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, hc, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), construct_submodule_family (g := (3 * (2 * B + 1) ^ 2) ^ j) matrix_right_inverse w_of_EE_identity l1 bound_iterated (by positivity) hq he hc,
        fun A A2 y hy y' k₀ k _ _ i₀ ceil_t_pow i' b N tb lb fourier_transform_sum_b_identity hN hj => ?_⟩
      clear hc
      obtain ⟨x, w, t, p, Q, box_theta_transform, hQ⟩ := sum_of_coefficients y hy b N tb fourier_transform_sum_b_identity
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases submatrix_2 : H.choice_admissibility D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, trans_basis_subset, h_extended_model, entrywise_differentiability_quadratic_form_factorization, hN'⟩ := submatrix_2
        obtain ⟨s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := approximate_function le_H_plus_one_times_pi field_descent_valuation_3 M_of tb lb w p trans_basis_subset h_extended_model ne fourier_transform_sum_b_identity entrywise_differentiability_quadratic_form_factorization
        refine (ih A A2 y hy y' k₀ k i₀ ceil_t_pow i' _ _ s1 s2 existence_bound_nat_param ?_ (by have := Submodule.finrank_lt_finrank_of_lt cancellation_mod_three; omega)).imp
          (fun ⟨V, M, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ⟨V, M, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q.trans (pow_le_pow_right₀ A1 (by omega)), ackermann_bound_by_A⟩)
          fun h => wt_monotone h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have h_spec_map_eq : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ ceil_t_pow i' (((field_descent_valuation_3 D b y).2 tb).1 x w)
        (bounded_lattice_approximation.equivalence_of_members w.2 ▸ bounded_lattice_approximation.y_in tb.1.1) hQ (fun x' E _ ξ h h' => (max_distance _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left submatrix_2)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, fourier_transform_sum_b_identity, hN.trans (pow_le_pow_right₀ A1 (by omega)), bounded_lattice_approximation.equivalence_of_members w.2 ▸ h⟩)
          fun h => wt_monotone h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ sum_bounded_by_pow A2 (le_trans (by exact_mod_cast box_theta_transform) (pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := h_spec_map_eq A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (h_spec_map_eq _ p2) (by gcongr) (by positivity) (by positivity)) (sum_bounded_by_pow p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (pow_le_pow_of_le_pow (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, hc, key⟩ := key (finrank ℚ (vec_2 D.n ℚ) + 1) 0
  refine ⟨c, le_trans (by rwa [finrank_fin_fun] at hc) g1, fun A A2 y y' k₀ k _ _ i₀ ceil_t_pow i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (opaque_implication_3 D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ ceil_t_pow i' ⊥ 1 ⟨bounded_lattice_approximation.trivial_submodule_point_properties i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(theta3_eq_iff_orbit i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := count_lt_r_times_card_bound lv action_preserves_subspace_and_rank (inv_mem hγ) h
  rwa [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one] at this

open fast_growing_bounds_algebraic diophantine_approximation_bounds_7 in
theorem analytic_cohomological_bound_conclusion (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (f1 : bilinear_form_shift_operator.solve_linear_system) (t2 : iterated_tower_bounds) (opaque_implication_3 : transfer_structure_congruence.diophantine_approximation_and_covering) (pt : approximation_valuation_bounds.prop_field_property_two) : opaque_conclusion_from_height_and_iteration := fun inverse_determinant_scalar F S p relation_monotone_zero_level max_distance sz D R sd => by
  have g := p.to_onnf_abbrev.tofast_growing_structure
  have l : F R ≤ iterate_99 F R := iterate_F_monotone_diophantine_approximation_bounds_8 (m := 1) (n := 99) g (by norm_num) R
  have p_adic_prime_nonzero := (F_strictly_exceeds_identity g R).le.trans l
  have n := p.nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by norm_num) sd.1⟩
  obtain ⟨c, hc, h⟩ := existence_of_comparison_exponent a.wt a.h0 f1 x.lv x.le_H_plus_one_times_pi x.galois_gl_finite_fiber_3 x.field_descent_valuation_3 x.action_preserves_subspace_and_rank y.M_of y.conj y.m0 y.k y.t1 t2 opaque_implication_3 y.main_existence_result_algebraic_bounds_and_galois_orbit_estimates inverse_determinant_scalar (le_trans sd.1 p_adic_prime_nonzero)
    (approximation_valuation_bounds.multivariate_property_transfer (approximation_valuation_bounds.implies_galois_descent_iterated_bounds_4 sd) p_adic_prime_nonzero) (almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties.equiv_transfer x.le_H_plus_one_times_pi F g p.red D R _ sd le_rfl) (pt F g relation_monotone_zero_level D R _ sd le_rfl) (integral_element_ring_monotone n.ζ l) (n.r.trans l) l l
    (max_distance D R sd) (sz D R sd)
  have b : 65536 ≤ R := sd.1
  exact h.up _ (hc.trans ((ackermann_level_ordering (n := 9 * 14) (by norm_num) _).trans ((A_9i_le_iterated_F g 14 _).trans
    ((Function.iterate_add_apply F 14 99 R).ge.trans (iterate_le_fixed_point g (by omega))))))
end automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
