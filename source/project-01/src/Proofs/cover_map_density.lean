import Proofs.isogeny_homogeneous

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec MvPolynomial analytic_cover_structure

variable {K : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : analytic_cover_structure g q m C (stabilizer_of_fixed_point (e '' K))} {Y' : analytic_cover_structure g q m' C' (stabilizer_of_fixed_point (e '' K))} {c : auxiliary_data_structure_matrix_quadratic_forms g k m}
  {c' : auxiliary_data_structure_matrix_quadratic_forms g k m'}

theorem auxiliary_data_structure_matrix_quadratic_forms.bidirectional_correspondence.symm {S} (h : c.bidirectional_correspondence c' K q d S) : c'.bidirectional_correspondence c K q d (Prod.swap ⁻¹' S) := by
  obtain ⟨⟨p, hp, z₁, z₂⟩, double, E_element_sum_zero, forward, backward⟩ := h
  refine ⟨⟨p.swap, hp, z₂, z₁⟩, fun p hp => ?_, fun s p hp => ?_, backward, forward⟩
  · obtain ⟨p', hp', u, v⟩ := double _ hp
    exact ⟨p'.swap, hp', v, u⟩
  · obtain ⟨p', hp', u, v⟩ := E_element_sum_zero s _ hp
    exact ⟨p'.swap, hp', v, u⟩

private theorem cover_map_scaling_formula (l : genus_k_level_type g k) :
    scaled_lift_vector_dense_set_cover_map l = ((16 * scaled_tower_exponent_bound g k : ℕ) : ℝ)⁻¹ • lattice_span (approximation_hypotheses_valuation_definitions.up l) := by
  rw [scaled_lift_vector_dense_set_cover_map, main_result_degree_four, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem up_zero_implies_cover_zero {l : genus_k_level_type g k} (h : approximation_hypotheses_valuation_definitions.up l = 0) : scaled_lift_vector_dense_set_cover_map l = 0 := by
  rw [cover_map_scaling_formula, h, approximation_hypotheses_valuation_definitions.zero_eq_zero_theta_exponential_symmetry, smul_zero]

private theorem cover_map_double (k₀ : k ≠ 0) (hq : q ∣ k) {l l' : genus_k_level_type g k}
    (h : ∃ t, approximation_hypotheses_valuation_definitions.up l' = 2 • (approximation_hypotheses_valuation_definitions.up l + (8 * k * scaled_tower_exponent_bound g k) • t)) :
    Y.cover.map (scaled_lift_vector_dense_set_cover_map l') = 2 • Y.cover.map (scaled_lift_vector_dense_set_cover_map l) := by
  obtain ⟨t, h⟩ := h
  rw [cover_map_simplified k₀ hq (x := 2 • approximation_hypotheses_valuation_definitions.up l) (t := t) (by rw [h, smul_add, smul_smul]; congr 2; ring), ← map_nsmul,
    cover_map_scaling_formula, smul_comm 2, show lattice_span (2 • approximation_hypotheses_valuation_definitions.up l) = 2 • lattice_span (approximation_hypotheses_valuation_definitions.up l) from map_nsmul (lattice_to_module_homomorphism g) 2 _]

private theorem action_preserves_cover_map (t : Y.ring_hom_compatibility_dense_set_cover_map e c) {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)} {s : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hs : ∀ x, σ.1 (e x) = e (s x)) {l l' : genus_k_level_type g k} (h : c.perm_preserves_agreement_sets s l l') :
    Y.action σ (Y.cover.map (scaled_lift_vector_dense_set_cover_map l)) = Y.cover.map (scaled_lift_vector_dense_set_cover_map l') :=
  action_cover_map_proportional_iff.2 ((proportional_iff_cross_product_zero (coordinate_vector_nonzero _)).2 fun i j => by
    simp only [t.variable_inclusion_map_substitution_polynomial_construction, hs, ← map_mul, h i j])

private theorem density_criterion {R : ℕ} (k₀ : k ≠ 0) (dvd : q * q * R.factorial ∣ k) {S : Set C}
    (h : ∀ l : genus_k_level_type g k, (∃ t, approximation_hypotheses_valuation_definitions.up l = q • t) → Y.cover.map (scaled_lift_vector_dense_set_cover_map l) ∈ S) : Y.IsDense R S := by
  intro r hr Q hQ zero a
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  have := NeZero.mk (mul_ne_zero (mul_ne_zero (by decide : 16 ≠ 0) k₀) M₀)
  obtain ⟨u, hu⟩ := dvd
  have hM : scaled_tower_exponent_bound g k = q * (16 * q * R.factorial * (u * tower_exponent_bound_matrix_quadratic_forms g (16 * k))) := by
    rw [scaled_tower_exponent_bound]
    nth_rw 1 [hu]
    ring
  suffices (fun x => eval (Y.ψ · x) Q) = 0 from congrFun this (16 • a)
  by_contra F₀
  obtain ⟨l, hl⟩ := (periodic_eigenform_structure.eval (w := 1) (x := fun x i => Y.ψ i x)
    (fun i => (Y.spanning_property_scaled.isTheta i).modular_form_even_weight) hQ).nonvanishing_of_factorial_divisibility Y.cover.symm_implies (Even.mul_right (by decide) q)
    (right_ne_zero_of_mul (hM ▸ M₀)) (dvd_mul_right _ _) hr F₀
  obtain ⟨b, hb⟩ := approximation_hypotheses_valuation_definitions.subgroup_map (m := 16 * k * scaled_tower_exponent_bound g k) (q • l)
  obtain ⟨l', hl'⟩ := hb 0
  have hb : approximation_hypotheses_valuation_definitions.up b = q • l + (16 * k * scaled_tower_exponent_bound g k) • (-l') := by
    rw [zero_add b, show approximation_hypotheses_valuation_definitions.up (0 : genus_k_level_type g k) = 0 by ext <;> simp [approximation_hypotheses_valuation_definitions.up], zero_add, natCast_zsmul] at hl'
    rw [hl', smul_neg, add_neg_cancel_right]
  have := zero _ (cover_map_simplified (Y := Y) k₀ hq hb ▸ h b (hq.elim fun v ratio_le_sum_cross => ⟨l + (16 * v * scaled_tower_exponent_bound g k) • (-l'), by
    rw [hb, smul_add, smul_smul]
    nth_rw 1 [ratio_le_sum_cross]
    congr 2
    ring⟩))
  refine hl (Eq.trans ?_ this)
  have q₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Y.cover.ne_zero
  congr 2
  funext i
  rw [variable_inclusion_map_substitution_polynomial_construction, show lattice_span (q • l) = q • lattice_span l from map_nsmul (lattice_to_module_homomorphism g) q l, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, main_result_degree_four, hM]
  congr 2
  push_cast
  field_simp

theorem auxiliary_data_structure_matrix_quadratic_forms.bidirectional_correspondence.joint_cover_density {S} (h : c.bidirectional_correspondence c' K q d S) (v : c.good_hypotheses K n)
    (dvd : q * q * (degree_bound_formula_matrix_quadratic_forms_3 g q d).factorial ∣ k) (t : Y.ring_hom_compatibility_dense_set_cover_map e c) (t' : Y'.ring_hom_compatibility_dense_set_cover_map e c') :
    Y.analytic_slice_structure Y' d ((fun p => (Y.cover.map (scaled_lift_vector_dense_set_cover_map p.1), Y'.cover.map (scaled_lift_vector_dense_set_cover_map p.2))) '' S) := by
  have hq : q ∣ k := (dvd_mul_of_dvd_left (dvd_mul_right q q) _).trans dvd
  obtain ⟨⟨o, ho, z₁, z₂⟩, double, E_element_sum_zero, ⟨exists_floor_interval, G, ⟨i₀, G₀⟩, hG⟩, -⟩ := h
  refine ⟨⟨o, ho, by simp [up_zero_implies_cover_zero, z₁, z₂]⟩, ?_, fun σ => ?_, density_criterion v.ne_zero dvd fun l hl => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', u, w⟩ := double p hp
    exact ⟨p', hp', Prod.ext (cover_map_double v.ne_zero hq u) (cover_map_double v.ne_zero hq w)⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := group_action_lifting.T.ring_aut_extends_to_group_action e (K := K) (σ := σ.1) fun x hx => σ.2 _ ⟨x, hx, rfl⟩
    obtain ⟨p', hp', u, w⟩ := E_element_sum_zero ⟨s.1, s.2⟩ p hp
    exact ⟨p', hp', Prod.ext (action_preserves_cover_map t hs u).symm (action_preserves_cover_map t' hs w).symm⟩
  · obtain ⟨l', hl'⟩ := exists_floor_interval l hl
    exact ⟨_, ⟨_, hl', rfl⟩, rfl⟩
  choose Q hQ value using fun i => homogeneous_poly_from_coefficient_function fun μ => e (G i μ)
  have table (l i) : eval (Y.variable_inclusion_map_substitution_polynomial_construction (scaled_lift_vector_dense_set_cover_map l)) (Q i) = e (∑ μ, G i μ * ∏ t, c.value (μ t) l) := by
    simp only [value, t.variable_inclusion_map_substitution_polynomial_construction, map_sum, map_mul, map_prod]
  refine ⟨Q, hQ, ⟨i₀, ?_⟩, ?_⟩
  · rw [← up_zero_implies_cover_zero z₁, table]
    simpa only [(v.zero _ z₁).1, map_ne_zero] using G₀
  rintro a a' ⟨p, hp, q⟩
  obtain ⟨κ, hκ⟩ := cover_map_proportional_iff.1 (Prod.ext_iff.1 q).1.symm
  obtain ⟨κ', hκ'⟩ := cover_map_proportional_iff.1 (Prod.ext_iff.1 q).2
  obtain ⟨u, hu⟩ := (proportional_iff_cross_product_zero (x := fun i => eval (Y.variable_inclusion_map_substitution_polynomial_construction (scaled_lift_vector_dense_set_cover_map p.1)) (Q i))
    (Y'.coordinate_vector_nonzero (scaled_lift_vector_dense_set_cover_map p.2))).2 fun i j => by
      simp only [table, t'.variable_inclusion_map_substitution_polynomial_construction, ← map_mul, hG p hp i j]
  refine ⟨κ ^ d * (u * κ'), fun i => ?_⟩
  rw [show Y.variable_inclusion_map_substitution_polynomial_construction a = _ from _root_.funext hκ, eval_homogeneous_scaling_matrix_quadratic_forms_3 (hQ i), hu, hκ']
  ring

end matrix_quadratic_forms_2
