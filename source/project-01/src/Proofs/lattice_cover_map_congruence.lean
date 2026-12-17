import Proofs.isogeny_homogeneous

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec MvPolynomial analytic_cover_structure

variable {K : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g q k m m' d n n' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
  {Y : analytic_cover_structure g q m C (stabilizer_of_fixed_point (e '' K))} {Y' : analytic_cover_structure g q m' C' (stabilizer_of_fixed_point (e '' K))} {c : auxiliary_data_structure_matrix_quadratic_forms g k m}
  {c' : auxiliary_data_structure_matrix_quadratic_forms g k m'}

private theorem exists_solution_of_nonzero {R R' κ I : Type} [Field R] [Field R'] [Fintype κ] (φ : R →+* R') (P : I → Prop)
    (A : κ → I → R) (r : κ → R) {x : κ → R'} (hx : ∀ i, P i → ∑ j, x j * φ (A j i) = 0)
    (h : ∑ j, x j * φ (r j) ≠ 0) : ∃ y : κ → R, (∀ i, P i → ∑ j, y j * A j i = 0) ∧ ∑ j, y j * r j ≠ 0 := by
  by_contra! ne
  refine h ((lattice_reindexing_linear_maps.K.ring_hom_row_transfer.linear_independence_transfer_ring_hom_row_transfer φ P A _).2 (fun y hy => ?_) x hx)
  simpa only [map_sum, map_mul, map_zero] using congrArg φ (ne y hy)

private theorem sum_product_type_split {R α β : Type} [Field R] [Fintype α] [DecidableEq α] [Fintype β] (x : α × β → R) (i : α)
    (f : β → R) : ∑ j, x j * (if j.1 = i then f j.2 else 0) = ∑ μ, x (i, μ) * f μ := by
  simp [Fintype.sum_prod_type_right]

private theorem discriminant_nonzero_for_nonzero_k (k₀ : k ≠ 0) : scaled_tower_exponent_bound g k ≠ 0 := by
  unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
  positivity

private theorem lattice_shift_surjection {s : ℕ} (hs : s ≠ 0) (x : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s) (t : (Fin g → ℤ) × (Fin g → ℤ)), approximation_hypotheses_valuation_definitions.up l = x + s • t := by
  have := NeZero.mk hs
  obtain ⟨r, hr⟩ := approximation_hypotheses_valuation_definitions.subgroup_map (m := s) x
  obtain ⟨t, ht⟩ := hr 0
  rw [show approximation_hypotheses_valuation_definitions.up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  exact ⟨r, -t, by rw [ht, smul_neg, add_neg_cancel_right]⟩

private theorem cover_map_scaling_formula (l : genus_k_level_type g k) :
    scaled_lift_vector_dense_set_cover_map l = ((16 * scaled_tower_exponent_bound g k : ℕ) : ℝ)⁻¹ • lattice_span (approximation_hypotheses_valuation_definitions.up l) := by
  rw [scaled_lift_vector_dense_set_cover_map, main_result_degree_four, smul_smul, Nat.cast_mul, mul_inv, Nat.cast_ofNat]

private theorem double_cover_map_congruence (k₀ : k ≠ 0) (l : genus_k_level_type g k) : ∃ l' : genus_k_level_type g k,
    (∃ t, approximation_hypotheses_valuation_definitions.up l' = 2 • (approximation_hypotheses_valuation_definitions.up l + (8 * k * scaled_tower_exponent_bound g k) • t)) ∧ ∀ {m C} [AddCommGroup C] {Γ}
      (Y : analytic_cover_structure g q m C Γ), q ∣ k → Y.cover.map (scaled_lift_vector_dense_set_cover_map l') = Y.cover.map (2 • scaled_lift_vector_dense_set_cover_map l) := by
  obtain ⟨l', t, h⟩ := lattice_shift_surjection (s := 16 * k * scaled_tower_exponent_bound g k)
    (by have := discriminant_nonzero_for_nonzero_k (g := g) k₀; positivity) (2 • approximation_hypotheses_valuation_definitions.up l)
  refine ⟨l', ⟨t, ?_⟩, fun Y hq => ?_⟩
  · rw [h, smul_add, smul_smul, ← mul_assoc, ← mul_assoc, show 2 * 8 = 16 from rfl]
  · rw [cover_map_simplified k₀ hq h, cover_map_scaling_formula, two_smul, two_smul, approximation_hypotheses_valuation_definitions.isogeny_addition_formula, smul_add]

variable {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)}

private theorem analytic_cover_structure.linear_map_compatibility_dense_set_cover_map.congr {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.linear_map_compatibility_dense_set_cover_map Y' U) {a b : V (Fin g)}
    (e : Y.cover.map a = Y.cover.map b) : Y'.cover.map (U a) = Y'.cover.map (U b) := by
  rw [← sub_eq_zero, ← map_sub] at e ⊢
  rw [← map_sub]
  exact h.kernel _ e

private theorem analytic_cover_structure.linear_map_compatibility_dense_set_cover_map.approx_nsmul {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.linear_map_compatibility_dense_set_cover_map Y' U) {a : V (Fin g)} {r : ℕ}
    (e : r • Y.cover.map a = 0) : r • Y'.cover.map (U a) = 0 := by
  rw [← map_nsmul] at e ⊢
  rw [← map_nsmul]
  exact h.kernel _ e

variable (Y Y') in
private def rule_pair_list (k : ℕ) (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (genus_k_level_type g k × genus_k_level_type g k) :=
  {p | (16 * scaled_tower_exponent_bound g k) • Y.cover.map (scaled_lift_vector_dense_set_cover_map p.1) = 0 ∧
    Y'.cover.map (U (scaled_lift_vector_dense_set_cover_map p.1)) = Y'.cover.map (scaled_lift_vector_dense_set_cover_map p.2)}

private theorem cover_congruence_pair_swap_symmetry (h : Y.linear_map_compatibility_dense_set_cover_map Y' U) (h' : Y'.linear_map_compatibility_dense_set_cover_map Y U.symm) :
    Prod.swap ⁻¹' rule_pair_list Y Y' k U = rule_pair_list Y' Y k U.symm := Set.ext fun _ =>
  ⟨fun hp => ⟨hp.2 ▸ h.approx_nsmul hp.1, by simpa using (h'.congr hp.2).symm⟩,
    fun hp => ⟨hp.2 ▸ h'.approx_nsmul hp.1, by simpa using (h.congr hp.2).symm⟩⟩

private theorem equivalence_transfer_under_divisibility (v : c.good_hypotheses K n) (dvd : q ∣ k) (t : Y.ring_hom_compatibility_dense_set_cover_map e c) (t' : Y'.ring_hom_compatibility_dense_set_cover_map e c')
    {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.linear_map_compatibility_dense_set_cover_map Y' U) (triple_from_pair : ∃ G, Y.equivariant_ratio_condition Y' d (Y.unit_graph_submodule Y' U) G) :
    c.proportional_to_val c' q d (rule_pair_list Y Y' k U) := by
  have k₀ := v.ne_zero
  have M₀ := discriminant_nonzero_for_nonzero_k (g := g) k₀
  refine ⟨fun l ⟨x, hx⟩ => ?_, ?_⟩
  · have z : (16 * scaled_tower_exponent_bound g k) • Y.cover.map (scaled_lift_vector_dense_set_cover_map l) = 0 := by
      rw [← map_nsmul, cover_map_scaling_formula, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity), hx,
        show lattice_span (q • x) = q • lattice_span x from map_nsmul (lattice_to_module_homomorphism g) q x]
      exact Y.cover.exponent x
    obtain ⟨l', hl'⟩ := cover_map_surjective k₀ dvd (h.approx_nsmul z)
    exact ⟨l', z, hl'.symm⟩
  obtain ⟨G, hG, ⟨i₀, h₀⟩, send⟩ := triple_from_pair
  choose w hw using fun i => dual_element_basis_expansion (hG i)
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  have origin : ∀ i, Y.variable_inclusion_map_substitution_polynomial_construction 0 i = e (c.origin i) := fun i => by
    rw [← (v.zero 0 rfl).1 i, ← t.variable_inclusion_map_substitution_polynomial_construction, cover_map_scaling_formula, show approximation_hypotheses_valuation_definitions.up (0 : genus_k_level_type g k) = 0 from rfl,
      approximation_hypotheses_valuation_definitions.zero_eq_zero_theta_exponential_symmetry, smul_zero]
  obtain ⟨y, hy, y₀⟩ := exists_solution_of_nonzero e (fun z : _ × Fin m' × Fin m' => z.1 ∈ rule_pair_list Y Y' k U)
    (fun (j : Fin m' × (Fin d → Fin m)) z =>
      (if j.1 = z.2.1 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.2 z.1.2 else 0) -
        if j.1 = z.2.2 then (∏ s, c.value (j.2 s) z.1.1) * c'.value z.2.1 z.1.2 else 0)
    (fun j => if j.1 = i₀ then ∏ s, c.origin (j.2 s) else 0) (x := fun j => w j.1 j.2)
    (fun ⟨p, i, j⟩ hp => by
      obtain ⟨a, ha⟩ := send (scaled_lift_vector_dense_set_cover_map p.1) (scaled_lift_vector_dense_set_cover_map p.2) ⟨_, Prod.ext rfl hp.2⟩
      simp only [hw, t.variable_inclusion_map_substitution_polynomial_construction, t'.variable_inclusion_map_substitution_polynomial_construction] at ha
      simp only [map_sub, apply_ite e, map_zero, map_mul, map_prod, mul_sub, Finset.sum_sub_distrib]
      rw [sum_product_type_split _ i fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value j p.2),
        sum_product_type_split _ j fun μ : Fin d → Fin m => (∏ s, e (c.value (μ s) p.1)) * e (c'.value i p.2)]
      simp only [← mul_assoc, ← Finset.sum_mul, ha]
      ring)
    (by
      simp only [apply_ite e, map_zero, map_prod, ← origin]
      rwa [sum_product_type_split _ i₀ fun μ : Fin d → Fin m => ∏ s, Y.variable_inclusion_map_substitution_polynomial_construction 0 (μ s), ← hw])
  refine ⟨fun i μ => y (i, μ), ⟨i₀, by rwa [sum_product_type_split _ i₀ fun μ : Fin d → Fin m => ∏ s, c.origin (μ s)] at y₀⟩,
    fun p hp i j => ?_⟩
  have z := hy (p, i, j) hp
  simp only [mul_sub, Finset.sum_sub_distrib] at z
  rw [sum_product_type_split _ i fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value j p.2,
    sum_product_type_split _ j fun μ : Fin d → Fin m => (∏ s, c.value (μ s) p.1) * c'.value i p.2, sub_eq_zero] at z
  simpa only [← mul_assoc, ← Finset.sum_mul] using z

private theorem action_compatibility_with_ring_aut (t : Y.ring_hom_compatibility_dense_set_cover_map e c) {s : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic} {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)}
    (hσ : ∀ a, σ.1 (e a) = e (s a)) {l l' : genus_k_level_type g k}
    (h : Y.action σ (Y.cover.map (scaled_lift_vector_dense_set_cover_map l)) = Y.cover.map (scaled_lift_vector_dense_set_cover_map l')) : c.perm_preserves_agreement_sets s l l' := by
  obtain ⟨a, ha⟩ := action_cover_map_proportional_iff.1 h
  simp only [t.variable_inclusion_map_substitution_polynomial_construction, hσ] at ha
  exact fun i j => e.injective (by rw [map_mul, map_mul, ha, ha, mul_right_comm])

theorem auxiliary_data_structure_matrix_quadratic_forms.bidirectional_equivalence_transfer (v : c.good_hypotheses K n) (v' : c'.good_hypotheses K n') (dvd : q ∣ k) (t : Y.ring_hom_compatibility_dense_set_cover_map e c)
    (t' : Y'.ring_hom_compatibility_dense_set_cover_map e c') {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)} (h : Y.linear_map_compatibility_dense_set_cover_map Y' U) (h' : Y'.linear_map_compatibility_dense_set_cover_map Y U.symm)
    (triple_from_pair : ∃ G, Y.equivariant_ratio_condition Y' d (Y.unit_graph_submodule Y' U) G) (h_decomp_symm : ∃ G, Y'.equivariant_ratio_condition Y d (Y'.unit_graph_submodule Y U.symm) G) :
    c.auxiliary_prop_structure c' K q d := by
  have k₀ := v.ne_zero
  have M₀ := discriminant_nonzero_for_nonzero_k (g := g) k₀
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  refine ⟨rule_pair_list Y Y' k U, ⟨0, ?_, rfl, rfl⟩, fun p hp => ?_, fun s p hp => ?_, equivalence_transfer_under_divisibility v dvd t t' h triple_from_pair, ?_⟩
  · have z : scaled_lift_vector_dense_set_cover_map (0 : genus_k_level_type g k) = 0 := by
      rw [cover_map_scaling_formula, show approximation_hypotheses_valuation_definitions.up (0 : genus_k_level_type g k) = 0 from rfl, approximation_hypotheses_valuation_definitions.zero_eq_zero_theta_exponential_symmetry, smul_zero]
    simp [rule_pair_list, z]
  · obtain ⟨l, h₁, h₂⟩ := double_cover_map_congruence (q := q) k₀ p.1
    obtain ⟨l', k₁, k₂⟩ := double_cover_map_congruence (q := q) k₀ p.2
    refine ⟨(l, l'), ⟨?_, ?_⟩, h₁, k₁⟩
    · rw [h₂ Y dvd, map_nsmul, smul_comm, hp.1, smul_zero]
    · rw [h.congr (h₂ Y dvd), k₂ Y' dvd, map_nsmul, map_nsmul, map_nsmul, hp.2]
  · obtain ⟨σ, hσ⟩ := group_action_lifting.T.field_aut_extension_to_complex e s.1
    let τ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) := ⟨σ, by
      rintro _ ⟨z, hz, rfl⟩
      rw [hσ, s.2 z hz]⟩
    have z : (16 * scaled_tower_exponent_bound g k) • Y.action τ (Y.cover.map (scaled_lift_vector_dense_set_cover_map p.1)) = 0 := by
      rw [← map_nsmul, hp.1, map_zero]
    obtain ⟨l, hl⟩ := cover_map_surjective k₀ dvd z
    obtain ⟨l', hl'⟩ := cover_map_surjective k₀ dvd (h.approx_nsmul (hl ▸ z))
    have act := h.action τ (16 * scaled_tower_exponent_bound g k) _ _ (by positivity) ((map_nsmul _ _ _).trans hp.1) hl.symm
    exact ⟨(l, l'), ⟨hl ▸ z, hl'.symm⟩, action_compatibility_with_ring_aut t hσ hl.symm,
      action_compatibility_with_ring_aut t' hσ (by rw [← hp.2, act, hl'])⟩
  · rw [cover_congruence_pair_swap_symmetry h h']
    exact equivalence_transfer_under_divisibility v' dvd t' t h' h_decomp_symm

end matrix_quadratic_forms_2
