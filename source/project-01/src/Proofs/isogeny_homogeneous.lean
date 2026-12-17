import Proofs.isogeny_correspondence_curves

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : analytic_cover_structure g q m C Γ} {Y' : analytic_cover_structure g q m' C' Γ}

noncomputable def abelian_variety_data.construct_isogeny_structure {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (q₀ : q ≠ 0) (j : V (Fin g) →+ C)
    (mvpoly_eq_sum_monomials_from_support : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l, a = lattice_span l) (exponent : ∀ l, j (q • lattice_span l) = 0) :
    abelian_variety_data g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  symm_implies := h
  ne_zero := q₀
  surjective := mvpoly_eq_sum_monomials_from_support
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨relation_data_fast_growing_bounds_algebraic Ω, h.c_prime_is_valid, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • lattice_span l = lattice_span (16 • l) from (map_nsmul (lattice_to_module_homomorphism g) 16 l).symm]
      refine (h.gaussian_shift_on_base _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem proportional_iff_cross_product_zero {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem eval_homogeneous_scaling_matrix_quadratic_forms_3 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem homogeneous_poly_from_coefficient_function (w : (Fin d → Fin m) → ℂ) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _, fun x => by simp⟩

theorem dual_element_basis_expansion {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) : ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := homogeneous_vanishing_height.homogeneous_coefficient_decomposition _ Q h
  exact ⟨w, fun x => by simp⟩

theorem nonvanishing_of_nonzero_param (k₀ : k ≠ 0) : scaled_tower_exponent_bound g k ≠ 0 := by
  unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
  positivity

namespace analytic_cover_structure

theorem coordinate_vector_nonzero (a : V (Fin g)) : Y.variable_inclusion_map_substitution_polynomial_construction a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.spanning_property_scaled.period_matrix_implies_approximation
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem cover_map_proportional_iff {a b : V (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.variable_inclusion_map_substitution_polynomial_construction a i = c * Y.variable_inclusion_map_substitution_polynomial_construction b i := by
  obtain ⟨f, Λ, h⟩ := Y.spanning_property_scaled.period_matrix_implies_approximation
  obtain ⟨P, hP⟩ := Y.cover.symm_implies.lift_equiv_from_images
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i => ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem action_cover_map_proportional_iff {σ : Γ} {a b : V (Fin g)} : Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.variable_inclusion_map_substitution_polynomial_construction a i) = c * Y.variable_inclusion_map_substitution_polynomial_construction b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => coordinate_vector_nonzero a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (cover_map_proportional_iff.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def scaled_lift_vector_dense_set_cover_map (l : genus_k_level_type g k) : V (Fin g) := (16 : ℝ)⁻¹ • main_result_degree_four (scaled_tower_exponent_bound g k) (approximation_hypotheses_valuation_definitions.up l)

theorem ring_hom_compatibility_dense_set_cover_map.variable_inclusion_map_substitution_polynomial_construction {e : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} (h : Y.ring_hom_compatibility_dense_set_cover_map e c) (l i) :
    Y.variable_inclusion_map_substitution_polynomial_construction (scaled_lift_vector_dense_set_cover_map l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (scalar_cancel_natural (n := 16) (by decide) _)).trans (h i l)

theorem cover_map_simplified (k₀ : k ≠ 0) (hq : q ∣ k) {l : genus_k_level_type g k} {x t}
    (h : approximation_hypotheses_valuation_definitions.up l = x + (16 * k * scaled_tower_exponent_bound g k) • t) :
    Y.cover.map (scaled_lift_vector_dense_set_cover_map l) = Y.cover.map (((16 * scaled_tower_exponent_bound g k : ℕ) : ℝ)⁻¹ • lattice_span x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (scaled_tower_exponent_bound g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (nonvanishing_of_nonzero_param k₀)
  have e : scaled_lift_vector_dense_set_cover_map l = ((16 * scaled_tower_exponent_bound g (q * r) : ℕ) : ℝ)⁻¹ • lattice_span x + r • q • lattice_span t := by
    rw [scaled_lift_vector_dense_set_cover_map, main_result_degree_four, h, approximation_hypotheses_valuation_definitions.isogeny_addition_formula, show lattice_span (_ • t) = _ • lattice_span t from map_nsmul (lattice_to_module_homomorphism g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem cover_map_surjective (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * scaled_tower_exponent_bound g k) • P = 0) :
    ∃ l : genus_k_level_type g k, Y.cover.map (scaled_lift_vector_dense_set_cover_map l) = P := by
  have M₀ := nonvanishing_of_nonzero_param (g := g) k₀
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := approximation_hypotheses_valuation_definitions.subgroup_map (m := 16 * k * scaled_tower_exponent_bound g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show approximation_hypotheses_valuation_definitions.up (0 : genus_k_level_type g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (cover_map_simplified k₀ hq (x := x) (t := -t) (by rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end analytic_cover_structure

end matrix_quadratic_forms_2
