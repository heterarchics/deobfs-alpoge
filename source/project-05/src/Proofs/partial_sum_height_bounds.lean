module
public import Proofs.tree_structure_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core MvPolynomial IntermediateField

namespace partial_sums_and_smoothness_properties

def partial_sum_partial_sums_and_smoothness_properties (G : ℕ → ℕ) (b : ℕ) : ℕ := ∑ i ∈ Finset.range (b + 1), G i

theorem partial_sum_monotone_partial_sums_and_smoothness_properties (G : ℕ → ℕ) : Monotone (partial_sum_partial_sums_and_smoothness_properties G) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

theorem term_le_partial_sum (G : ℕ → ℕ) (b : ℕ) : G b ≤ partial_sum_partial_sums_and_smoothness_properties G b :=
  Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)

def nested_function_composition (F V : ℕ → ℕ) (b : ℕ) : ℕ :=
  F (F (V b + 2 * b + 2) + (V b + 2 * b + 2)) + (F (V b + 2 * b + 2) + (V b + 2 * b + 2))

theorem constant_poly_nat_abs {σ : Type} (c : ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (C c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [C_apply, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem one_partial_sums_and_smoothness_properties {X : ℕ} {σ : Type} : choice_admissibility X 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, constant_poly_nat_abs]
  simp

theorem X_s {X : ℕ} (hX : 2 ≤ X) {σ : Type} (i : σ) : choice_admissibility X 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X], ?_⟩
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using (by omega : 1 ≤ X)

theorem bound_nat_abs_implies {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) : choice_admissibility X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, by rw [constant_poly_nat_abs]; exact h⟩

theorem val_at_mono_bound (hSC : mv_polynomial_height_axioms) {X a b : ℕ} (hX : 2 ≤ X) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : choice_admissibility X a P) (hab : a ≤ b) : choice_admissibility X b P :=
  (hSC σ X a b P P hX).1 h hab

theorem product_partial_sums_and_smoothness_properties (hSC : mv_polynomial_height_axioms) {X : ℕ} (hX : 2 ≤ X) {σ : Type} :
    ∀ (n : ℕ) (f : Fin n → σ), choice_admissibility X n (∏ i, (MvPolynomial.X (f i) : MvPolynomial σ ℤ))
  | 0, f => by simpa using one_partial_sums_and_smoothness_properties (σ := σ) (X := X)
  | n + 1, f => by
    rw [Fin.prod_univ_succ]
    have h := (hSC σ X 1 n _ _ hX).2.2.2.1 (X_s hX (f 0)) (product_partial_sums_and_smoothness_properties hSC hX n fun i => f i.succ)
    rwa [Nat.add_comm 1 n] at h

theorem valuation_bound_of_one {X s : ℕ} (hX : 2 ≤ X) (n : ℕ) : bounded_growth_embeddings X n (1 : integral_closure_of_poly_in_alg_closure s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem isHeighty_mono (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) {X a n s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} {f : K} (hX : 2 ≤ X) (h : has_bounded_ratio_representation X a f)
    (han : a ≤ n) : has_bounded_ratio_representation X n f := by
  obtain ⟨y, z, hy, hz, cross_term_matrix, sz, norm_nonneg_z, e⟩ := h
  exact ⟨y, z, hy, hz, (h_height_axiom s X a n y y hX).1 cross_term_matrix han, (h_height_axiom s X a n z z hX).1 sz han, norm_nonneg_z, e⟩

theorem isHeighty_one {X n s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} (hX : 2 ≤ X) : has_bounded_ratio_representation X n (1 : K) :=
  ⟨1, 1, by simpa using one_mem K, by simpa using one_mem K, valuation_bound_of_one hX n, valuation_bound_of_one hX n, one_ne_zero,
    by simp⟩

theorem nonzero_or_one_is_nonzero {K : Type} [Field K] (a : K) : nonzero_or_one_algebraic_height_bounds_5 a ≠ 0 := by
  unfold nonzero_or_one_algebraic_height_bounds_5
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem pred_preserved_under_map {X n s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} (hX : 2 ≤ X) {a : K} (h : has_bounded_ratio_representation X n a) : has_bounded_ratio_representation X n (nonzero_or_one_algebraic_height_bounds_5 a) := by
  unfold nonzero_or_one_algebraic_height_bounds_5
  split_ifs
  · exact isHeighty_one hX
  · exact h

theorem variables_are_nonzero_and_d_1_smooth (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) {X s : ℕ} (hX : 2 ≤ X) (K : intermediate_field_algebraic_height_bounds_5 s) (i : Fin s) :
    variable_in_intermediate_field K i ≠ 0 ∧ has_bounded_ratio_representation X 1 (variable_in_intermediate_field K i) := by
  have hcoe : ((poly_to_integral_closure_map (MvPolynomial.X i) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
      algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨(map_ne_zero_iff _ (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))).mpr (X_ne_zero i)),
    poly_to_integral_closure_map (MvPolynomial.X i), 1, ?_, by simpa using one_mem K,
    (h_height_axiom s X 1 1 0 0 hX).2.2.2.2.1 _ (X_s hX i), valuation_bound_of_one hX 1, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

theorem theta_is_integral_over_fraction_ring {s : ℕ} (Θ : integral_closure_of_poly_in_alg_closure s) : IsIntegral (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) :=
  IsIntegral.tower_top (A := fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ.2 : IsIntegral (mv_poly_over_int s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))

theorem theta_generated_ring_is_finite_dimensional {s : ℕ} (Θ : integral_closure_of_poly_in_alg_closure s) : FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (generated_subring_abbrev Θ) :=
  IntermediateField.adjoin.finiteDimensional (theta_is_integral_over_fraction_ring Θ)

theorem finrank_le_minpoly_degree {s : ℕ} (Θ : integral_closure_of_poly_in_alg_closure s) :
    Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (generated_subring_abbrev Θ) ≤ (minpoly (mv_poly_over_int s) Θ).natDegree := by
  have hΘ : IsIntegral (mv_poly_over_int s) Θ := integralClosure.isIntegral Θ
  have hm := minpoly.monic hΘ
  rw [IntermediateField.adjoin.finrank (theta_is_integral_over_fraction_ring Θ)]
  have h0 : Polynomial.aeval (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ((minpoly (mv_poly_over_int s) Θ).map (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have h := Polynomial.aeval_algHom_apply (integral_closure_of_poly_in_alg_closure s).val Θ (minpoly (mv_poly_over_int s) Θ)
    rw [minpoly.aeval, map_zero] at h
    exact h
  calc (minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).natDegree
      ≤ ((minpoly (mv_poly_over_int s) Θ).map (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h0) (hm.map _).ne_zero
    _ = (minpoly (mv_poly_over_int s) Θ).natDegree := hm.natDegree_map _

theorem frame_value_nonzero_and_smooth (hSC : mv_polynomial_height_axioms) (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) {F V : ℕ → ℕ}
    (hF : height_bound_arithmetic F) (hV : height_bound_property_algebraic_height_bounds_5_3 V) (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ)
    (𝔽 : generator_data_structure X b₀ s d t c) (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 (generated_subring_abbrev 𝔽.Θ)) (S : Finset (Frame d s))
    (𝒯 : tree_structure_algebraic_height_bounds_5 𝒟 (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) X b₁ S) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hb₁ : b₁ ≤ b)
    (hs : s ≤ b) (hd : d ≤ b) (hc : ∀ i, c i ≠ 0 ∧ c i ≠ 1) (φ : frame_index_type_algebraic_height_bounds_5 d s S) :
    𝒯.tree_eval φ ≠ 0 ∧ has_bounded_ratio_representation X (nested_function_composition F V b) (𝒯.tree_eval φ) := by
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = V b + 2 * b + 2 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = F B₀ + B₀ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, B₂ = F B₁ + B₁ := ⟨_, rfl⟩
  have hfi : nested_function_composition F V b = B₂ := by rw [nested_function_composition, ← hB₀, ← hB₁, ← hB₂]
  rw [hfi]
  haveI : FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (generated_subring_abbrev 𝔽.Θ) := theta_generated_ring_is_finite_dimensional 𝔽.Θ
  have hrank : ∀ n, b ≤ n → Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (generated_subring_abbrev 𝔽.Θ) ≤ n := fun n hn =>
    (finrank_le_minpoly_degree 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans hn))
  have h_total_deg_zero := fun n (hn : b ≤ n) => hF X n s (generated_subring_abbrev 𝔽.Θ) 𝒟 hX (hs.trans hn) (hrank n hn)
  have h_b_le_b0 : b ≤ B₀ := by omega
  have h_b_le_b : b ≤ B₁ := by omega
  have h_b_le_b2 : b ≤ B₂ := by omega
  have bound_le_b1 : F B₀ ≤ B₁ := by omega
  have h_f_b1_le_b2 : F B₁ ≤ B₂ := by omega
  have h_univ_witness : 𝔽.χ (𝔽.g₀ : integral_closure_of_poly_in_alg_closure s) = (𝔽.g₀ : ℂ) := map_intCast 𝔽.χ 𝔽.g₀
  have hg0 : (𝔽.g₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr 𝔽.hg.1
  have h_sum_bound_5 : (𝔽.g₀ : integral_closure_of_poly_in_alg_closure s) ≠ 0 := fun h => hg0 (by rw [← h_univ_witness, h, map_zero])
  have g_plus_two_le_error : ((𝔽.g₀ : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = (𝔽.g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := map_intCast (integral_closure_of_poly_in_alg_closure s).val 𝔽.g₀
  have h_f_g0_ne_zero : (𝔽.g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ≠ 0 := by
    intro h
    apply h_sum_bound_5
    apply Subtype.ext
    rw [g_plus_two_le_error, h]
    rfl
  have h_conj_eq_div : ∀ i, ((𝔽.conj i : generated_subring_abbrev 𝔽.Θ) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = (𝔽.y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) / (𝔽.g₀ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := by
    intro i
    show (generated_subring_abbrev 𝔽.Θ).val (⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : generated_subring_abbrev 𝔽.Θ)) = _
    rw [map_div₀, map_intCast]
    rfl
  have hx0 : ∀ i, 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) / 𝔽.g₀ = 0 := by
      rw [← h_conj_eq_div]
      exact congrArg Subtype.val h
    rcases div_eq_zero_iff.mp h1 with h1 | h1
    · have h3 : 𝔽.y i = 0 := Subtype.ext h1
      have h2 := (𝔽.hy i).2.2
      rw [h3, map_zero] at h2
      exact (hc i).1 ((mul_eq_zero.mp h2.symm).resolve_left hg0)
    · exact h_f_g0_ne_zero h1
  have hx1 : ∀ i, 1 - 𝔽.conj i ≠ 0 := by
    intro i h
    have h1 : (𝔽.y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) / 𝔽.g₀ = 1 := by
      rw [← h_conj_eq_div]
      exact congrArg Subtype.val (sub_eq_zero.mp h).symm
    rw [div_eq_one_iff_eq h_f_g0_ne_zero] at h1
    have h3 : 𝔽.y i = (𝔽.g₀ : integral_closure_of_poly_in_alg_closure s) := Subtype.ext (h1.trans g_plus_two_le_error.symm)
    have h2 := (𝔽.hy i).2.2
    rw [h3, h_univ_witness] at h2
    exact (hc i).2 (mul_left_cancel₀ hg0 (h2.symm.trans (mul_one _).symm))
  have h_bounded_growth_4 : bounded_growth_embeddings X b₀ (𝔽.g₀ : integral_closure_of_poly_in_alg_closure s) := by
    have h := (h_height_axiom s X b₀ b₀ 0 0 hX).2.2.2.2.1 (C 𝔽.g₀) (bound_nat_abs_implies 𝔽.hg.2)
    rwa [eq_intCast C, map_intCast] at h
  have h_conj_embedding : ∀ i, has_bounded_ratio_representation X B₀ (𝔽.conj i) := fun i => isHeighty_mono h_height_axiom hX
    ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [g_plus_two_le_error]; exact intCast_mem _ _, (𝔽.hy i).2.1, h_bounded_growth_4, h_sum_bound_5,
      by rw [h_conj_eq_div, g_plus_two_le_error, div_mul_cancel₀ _ h_f_g0_ne_zero]⟩ (by omega)
  have card_zeta_le_h : bounded_growth_embeddings X 0 𝔽.ζ := by
    intro χ' r _ _
    have house_pow_le_pow_house : ‖χ' 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    rw [pow_zero]
    exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).mp house_pow_le_pow_house)
  have h_zeta_ne_zero_2 : has_bounded_ratio_representation X 0 𝔽.field_data_zeta :=
    ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simpa using one_mem (generated_subring_abbrev 𝔽.Θ), card_zeta_le_h, valuation_bound_of_one hX 0, one_ne_zero, by
      rw [OneMemClass.coe_one, mul_one]
      rfl⟩
  have zeta_nonneg : 𝔽.field_data_zeta ≠ 0 := by
    intro h
    have h1 : (𝔽.ζ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = 0 := congrArg Subtype.val h
    have h2 : 𝔽.ζ = 0 := Subtype.ext h1
    have h3 := 𝔽.hζ.2.1
    rw [h2, zero_pow (Nat.factorial_ne_zero d)] at h3
    exact zero_ne_one h3
  have hypothesis_name : ∀ j, variable_in_intermediate_field (generated_subring_abbrev 𝔽.Θ) j ≠ 0 ∧ has_bounded_ratio_representation X B₀ (variable_in_intermediate_field (generated_subring_abbrev 𝔽.Θ) j) := fun j =>
    ⟨(variables_are_nonzero_and_d_1_smooth h_height_axiom hX _ j).1, isHeighty_mono h_height_axiom hX (variables_are_nonzero_and_d_1_smooth h_height_axiom hX _ j).2 (by omega)⟩
  have complex_sign_to_zmod2 : ∀ a : branch_data d, eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj a ≠ 0 ∧ has_bounded_ratio_representation X B₀ (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj a) :=
    fun a => ⟨nonzero_or_one_is_nonzero _, isHeighty_mono h_height_axiom hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).1 (by omega)⟩
  have hbase : ∀ a : branch_data d, nonzero_or_one_algebraic_height_bounds_5 (a.pair_def 𝔽.field_data_zeta 𝔽.conj) ≠ 0 ∧ has_bounded_ratio_representation X B₀ (nonzero_or_one_algebraic_height_bounds_5 (a.pair_def 𝔽.field_data_zeta 𝔽.conj)) :=
    fun a => ⟨nonzero_or_one_is_nonzero _, isHeighty_mono h_height_axiom hX (hV X b₀ b s d t c 𝔽 hX hb₀ hs hd a).2 (by omega)⟩
  have hframe : ∀ (β : Fin s → Option (branch_data d)) (i : Fin s),
      option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β i ≠ 0 ∧ has_bounded_ratio_representation X B₀ (option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β i) := by
    intro β i
    unfold option_elim_substitution
    cases β i with
    | none => exact hypothesis_name i
    | some a => exact complex_sign_to_zmod2 a
  have h_edge_surj : ∀ (β : Fin s → Option (branch_data d)) (j : Fin s) (o : Option (Fin s)),
      has_bounded_ratio_representation X B₀ (option_elim_evaluation_algebraic_height_bounds_5 (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β j o) := by
    intro β j o
    cases o with
    | none => exact (hypothesis_name j).2
    | some i => exact (hframe β i).2
  have h_choice_admissible : ∀ (β : S) (o : Option (Fin s)), choice_admissibility X B₀ (pderiv o (𝒯.P β)) := fun β o =>
    val_at_mono_bound hSC hX ((hSC _ X b₁ b₁ (𝒯.P β) (𝒯.P β) hX).2.2.2.2.1 o (𝒯.det_ne_zero_2 β).2) (by omega)
  have hpd : ∀ (β : S) (o : Option (Fin s)), has_bounded_ratio_representation X B₂
      (nonzero_or_one_algebraic_height_bounds_5 (aeval (option_elim_evaluation_algebraic_height_bounds_5 (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) (β : Fin s → Option (branch_data d)) (𝒯.pos β))
        (pderiv o (𝒯.P β)))⁻¹) := by
    intro β o
    have hE := (h_total_deg_zero B₀ h_b_le_b0).2.2 (Option (Fin s)) (option_elim_evaluation_algebraic_height_bounds_5 (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β (𝒯.pos β))
      (pderiv o (𝒯.P β)) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (h_edge_surj β (𝒯.pos β))
      (h_choice_admissible β o)
    exact isHeighty_mono h_height_axiom hX (pred_preserved_under_map hX ((h_total_deg_zero B₁ h_b_le_b).1 _ (isHeighty_mono h_height_axiom hX hE bound_le_b1)).1) (by omega)
  have hderiv : ∀ i j, has_bounded_ratio_representation X B₂ (nonzero_or_one_algebraic_height_bounds_5 (𝒟.D j (𝔽.conj i))) := fun i j =>
    isHeighty_mono h_height_axiom hX (pred_preserved_under_map hX (((h_total_deg_zero B₀ h_b_le_b0).1 _ (h_conj_embedding i)).2 j)) (by omega)
  have hsub : ∀ i, has_bounded_ratio_representation X B₂ (1 - 𝔽.conj i) := by
    intro i
    have hP : choice_admissibility X B₀ (1 + -MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) :=
      val_at_mono_bound hSC hX ((hSC (Fin 1) X 0 1 1 (-MvPolynomial.X 0) hX).2.2.1 one_partial_sums_and_smoothness_properties
        ((hSC (Fin 1) X 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0) hX).2.1 (X_s hX 0))) (by omega)
    have h := (h_total_deg_zero B₀ h_b_le_b0).2.2 (Fin 1) (fun _ => 𝔽.conj i) _ (by rw [Fintype.card_fin]; omega)
      (fun _ => h_conj_embedding i) hP
    rw [map_add, map_one, map_neg, aeval_X, ← sub_eq_add_neg] at h
    exact isHeighty_mono h_height_axiom hX h (by omega)
  have group_inclusion_hypothesis : ∀ β : S,
      (∏ i, option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β i) / 𝒟.det (option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β) ≠ 0 ∧
      has_bounded_ratio_representation X B₂ ((∏ i, option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β i) /
        𝒟.det (option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β)) := by
    intro β
    have hP : (∏ i, option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β i) =
        aeval (option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β) (∏ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) ℤ)) := by
      rw [map_prod]
      simp only [aeval_X]
    have H_product_rule : has_bounded_ratio_representation X (F B₀) (∏ i, option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β i) := by
      rw [hP]
      exact (h_total_deg_zero B₀ h_b_le_b0).2.2 (Fin s) _ _ (by rw [Fintype.card_fin]; omega) (fun i => (hframe β i).2)
        (val_at_mono_bound hSC hX (product_partial_sums_and_smoothness_properties hSC hX s id) (by omega))
    have det_bound_divisibility : has_bounded_ratio_representation X (F B₀) (𝒟.det (option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β)) :=
      (h_total_deg_zero B₀ h_b_le_b0).2.1 _ (fun a => (hframe β a).2)
    have hinv : has_bounded_ratio_representation X B₁ (𝒟.det (option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β))⁻¹ :=
      ((h_total_deg_zero B₁ h_b_le_b).1 _ (isHeighty_mono h_height_axiom hX det_bound_divisibility bound_le_b1)).1
    have h_choice_admissibility : choice_admissibility X B₁ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) :=
      val_at_mono_bound hSC hX ((hSC (Fin 2) X 1 1 _ _ hX).2.2.2.1 (X_s hX 0) (X_s hX 1)) (by omega)
    have hq : (∏ i, option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β i) / 𝒟.det (option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β) =
        aeval ![∏ i, option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β i, (𝒟.det (option_elim_substitution (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) β))⁻¹]
          (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) := by
      simp [div_eq_mul_inv]
    refine ⟨div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hframe β i).1) (𝒯.det_ne_zero_2 β).1, ?_⟩
    rw [hq]
    refine isHeighty_mono h_height_axiom hX ((h_total_deg_zero B₁ h_b_le_b).2.2 (Fin 2) _ _ (by rw [Fintype.card_fin]; omega) ?_ h_choice_admissibility) h_f_b1_le_b2
    intro i
    fin_cases i
    · exact isHeighty_mono h_height_axiom hX H_product_rule bound_le_b1
    · exact hinv
  have log_bound_2 : ∀ ψ, 𝒯.tree_eval (false, ψ) ≠ 0 ∧ has_bounded_ratio_representation X B₂ (𝒯.tree_eval (false, ψ)) := by
    rintro (j | a | a | ⟨i, _ | _⟩ | ⟨i, j⟩ | ⟨⟩ | ⟨β, k⟩)
    · exact ⟨(hypothesis_name j).1, isHeighty_mono h_height_axiom hX (hypothesis_name j).2 (by omega)⟩
    · exact ⟨(complex_sign_to_zmod2 a).1, isHeighty_mono h_height_axiom hX (complex_sign_to_zmod2 a).2 (by omega)⟩
    · exact ⟨(hbase a).1, isHeighty_mono h_height_axiom hX (hbase a).2 (by omega)⟩
    · exact ⟨hx0 i, isHeighty_mono h_height_axiom hX (h_conj_embedding i) (by omega)⟩
    · exact ⟨hx1 i, hsub i⟩
    · exact ⟨nonzero_or_one_is_nonzero _, hderiv i j⟩
    · exact ⟨zeta_nonneg, isHeighty_mono h_height_axiom hX h_zeta_ne_zero_2 (Nat.zero_le _)⟩
    · simp only [tree_structure_algebraic_height_bounds_5.tree_eval, Bool.false_eq_true, ↓reduceIte, Sum.elim_inr]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      · exact ⟨nonzero_or_one_is_nonzero _, hpd β none⟩
      · exact ⟨nonzero_or_one_is_nonzero _, hpd β (some (𝒯.pos β))⟩
      · exact group_inclusion_hypothesis β
  obtain ⟨e, ψ⟩ := φ
  cases e
  · exact log_bound_2 ψ
  · have h : 𝒯.tree_eval (true, ψ) = (𝒯.tree_eval (false, ψ))⁻¹ := rfl
    rw [h]
    exact ⟨inv_ne_zero (log_bound_2 ψ).1, ((h_total_deg_zero B₂ h_b_le_b2).1 _ (log_bound_2 ψ).2).1⟩

end partial_sums_and_smoothness_properties

open partial_sums_and_smoothness_properties in
theorem main_result_prop_chain : prop_d_implies_e_implies_f := by
  rintro hSC h_height_axiom ⟨G₁, hG₁⟩ ⟨G₂, hG₂⟩
  refine ⟨nested_function_composition (partial_sum_partial_sums_and_smoothness_properties G₁) (partial_sum_partial_sums_and_smoothness_properties G₂), fun G _ hle => ?_⟩
  have hF := hG₁ _ (partial_sum_monotone_partial_sums_and_smoothness_properties G₁) (term_le_partial_sum G₁)
  have hV := hG₂ _ (partial_sum_monotone_partial_sums_and_smoothness_properties G₂) (term_le_partial_sum G₂)
  intro X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h0, hfr⟩ := frame_value_nonzero_and_smooth hSC h_height_axiom hF hV X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h0, isHeighty_mono h_height_axiom hX hfr (hle b)⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
