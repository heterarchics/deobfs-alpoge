import Mathlib
import Proofs.analytic_section_surjectivity
import Proofs.analytic_bundle_trivial
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem algebraically_independent_symmetric_matrix_foundation.reindex_preserves_property_symmetric_matrix_foundation {E d d' : Type} {D : Set E} {a : E → d → ℂ} (h : algebraically_independent_symmetric_matrix_foundation D a) {φ : d' → d}
    (hφ : Function.Injective φ) : algebraically_independent_symmetric_matrix_foundation D fun w k => a w (φ k) := fun P hP =>
  MvPolynomial.rename_injective φ hφ (by
    rw [map_zero]
    exact h _ fun w hw => by rw [MvPolynomial.eval_rename]; exact hP w hw)

theorem algebraic_dependence_symmetric_matrix_foundation.reindex_pullback_property {E d d' : Type} {D : Set E} {a : E → d → ℂ} {f : E → ℂ} {φ : d' → d}
    (hφ : Function.Injective φ) (h : algebraic_dependence_symmetric_matrix_foundation D (fun w k => a w (φ k)) f) : algebraic_dependence_symmetric_matrix_foundation D a f := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.map (MvPolynomial.rename φ).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective φ hφ)).2 hP, fun w hw => ?_⟩
  have := h0 w hw
  unfold eval_mod_p at this ⊢
  rw [Polynomial.map_map]
  convert this using 3
  ext <;> simp

theorem main_result_statement : hypotheses_h_implies_local_chart_const := by
  intro fin_prod_embedding j_cusp_form_discriminant_decay prove_group_action_analyticity h_equivariant_matrix det_identity_hypothesis rho_inv_mul_eq_one implication_chain_14 stabilizer_axioms h_impl_chain_3 hypothesis_ref_2 g M 𝒯 hL c₀ v1 ratio_le_sum_cross h0
  obtain ⟨L₁, W, complexification_tensor_lift_2, hW, det_bound_divisibility, analyticity_hyp_2⟩ := h_equivariant_matrix g (fun i => ((c₀ i : ℕ) : ℚ) / M) v1 ratio_le_sum_cross h0
  obtain ⟨M₀, omega1_relation, h_pos_zero_two⟩ := fin_prod_embedding g
  have hk : 0 < M₀ * L₁ := Nat.mul_pos omega1_relation complexification_tensor_lift_2
  obtain ⟨hl_bound, hL'⟩ := h_pos_zero_two (M * (M₀ * L₁)) (Nat.mul_pos hL.1 hk) ⟨M * L₁, by ring⟩
  let up : extended_index_type_sieve_bilinear_intersection_axioms g M → extended_index_type_sieve_bilinear_intersection_axioms g (M * (M₀ * L₁)) := fun c i => ⟨c i * (M₀ * L₁), Nat.mul_lt_mul_of_pos_right (c i).2 hk⟩
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ τ c, rational_theta_series (M * (M₀ * L₁)) τ (up c) = rational_theta_series M τ c := fun τ c => by
    unfold rational_theta_series
    congr 1
    funext i
    have : ((M₀ * L₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [up]
    rw [Nat.cast_mul, Nat.cast_mul M, mul_div_mul_right _ _ this]
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL'
  obtain ⟨T, hT, hχ⟩ := hB.chi_extended _ ratio_le_sum_cross
  obtain ⟨U, hU⟩ := rho_inv_mul_eq_one g _ hl_bound hL' (up c₀) T hT
  obtain ⟨f, hf⟩ := implication_chain_14 g M 𝒯 hL c₀ v1 ratio_le_sum_cross h0
  obtain ⟨𝓜, hM, infimum_related_value, hinv⟩ := stabilizer_axioms g _ hl_bound hL' (up c₀) T hT U hU fun p => up (f p)
  obtain ⟨n, hn, hw⟩ := det_identity_hypothesis g _ hl_bound hL'
  obtain ⟨hΓ, sym_implies, hx⟩ := hU
  have hxr : ∀ v p, U.x v (some (up (f p))) = boltzmann_factor M c₀ (sym v) (f p) := fun v p => by
    rw [hx]
    simp only [coordinate_function_symmetric_matrix_foundation, Option.elim, boltzmann_factor, homogeneous_poly_norm_bound_variety_ideal_tools]
  have hmem : ∀ v ∈ U.Ω, v ∈ transcendence_flatness_framework g ∧ rational_theta_series M (sym v) c₀ ≠ 0 := fun v h => by
    rw [sym_implies] at h
    exact ⟨h.1, homogeneous_poly_norm_bound_variety_ideal_tools _ _ ▸ h.2.1⟩
  have hv1 : v1 ∈ U.Ω := by
    rw [sym_implies]
    exact ⟨ratio_le_sum_cross, by rw [homogeneous_poly_norm_bound_variety_ideal_tools]; exact h0, hχ⟩
  simp only [homogeneous_poly_norm_bound_variety_ideal_tools] at hinv
  obtain ⟨X, G, hF⟩ := h_impl_chain_3 g _ U _ 𝓜 hM v1 hv1 (fun v => (rational_theta_series M (sym v) c₀)⁻¹ • W v)
    (fun v => (rational_theta_series M (sym v) c₀)⁻¹ ^ (2 * n)) n hn (fun i j => 𝓜.mul_mem hinv (infimum_related_value _ (hW i j)))
    (𝓜.pow_mem hinv _) (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) det_bound_divisibility)
    (pow_ne_zero _ (inv_ne_zero h0)) (fun γ hγ => by
      have hγ' : γ ∈ stab_u g (M * (M₀ * L₁)) := hΓ ▸ hγ
      have hd : ((2 * L₁ : ℕ) : ℤ) ∣ ((2 * (M * (M₀ * L₁)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 ⟨M * M₀, by ring⟩
      obtain ⟨ε, hε, hl⟩ := analyticity_hyp_2 γ ((hB.poly_congruent_mod_uniformizer_implies_divisibility γ hγ').imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h i j))
      refine ⟨ε, hε, fun v ratio_le_sum_cross => ?_⟩
      obtain ⟨h1, h2⟩ := hmem v ratio_le_sum_cross
      have h3 := (hmem _ (U.E_element_sum_zero γ hγ v ratio_le_sum_cross).1).2
      have h4 : rational_theta_series M (sym v) c₀ • W (extend_action γ v) =
        (ε * rational_theta_series M (sym (extend_action γ v)) c₀) • (den γ.1 (sym v) * W v) := hl v h1
      constructor
      · rw [show W (extend_action γ v) = (rational_theta_series M (sym v) c₀)⁻¹ • rational_theta_series M (sym v) c₀ • W (extend_action γ v) from
          (inv_smul_smul₀ h2 _).symm, h4, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      · have h5 := hw γ hγ' _ h1 (up c₀)
        rw [homogeneous_poly_norm_bound_variety_ideal_tools, homogeneous_poly_norm_bound_variety_ideal_tools, ← ((prove_group_action_analyticity g v).2 γ (U.unit_sum_preservation_hypothesis_r3 γ hγ v ratio_le_sum_cross)).2.1] at h5
        have reduction_coordinate_height_dichotomy := U.unit_sum_preservation_hypothesis_r3 γ hγ v ratio_le_sum_cross
        rw [inv_pow, inv_pow, h5]
        field_simp)
  obtain ⟨C, hC, -⟩ := hypothesis_ref_2 g _ U _ 𝓜 hM v1 hv1 (by simpa only [hxr] using hf) X G hF
  exact ⟨_, U, C, f, fun v h => (hmem v h).1, fun v p => by rw [hC]; exact hxr v p⟩

theorem basis_composition_expansion {g : ℕ} (τ : valuation_ring_structure g) : P_monotone_decreasing τ = pp (complex_structure_I τ) := by
  unfold P_monotone_decreasing pp
  rw [add_comm]
  rfl

theorem finset_card_bound_by_rank {ι κ : Type} (s : Finset ι) (F : ℂ → ι → ℂ) (hF : generic_point_condition_symmetric_matrix_foundation 0 fun u (i : s) => F u i.1)
    (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (f : ℂ → κ → ℂ) (hr : is_algebraically_dependent r f)
    (h : ∀ i ∈ t, ∃ k, ∀ u ∈ ball (0 : ℂ) 1, F u i = f u k) : t.card ≤ r := by
  by_contra hc
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) ↪ t) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  choose k hk using h
  obtain ⟨P, hP, h0⟩ := hr fun i => k _ (e i).2
  let φ : Fin (r + 1) → s := fun i => ⟨(e i).1, ht (e i).2⟩
  have hφ : Function.Injective φ := fun i j hij => e.injective (Subtype.ext (congrArg (fun x : s => x.1) hij))
  refine hP (MvPolynomial.rename_injective φ hφ ?_)
  rw [map_zero]
  refine hF _ (Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun u hu => ?_)
  have := h0 u hu
  simp only [← hk _ _ u hu] at this
  show MvPolynomial.eval _ _ = 0
  rw [MvPolynomial.eval_rename]
  exact this

theorem secondary_result_statement : main_theorem_hypothesis_conjunction := by
  intro fin_prod_embedding j_cusp_form_discriminant_decay nilpotency_transfer bound_on_bind_one_pow_height_bound_parameters conn core_derives_rank_bound g
  classical
  obtain ⟨M₀, omega1_relation, h_pos_zero_two⟩ := fin_prod_embedding g
  refine ⟨M₀, omega1_relation, fun M hM hd τ c₀ ⟨c_prime_is_valid, hs, t1, flat_subproperty_from_valuation_separation, kernel_nonzero⟩ h0 => ?_⟩
  obtain ⟨𝒯, hL⟩ := h_pos_zero_two M hM hd
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (main_result_3_2 (τ t)) = τ t := fun t ht => (j_cusp_form_discriminant_decay g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, main_result_3_2 (τ t) ∈ transcendence_flatness_framework g := fun t ht => by
    show sym _ ∈ symm_implies g
    rw [hsym t ht]
    exact hs t ht
  have left_kernel_of_one_minus_eps : ∀ t ∈ ball (0 : ℂ) 1, upper_to_real_block (main_result_3_2 (τ t)) = cast_to_complex (τ t) := fun t ht => by
    unfold upper_to_real_block
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => main_result_3_2 (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (c_prime_is_valid p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (main_result_3_2 (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, homogeneous_submodule_as_span, h_dom, aeval_homogeneous_scaling_independence_valuation, s, hind, hdim⟩ := core_derives_rank_bound g _ U (fun t => main_result_3_2 (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h flat_subproperty_from_valuation_separation
    exact kernel_nonzero (by rw [← hsym _ flat_subproperty_from_valuation_separation, ← hsym _ hz]; exact congrArg sym this))
  have h3 := bound_on_bind_one_pow_height_bound_parameters g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz h_dom (nilpotency_transfer g 𝔫).1 aeval_homogeneous_scaling_independence_valuation
  refine ⟨𝔫, ⟨hs 0 hz, homogeneous_submodule_as_span, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← left_kernel_of_one_minus_eps 0 hz]
    exact h_dom _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← left_kernel_of_one_minus_eps 0 hz, ← left_kernel_of_one_minus_eps t ht]
    exact (h3 t ht).2.1
  · have h1 := finset_card_bound_by_rank s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := finset_card_bound_by_rank s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (upper_to_real_block (main_result_3_2 (τ 0))) = P_monotone_decreasing (τ 0) := by rw [basis_composition_expansion, upper_to_real_block, hsym 0 hz]
    unfold ex_mem_degree_sum real_span_lie
    rw [← h5]
    beta_reduce at hdim
    omega

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
