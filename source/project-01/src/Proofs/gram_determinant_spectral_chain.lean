import Proofs.fisher_metric_correction

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

namespace gram_determinant_and_norm_scaling
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem gt_implies_trivial_gt {p r : ℕ} {x : Fin p → V} {y : Fin p → W} (h : ∀ i j, ⟪x i, x j⟫_ℂ = (r : ℂ)⁻¹ * ⟪y i, y j⟫_ℂ) :
    gram_determinant_derivation_frame_existence x = (r : ℝ)⁻¹ ^ p * gram_determinant_derivation_frame_existence y := by
  have e : Matrix.gram ℂ x = (r : ℂ)⁻¹ • Matrix.gram ℂ y := Matrix.ext h
  rw [gram_determinant_derivation_frame_existence, e, det_smul, Fintype.card_fin, gram_determinant_derivation_frame_existence, ← Complex.re_ofReal_mul]
  push_cast
  rfl

theorem squared_norm_vector {r : ℕ} {x : V} {y : W} (h : ⟪x, x⟫_ℂ = (r : ℂ)⁻¹ * ⟪y, y⟫_ℂ) : ‖x‖ ^ 2 = ‖y‖ ^ 2 / r := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h.trans (div_eq_inv_mul _ _).symm

theorem sup_2 {Ψ ker_cod_restrict : ℂ → ℝ} {t₀ : ℂ} {κ l : ℝ} (h : local_lower_bound_via_analytic Ψ t₀ κ) (p : 0 < l) (e : ∀ᶠ t in 𝓝 t₀, ker_cod_restrict t = l * Ψ t) :
    local_lower_bound_via_analytic ker_cod_restrict t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  refine ⟨fun t => (Real.log l : ℂ) + g t, C, analyticAt_const.add a, ?_, (c.and e).mono fun t u => ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, Real.exp_add, Real.exp_log p, b, e.self_of_nhds]
  · rw [Complex.add_re, Complex.ofReal_re, add_assoc, add_sub_assoc, Real.exp_add, Real.exp_log p, u.2]
    exact mul_le_mul_of_nonneg_left u.1 p.le

theorem root_of_mapped_polynomial {r x y : ℝ} (p : 0 ≤ r) (q : 0 ≤ y) (h : x ^ 2 ≤ r * y ^ 2) : (√r)⁻¹ * x ≤ y :=
  inv_mul_le_of_le_mul₀ (Real.sqrt_nonneg r) q ((abs_le_of_sq_le_sq' (by rwa [mul_pow, Real.sq_sqrt p]) (by positivity)).2)
end gram_determinant_and_norm_scaling
open gram_determinant_and_norm_scaling

theorem main_chain_implication_spectral_sl2_analytic : linear_map_norm_bound_spectral_sl2_analytic → homeomorphism_invariance → continuous_inner_product_condition → gramian_log_derivative_bound_analytic → fibered_manifold_structure → characteristic_class_existence → analytic_family_equivalence → bounded_coefficient_estimate_spectral_sl2_analytic → local_isometry_inner_product_property → closure_under_operation_property_spectral_sl2_analytic := by
  intro of search_elimination hg coeff_map_sum perm_cond_apply family_restrict_to_inl term_inv vb tg n N d J _ θ hθ a b
  have tg := fun k => tg n N d J θ hθ k a b
  obtain ⟨m, Γ, Z, ε, K, h⟩ := hθ
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, ideal_saturation_main_theorems.good_family_structure n d a b U G → ∀ t ∈ U, projection_structure_step_filtration_projection d (G t) (Z (G t)) (ε (G t)) := fun F t ht =>
    (h _ (perm_cond_apply n N _ d a b J _ _ F t ht)).1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, ideal_saturation_main_theorems.good_family_structure n d a b U G → ∀ t ∈ U, ∀ v, ∃ μ, homogeneous_ideal_vanishing_condition d (G t) (tuple_l_a_P_Q_R d G t v) (ε (G t)) μ ∧ connection_exists_locally μ ∧
      ∃ β : Fin (K (G t)).rank_in_subset → Completion (K (G t)).S, (K (G t)).P.matrix_submodule_retraction β ∧
        ‖coefficient_true_branch d θ G t v‖ = (√((K (G t)).rank_in_subset : ℝ))⁻¹ * ‖to_int_finsupp (self_matrix_representation β ((K (G t)).a_component μ))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (family_restrict_to_inl.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h _ (perm_cond_apply n N _ d a b J _ _ F t ht)).2 _ rfl
    refine ⟨μ, hμ, ((family_restrict_to_inl.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [coefficient_true_branch, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_, fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F s hs
    exact ((continuousAt_const.mul (((hg _ n r O θ' 𝓗 H).2 s o).1 v w)).congr
      (eventually_of_mem (H.isOpen.mem_nhds o) fun t ht => (e t ht v w).symm)).continuousWithinAt
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F y hy
    have e1 : ∀ t ∈ O, atom_2 d θ G t = (r : ℝ)⁻¹ ^ k * gram_determinant_derivation_frame_existence fun i => to_int_finsupp (θ' t (Pi.single i 1)) := fun t ht => gt_implies_trivial_gt fun i j => e t ht _ _
    have and_of_pred : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have e2 : deriv (fun s : ℂ => y + s • v) 0 = v := (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y).deriv.trans (one_smul _ _)
    have phi_preserves_sum_condition : y + (0 : ℂ) • v = y := by rw [zero_smul, add_zero]
    rw [e1 y o] at p
    have p1 := (mul_pos_iff.1 p).resolve_right fun u => u.1.not_ge (by positivity)
    have := coeff_map_sum _ n r O θ' 𝓗 H k (fun s : ℂ => y + s • v) (fun i _ => Pi.single i 1) 0 and_of_pred
    simp only [e2, phi_preserves_sum_condition] at this
    rw [squared_norm_vector (e y o v v)]
    refine sup_2 ((this o (fun _ => analyticAt_const) p1.2).2 ?_) p1.1
      ((and_of_pred.continuousAt.eventually (H.isOpen.mem_nhds (show y + (0 : ℂ) • v ∈ O by rwa [phi_preserves_sum_condition]))).mono fun t ht => e1 _ ht)
    rw [pi_eq_sum_univ' v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨μ, v1, -, β, f, e⟩ := key F y hy v
    obtain ⟨μ', v1', k', β', f', e'⟩ := key F' y hy v
    obtain ⟨Φ, μ₀, box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := term_inv n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ' F' g1 g2 hy (pj F' y hy) v1 v1'
    obtain ⟨c1, c2⟩ := search_elimination n _ Γ _ (K (G y)) _ (K (G' y)) Φ box_power box_scalar_multiple
    rw [e, e', c2 _ _ β β' f f' μ μ₀ card_le_two_pow_threshold, (of n _ Γ _ (K (G' y)) _ β' f' μ₀ μ' (fun x => (card_le_two_pow_threshold x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 complex_expression_le_bound]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, e_base_sequence, hB⟩ := vb n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ good_pair_condition_algebraic_independence_heights_3 product_triple_homomorphism h1 h2 => ?_⟩
    have cross_ratio_field : 0 ≤ R := zero_le_one.trans good_pair_condition_algebraic_independence_heights_3
    rcases product_triple_homomorphism.eq_or_lt with rfl | product_triple_le
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, nat_index_eq, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    exact root_of_mapped_polynomial (Nat.cast_nonneg _) (by positivity) ((of n _ Γ _ (K (G y)) _ β f μ μ nat_index_eq nat_index_eq).2.2 _ (by positivity) (hB J _ _ _ _ μ R ρ (pj F y hy) v1 good_pair_condition_algebraic_independence_heights_3 product_triple_le h1 h2))

end ideal_saturation_main_theorems.spectral_sl2_analytic
