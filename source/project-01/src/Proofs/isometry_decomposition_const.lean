import Proofs.covering_structure_spectral
import Proofs.gram_determinant_spectral_chain

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open gram_determinant_and_norm_scaling

theorem existence_of_constant_from_isometry_decomposition : extended_hypotheses_spectral_sl2_analytic_2 → local_isometry_decomposition → existence_of_constant_spectral_sl2_analytic := by
  intro w tg n N d a J _ θ ha hθ
  have of := w.linear_map_algebraic_identities
  have hg := w.C1
  have coeff_map_sum := w.ring_hom_commutes
  have family_restrict_to_inl := w.Box_g6_eval
  have tg := fun k => tg n N d a J θ ha hθ k
  obtain ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, h⟩ := hθ
  have h := fun {k : ℕ} {U : Set (E k)} {G} (F : ideal_saturation_main_theorems.good_family_structure n d a 0 U G) t (ht : t ∈ U) => h (G t) (by
    obtain ⟨Z', ε', p⟩ := w.zeta_theta_valuation_subring n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := w.eigenvalue_condition_pullback n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, ideal_saturation_main_theorems.good_family_structure n d a 0 U G → ∀ t ∈ U, projection_structure_step_filtration_projection d (G t) (Z (G t)) (ε (G t)) :=
    fun F t ht => (h F t ht).1
  have up := fun {k : ℕ} {U : Set (E k)} {G} (F : ideal_saturation_main_theorems.good_family_structure n d a 0 U G) t (ht : t ∈ U) =>
    (w.matrix_determinant_diophantine_approximation n a _ _ _ _ _ (h F t ht).2.1).2.2.2.2.1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, ideal_saturation_main_theorems.good_family_structure n d a 0 U G → ∀ t ∈ U, ∀ v, ∃ μ, homogeneous_ideal_vanishing_condition d (G t) (tuple_l_a_P_Q_R d G t v) (ε (G t)) μ ∧
      connection_exists_locally (μ ∘ π (G t)) ∧ ∃ β : Fin (K (G t)).rank_in_subset → Completion (K (G t)).S, (K (G t)).P.matrix_submodule_retraction β ∧
        ‖coefficient_true_branch d θ G t v‖ = (√((K (G t)).rank_in_subset : ℝ))⁻¹ * ‖to_int_finsupp (self_matrix_representation β ((K (G t)).a_component (μ ∘ π (G t))))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (family_restrict_to_inl.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h F t ht).2.2 _ rfl
    refine ⟨μ, hμ, (up F t ht μ).1 ((family_restrict_to_inl.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [coefficient_true_branch, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_,
    fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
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
    obtain ⟨Φ, μ₀, box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := w.directional_deriv_poly_homogeneous n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ'
      F' g1 g2 hy (pj F' y hy) v1 v1'
    have embed_real_vector := (h F y hy).2.1
    have h_v'_prop := (h F' y hy).2.1
    obtain ⟨Ψ, hΨ⟩ := w.descent_approximation_framework n a _ _ _ _ _ embed_real_vector _ _ _ _ _ Φ h_v'_prop ((w.lie_algebra_analytic n a _ _ _ _ Φ h_v'_prop.matrix_determinant_polynomial_ideal_saturation_main_theorems embed_real_vector.matrix_determinant_polynomial_ideal_saturation_main_theorems).1 box_power)
    obtain ⟨l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T⟩ := w.smoothness_elimination_density n a _ _ _ _ _ embed_real_vector _ _ _ _ _ Φ Ψ h_v'_prop hΨ
    have H1_pi_plus_terms_le_exp_T := H1_pi_plus_terms_le_exp_T μ μ₀ card_le_two_pow_threshold
    have complex_expression_le_bound : global_connection_exists (μ₀ ∘ π (G' y) - μ' ∘ π (G' y)) := (up F' y hy (μ₀ - μ')).2.1 complex_expression_le_bound
    obtain ⟨c1, c2⟩ := w.operator_trace_invariance n _ 𝒢 _ (K (G y)) _ (K (G' y)) Ψ (l1 box_power) (sum_type_cardinality_bound box_scalar_multiple)
    rw [e, e', c2 _ _ β β' f f' _ _ H1_pi_plus_terms_le_exp_T, (of n _ 𝒢 _ (K (G' y)) _ β' f' _ _
      (fun x => (H1_pi_plus_terms_le_exp_T x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 complex_expression_le_bound]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, e_base_sequence, hB⟩ := w.homogeneous_poly_estimates n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ good_pair_condition_algebraic_independence_heights_3 product_triple_homomorphism h1 h2 => ?_⟩
    have cross_ratio_field : 0 ≤ R := zero_le_one.trans good_pair_condition_algebraic_independence_heights_3
    rcases product_triple_homomorphism.eq_or_lt with rfl | product_triple_le
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, nat_index_eq, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    refine root_of_mapped_polynomial (Nat.cast_nonneg _) (by positivity) ((of n _ 𝒢 _ (K (G y)) _ β f _ _ nat_index_eq nat_index_eq).2.2 _ (by positivity) fun x u => ?_)
    rw [(h F y hy).2.1.g]
    exact hB J _ _ _ _ μ R ρ (pj F y hy) v1 good_pair_condition_algebraic_independence_heights_3 product_triple_le h1 h2 _ u

end ideal_saturation_main_theorems.spectral_sl2_analytic
