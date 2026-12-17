import Proofs.scalar_norm_derivation_bound
import Proofs.kahler_differential_height_2
import Proofs.bivariate_transcendence

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.admissible_growth
open derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data NumberField Module Height

theorem log_deriv_pairing {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K, derivative_pair_condition F τ M z ∧ (N : K) * (s * (z.1 / z.2) ^ m) ∈ W) :
    valuation_subring_condition_field_extension_valuation (((N : K) * s) • omega_tprod F m (KaehlerDifferential.D F K τ)) v := by
  intro W frame_derivative_formula
  obtain ⟨⟨u, d⟩, ⟨hD, hd, -⟩, hf⟩ := hW W frame_derivative_formula
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, divisor_chart_data.kaehler_differential_zero]
  · rw [hD, smul_smul, divisor_chart_data.kaehler_differential_smul_height_kahler_differential_bounds, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem product_formula_log_valuations {E : Type} [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) (α : FinitePlace E → E)
    (hα : ∀ v, α v ≠ 0) (hfin : (Set.range α).Finite) : {v : FinitePlace E | v ((N : E) * α v) ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v ((N : E) * α v)) =
        -(finrank ℚ E * Real.log N) + ∑ᶠ v : FinitePlace E, Real.log (v (α v)) := by
  have valuation_bound_submodule_2 : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS : (⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a)).Finite :=
    hfin.biUnion fun a ⟨w, hw⟩ => hw ▸ FinitePlace.hasFiniteMulSupport (hα w)
  have h_contradiction_3 : (Function.mulSupport (fun v : FinitePlace E => v (N : E))).Finite :=
    FinitePlace.hasFiniteMulSupport valuation_bound_submodule_2
  have hsub : ∀ v : FinitePlace E, v (α v) ≠ 1 →
      v ∈ ⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a) :=
    fun v frame_derivative_formula => Set.mem_biUnion ⟨v, rfl⟩ frame_derivative_formula
  constructor
  · refine (h_contradiction_3.union hS).subset fun v frame_derivative_formula => ?_
    by_contra H
    rw [Set.mem_union, not_or] at H
    apply frame_derivative_formula
    have h1 : v (N : E) = 1 := by simpa [Function.mem_mulSupport] using H.1
    have h2 : v (α v) = 1 := by
      by_contra H2
      exact H.2 (hsub v H2)
    simp only [map_mul, h1, h2, mul_one]
  · rw [← sum_log_finite_place_values N hN, ← finsum_add_distrib]
    · congr 1
      ext v
      rw [map_mul, Real.log_mul ((map_ne_zero v).mpr valuation_bound_submodule_2) ((map_ne_zero v).mpr (hα v))]
    · exact h_contradiction_3.subset fun v frame_derivative_formula h1 => frame_derivative_formula (by beta_reduce at h1 ⊢; rw [h1, Real.log_one])
    · exact hS.subset fun v frame_derivative_formula => hsub v fun h1 => frame_derivative_formula (by beta_reduce; rw [h1, Real.log_one])

theorem modular_form_axioms_imply_valuation_condition : verification_structure_A → valuation_condition_on_derivation := by
  intro G m k M N hm
  have gauge := G.h_standard_filtrations
  refine ⟨(k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b h ha hb h_unit_submodule_prod hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, h_im_symm, morphism_evaluation_at_points, hZc, h_good_regime⟩ := h_unit_submodule_prod
  choose y term_zfbmin h_rxj_in_o h_choose_6 using fun v : InfinitePlace E =>
    h_good_regime (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' h_y_in_y w_selected term_oinmrv using fun v : FinitePlace E =>
    h_good_regime (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, h_y_in_y v, rfl⟩)
  have valuation_bound_submodule_2 : ((N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  obtain ⟨f1, f2⟩ := product_formula_log_valuations N N.pos (fun v => (y' v).2) (fun v => (h_im_symm _ (h_y_in_y v)).2.2) hfin
  have eval2_homogeneous_scaling_compatible_embedding_lifting := hcan τ (fun v => (y v).1) (fun v => (y v).2) (fun v => algebraMap E _ ((N : ℕ) : E) * (y' v).1)
    (fun v => ((N : ℕ) : E) * (y' v).2) hτ
    (fun v => ⟨h_im_symm _ (term_zfbmin v), fun σ hσ => ⟨Z, morphism_evaluation_at_points, hZc, fun χ =>
      h_choose_6 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have coroot_commutes_with_other_e : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact coroot_commutes_with_other_e⟩⟩)
    (fun v => ⟨scaled_condition_preservation G.curve_over_field_axiom_2 (h_im_symm _ (h_y_in_y v)) valuation_bound_submodule_2, by
      rw [map_natCast]
      exact log_deriv_pairing v.1 m M N τ (y' v).1 fun W hW => by
        obtain ⟨z, hz, hfz⟩ := term_oinmrv v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
          ((gauge C.field).1 W) fun M' e he => by
            have := (hW (((M' : ℕ) : E) * e)).2 he
            show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
            simpa only [map_mul, map_natCast] using this
        exact ⟨z, hZc z hz, hfz⟩⟩) f1
  have hcmp := G.height_bounds_8 E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl hfin
    (fun v => ⟨(h_im_symm _ (term_zfbmin v)).2.2, by
      obtain ⟨j, hj⟩ := h_rxj_in_o v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(h_im_symm _ (h_y_in_y v)).2.2, w_selected v⟩
  rw [f2] at eval2_homogeneous_scaling_compatible_embedding_lifting
  have s1 := mul_le_mul_of_nonneg_left eval2_homogeneous_scaling_compatible_embedding_lifting (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

end bounded_height_framework.smooth_proper_integral_curve.admissible_growth
