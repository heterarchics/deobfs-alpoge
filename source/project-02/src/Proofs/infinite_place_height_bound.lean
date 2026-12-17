import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace log_height_infinite_place_bound
open NumberField Module Height

theorem log_height_bound_by_infinite_places_log_height_infinite_place_bound {E : Type} [Field E] [NumberField E] (g : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v g)⁻¹) ≤ logHeight₁ g := by
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    (finsum_nonneg fun _ => Real.posLog_nonneg)
  rw [map_inv₀, Real.posLog_eq_log_max_one (x := (v g)⁻¹) (inv_nonneg.2 (v.1.nonneg g))]

theorem log_product_decomposition_log_height_infinite_place_bound {ι : Type} (Z : Finset ι) (x : ι → ℝ) (c δ : ℝ) (hc : 1 ≤ c) :
    Real.log (2 * (c * ∏ z ∈ Z, (max 1 (x z)⁻¹) ^ δ)) =
      Real.log 2 + Real.log c + δ * ∑ z ∈ Z, Real.log (max 1 (x z)⁻¹) := by
  have hp : ∀ z ∈ Z, (max 1 (x z)⁻¹) ^ δ ≠ 0 := fun z _ =>
    (Real.rpow_pos_of_pos (lt_max_of_lt_left one_pos) δ).ne'
  rw [Real.log_mul two_ne_zero (mul_ne_zero (by linarith) (Finset.prod_ne_zero_iff.2 hp)),
    Real.log_mul (by linarith) (Finset.prod_ne_zero_iff.2 hp), Real.log_prod hp, Finset.mul_sum]
  simp only [Real.log_rpow (lt_max_of_lt_left one_pos)]
  ring

theorem h_vanishes_on_U : eight_hypotheses_to_height_difference_bound := by
  intro G gauge mass log_deriv_pairing compare param scale m k M N δ hm hδ
  obtain ⟨δ', set_delta_prime⟩ : ∃ δ' : ℝ, δ' = δ / (k * m * M + 1) := ⟨_, rfl⟩
  have final_assembly_result : (0 : ℝ) ≤ k * m * M := by positivity
  have h_delta_prime_bound : 0 < δ' := set_delta_prime ▸ div_pos hδ (by linarith)
  have h_k_delta_bound : (k * m * M : ℝ) * δ' ≤ δ := by
    rw [set_delta_prime, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨c₀, hc₀, top_val_eq⟩ := mass m M N δ' hm h_delta_prime_bound
  refine ⟨k * m * (Real.log 2 + Real.log c₀) + (k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x n n' a b H h ha hb hH h_unit_submodule_prod hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, h_im_symm, morphism_evaluation_at_points, hZc, h_good_regime⟩ := h_unit_submodule_prod
  have h_le_hi : purely_transcendental E C.field := (G.words' E C).1
  have pred_trace : Transcendental E τ := (param E C x τ hτ).1
  choose y term_zfbmin h_rxj_in_o h_choose_6 using fun v : InfinitePlace E =>
    h_good_regime (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' h_y_in_y w_selected term_oinmrv using fun v : FinitePlace E =>
    h_good_regime (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  obtain ⟨A, hA⟩ : ∃ A : InfinitePlace E → ℝ, ∀ v, A v = c₀ * ∏ z ∈ Z, (max 1 (v z.2.2)⁻¹) ^ δ' :=
    ⟨_, fun _ => rfl⟩
  have hA1 : ∀ v, 1 ≤ A v := fun v => by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le hc₀
      (Finset.one_le_prod₀ fun z _ => Real.one_le_rpow (le_max_left _ _) h_delta_prime_bound.le)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, h_y_in_y v, rfl⟩)
  have h_infinite_place_6 : ∀ v : InfinitePlace E, ∀ σ, InfinitePlace.mk σ = v →
      lindelof_integral σ m (y v).1 τ ≤ ENNReal.ofReal (A v) := by
    intro v σ hσ
    have key := top_val_eq E C.field h_le_hi σ τ (y v).1 H Z pred_trace morphism_evaluation_at_points hZc fun χ =>
      h_choose_6 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have coroot_commutes_with_other_e : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact coroot_commutes_with_other_e
    subst hσ
    rw [hA]
    simpa only [InfinitePlace.apply] using key
  have eval2_homogeneous_scaling_compatible_embedding_lifting := scale E C x ∅ m N h τ (fun v => (y v).1) (fun v => (y v).2) (fun v => (y' v).1)
    (fun v => (y' v).2) A hm N.pos hcan hτ hfin (fun v => ⟨h_im_symm _ (term_zfbmin v), hA1 v, h_infinite_place_6 v⟩)
    fun v => ⟨h_im_symm _ (h_y_in_y v), log_deriv_pairing E C.field h_le_hi v.1 m M N τ (y' v).1 H pred_trace fun W hW => by
      obtain ⟨z, hz, hfz⟩ := term_oinmrv v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
        ((gauge C.field).1 W) fun M' e he => by
          have := (hW (((M' : ℕ) : E) * e)).2 he
          show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
          simpa only [map_mul, map_natCast] using this
      exact ⟨z, hZc z hz, hfz⟩⟩
  have hcmp := compare E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl
    hfin (fun v => ⟨(h_im_symm _ (term_zfbmin v)).2.2, by
      obtain ⟨j, hj⟩ := h_rxj_in_o v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(h_im_symm _ (h_y_in_y v)).2.2, w_selected v⟩
  have hT : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) ≤
      finrank ℚ E * (Real.log 2 + Real.log c₀) + δ' * (M * H) := by
    have e1 : ∀ v : InfinitePlace E, (v.mult : ℝ) * Real.log (2 * A v) = v.mult *
        (Real.log 2 + Real.log c₀) + δ' * ∑ z ∈ Z, v.mult * Real.log (max 1 (v z.2.2)⁻¹) := by
      intro v
      rw [hA, log_product_decomposition_log_height_infinite_place_bound Z (fun z => v z.2.2) c₀ δ' hc₀, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have aeval_homogeneous_scaling_span_integrality_transcendence : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, ← Finset.sum_mul, aeval_homogeneous_scaling_span_integrality_transcendence,
      ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h_delta_prime_bound.le)
    calc ∑ z ∈ Z, ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (v z.2.2)⁻¹)
        ≤ ∑ _z ∈ Z, H := Finset.sum_le_sum fun z hz => (log_height_bound_by_infinite_places_log_height_infinite_place_bound z.2.2).trans (hZc z hz).2.2.2.2
      _ = Z.card * H := by simp
      _ ≤ M * H := by gcongr
  have s1 := mul_le_mul_of_nonneg_left eval2_homogeneous_scaling_compatible_embedding_lifting (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have s2 := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ k * m)
  have main_theorem_chain_2_main_implication_chains := mul_le_mul_of_nonneg_right h_k_delta_bound hH
  nlinarith

end log_height_infinite_place_bound

theorem restated_height_difference_bound_result : eight_hypotheses_to_height_difference_bound := by
  exact log_height_infinite_place_bound.h_vanishes_on_U

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
