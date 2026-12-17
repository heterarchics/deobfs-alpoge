module
public import Proofs.log_height_embedding_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module

private lemma cone_integral_height_bound (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') {s₀ : L} {H B continuity_law_structure : ℝ}
    (hB : 0 ≤ B) (hLc : 0 ≤ continuity_law_structure) (hH : B < H) {N : ℕ} (valuation_bound_submodule_2 : 0 < N) (hN1 : Real.exp H ≤ N)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hint : ∀ a, IsIntegral ℤ (s₀ * t a))
    (integral_s0_y : ∀ j, IsIntegral ℤ (algebraMap L L' s₀ ^ 𝒞.wt j * y j))
    (h_u_exists_4 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B)
    (hy : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp continuity_law_structure * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :
    (∀ v, IsIntegral ℤ (𝒞.cone_eval_map s₀ t y v)) ∧
    (∀ (φ : L' →+* ℂ) v, ‖φ (𝒞.cone_eval_map s₀ t y v)‖ ≤
      Real.exp (continuity_law_structure + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    (∀ v, 𝒞.cone_eval_map (s₀ / N) t y v = 𝒞.cone_eval_map s₀ t y v / (N : L') ^ 𝒞.action_2 v) ∧
    (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-(B + 1)) ≤ ‖φ (𝒞.cone_eval_map (s₀ / N) t y (Sum.inl a))‖) ∧
      ∀ v, ‖φ (𝒞.cone_eval_map (s₀ / N) t y v)‖ ≤ Real.exp (continuity_law_structure + B * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    ∀ v, logHeight₁ (𝒞.cone_eval_map (s₀ / N) t y v) ≤
      finrank ℚ L' * (continuity_law_structure + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)) +
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (H + 1)) := by
  classical
  have sum_nonneg_2 : 0 ≤ H + B := by linarith
  have h_n_pos : (0 : ℝ) < N := by exact_mod_cast valuation_bound_submodule_2
  have hw0 : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have bound_monotone_exponent : ∀ (φ : L' →+* ℂ) a, ‖φ (algebraMap L L' (s₀ * t a))‖ ≤ Real.exp (H + B) := by
    intro φ a
    obtain ⟨-, _, h⟩ := h_u_exists_4 (φ.comp (algebraMap L L'))
    exact norm_le_exp_of_log_le (h a)
  have hxt : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.cone_eval_map s₀ t y v)‖ ≤ Real.exp (continuity_law_structure + (H + B) * 𝒞.action_2 v) := by
    intro φ v
    rcases v with a | j
    · simp only [Cone.cone_eval_map, Sum.elim_inl, Cone.action_2, Nat.cast_one, mul_one]
      exact (bound_monotone_exponent φ a).trans (Real.exp_le_exp.mpr (by linarith))
    · simp only [Cone.cone_eval_map, Sum.elim_inr, Cone.action_2, map_mul, map_pow, norm_mul,
        norm_pow]
      have sup_norm_nonneg : 0 ≤ ⨆ a, ‖φ (algebraMap L L' (t a))‖ :=
        Real.iSup_nonneg fun _ => norm_nonneg _
      have hsup : ‖φ (algebraMap L L' s₀)‖ * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ≤
          Real.exp (H + B) := by
        rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
        refine Real.iSup_le (fun a => ?_) (Real.exp_pos _).le
        have := bound_monotone_exponent φ a
        rwa [map_mul, map_mul, norm_mul] at this
      calc ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j * ‖φ (y j)‖
          ≤ ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j *
              (Real.exp continuity_law_structure * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :=
            mul_le_mul_of_nonneg_left (hy φ j) (by positivity)
        _ = Real.exp continuity_law_structure *
              (‖φ (algebraMap L L' s₀)‖ * ⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := by
            ring
        _ ≤ Real.exp continuity_law_structure * Real.exp (H + B) ^ 𝒞.wt j := by
            gcongr
        _ = Real.exp (continuity_law_structure + (H + B) * 𝒞.wt j) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
  have log_height_division_bound : ∀ v, 𝒞.cone_eval_map (s₀ / N) t y v =
      𝒞.cone_eval_map s₀ t y v / (N : L') ^ 𝒞.action_2 v := by
    rintro (a | j)
    · simp only [Cone.cone_eval_map, Sum.elim_inl, Cone.action_2, pow_one, map_mul, map_div₀,
        map_natCast]
      ring
    · simp only [Cone.cone_eval_map, Sum.elim_inr, Cone.action_2, map_div₀, map_natCast, div_pow]
      ring
  have h_exp_bound_6 : ∀ v, Real.exp (H * 𝒞.action_2 v) ≤ (N : ℝ) ^ 𝒞.action_2 v := by
    intro v
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hN1 _
  have h_forall_phi : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.cone_eval_map s₀ t y v)‖ ≤ Real.exp (continuity_law_structure + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) := by
    intro φ v
    refine (hxt φ v).trans (Real.exp_le_exp.mpr ?_)
    have := cone_value_le_one_plus_weight_sum 𝒞 v
    nlinarith
  have h_cone_integral : ∀ v, IsIntegral ℤ (𝒞.cone_eval_map s₀ t y v) := by
    rintro (a | j)
    · simp only [Cone.cone_eval_map, Sum.elim_inl]
      exact (hint a).map (algebraMap L L').toIntAlgHom
    · simpa [Cone.cone_eval_map] using integral_s0_y j
  refine ⟨h_cone_integral, h_forall_phi, log_height_division_bound, fun φ => ⟨?_, fun v => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha, -⟩ := h_u_exists_4 (φ.comp (algebraMap L L'))
    refine ⟨a, ?_⟩
    rw [log_height_division_bound]
    simp only [Cone.cone_eval_map, Sum.elim_inl, Cone.action_2, pow_one, map_div₀, map_natCast,
      norm_div, Complex.norm_natCast]
    have h1 : Real.exp (H - B) ≤ ‖φ (algebraMap L L' (s₀ * t a))‖ :=
      exp_le_norm_of_log_ge (by linarith) ha
    rw [le_div_iff₀ h_n_pos]
    calc Real.exp (-(B + 1)) * N ≤ Real.exp (-(B + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - B) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := h1
  · rw [log_height_division_bound, map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    calc ‖φ (𝒞.cone_eval_map s₀ t y v)‖ ≤ Real.exp (continuity_law_structure + (H + B) * 𝒞.action_2 v) := hxt φ v
      _ = Real.exp (continuity_law_structure + B * 𝒞.action_2 v) * Real.exp (H * 𝒞.action_2 v) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (continuity_law_structure + B * (1 + ∑ j, (𝒞.wt j : ℝ))) * (N : ℝ) ^ 𝒞.action_2 v := by
          gcongr
          · exact cone_value_le_one_plus_weight_sum 𝒞 v
          · exact h_exp_bound_6 v
  · rw [log_height_division_bound, div_eq_mul_inv]
    have log_bound_2 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp h_n_pos]
      exact hN2
    have log_nonneg_5 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast valuation_bound_submodule_2)
    have hW := cone_value_le_one_plus_weight_sum 𝒞 v
    have h1 := log_height_bound_by_embeddings (h_cone_integral v)
      (by positivity : (0 : ℝ) ≤ continuity_law_structure + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) (h_forall_phi · v)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.action_2 v)⁻¹) ≤
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (finrank ℚ L' * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := log_height_of_natural_number (K := L') N valuation_bound_submodule_2.ne'
      have hd : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
      have h4 : logHeight₁ (N : L') ≤ finrank ℚ L' * (H + 1) :=
        h3.trans (mul_le_mul_of_nonneg_left log_bound_2 hd)
      exact mul_le_mul hW h4 (zero_le_logHeight₁ _) (by linarith)
    calc logHeight₁ (𝒞.cone_eval_map s₀ t y v * ((N : L') ^ 𝒞.action_2 v)⁻¹)
        ≤ logHeight₁ (𝒞.cone_eval_map s₀ t y v) + logHeight₁ (((N : L') ^ 𝒞.action_2 v)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ _ := by nlinarith

private lemma logHeight_pair_eq_logHeight_one {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

private lemma auxiliary_diophantine_construction {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu hilbert_irreducibility_condition : ℝ} (hB' : 0 ≤ B') (h_apply_10 : B' < H')
    {N : ℕ} (valuation_bound_submodule_2 : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (h_u_exists_4 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (log_height_bound_4 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (h_omega_bound : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (hilbert_irreducibility_condition * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ hilbert_irreducibility_condition * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|hilbert_irreducibility_condition| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |hilbert_irreducibility_condition| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have h_n_pos : (N : L') ≠ 0 := by exact_mod_cast valuation_bound_submodule_2.ne'
  have h_reduction_bound : (0 : ℝ) < N := by exact_mod_cast valuation_bound_submodule_2
  have log_bound_2 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp h_reduction_bound]; exact hN2
  set G : L' := (N : L') / s' with hG
  have h_min_spec : G ≠ 0 := div_ne_zero h_n_pos hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have bound_monotone_exponent : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := h_u_exists_4 φ
    rw [hnorm, div_le_iff₀ h_reduction_bound]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := norm_le_exp_of_log_le (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have ideal_restriction_norm_bound : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := h_u_exists_4 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ h_reduction_bound]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := exp_le_norm_of_log_ge (by linarith) h1
  obtain ⟨A, hA1, hA2, coeff_map_2⟩ := h_omega_bound (fun f => u f / G) (B' + 1) (fun φ => by simpa using ideal_restriction_norm_bound φ)
    (fun φ f => (bound_monotone_exponent φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (log_height_of_natural_number N valuation_bound_submodule_2.ne').trans (mul_le_mul_of_nonneg_left log_bound_2 hn)
  have transcendence_basis_implies_intermediate_field_generation : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine log_height_bound_by_embeddings (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := h_u_exists_4 φ
    exact norm_le_exp_of_log_le (h2 f)
  have h_log_height_2 : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (transcendence_basis_implies_intermediate_field_generation f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, h_min_spec, ?_, fun φ => ⟨ideal_restriction_norm_bound φ, bound_monotone_exponent φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : hilbert_irreducibility_condition * (B' + 1 + 1) ≤ |hilbert_irreducibility_condition| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [logHeight_pair_eq_logHeight_one]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := h_u_exists_4 φ₀
    have s_prime_u_ne_zero : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul s_prime_u_ne_zero
    have log_height_bound_7 : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (transcendence_basis_implies_intermediate_field_generation f) (log_height_bound_4 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN log_height_bound_7
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [logHeight_pair_eq_logHeight_one]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => h_log_height_2 f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have h_log_height_nonneg_4 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ hilbert_irreducibility_condition * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := coeff_map_2 f
      _ ≤ |hilbert_irreducibility_condition| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_log_height_nonneg_4
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

theorem secondary_hypothesis_bundle_holds : secondary_hypothesis_bundle := by
  intro h_intro_55 hBS h_omega_bound h_finrank_le_s h_remaining_15 𝒞 g d K a₀ α
  obtain ⟨CP, h_intro_10⟩ := h_intro_55 d
  obtain ⟨box_bound_combined, hCB⟩ := hBS d 𝒞.θ
  obtain ⟨h_bs_decomp, bs_bound⟩ := hBS d 𝒞.Φ
  obtain ⟨hilbert_irreducibility_condition, h_param_18⟩ := h_omega_bound d g 𝒞.Φ
  obtain ⟨group_action_orbit_separation, orbit_separation⟩ := h_finrank_le_s 𝒞
  obtain ⟨complex_valued_graded, hCD⟩ := h_remaining_15 𝒞 d
  obtain ⟨P, h_p_def_4⟩ : ∃ P : ℝ, P = |CP| := ⟨_, rfl⟩
  obtain ⟨B, b_def⟩ : ∃ B : ℝ, B = |box_bound_combined| := ⟨_, rfl⟩
  obtain ⟨B', abs_value_witness⟩ : ∃ B' : ℝ, B' = |h_bs_decomp| := ⟨_, rfl⟩
  obtain ⟨Z, z_def_3⟩ : ∃ Z : ℝ, Z = |hilbert_irreducibility_condition| := ⟨_, rfl⟩
  obtain ⟨continuity_law_structure, h_continuity_law⟩ : ∃ continuity_law_structure : ℝ, continuity_law_structure = |group_action_orbit_separation| := ⟨_, rfl⟩
  obtain ⟨tree_eval_degree_bound, coeff_sum_equals_one⟩ : ∃ tree_eval_degree_bound : ℝ, tree_eval_degree_bound = 1 + ∑ j, (𝒞.wt j : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, k_def⟩ : ∃ k : ℝ, k = (𝒞.k₁ : ℝ) := ⟨_, rfl⟩
  obtain ⟨sigma_mem_W_iff, h_sigma_mem_w⟩ : ∃ sigma_mem_W_iff : ℝ, sigma_mem_W_iff = ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    ⟨_, rfl⟩
  obtain ⟨coefficient_index, total_degree_sum⟩ : ∃ coefficient_index : ℕ, coefficient_index = ∑ f, (𝒞.W f).totalDegree := ⟨_, rfl⟩
  obtain ⟨low_rank_decomposition_circuit_complexity_encoding_3, h_decomp_eq⟩ : ∃ low_rank_decomposition_circuit_complexity_encoding_3 : ℝ, low_rank_decomposition_circuit_complexity_encoding_3 = continuity_law_structure + B * tree_eval_degree_bound := ⟨_, rfl⟩
  obtain ⟨idempotent_decomposition_properties, h_solution⟩ : ∃ idempotent_decomposition_properties : ℝ, idempotent_decomposition_properties = Real.log (sigma_mem_W_iff + 1) + low_rank_decomposition_circuit_complexity_encoding_3 * coefficient_index := ⟨_, rfl⟩
  obtain ⟨Δ, delta_def⟩ : ∃ Δ : ℝ, Δ = d * (|K| + |complex_valued_graded|) := ⟨_, rfl⟩
  obtain ⟨C₁, c_one_def⟩ : ∃ C₁ : ℝ, C₁ = (P + B + 1) * (Δ + d + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, h_c2_def⟩ : ∃ C₂ : ℝ, C₂ = B' * (d * (C₁ * k + k + idempotent_decomposition_properties) + Δ + 1) + B' + 1 :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := h_p_def_4 ▸ abs_nonneg _
  have hB0 : 0 ≤ B := b_def ▸ abs_nonneg _
  have b_nonneg : 0 ≤ B' := abs_value_witness ▸ abs_nonneg _
  have h_z_nonneg : 0 ≤ Z := z_def_3 ▸ abs_nonneg _
  have h_nonneg_cont : 0 ≤ continuity_law_structure := h_continuity_law ▸ abs_nonneg _
  have implies_sum_bounds : 1 ≤ tree_eval_degree_bound := by
    have : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [coeff_sum_equals_one]; linarith
  have transition_matrix_existence : 0 ≤ k := k_def ▸ Nat.cast_nonneg _
  have h_sigma_mem_iff : 0 ≤ sigma_mem_W_iff :=
    h_sigma_mem_w ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_nonneg_complexity : 0 ≤ low_rank_decomposition_circuit_complexity_encoding_3 := by rw [h_decomp_eq]; positivity
  have solution_bundle_nonneg : 0 ≤ idempotent_decomposition_properties := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ sigma_mem_W_iff + 1 by linarith)
    rw [h_solution]; positivity
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_ne_zero_right : 0 ≤ Δ := by rw [delta_def]; positivity
  have hC₁ : P + B + 2 ≤ C₁ := by
    have : (P + B + 1) * 1 ≤ (P + B + 1) * (Δ + d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [c_one_def]; linarith
  have hC₂ : B' + 1 ≤ C₂ := by
    have : 0 ≤ B' * (d * (C₁ * k + k + idempotent_decomposition_properties) + Δ + 1) := by
      have : 0 ≤ C₁ * k := mul_nonneg (by linarith) transition_matrix_existence
      positivity
    rw [h_c2_def]; linarith
  obtain ⟨C, h_c_def_3⟩ : ∃ C : ℝ, C = (P + 1) + (low_rank_decomposition_circuit_complexity_encoding_3 + B + 1) + (B' + 1) + Z * (B' + 2) +
    (2 * C₁ + P + 1) + (low_rank_decomposition_circuit_complexity_encoding_3 + tree_eval_degree_bound + 2 * tree_eval_degree_bound * C₁) + (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + idempotent_decomposition_properties) +
    Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := ⟨_, rfl⟩
  have h_nonneg_product_14 : 0 ≤ Z * (B' + 2) := by positivity
  have h_combined_conditions : 0 ≤ Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := by
    have : 0 ≤ C₂ := by linarith
    positivity
  have h_lex_group_def : 0 ≤ 2 * tree_eval_degree_bound * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have h_det_ne_zero_10 : 0 ≤ 2 * k * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have h_bound_conjunction : P + 1 ≤ C ∧ low_rank_decomposition_circuit_complexity_encoding_3 + B + 1 ≤ C ∧ B' + 1 ≤ C ∧ Z * (B' + 2) ≤ C ∧
      2 * C₁ + P + 1 ≤ C ∧ low_rank_decomposition_circuit_complexity_encoding_3 + tree_eval_degree_bound + 2 * tree_eval_degree_bound * C₁ ≤ C ∧
      2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + idempotent_decomposition_properties ≤ C ∧
      Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) ≤ C := by
    have h_c1_nonneg : 0 ≤ C₁ := by linarith only [hC₁, hP0, hB0]
    have c2_nonneg : 0 ≤ C₂ := by linarith only [hC₂, b_nonneg]
    rw [h_c_def_3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hP0, hB0, b_nonneg, h_nonneg_product_14, h_combined_conditions, h_c1_nonneg, c2_nonneg, h_lex_group_def, h_det_ne_zero_10, h_nonneg_complexity, solution_bundle_nonneg, implies_sum_bounds, transition_matrix_existence]
  obtain ⟨obtain_tuple, destruct_x, h_remaining_17, h_ca, h_coeff_map, h_last_19, h_obtained_12, hCA⟩ := h_bound_conjunction
  have h_cp_le_p : CP ≤ P := h_p_def_4 ▸ le_abs_self CP
  have h_box_bound_le_b : box_bound_combined ≤ B := b_def ▸ le_abs_self box_bound_combined
  have h_le_b_prime : h_bs_decomp ≤ B' := abs_value_witness ▸ le_abs_self h_bs_decomp
  have h_le_abs : group_action_orbit_separation ≤ continuity_law_structure := h_continuity_law ▸ le_abs_self group_action_orbit_separation
  have w_complexity_eq : continuity_law_structure + B * (1 + ∑ j, (𝒞.wt j : ℝ)) = low_rank_decomposition_circuit_complexity_encoding_3 := by rw [h_decomp_eq, coeff_sum_equals_one]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ t y cone_satisfaction_2
  obtain ⟨total_coeff_degree, hgen, hrel, -, height_of_finite_family_nonneg, ⟨f₀, hf₀⟩, hdisc⟩ := cone_satisfaction_2
  have finrank_pos_8 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have h_one_le_finrank : (1 : ℝ) ≤ finrank ℚ L' := by
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L')
  have h_finrank_le_d : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast total_coeff_degree
  have j_squared_eq_neg_one : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨T, ht_def⟩ : ∃ T : ℝ, T = normalized_log_height_gaussian_theta_transformations_2 t + 1 := ⟨_, rfl⟩
  rw [← ht_def]
  rw [← ht_def] at hdisc
  have analytic_approx : 1 ≤ T := by linarith only [j_squared_eq_neg_one, ht_def]
  have h_approx_bound_11 : logHeight t + finrank ℚ L = finrank ℚ L * T := by
    rw [ht_def, normalized_log_height_gaussian_theta_transformations_2]
    field_simp
  obtain ⟨h_discriminant_bound, hDL, h_disc_bound_3⟩ := discriminant_and_degree_bound total_coeff_degree analytic_approx h_approx_bound_11 hdisc (hCD L L' total_coeff_degree t y hgen hrel)
  rw [← delta_def] at hDL h_disc_bound_3
  have h_rank_bound : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast h_discriminant_bound
  have log_height_le_dt : logHeight t ≤ d * T := by
    have := mul_le_mul_of_nonneg_right h_rank_bound (by linarith only [analytic_approx] : (0 : ℝ) ≤ T)
    linarith only [this, h_approx_bound_11, finrank_pos_8]
  have h_log_disc_nonneg : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L
    exact_mod_cast Int.one_le_abs this)
  have h_log_discr_nonneg : 0 ≤ Real.log |(discr L' : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L'
    exact_mod_cast Int.one_le_abs this)
  obtain ⟨H, h_height_def_2⟩ : ∃ H : ℝ, H = C₁ * T := ⟨_, rfl⟩
  have c1_le_h : C₁ ≤ H := by
    have := mul_le_mul_of_nonneg_left analytic_approx (show 0 ≤ C₁ by linarith only [hC₁, hP0, hB0])
    rw [h_height_def_2]; linarith only [this]
  have h_sum_bound_20 : P + B + 2 ≤ H := hC₁.trans c1_le_h
  have h_alg_indep_apply : 0 ≤ H := by linarith only [h_sum_bound_20, hP0, hB0]
  have h_product_bound_3 : P * (Δ + 1) ≤ C₁ := by
    have : 0 ≤ P * d + (B + 1) * (Δ + d + 1) := by positivity
    rw [c_one_def]; linarith only [this]
  have bound_product : B * (d + Δ + 1) ≤ C₁ := by
    have : 0 ≤ (P + 1) * (Δ + d + 1) := by positivity
    rw [c_one_def]; linarith only [this]
  have cp_bound_h : ∀ D : ℝ, 0 ≤ D → D ≤ Δ * T → CP * (D + 1) ≤ H := by
    intro D hD0 hD
    calc CP * (D + 1) ≤ P * (D + 1) := mul_le_mul_of_nonneg_right h_cp_le_p (by linarith only [hD0])
      _ ≤ P * ((Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hD, analytic_approx]) hP0
      _ = (P * (Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right h_product_bound_3 (by linarith only [analytic_approx])
      _ = H := h_height_def_2.symm
  have h_box_bound_combined : box_bound_combined * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H := by
    have h0 : 0 ≤ logHeight t + Real.log |(discr L : ℝ)| + 1 := by
      have := logHeight_nonneg t; linarith only [this, h_log_disc_nonneg]
    calc box_bound_combined * (logHeight t + Real.log |(discr L : ℝ)| + 1)
        ≤ B * (logHeight t + Real.log |(discr L : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right h_box_bound_le_b h0
      _ ≤ B * ((d + Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [log_height_le_dt, hDL, analytic_approx]) hB0
      _ = (B * (d + Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right bound_product (by linarith only [analytic_approx])
      _ = H := h_height_def_2.symm
  obtain ⟨N, valuation_bound_submodule_2, hN1, hN2⟩ := exists_natural_between_exp_bounds h_alg_indep_apply
  have h_intro_19 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr valuation_bound_submodule_2.ne'
  obtain ⟨θ, theta_property, h_theta_le_bound, h_theta_bound_2, h_last_11⟩ := h_intro_10 L h_discriminant_bound H (cp_bound_h _ h_log_disc_nonneg hDL)
  obtain ⟨θ', h_theta_exists, h_theta_degree, h_theta, h_theta_6⟩ := h_intro_10 L' total_coeff_degree H (cp_bound_h _ h_log_discr_nonneg h_disc_bound_3)
  have h_cp_lt_h : CP < H := by linarith only [h_cp_le_p, h_sum_bound_20, hB0]
  obtain ⟨h_scaled_gen, witt_vector_measure_mul, scaled_gen_height_sep, h_generator_height⟩ := scaled_generator_height_and_separation θ theta_property h_cp_lt_h h_theta_le_bound h_theta_bound_2 h_last_11 valuation_bound_submodule_2 hN1 hN2
  obtain ⟨h_obtain_5, h_obtained_8, h_witness_31, h_last_component_4⟩ :=
    scaled_generator_height_and_separation θ' h_theta_exists h_cp_lt_h h_theta_degree h_theta h_theta_6 valuation_bound_submodule_2 hN1 hN2
  have htne : t ≠ 0 := fun h => height_of_finite_family_nonneg (by rw [h]; rfl)
  obtain ⟨s₀, hs₀, hint, h_u_exists_4⟩ := hCB L h_discriminant_bound t htne H h_box_bound_combined
  obtain ⟨integral_s0_y, hy⟩ := orbit_separation L L' t y hrel
  have h_ring_hom_log_bound : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B := by
    intro φ
    obtain ⟨a, h1, h2⟩ := h_u_exists_4 φ
    exact ⟨a, by linarith only [h1, h_box_bound_le_b], fun a' => (h2 a').trans (by linarith only [h_box_bound_le_b])⟩
  have hy' : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp continuity_law_structure * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := fun φ j =>
    (hy φ j).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h_le_abs)
      (pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _))
  have b_lt_h : B < H := by linarith only [h_sum_bound_20, hP0]
  obtain ⟨h_exists_9, h_second_component_9, -, hxb, hxh⟩ :=
    cone_integral_height_bound 𝒞 t y hB0 h_nonneg_cont b_lt_h valuation_bound_submodule_2 hN1 hN2 hint (integral_s0_y s₀ hint) h_ring_hom_log_bound hy'
  rw [w_complexity_eq] at hxb
  rw [← coeff_sum_equals_one] at hxh
  have n_ne_zero_2 : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr valuation_bound_submodule_2.ne'
  obtain ⟨u, hu_def⟩ : ∃ u : 𝒞.Φ → L',
      u = fun f => aeval (𝒞.cone_eval_map (s₀ / N) t y) (𝒞.W f) := ⟨_, rfl⟩
  have hW : ∀ f, aeval (𝒞.cone_eval_map s₀ t y) (𝒞.W f) =
      (N : L') ^ 𝒞.k₁ * aeval (𝒞.cone_eval_map (s₀ / N) t y) (𝒞.W f) := by
    intro f
    simp only [aeval_cone_decomposition, map_div₀, map_natCast, div_pow]
    field_simp
  have select_local_pick_structure : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval (𝒞.cone_eval_map (s₀ / N) t y) (𝒞.W f))‖ ≤
      Real.exp idempotent_decomposition_properties := fun φ f => by
    have := cone_aeval_embedding_norm_bound 𝒞 φ _ h_nonneg_complexity (hxb φ).2 f
    rwa [← h_sigma_mem_w, ← total_degree_sum, ← h_solution] at this
  obtain ⟨cone_height_bound_2, cone_height_bound_3⟩ := cone_height_bound_via_scaling 𝒞 _ _ valuation_bound_submodule_2 h_alg_indep_apply solution_bundle_nonneg hN2 h_exists_9 hW select_local_pick_structure
  rw [← k_def] at cone_height_bound_2 cone_height_bound_3
  have log_height_bound_4 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * (2 * k * (H + 1) + idempotent_decomposition_properties) := by
    rw [hu_def]; exact cone_height_bound_2
  have hsN : algebraMap L L' (s₀ / N) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hs₀ h_intro_19)
  have u_ne_zero : u ≠ 0 := by
    intro h
    have h' := congrFun h f₀
    simp only [hu_def, aeval_cone_decomposition, Pi.zero_apply] at h'
    exact mul_ne_zero (pow_ne_zero _ hsN) hf₀ h'
  have nonneg_expression : 0 ≤ k * (H + 1) + idempotent_decomposition_properties := by positivity
  have h_log_height_bound_21 : logHeight u ≤ d * ((C₁ * k + k + idempotent_decomposition_properties) * T) := by
    have h2 : k * (H + 1) + idempotent_decomposition_properties ≤ (C₁ * k + k + idempotent_decomposition_properties) * T := by
      have a1 : k * 1 ≤ k * T := mul_le_mul_of_nonneg_left analytic_approx transition_matrix_existence
      have a2 : idempotent_decomposition_properties * 1 ≤ idempotent_decomposition_properties * T := mul_le_mul_of_nonneg_left analytic_approx solution_bundle_nonneg
      rw [h_height_def_2]; linarith only [a1, a2]
    rw [hu_def]
    exact cone_height_bound_3.trans (mul_le_mul h_finrank_le_d h2 nonneg_expression moller_character_formula)
  obtain ⟨H', h_prime_eq_c2_t⟩ : ∃ H' : ℝ, H' = C₂ * T := ⟨_, rfl⟩
  have h_c2_le_h_prime : C₂ ≤ H' := by
    have := mul_le_mul_of_nonneg_left analytic_approx (show 0 ≤ C₂ by linarith only [hC₂, b_nonneg])
    rw [h_prime_eq_c2_t]; linarith only [this]
  have height_pos_x : 0 ≤ H' := by linarith only [h_c2_le_h_prime, hC₂, b_nonneg]
  have log_height_bound_le_h : h_bs_decomp * (logHeight u + Real.log |(discr L' : ℝ)| + 1) ≤ H' := by
    have h0 : 0 ≤ logHeight u + Real.log |(discr L' : ℝ)| + 1 := by
      have := logHeight_nonneg u; linarith only [this, h_log_discr_nonneg]
    have opaque_X_property_from_group_data : logHeight u + Real.log |(discr L' : ℝ)| + 1 ≤
        (d * (C₁ * k + k + idempotent_decomposition_properties) + Δ + 1) * T := by linarith only [h_log_height_bound_21, h_disc_bound_3, analytic_approx]
    calc h_bs_decomp * (logHeight u + Real.log |(discr L' : ℝ)| + 1)
        ≤ B' * (logHeight u + Real.log |(discr L' : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right h_le_b_prime h0
      _ ≤ B' * ((d * (C₁ * k + k + idempotent_decomposition_properties) + Δ + 1) * T) := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data b_nonneg
      _ = (B' * (d * (C₁ * k + k + idempotent_decomposition_properties) + Δ + 1)) * T := by ring
      _ ≤ C₂ * T := by
          have : B' * (d * (C₁ * k + k + idempotent_decomposition_properties) + Δ + 1) ≤ C₂ := by rw [h_c2_def]; linarith only [b_nonneg]
          exact mul_le_mul_of_nonneg_right this (by linarith only [analytic_approx])
      _ = H' := h_prime_eq_c2_t.symm
  obtain ⟨s', hs', hint', coeff_degree_bound_3⟩ := bs_bound L' total_coeff_degree u u_ne_zero H' log_height_bound_le_h
  have h_log_bound_exists : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B' := by
    intro φ
    obtain ⟨f, h1, h2⟩ := coeff_degree_bound_3 φ
    exact ⟨f, by linarith only [h1, h_le_b_prime], fun f' => (h2 f').trans (by linarith only [h_le_b_prime])⟩
  have h_strict_inequality : B' < H' := by linarith only [h_c2_le_h_prime, hC₂]
  obtain ⟨N', nat_between_bounds, h_natural_bound, h_natural_bound_2⟩ := exists_natural_between_exp_bounds height_pos_x
  obtain ⟨G, A, hG, hsum, hω, hA, h_extra_prop, h_remaining_9⟩ :=
    auxiliary_diophantine_construction g u hs' b_nonneg h_strict_inequality nat_between_bounds h_natural_bound h_natural_bound_2 hint' h_log_bound_exists log_height_bound_4 (h_param_18 L' total_coeff_degree)
  rw [← z_def_3] at hA h_remaining_9
  have h_div_bound : ∀ {X h n : ℝ}, X ≤ C * T → 0 < n → h ≤ n * X → h / n ≤ C * T := by
    intro X h n hX hn hh
    rw [div_le_iff₀ hn]
    calc h ≤ n * X := hh
      _ ≤ n * (C * T) := mul_le_mul_of_nonneg_left hX hn.le
      _ = C * T * n := by ring
  have finrank_pos_3 : (0 : ℝ) < finrank ℚ L := by linarith only [finrank_pos_8]
  have h_finrank_pos : (0 : ℝ) < finrank ℚ L' := by linarith only [h_one_le_finrank]
  have two_h_le_bound : 2 * H + CP + 1 ≤ C * T := by
    have a1 : (P + 1) * 1 ≤ (P + 1) * T := mul_le_mul_of_nonneg_left analytic_approx (by linarith only [hP0])
    have a2 : (2 * C₁ + P + 1) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_coeff_map (by linarith only [analytic_approx])
    rw [h_height_def_2]; linarith only [a1, a2, h_cp_le_p]
  subst hu_def
  refine ⟨⟨(θ' : L') / N, (θ : L) / N, s₀ / N, G, A⟩,
    ⟨h_obtain_5, h_scaled_gen, div_ne_zero hs₀ h_intro_19, hG, hsum⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun φ => (h_obtained_8 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [obtain_tuple, destruct_x, h_remaining_17, h_ca, h_cp_le_p, h_nonneg_complexity, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [obtain_tuple, destruct_x, h_remaining_17, h_ca, h_cp_le_p, h_nonneg_complexity, hB0])) (h_witness_31 φ ψ h)
  · exact fun φ => (witt_vector_measure_mul φ).trans (Real.exp_le_exp.mpr (by
      linarith only [obtain_tuple, destruct_x, h_remaining_17, h_ca, h_cp_le_p, h_nonneg_complexity, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [obtain_tuple, destruct_x, h_remaining_17, h_ca, h_cp_le_p, h_nonneg_complexity, hB0])) (scaled_gen_height_sep φ ψ h)
  · intro φ
    obtain ⟨⟨a, ha⟩, boolean_component_weight⟩ := hxb φ
    refine ⟨⟨a, le_trans (Real.exp_le_exp.mpr (by
        linarith only [obtain_tuple, destruct_x, h_remaining_17, h_ca, h_cp_le_p, h_nonneg_complexity, hB0])) ha⟩,
      fun v => (boolean_component_weight v).trans (Real.exp_le_exp.mpr (by
          linarith only [obtain_tuple, destruct_x, h_remaining_17, h_ca, h_cp_le_p, h_nonneg_complexity, hB0]))⟩
  · intro φ
    obtain ⟨⟨f, hf⟩, boolean_component_weight⟩ := hω φ
    refine ⟨⟨f, le_trans (Real.exp_le_exp.mpr (by
        linarith only [obtain_tuple, destruct_x, h_remaining_17, h_ca, h_cp_le_p, h_nonneg_complexity, hB0])) hf⟩,
      fun f => (boolean_component_weight f).trans (Real.exp_le_exp.mpr (by
          linarith only [obtain_tuple, destruct_x, h_remaining_17, h_ca, h_cp_le_p, h_nonneg_complexity, hB0]))⟩
  · exact fun φ f => (hA φ f).trans (Real.exp_le_exp.mpr (by
      linarith only [obtain_tuple, destruct_x, h_remaining_17, h_ca, h_cp_le_p, h_nonneg_complexity, hB0]))
  · exact h_div_bound two_h_le_bound h_finrank_pos h_last_component_4
  · exact h_div_bound two_h_le_bound finrank_pos_3 h_generator_height
  · intro v
    rw [logHeight_pair_eq_logHeight_one]
    refine h_div_bound ?_ h_finrank_pos (hxh v)
    have a1 : (low_rank_decomposition_circuit_complexity_encoding_3 + tree_eval_degree_bound) * 1 ≤ (low_rank_decomposition_circuit_complexity_encoding_3 + tree_eval_degree_bound) * T :=
      mul_le_mul_of_nonneg_left analytic_approx (by linarith only [h_nonneg_complexity, implies_sum_bounds])
    have a2 : (low_rank_decomposition_circuit_complexity_encoding_3 + tree_eval_degree_bound + 2 * tree_eval_degree_bound * C₁) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_last_19 (by linarith only [analytic_approx])
    rw [h_height_def_2]; linarith only [a1, a2, h_decomp_eq]
  · refine h_div_bound ?_ h_finrank_pos h_extra_prop
    have a1 : (B' + 1 + 2 * k + idempotent_decomposition_properties) * 1 ≤ (B' + 1 + 2 * k + idempotent_decomposition_properties) * T :=
      mul_le_mul_of_nonneg_left analytic_approx (by linarith only [b_nonneg, transition_matrix_existence, solution_bundle_nonneg])
    have a2 : (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + idempotent_decomposition_properties) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right h_obtained_12 (by linarith only [analytic_approx])
    rw [h_height_def_2, h_prime_eq_c2_t]; linarith only [a1, a2]
  · intro f
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝒞.Φ := Nat.cast_nonneg _
    have exponential_size_bound : (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * (B' + 1) ≤
        (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * ((B' + 1) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [b_nonneg]) analytic_approx)
        (by positivity)
    have product_le_exponential : (finrank ℚ L' : ℝ) * (B' + 2) ≤ finrank ℚ L' * ((B' + 2) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [b_nonneg]) analytic_approx)
        (by positivity)
    have card_le_two_pow_threshold : Δ * T ≤ finrank ℚ L' * (Δ * T) := by
      have : 0 ≤ Δ * T := mul_nonneg h_ne_zero_right (by linarith only [analytic_approx])
      exact le_mul_of_one_le_left this h_one_le_finrank
    have opaque_X_property_from_group_data : (Fintype.card 𝒞.Φ : ℝ) * (finrank ℚ L' * (2 * H' + B' + 1)) +
        Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2) ≤
        finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) := by
      rw [h_prime_eq_c2_t]; linarith only [exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, h_disc_bound_3]
    refine h_div_bound (X := Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) ?_ h_finrank_pos ?_
    · exact mul_le_mul_of_nonneg_right hCA (by linarith only [analytic_approx])
    · calc _ ≤ _ := h_remaining_9 f
        _ ≤ Z * (finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T)) :=
          mul_le_mul_of_nonneg_left opaque_X_property_from_group_data h_z_nonneg
        _ = _ := by ring

end bounded_height_framework.gaussian_theta_transformations
