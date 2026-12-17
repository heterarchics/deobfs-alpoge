module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.log_height_embedding_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

namespace diophantine_complexity_bound

open MvPolynomial NumberField Height Module

def pullback_section_to_ring (P B Z continuity_law_structure W₁ k l δ d Δ c : ℝ) : ℝ :=
  let low_rank_decomposition_circuit_complexity_encoding_3 := continuity_law_structure + B * W₁
  let idempotent_decomposition_properties := l + low_rank_decomposition_circuit_complexity_encoding_3 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + idempotent_decomposition_properties) + Δ + 1) + B + 1
  (P + 1) + (low_rank_decomposition_circuit_complexity_encoding_3 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (low_rank_decomposition_circuit_complexity_encoding_3 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + idempotent_decomposition_properties) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

def complexity_bound_nat (P B Z continuity_law_structure W₁ k l δ d Δ c : ℕ) : ℕ :=
  let low_rank_decomposition_circuit_complexity_encoding_3 := continuity_law_structure + B * W₁
  let idempotent_decomposition_properties := l + low_rank_decomposition_circuit_complexity_encoding_3 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + idempotent_decomposition_properties) + Δ + 1) + B + 1
  (P + 1) + (low_rank_decomposition_circuit_complexity_encoding_3 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (low_rank_decomposition_circuit_complexity_encoding_3 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + idempotent_decomposition_properties) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

lemma nat_bound_casts_to_real (P B Z continuity_law_structure W₁ k l δ d Δ c : ℕ) :
    ((complexity_bound_nat P B Z continuity_law_structure W₁ k l δ d Δ c : ℕ) : ℝ) = pullback_section_to_ring P B Z continuity_law_structure W₁ k l δ d Δ c := by
  simp only [complexity_bound_nat, pullback_section_to_ring]
  push_cast
  ring

lemma monotone_in_all_args {P B Z continuity_law_structure W₁ k l δ d Δ c P' B' Z' h_continuity W₁' k' l' δ' d' Δ' c' : ℝ}
    (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (h_z_nonneg : 0 ≤ Z) (l_pos : 0 ≤ continuity_law_structure) (h_w_nonneg : 0 ≤ W₁) (transition_matrix_existence : 0 ≤ k)
    (h_last_bound_2 : 0 ≤ l) (h_delta_nonneg_2 : 0 ≤ δ) (moller_character_formula : 0 ≤ d) (h_ne_zero_right : 0 ≤ Δ) (hc0 : 0 ≤ c)
    (hP : P ≤ P') (hB : B ≤ B') (morphism_evaluation_at_points : Z ≤ Z') (hL : continuity_law_structure ≤ h_continuity) (hW : W₁ ≤ W₁') (hk : k ≤ k')
    (hl : l ≤ l') (hδ : δ ≤ δ') (hd : d ≤ d') (hΔ : Δ ≤ Δ') (hc : c ≤ c') :
    pullback_section_to_ring P B Z continuity_law_structure W₁ k l δ d Δ c ≤ pullback_section_to_ring P' B' Z' h_continuity W₁' k' l' δ' d' Δ' c' := by
  have h_pow_ne_zero_4 : 0 ≤ P' := hP0.trans hP
  have poly_eval_nonzero_2 : 0 ≤ B' := hB0.trans hB
  have h_z_nonneg_2 : 0 ≤ Z' := h_z_nonneg.trans morphism_evaluation_at_points
  have h_nonneg_10 : 0 ≤ h_continuity := l_pos.trans hL
  have h_poly_eval_zero_2 : 0 ≤ W₁' := h_w_nonneg.trans hW
  have h_zero_ne_k : 0 ≤ k' := transition_matrix_existence.trans hk
  have h_z : 0 ≤ l' := h_last_bound_2.trans hl
  have delta'_nonneg : 0 ≤ δ' := h_delta_nonneg_2.trans hδ
  have h_one_le_d0 : 0 ≤ d' := moller_character_formula.trans hd
  have h_delta_nonneg : 0 ≤ Δ' := h_ne_zero_right.trans hΔ
  have h_c0_ne_zero : 0 ≤ c' := hc0.trans hc
  simp only [pullback_section_to_ring]
  gcongr

lemma multivariate_polynomial_support_card_bound {σ : Type} [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have hmaps : Set.MapsTo (fun (e : σ →₀ ℕ) (i : σ) => e i) (p.support : Set (σ →₀ ℕ))
      (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1) : Set (σ → ℕ)) := by
    intro e he
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_add_one_iff]
    intro i
    exact (monomial_le_degreeOf i he).trans (degreeOf_le_totalDegree p i)
  calc p.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps fun e _ e' _ h => DFunLike.coe_injective h
    _ = _ := by simp

lemma cone_coeff_sum_bound (𝒞 : Cone) {N : ℕ} (hs : 𝒞.bounded_size_condition N) :
    ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, theta_s_le_theta, h_size_component, h_size_comp, _, _, _, h_size_component_2, _⟩ := hs
  have hf : ∀ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
    intro f
    have hcard : (𝒞.W f).support.card ≤ (N + 1) ^ (2 * N) := by
      have h2 : (𝒞.W f).totalDegree + 1 ≤ N + 1 := by have := (h_size_component_2 f).1; omega
      have h3 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
      exact (multivariate_polynomial_support_card_bound (𝒞.W f)).trans
        ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h3))
    calc ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤ ∑ _e ∈ (𝒞.W f).support, (N : ℝ) :=
          Finset.sum_le_sum fun e _ => by
            rw [← Int.cast_abs]
            exact_mod_cast (h_size_component_2 f).2 e
      _ = (𝒞.W f).support.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
          push_cast
          gcongr
          exact_mod_cast hcard
  calc _ ≤ ∑ _f : 𝒞.Φ, (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := Finset.sum_le_sum fun f _ => hf f
    _ = Fintype.card 𝒞.Φ * (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        push_cast
        gcongr

def cone_complexity_measure (𝒞 : Cone) (P B Z continuity_law_structure complex_valued_graded d K : ℕ) : ℝ :=
  pullback_section_to_ring P B Z continuity_law_structure (1 + ∑ j, (𝒞.wt j : ℝ)) 𝒞.k₁
    (Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1))
    (∑ f, (𝒞.W f).totalDegree : ℕ) d (d * (K + complex_valued_graded)) (Fintype.card 𝒞.Φ)

def bound (FP frobenius_lift_theta_axioms_bundle algebraic_zeros_property mobius_transformations_list solution_constraints : ℕ → ℕ) (N : ℕ) : ℕ :=
  complexity_bound_nat (FP N) (frobenius_lift_theta_axioms_bundle N) (algebraic_zeros_property N) (mobius_transformations_list N) (1 + N * N) N (N * ((N + 1) ^ (2 * N) * N)) (N * N) N
    (N * (N + solution_constraints N)) N

lemma cone_measure_le_uniform_bound {FP frobenius_lift_theta_axioms_bundle algebraic_zeros_property mobius_transformations_list solution_constraints : ℕ → ℕ} {𝒞 : Cone} {N d K : ℕ}
    (hs : 𝒞.bounded_size_condition N) (hd : d ≤ N) (hK : K ≤ N) :
    cone_complexity_measure 𝒞 (FP N) (frobenius_lift_theta_axioms_bundle N) (algebraic_zeros_property N) (mobius_transformations_list N) (solution_constraints N) d K ≤ bound FP frobenius_lift_theta_axioms_bundle algebraic_zeros_property mobius_transformations_list solution_constraints N := by
  have h_log_sum_bound := cone_coeff_sum_bound 𝒞 hs
  obtain ⟨_, _, _, _, _, _, _, h_size_component, h_size_comp, _, h_size_bound_3, transition_bound, h_size_component_2, _⟩ := hs
  have h_sigma_mem_iff : 0 ≤ ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hwt : 1 + ∑ j, 𝒞.wt j ≤ 1 + N * N := by
    have : ∑ j, 𝒞.wt j ≤ ∑ _j : 𝒞.η, N := Finset.sum_le_sum fun j _ => h_size_bound_3 j
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have := Nat.mul_le_mul_right N h_size_component
    omega
  have total_coeff_degree : ∑ f, (𝒞.W f).totalDegree ≤ N * N := by
    have : ∑ f, (𝒞.W f).totalDegree ≤ ∑ _f : 𝒞.Φ, N := Finset.sum_le_sum fun f _ => (h_size_component_2 f).1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right N h_size_comp)
  have nonvanishing_log_representation : Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1) ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < _ + 1)
    linarith
  rw [bound, nat_bound_casts_to_real, cone_complexity_measure]
  refine monotone_in_all_args (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (Real.log_nonneg (by linarith)) (by positivity) (by positivity)
    (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl ?_ (by exact_mod_cast transition_bound) nonvanishing_log_representation
    (by exact_mod_cast total_coeff_degree) (by exact_mod_cast hd) ?_ (by exact_mod_cast h_size_comp)
  · exact_mod_cast hwt
  · exact_mod_cast Nat.mul_le_mul hd (Nat.add_le_add_right hK _)

lemma uniform_bound_computable {FP frobenius_lift_theta_axioms_bundle algebraic_zeros_property mobius_transformations_list solution_constraints : ℕ → ℕ} (hP : Computable FP)
    (hB : Computable frobenius_lift_theta_axioms_bundle) (morphism_evaluation_at_points : Computable algebraic_zeros_property) (hL : Computable mobius_transformations_list) (hD : Computable solution_constraints) :
    Computable (bound FP frobenius_lift_theta_axioms_bundle algebraic_zeros_property mobius_transformations_list solution_constraints) := by
  have height_sum_bound_root_of_unity_height : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have house_pow_le_pow_house : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n ^ g n :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hconst : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  change Computable fun N => bound FP frobenius_lift_theta_axioms_bundle algebraic_zeros_property mobius_transformations_list solution_constraints N
  simp only [bound, complexity_bound_nat]
  repeat' first
    | apply height_sum_bound_root_of_unity_height | apply hmul | apply house_pow_le_pow_house | exact hP | exact hB | exact morphism_evaluation_at_points | exact hL | exact hD
    | exact Computable.id | exact hconst 1 | exact hconst 2

lemma monotone_in_C {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : cone_data_bundle 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.height_bound_condition_cone_data_arithmetic_conditions C t y) :
    D.height_bound_condition_cone_data_arithmetic_conditions C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_b3_prop, b₆, h_b6⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_b6 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, cubic_diophantine_bound_for_helper_fn⟩ := h_b3_prop φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (cubic_diophantine_bound_for_helper_fn v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, cubic_diophantine_bound_for_helper_fn⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (cubic_diophantine_bound_for_helper_fn f).trans h₁⟩

lemma logHeight_pair_eq_logHeight_one {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

lemma auxiliary_diophantine_construction {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu existence_of_nonvanishing_scalar : ℝ} (hB' : 0 ≤ B') (h_apply_14 : B' < H')
    {N : ℕ} (valuation_bound_submodule : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (h_u_exists_4 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (log_height_bound_8 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (h_omega_bound : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (existence_of_nonvanishing_scalar * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ existence_of_nonvanishing_scalar * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|existence_of_nonvanishing_scalar| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |existence_of_nonvanishing_scalar| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have h_n_pos_2 : (N : L') ≠ 0 := by exact_mod_cast valuation_bound_submodule.ne'
  have h_reduction_bound : (0 : ℝ) < N := by exact_mod_cast valuation_bound_submodule
  have log_bound_3 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp h_reduction_bound]; exact hN2
  set G : L' := (N : L') / s' with hG
  have h_min_spec : G ≠ 0 := div_ne_zero h_n_pos_2 hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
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
    (fun φ f => (homogeneous_poly_norm_bound_variety_ideal_tools φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (log_height_of_natural_number N valuation_bound_submodule.ne').trans (mul_le_mul_of_nonneg_left log_bound_3 hn)
  have transcendence_basis_implies_intermediate_field_generation : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine log_height_bound_by_embeddings (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := h_u_exists_4 φ
    exact norm_le_exp_of_log_le (h2 f)
  have h_log_height : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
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
  refine ⟨G, A, h_min_spec, ?_, fun φ => ⟨ideal_restriction_norm_bound φ, homogeneous_poly_norm_bound_variety_ideal_tools φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : existence_of_nonvanishing_scalar * (B' + 1 + 1) ≤ |existence_of_nonvanishing_scalar| * (B' + 1 + 1) :=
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
    have log_height_bound_11 : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (transcendence_basis_implies_intermediate_field_generation f) (log_height_bound_8 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN log_height_bound_11
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [logHeight_pair_eq_logHeight_one]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => h_log_height f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have h_log_height_nonneg_4 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ existence_of_nonvanishing_scalar * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := coeff_map_2 f
      _ ≤ |existence_of_nonvanishing_scalar| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h_log_height_nonneg_4
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

end diophantine_complexity_bound

end bounded_height_framework_2.gaussian_theta_transformations
