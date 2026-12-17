module
public import Proofs.sl2z_mod_p_algebraicity
public import Proofs.valuation_residue_frobenius
public import Proofs.perm_polynomial_sl2
public import Proofs.valuation_matrix_reduction
public import Proofs.pocklington_lattice_approx
public import Proofs.j_invariant_sl2z
public import Proofs.mobius_valuation_height_bounds
public import Proofs.valuation_height_bounds_7

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma SL2Z_action_implies_mobius (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : perm_preserves_agreement_sets g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h0
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h0
    simp at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
    have hc : g 1 0 = 0 := by
      rcases hasFDeriv_im_of_hasDerivAt with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using hasFDeriv_re_of_hasDerivAt
    have det_bound_divisibility := g.2
    rw [Matrix.det_fin_two] at det_bound_divisibility
    simp [hc, hd] at det_bound_divisibility
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma mobius_composition_valuation_height_bounds_5_3 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : perm_preserves_agreement_sets X τ σ)
    (hY : perm_preserves_agreement_sets Y σ ρ) : perm_preserves_agreement_sets (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma relation_invariance_under_sl2z (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : perm_preserves_agreement_sets A τ τ) : perm_preserves_agreement_sets (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  mobius_composition_valuation_height_bounds_5_3 (mobius_composition_valuation_height_bounds_5_3 (SL2Z_action_implies_mobius g⁻¹ (inv_smul_smul g τ)) h) (SL2Z_action_implies_mobius g rfl)

private lemma scalar_mul_preserves_matrix_condition {X : Matrix (Fin 2) (Fin 2) ℤ} {τ σ : ℍ} (h : perm_preserves_agreement_sets X τ σ) {k : ℤ}
    (hk : 0 < k) : perm_preserves_agreement_sets (k • X) τ σ := by
  refine ⟨by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hk 2) h.1, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_eq_one_of_indicator_zero {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : valuation_log_at v x = 0) : v.valuation F x = 1 := by
  unfold valuation_log_at at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma valuation_one_implies_nonneg {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : v.valuation F x ≤ 1) : 0 ≤ valuation_log_at v x := by
  unfold valuation_log_at
  rcases eq_or_ne (v.valuation F x) 0 with h0 | h0
  · rw [h0, WithZero.log_zero]; simp
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma indicator_preserved_under_comap {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : valuation_log_at q x = 0) :
    valuation_log_at w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold valuation_log_at
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, valuation_eq_one_of_indicator_zero hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma ideal_lifting_along_extension {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma uniformizer_existence_two_step {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, valuation_log_at q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have boolean_component_weight : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [valuation_log_at, boolean_component_weight], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, boolean_component_weight]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
theorem isogeny_height_bound_main_valuation_height_bounds_5_2 (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, period_pair_matches_invariants ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_q_pow_le_rho : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p)
    (h_witness_21 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (j_invariant_variant (W i) = 0 ∧ l % 3 = 1) ∨ (j_invariant_variant (W i) = 1728 ∧ l % 4 = 1) ∨
      (j_invariant_variant (W i) ≠ 0 ∧ j_invariant_variant (W i) ≠ 1728 ∧ valuation_log_at q (j_invariant_variant (W i)) = 0 ∧ valuation_log_at q (j_invariant_variant (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (h_intro_39 : ∃ i, j_invariant_variant (W i) = 0 ∨ j_invariant_variant (W i) = 1728) (σ : L ≃ₐ[K] L) (hσ : fixed_point_mod_prime_ideal l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (h_degree_cond : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    height_one_spectrum_bound_condition_valuation_height_bounds_5 p A N ρ (algebraMap K L (j_invariant_variant (W 0))) (algebraMap K L (j_invariant_variant (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  set K₀ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ with k_def_2
  have h_last_bound : (0 : ℝ) < 3 * l := by have := hl.pos; positivity
  have hK₀ : 1 ≤ K₀ := Nat.le_floor (by rw [Nat.cast_one, one_le_div h_last_bound]; exact h_witness_21.le)
  have psi_zero_eq : ψ.det ≠ 0 := hψ ▸ ht
  have h_mem_filter_5 : ∀ i, (j_invariant_variant (W i) = 0 ∨ j_invariant_variant (W i) = 1728) →
      (j_invariant_variant (W i) = 0 ∧ l % 3 = 1) ∨ (j_invariant_variant (W i) = 1728 ∧ l % 4 = 1) := fun i hi => by
    rcases hj i with h | h | h
    exacts [Or.inl h, Or.inr h, (hi.elim h.1 h.2.1).elim]
  have h_j_le_g : ∀ i, ¬ (j_invariant_variant (W i) = 0 ∨ j_invariant_variant (W i) = 1728) →
      j_invariant_variant (W i) ≠ 0 ∧ j_invariant_variant (W i) ≠ 1728 ∧ valuation_log_at q (j_invariant_variant (W i)) = 0 ∧
        valuation_log_at q (j_invariant_variant (W i) - 1728) = 0 := fun i hi => by
    rcases hj i with h | h | h
    exacts [(hi (Or.inl h.1)).elim, (hi (Or.inr h.1)).elim, h]
  have hint : ∀ i, 0 ≤ valuation_log_at w (algebraMap K L (j_invariant_variant (W i))) := fun i => by
    by_cases hi : j_invariant_variant (W i) = 0 ∨ j_invariant_variant (W i) = 1728
    · refine valuation_one_implies_nonneg ?_
      rcases hi with h | h
      · rw [h, map_zero, map_zero]; exact zero_le_one
      · rw [h, map_ofNat, show (1728 : L) = algebraMap (𝓞 L) L 1728 from (map_ofNat _ 1728).symm]
        exact w.valuation_le_one _
    · exact (indicator_preserved_under_comap q w hw (h_j_le_g i hi).2.2.1).ge
  have hFs : ∀ i, (j_invariant_variant (W i) = 0 ∨ j_invariant_variant (W i) = 1728) → ∃ A' : Matrix (Fin 2) (Fin 2) ℤ,
      A'.det = l ∧ perm_preserves_agreement_sets A' (τ i) (τ i) ∧ A'.map ((↑) : ℤ → ZMod p) = M i := fun i hi =>
    lift_modular_matrix_mod_p hT ι p hp (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) l hl
      h_norm_bound_5 ring_equiv_mul_div_identity q hq w hw (h_mem_filter_5 i hi) σ hσ (M i) (hM i)
  have key : (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ valuation_log_at w ρ := by
    have h_floor_le : ∀ k : ℕ, k ≤ K₀ → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) := fun k hk =>
      (Nat.cast_le.2 hk).trans (Nat.floor_le (by positivity))
    have h_pderiv_zero : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℤ, perm_preserves_agreement_sets X₀ (τ 0) (τ 1) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → bounded_matrix_condition_valuation_height_bounds_5 ψ ((k : ℤ) • X₀)) →
          False := by
      intro X₀ h_x_nonneg h_lattice_approx_conclusion
      set S := (Finset.Icc 1 K₀).image (fun k : ℕ => (k : ℤ) • X₀) with hS
      have h_log_height_nonneg_2 : X₀ ≠ 0 := by
        rintro rfl
        have := h_x_nonneg.1
        simp at this
      have hmem : ∀ X ∈ S, bounded_matrix_condition_valuation_height_bounds_5 ψ X ∧ perm_preserves_agreement_sets X (τ 0) (τ 1) ∧ -X ∉ S := by
        intro X hX
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨from_membership, h_log_le_sub_one⟩ := Finset.mem_Icc.1 hk
        refine ⟨h_lattice_approx_conclusion k from_membership (h_floor_le k h_log_le_sub_one), scalar_mul_preserves_matrix_condition h_x_nonneg (by omega), fun hneg => ?_⟩
        obtain ⟨k', hk', h_k_prime_def⟩ := Finset.mem_image.1 hneg
        have h1 := (Finset.mem_Icc.1 hk').1
        have h2 : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h_k_prime_def, neg_add_cancel]
        rcases smul_eq_zero.1 h2 with h | h
        · omega
        · exact h_log_height_nonneg_2 h
      obtain ⟨C, δ, hδ, hbound⟩ := hR.order ψ (τ 0) (τ 1) S hψ hmem
      have hcard : 0 < S.card :=
        Finset.card_pos.2 ⟨X₀, Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hK₀⟩, by simp⟩⟩
      have h0 := hbound (τ 0) (τ 1) 0 hδ (by simp) (by simp)
      rw [zero_pow (Nat.mul_pos hR.pos.1 hcard).ne', mul_zero, norm_le_zero_iff, ← hρ] at h0
      exact h_q_pow_le_rho (ι.injective (by rw [h0, map_zero]))
    have hfin : ∀ i s g : Fin 2, i ≠ s → s ≠ g → i = g := by decide
    have h_j_invariant_cases : ∀ s g : Fin 2, s ≠ g → (j_invariant_variant (W s) = 0 ∨ j_invariant_variant (W s) = 1728) →
        ¬ (j_invariant_variant (W g) = 0 ∨ j_invariant_variant (W g) = 1728) →
          (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ valuation_log_at w ρ := by
      intro s g hsg hs hg
      have hgen := h_j_le_g g hg
      obtain ⟨As, hAs, h_as_property, h_fs_result_2⟩ := hFs s hs
      obtain ⟨Mf, _, _, _, ιM, incl_mem, hζ, preservation⟩ := number_field_extension_with_algebraic_points hT ι p l hl
      obtain ⟨w', hw'⟩ := ideal_lifting_along_extension (M := Mf) w
      obtain ⟨ϖ, hϖ, h_val_lt_one_10⟩ := uniformizer_existence_two_step q w hw w' hw'
      obtain ⟨τ₁, A₁, j₀, hA₁, h_valuation_bound_result, sieve_bound, h_approx_bound_6⟩ := valuation_bound_for_j_invariant_difference hT ι l hl h_norm_bound_5 ιM incl_mem
        (fun τ₀ A hA h => (preservation τ₀ A hA h).1) q hq w hw w' hw' ϖ hϖ (j_invariant_variant (W g))
        (Or.inr (Or.inr ⟨hgen.2.2.1, hgen.2.2.2⟩))
      have h_val_lt_one_7 : w'.valuation Mf (algebraMap L Mf (algebraMap K L (j_invariant_variant (W g))) - j₀) < 1 := by
        have h2 := h_approx_bound_6.trans_lt h_val_lt_one_10
        rwa [map_pow, pow_lt_one_iff two_ne_zero] at h2
      have h_j_in_q : q.valuation K (j_invariant_variant (W g)) ≤ 1 :=
        (valuation_eq_one_of_indicator_zero hgen.1 hgen.2.2.1).le
      obtain ⟨g', h_indexed_bound⟩ := height_one_spectrum_main_valuation_height_bounds_5_2 hT ι p (W g) (e g) (he g) (τ g) (hτ g) (hΔ g) l hl h_norm_bound_5 ring_equiv_mul_div_identity
        ιM incl_mem hζ (fun τ₀ A hA h => (preservation τ₀ A hA h).2) q hq w hw w' hw' h_j_in_q τ₁ A₁ hA₁ h_valuation_bound_result j₀ sieve_bound
        h_val_lt_one_7
      have hA₂ : (g'.1 * (A₁ * (g'⁻¹).1)).det = l := by
        rw [Matrix.det_mul, Matrix.det_mul, hA₁, Matrix.SpecialLinearGroup.det_coe,
          Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
      have h_sl2z_invariance := relation_invariance_under_sl2z g' h_valuation_bound_result
      have h_sieve_bound_2 : ιM j₀ = modular_j_invariant_ratio (g' • τ₁) := by rw [j_invariant_sl2z_invariance_valuation_height_bounds_5_2, sieve_bound]
      obtain ⟨valuation_extension_transfer, g_analytic_at, h_transfer_2, h_eq_apply⟩ := matrix_lifting_galois_weierstrass hT ι p hp (W g) (e g) (he g)
        (τ g) (hτ g) (hΔ g) l hl h_norm_bound_5 ring_equiv_mul_div_identity ιM incl_mem q hq w hw w' hw' hgen σ hσ (M g) (hM g) (g' • τ₁) _
        hA₂ h_sl2z_invariance j₀ h_sieve_bound_2 h_val_lt_one_7 h_indexed_bound
      obtain ⟨τ₀, h_surj_image, h_tau_eq_2⟩ : ∃ τ₀ : Fin 2 → ℍ, τ₀ s = τ s ∧ τ₀ g = g' • τ₁ :=
        ⟨fun i => if i = s then τ s else g' • τ₁, by simp, by simp [Ne.symm hsg]⟩
      obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ, ∀ i, (B i).det = l ∧
          perm_preserves_agreement_sets (B i) (τ₀ i) (τ₀ i) ∧ (B i).map ((↑) : ℤ → ZMod p) = M i := by
        refine ⟨fun i => if i = s then As else valuation_extension_transfer, fun i => ?_⟩
        by_cases hi : i = s
        · subst hi
          simp only [↓reduceIte, h_surj_image]
          exact ⟨hAs, h_as_property, h_fs_result_2⟩
        · have hig := hfin i s g hi hsg
          simp only [hi, ↓reduceIte]
          rw [hig, h_tau_eq_2]
          exact ⟨g_analytic_at, h_transfer_2, h_eq_apply⟩
      have hint' : ψ * (B 0).map ((↑) : ℤ → ZMod p) = (B 1).map ((↑) : ℤ → ZMod p) * ψ := by
        rw [(hB 0).2.2, (hB 1).2.2]
        rcases h_degree_cond with h | ⟨hW, -⟩
        · exact h
        · exfalso
          have h_prod_pow : ∀ i, W i = W 0 := by
            intro i
            fin_cases i
            exacts [rfl, hW.symm]
          have w_s_eq_w_g : W s = W g := (h_prod_pow s).trans (h_prod_pow g).symm
          exact hg (w_s_eq_w_g ▸ hs)
      obtain ⟨X₀, h_x_nonneg, h_lattice_approx_conclusion⟩ := pocklington_lattice_approximation hT p l hl h_witness_21 (τ₀ 0) (τ₀ 1) (B 0) (B 1)
        (hB 0).1 (hB 1).1 (hB 0).2.1 (hB 1).2.1 ψ psi_zero_eq (Or.inl hint')
      have h_perm_preserves_agr : perm_preserves_agreement_sets (g'.1 * (A₁ * (g'⁻¹).1)) (τ₀ g) (τ₀ g) := by rw [h_tau_eq_2]; exact h_sl2z_invariance
      have j_invariant_eq : ιM j₀ = modular_j_invariant_ratio (τ₀ g) := by rw [h_tau_eq_2]; exact h_sieve_bound_2
      have h_exists_x : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : Mf,
          ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v (τ₀ g) ∧
          w'.valuation Mf (algebraMap L Mf (weber_function_value k p (W g) (e g v)) - x) < 1 := by
        rw [h_tau_eq_2]; exact h_indexed_bound
      exact valuation_lower_bound_main_valuation_height_bounds_5_3 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ h_q_pow_le_rho l hl h_norm_bound_5 ring_equiv_mul_div_identity ιM
        incl_mem hζ preservation q hq w hw w' hw' ϖ hϖ s g hsg hs τ₀ h_surj_image _ hA₂ h_perm_preserves_agr j₀ j_invariant_eq h_exists_x X₀ h_x_nonneg K₀
        (fun k from_membership h_log_le_sub_one => h_lattice_approx_conclusion k from_membership (h_floor_le k h_log_le_sub_one)) hgen h_approx_bound_6
    by_cases h0 : j_invariant_variant (W 0) = 0 ∨ j_invariant_variant (W 0) = 1728 <;>
      by_cases h1 : j_invariant_variant (W 1) = 0 ∨ j_invariant_variant (W 1) = 1728
    ·
      exfalso
      obtain ⟨e_two_arg_function, h_poly_coeff_nonneg, h_third_6, h_coeff_size⟩ := hFs 0 h0
      obtain ⟨A1, hA1, h_fs_result, last_component⟩ := hFs 1 h1
      obtain ⟨X₀, h_x_nonneg, h_lattice_approx_conclusion⟩ : ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, perm_preserves_agreement_sets X₀ (τ 0) (τ 1) ∧
          ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → bounded_matrix_condition_valuation_height_bounds_5 ψ ((k : ℤ) • X₀) := by
        rcases h_degree_cond with h | ⟨-, witness_pair, -, a, c, J, h_psi_zero, hJt, j_squared_eq_neg_one, theta_transform_law⟩
        · exact pocklington_lattice_approximation hT p l hl h_witness_21 (τ 0) (τ 1) e_two_arg_function A1 h_poly_coeff_nonneg hA1 h_third_6 h_fs_result ψ psi_zero_eq
            (Or.inl (by rw [h_coeff_size, last_component]; exact h))
        · exact pocklington_lattice_approximation hT p l hl h_witness_21 (τ 0) (τ 1) e_two_arg_function e_two_arg_function h_poly_coeff_nonneg h_poly_coeff_nonneg h_third_6 (witness_pair ▸ h_third_6) ψ psi_zero_eq
            (Or.inr ⟨witness_pair, rfl, a, c, J, h_psi_zero, hJt, j_squared_eq_neg_one, by rw [h_coeff_size]; exact theta_transform_law⟩)
      exact h_pderiv_zero X₀ h_x_nonneg h_lattice_approx_conclusion
    · exact h_j_invariant_cases 0 1 (by decide) h0 h1
    · exact h_j_invariant_cases 1 0 (by decide) h1 h0
    · exfalso
      obtain ⟨i, hi⟩ := h_intro_39
      fin_cases i
      exacts [h0 hi, h1 hi]
  unfold height_one_spectrum_bound_condition_valuation_height_bounds_5 height_one_weighted_sum
  rw [min_eq_left (by exact_mod_cast hint 0), min_eq_left (by exact_mod_cast hint 1)]
  calc (A / p : ℝ) * (0 + 0) + N * (K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6)
      = N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6 := by ring
    _ ≤ valuation_log_at w ρ := key

end valuation_height_bounds_4
