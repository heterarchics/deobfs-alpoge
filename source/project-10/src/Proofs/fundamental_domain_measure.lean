module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma vertical_line_volume_zero (t : ℝ) : volume {z : ℂ | z.re = t} = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' (({t} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) =
      {z : ℂ | z.re = t} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma fundamental_domain_boundary_measure_zero_valuation_height_bounds_5_3 :
    volume (((↑) : ℍ → ℂ) '' ModularGroup.fd \ (↑) '' ModularGroup.fdo) = 0 := by
  rw [ModularGroup.coe_fd, ModularGroup.coe_fdo]
  refine measure_mono_null (t := Metric.sphere (0 : ℂ) 1 ∪
    ({z : ℂ | z.re = 1 / 2} ∪ {z : ℂ | z.re = -(1 / 2)})) ?_ ?_
  · rintro z ⟨⟨hasFDeriv_im_of_hasDerivAt, hn, hasFDeriv_re_of_hasDerivAt⟩, hnot⟩
    simp only [Set.mem_ofPred_eq, not_and, not_lt] at hnot
    rcases eq_or_lt_of_le hn with h | h
    · left; simp [h.symm]
    · right
      have h2 : |z.re| = 1 / 2 := le_antisymm hasFDeriv_re_of_hasDerivAt (hnot hasFDeriv_im_of_hasDerivAt h)
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h2 with h3 | h3
      · left; exact h3
      · right; exact h3
  · exact measure_union_null (Measure.addHaar_sphere volume 0 1)
      (measure_union_null (vertical_line_volume_zero _) (vertical_line_volume_zero _))

private lemma integral_over_fdo_equals_fd (g : ℍ → ℂ) : squared_norm_integral g ModularGroup.fdo = squared_norm_integral g ModularGroup.fd := by
  unfold squared_norm_integral
  refine setLIntegral_congr (ae_eq_set.mpr ⟨?_, fundamental_domain_boundary_measure_zero_valuation_height_bounds_5_3⟩)
  rw [Set.sdiff_eq_empty.mpr (Set.image_mono ModularGroup.fdo_subset_fd)]
  exact measure_empty

private lemma fdo_representative_unique {M : ℕ} {σ₁ σ₂ : SL(2, ℤ) ⧸ Gamma0 M} {τ₁ τ₂ : ℍ}
    (h₁ : τ₁ ∈ ModularGroup.fdo) (h₂ : τ₂ ∈ ModularGroup.fdo)
    (h : (Quotient.mk'' ((σ₁.out)⁻¹ • τ₁) : MulAction.orbitRel.Quotient (Gamma0 M) ℍ) =
      Quotient.mk'' ((σ₂.out)⁻¹ • τ₂)) : σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (Quotient.eq''.mp h)
  rw [Subgroup.smul_def] at hγ
  set g : SL(2, ℤ) := σ₁.out * (γ : SL(2, ℤ)) * (σ₂.out)⁻¹ with hg
  have h_mem_graded_ideal : g • τ₂ = τ₁ := by
    simp only [g, mul_smul, hγ, smul_inv_smul]
  have hg₁ : g • τ₂ ∈ ModularGroup.fdo := h_mem_graded_ideal ▸ h₁
  have hτ : τ₁ = τ₂ := by
    have := ModularGroup.eq_smul_self_of_mem_fdo_mem_fdo h₂ hg₁
    rw [h_mem_graded_ideal] at this; exact this.symm
  refine ⟨?_, hτ⟩
  have hconj : (σ₁.out)⁻¹ * σ₂.out = (γ : SL(2, ℤ)) * ((σ₂.out)⁻¹ * g⁻¹ * σ₂.out) := by
    simp only [g]; group
  have hmid : (σ₂.out)⁻¹ * g⁻¹ * σ₂.out ∈ Gamma0 M := by
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo h₂ hg₁ with h1 | h1
    · rw [h1]; simp
    · rw [h1, CongruenceSubgroup.Gamma0_mem]; simp
  have hmem : (σ₁.out)⁻¹ * σ₂.out ∈ Gamma0 M := hconj ▸ (Gamma0 M).mul_mem γ.2 hmid
  have := (QuotientGroup.eq (s := Gamma0 M)).mpr hmem
  simpa using this

theorem main_chain_implies_period_lfunction_equality : main_chain_to_valuation_height_bounds_5_3 := by
  intro hE hA hL hT hI M f a c D L hM hc ha hf hP hD
  obtain ⟨D', hD', hle⟩ := hI M f a c L hM hc ha hf hP
  have h_d_mul_d_inv : D' = D := by
    have := hD'.symm.trans hD
    exact_mod_cast this
  rw [h_d_mul_d_inv] at hle
  refine le_antisymm hle ?_
  obtain ⟨-, disc_formula, -, -⟩ := hE M f a hM hf
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  have : Countable (SL(2, ℤ) ⧸ Gamma0 M) := Quotient.countable
  set K : ℝ := 4 * π ^ 2 * (c : ℝ) ^ 2 with h_k_def_2
  have hK : 0 ≤ K := by positivity
  set H : Set ℂ := {z | 0 < z.im} with h_height_def
  have h_is_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  set S : Set ℂ := ((↑) : ℍ → ℂ) '' ModularGroup.fdo with h_s_def_3
  have w_is_open : IsOpen S := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ ModularGroup.isOpen_fdo
  have h_bound_10 : S ⊆ H := by
    rintro _ ⟨t, -, rfl⟩
    exact t.im_pos
  set G : (SL(2, ℤ) ⧸ Gamma0 M) → ℂ → ℂ :=
    fun σ z => (c : ℂ) * period_function a ((σ.out)⁻¹ • ofComplex z) with h_zero
  have hG : ∀ σ, ∀ z ∈ H, HasDerivAt (G σ)
      ((c : ℂ) * (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z))) z := by
    intro σ z hz
    have h := (disc_formula (σ.out)⁻¹ ⟨z, hz⟩).const_mul (c : ℂ)
    rw [ofComplex_apply_of_im_pos hz]
    exact h
  have hdiff : ∀ σ, DifferentiableOn ℂ (G σ) H :=
    fun σ z hz => (hG σ z hz).differentiableAt.differentiableWithinAt
  set U : (SL(2, ℤ) ⧸ Gamma0 M) → Set ℂ := fun σ => H ∩ deriv (G σ) ⁻¹' {0}ᶜ with submatrix_def
  have hUopen : ∀ σ, IsOpen (U σ) := fun σ =>
    ((hdiff σ).analyticOnNhd h_is_open).deriv.continuousOn.isOpen_inter_preimage h_is_open
      isOpen_compl_singleton
  set s : (SL(2, ℤ) ⧸ Gamma0 M) → Set ℂ := fun σ => S ∩ U σ with h_sigma_over_sqrt_m
  have h_twenty_over_r_lt_a : ∀ σ, AEMeasurable (fun w : ℂ => ((s σ ∩ G σ ⁻¹' {w}).encard : ℝ≥0∞)) ∧
      ∫⁻ w : ℂ, ((s σ ∩ G σ ⁻¹' {w}).encard : ℝ≥0∞) = ∫⁻ z in s σ, ‖deriv (G σ) z‖ₑ ^ 2 :=
    fun σ => hA (G σ) (U σ) (s σ) (hUopen σ) ((hdiff σ).mono Set.inter_subset_left)
      Set.inter_subset_right (w_is_open.inter (hUopen σ)).measurableSet
      (Set.countable_empty.mono fun z hz => (hz.1.2 hz.2).elim)
  set n : ℂ → ℝ≥0∞ := fun w => ∑' σ, ((s σ ∩ G σ ⁻¹' {w}).encard : ℝ≥0∞) with h_degree_eq_3
  have hn : AEMeasurable n := AEMeasurable.tsum fun σ => (h_twenty_over_r_lt_a σ).1
  have hbound : ∀ w : ℂ, ∑' l : L.lattice, n (w + l) ≤ D := by
    intro w
    set A : Set (L.lattice × (SL(2, ℤ) ⧸ Gamma0 M) × ℂ) :=
      {x | x.2.2 ∈ s x.2.1 ∩ G x.2.1 ⁻¹' {w + x.1}} with ha_def_2
    have hsum : ∑' l : L.lattice, n (w + l) = (A.encard : ℝ≥0∞) := by
      have e1 : (A.encard : ℝ≥0∞) = ∑' x, A.indicator (fun _ => (1 : ℝ≥0∞)) x := by
        rw [← ENNReal.tsum_set_one]; exact tsum_subtype A (fun _ => (1 : ℝ≥0∞))
      rw [e1, ENNReal.tsum_prod']
      refine tsum_congr fun l => ?_
      rw [ENNReal.tsum_prod']
      show ∑' σ, ((s σ ∩ G σ ⁻¹' {w + l}).encard : ℝ≥0∞) = _
      refine tsum_congr fun σ => ?_
      have e2 : ((s σ ∩ G σ ⁻¹' {w + l}).encard : ℝ≥0∞) =
          ∑' z, (s σ ∩ G σ ⁻¹' {w + l}).indicator (fun _ => (1 : ℝ≥0∞)) z := by
        rw [← ENNReal.tsum_set_one]; exact tsum_subtype _ (fun _ => (1 : ℝ≥0∞))
      rw [e2]
      rfl
    rw [hsum]
    have hO : A.encard ≤ period_orbit_count (Gamma0 M) a c L := by
      refine le_trans ?_ (le_iSup (fun w : ℂ => {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
        ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * period_function a τ - w ∈ L.lattice}.encard) w)
      refine Set.encard_le_encard_of_injOn
        (f := fun x => (Quotient.mk'' ((x.2.1.out)⁻¹ • ofComplex x.2.2) :
          MulAction.orbitRel.Quotient (Gamma0 M) ℍ)) ?_ ?_
      · rintro ⟨l, σ, z⟩ ⟨-, h_last_component⟩
        refine ⟨_, rfl, ?_⟩
        have h1 : G σ z = w + l := h_last_component
        simp only [h_zero] at h1
        rw [h1, add_sub_cancel_left]
        exact l.2
      · rintro ⟨l₁, σ₁, z₁⟩ ⟨⟨hz₁, -⟩, hG₁⟩ ⟨l₂, σ₂, z₂⟩ ⟨⟨hz₂, -⟩, hG₂⟩ heq
        obtain ⟨t₁, ht₁, rfl⟩ := hz₁
        obtain ⟨t₂, ht₂, rfl⟩ := hz₂
        simp only [ofComplex_apply] at heq
        obtain ⟨rfl, rfl⟩ := fdo_representative_unique ht₁ ht₂ heq
        have h1 : G σ₁ t₁ = w + l₁ := hG₁
        have h2 : G σ₁ t₁ = w + l₂ := hG₂
        have : l₁ = l₂ := Subtype.ext (add_left_cancel (h1.symm.trans h2))
        rw [this]
    rw [hD] at hO
    calc (A.encard : ℝ≥0∞) ≤ ((D : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hO
      _ = D := by simp
  have h_norm_sq_eq : ∀ σ, ∀ z ∈ H, ‖deriv (G σ) z‖ₑ ^ 2 =
      ENNReal.ofReal K * ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ₑ ^ 2 := by
    intro σ z hz
    rw [(hG σ z hz).deriv, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul hK]
    congr 1
    simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Complex.norm_I,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, h_k_def_2]
    ring
  have top_val_eq : ∀ σ, ∫⁻ z in s σ, ‖deriv (G σ) z‖ₑ ^ 2 =
      ENNReal.ofReal K * squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fdo := by
    intro σ
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∫⁻ z in S \ U σ, ‖deriv (G σ) z‖ₑ ^ 2 = 0 := by
      rw [setLIntegral_congr_fun (w_is_open.measurableSet.diff (hUopen σ).measurableSet)
        (g := fun _ => 0) ?_]
      · simp
      · rintro z ⟨h_witness_3, h_mem_u⟩
        have h0 : deriv (G σ) z = 0 := by
          by_contra kernel_nonzero
          exact h_mem_u ⟨h_bound_10 h_witness_3, kernel_nonzero⟩
        simp [h0]
    calc ∫⁻ z in s σ, ‖deriv (G σ) z‖ₑ ^ 2 = ∫⁻ z in S, ‖deriv (G σ) z‖ₑ ^ 2 := by
          rw [← lintegral_inter_add_sdiff _ S (hUopen σ).measurableSet, house_zero_eq_zero_house_function_and_theta_polynomials, add_zero]
      _ = ∫⁻ z in S, ENNReal.ofReal K *
            ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ₑ ^ 2 :=
          setLIntegral_congr_fun w_is_open.measurableSet fun z hz => h_norm_sq_eq σ z (h_bound_10 hz)
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
  have hint : ∫⁻ w, n w = ENNReal.ofReal K * ENNReal.ofReal (peterson_norm_squared f) := by
    rw [lintegral_tsum fun σ => (h_twenty_over_r_lt_a σ).1, (hT M f hM).1, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun σ => ?_
    rw [(h_twenty_over_r_lt_a σ).2, top_val_eq σ, integral_over_fdo_equals_fd]
  have h_foldr_zero := (hL L n (D : ℝ≥0∞) hn).2.1 (Filter.Eventually.of_forall hbound)
  have ha_applied := (hL L n (D : ℝ≥0∞) hn).2.2
  rw [hint, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h_foldr_zero
  rcases ENNReal.ofReal_le_ofReal_iff'.mp h_foldr_zero with h | h
  · exact h
  · exact h.trans (mul_nonneg (Nat.cast_nonneg _) ha_applied.le)

end valuation_height_bounds_4
