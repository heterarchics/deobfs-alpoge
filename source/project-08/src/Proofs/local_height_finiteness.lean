module
public import Proofs.local_height_estimates
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module
open scoped Classical

private lemma finite_support_of_valuation_log_index {F : Type} [Field F] [NumberField F] (z : F) :
    {v : HeightOneSpectrum (𝓞 F) | local_deficiency v z ≠ 0}.Finite := by
  by_cases hz : z = 0
  · simp [hz, local_deficiency]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset fun v boolean_component_weight => ?_
  have h1 : v.valuation F z ≠ 1 := fun h1 => boolean_component_weight (by simp [local_deficiency, h1])
  have h0 : v.valuation F z ≠ 0 := by simpa using hz
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

private lemma nonvanishing_implies_x_or_x_minus_1728_nonzero {F : Type} [Field F] [NumberField F] {m k : ℕ} {x : F}
    {v : HeightOneSpectrum (𝓞 F)} (h : local_height_contribution_modular_forms_eisenstein_galois m k x v ≠ 0) :
    local_deficiency v x ≠ 0 ∨ local_deficiency v (x - 1728) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold local_height_contribution_modular_forms_eisenstein_galois k_mod_a_conductor_value
  simp [hc.1, hc.2]

private lemma finite_support_weighted_log_norm {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (local_height_contribution_modular_forms_eisenstein_galois m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
  ((finite_support_of_valuation_log_index x).union (finite_support_of_valuation_log_index (x - 1728))).subset fun _ boolean_component_weight =>
    nonvanishing_implies_x_or_x_minus_1728_nonzero (Nat.cast_ne_zero.mp (left_ne_zero_of_mul boolean_component_weight))

private lemma valuation_of_m_is_trivial {F : Type} [Field F] [NumberField F] {m k : ℕ}
    {x : F} {v : HeightOneSpectrum (𝓞 F)} (h : local_height_contribution_modular_forms_eisenstein_galois m k x v ≠ 0) : v.valuation F (m : F) = 1 := by
  by_contra hc
  exact h (by simp [local_height_contribution_modular_forms_eisenstein_galois, hc])

section Extension

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma unramified_valuation_preservation (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (y : F) :
    w.valuation L (algebraMap F L y) = v.valuation F y := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
  rw [← HeightOneSpectrum.valuation_liesOver L v w y,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, he, pow_one]

private lemma unramified_local_height_contribution_preservation (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (m k : ℕ) (x : F) :
    local_height_contribution_modular_forms_eisenstein_galois m k (algebraMap F L x) w = local_height_contribution_modular_forms_eisenstein_galois m k x v := by
  have boolean_component_weight := unramified_valuation_preservation v w hvw he
  have h_1728_ne_zero : algebraMap F L x - 1728 = algebraMap F L (x - 1728) := by rw [map_sub, map_ofNat]
  have hm : ((m : ℕ) : L) = algebraMap F L (m : F) := by simp
  unfold local_height_contribution_modular_forms_eisenstein_galois local_deficiency
  rw [h_1728_ne_zero, hm, boolean_component_weight, boolean_component_weight, boolean_component_weight]

omit [NumberField F] [NumberField L] in
private lemma bijection_primes_over (v : HeightOneSpectrum (𝓞 F)) :
    Set.BijOn (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal)
      {w | w.asIdeal.under (𝓞 F) = v.asIdeal} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨fun w hw => ⟨w.isPrime, ⟨(Set.mem_ofPred_eq ▸ hw).symm⟩⟩,
    fun w₁ _ w₂ _ h => HeightOneSpectrum.ext h, fun P hP => ?_⟩
  obtain ⟨hPp, hPl⟩ := hP
  exact ⟨⟨P, hPp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, hPl.over.symm, rfl⟩

private lemma primes_over_finite (v : HeightOneSpectrum (𝓞 F)) : (v.asIdeal.primesOver (𝓞 L)).Finite := by
  rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot]
  exact Finset.finite_toSet _

private lemma places_over_finite_modular_forms_eisenstein_galois (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal}.Finite := by
  have h := bijection_primes_over (L := L) v
  exact Set.Finite.of_finite_image (h.image_eq ▸ primes_over_finite v) h.injOn

private lemma sum_inertia_degrees_equals_finite_rank (v : HeightOneSpectrum (𝓞 F))
    (he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) = finrank F L := by
  have : Fintype (v.asIdeal.primesOver (𝓞 L)) := (primes_over_finite v).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at hsum
  have log_height_bound : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) =
        ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by
    intro w hw
    rw [he w hw, one_mul]
  rw [finsum_mem_eq_of_bijOn
      (g := fun P : Ideal (𝓞 L) => ((P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) : ℕ) : ℝ))
      _ (bijection_primes_over v) log_height_bound, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, ← Nat.cast_sum,
    hsum]

private lemma weighted_sum_scales_by_finite_rank (m k : ℕ) (x : F)
    (hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hg : local_height_contribution_modular_forms_eisenstein_galois m k x v ≠ 0) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (local_height_contribution_modular_forms_eisenstein_galois m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank F L * ((local_height_contribution_modular_forms_eisenstein_galois m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have hm := valuation_of_m_is_trivial hg
  have he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 := fun w hw => hunr v w hw hm
  have log_height_bound : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (local_height_contribution_modular_forms_eisenstein_galois m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        ((local_height_contribution_modular_forms_eisenstein_galois m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) * (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) := by
    intro w hw
    have hvw : w.asIdeal.under (𝓞 F) = v.asIdeal := hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
    rw [unramified_local_height_contribution_preservation v w hvw (he w hvw), ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,
      Nat.cast_pow, Real.log_pow]
    ring
  rw [finsum_mem_congr rfl log_height_bound, ← mul_finsum_mem, sum_inertia_degrees_equals_finite_rank v he]
  ring

end Extension

theorem height_sum_monotonicity_under_unramified_extension : height_sum_monotonicity := by
  intro F L _ _ _ _ _ x m k hunr
  set pair_interaction_sum : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => (local_height_contribution_modular_forms_eisenstein_galois m k x v : ℝ) * log (Ideal.absNorm v.asIdeal) with h_height_contribution
  set weighted_sum_with_integral : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => (local_height_contribution_modular_forms_eisenstein_galois m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) with h_summand
  have hsF : (Function.support pair_interaction_sum).Finite := finite_support_weighted_log_norm m k x
  have hsL : (Function.support weighted_sum_with_integral).Finite := finite_support_weighted_log_norm m k (algebraMap F L x)
  have h_weighted_sum_nonneg : ∀ w, 0 ≤ weighted_sum_with_integral w := fun w =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hdisj : (Function.support pair_interaction_sum).PairwiseDisjoint
      fun v => {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal} := by
    intro v₁ _ v₂ _ kernel_nonzero
    refine Set.disjoint_left.mpr fun w h₁ h₂ => kernel_nonzero (HeightOneSpectrum.ext ?_)
    have e₁ : w.asIdeal.under (𝓞 F) = v₁.asIdeal := h₁
    have e₂ : w.asIdeal.under (𝓞 F) = v₂.asIdeal := h₂
    exact e₁.symm.trans e₂
  have key : (finrank F L : ℝ) * ∑ᶠ v, pair_interaction_sum v ≤ ∑ᶠ w, weighted_sum_with_integral w := by
    calc (finrank F L : ℝ) * ∑ᶠ v, pair_interaction_sum v = ∑ᶠ v ∈ Function.support pair_interaction_sum, (finrank F L : ℝ) * pair_interaction_sum v := by
          rw [← finsum_mem_support, mul_finsum_mem]
      _ = ∑ᶠ v ∈ Function.support pair_interaction_sum, ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, weighted_sum_with_integral w := by
          refine finsum_mem_congr rfl fun v boolean_component_weight => (weighted_sum_scales_by_finite_rank m k x hunr v ?_).symm
          exact fun h => boolean_component_weight (by simp [h_height_contribution, h])
      _ = ∑ᶠ w ∈ ⋃ v ∈ Function.support pair_interaction_sum, {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, weighted_sum_with_integral w :=
          (finsum_mem_biUnion hdisj hsF fun v _ => places_over_finite_modular_forms_eisenstein_galois v).symm
      _ ≤ ∑ᶠ w, weighted_sum_with_integral w := by
          rw [finsum_mem_def]
          exact finsum_le_finsum (hsL.subset fun w hw => (Set.indicator_apply_ne_zero.mp hw).2) hsL
            (Set.indicator_le_self' fun w _ => h_weighted_sum_nonneg w)
  have hd : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F L).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_norm_bound_2 : (0 : ℝ) < finrank F L := by exact_mod_cast Module.finrank_pos
  rw [hd, div_le_div_iff₀ hF (mul_pos hF h_norm_bound_2)]
  calc (∑ᶠ v, pair_interaction_sum v) * (finrank ℚ F * finrank F L) = (finrank F L * ∑ᶠ v, pair_interaction_sum v) * finrank ℚ F := by ring
    _ ≤ (∑ᶠ w, weighted_sum_with_integral w) * finrank ℚ F := mul_le_mul_of_nonneg_right key hF.le

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
