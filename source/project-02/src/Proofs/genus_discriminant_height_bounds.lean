import Proofs.genus_asymptotic_bounds
import Proofs.formal_smoothness_height

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain smooth_proper_integral_curve

variable {F : Type} [Field F] [NumberField F] {C : smooth_proper_integral_curve F}

theorem mono {h h' : ℝ} (H : height_sum_bound_scheme_height_bounds C h) (e : h ≤ h') : height_sum_bound_scheme_height_bounds C h' :=
  fun E _ _ _ C' p S n hp hS => (H E C' p S n hp hS).trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))

theorem affine_ratio_map (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem ratio_mod_p {g : ℕ} (hg : 2 ≤ g) : ∃ c : ℝ, (2 * g + 1) / (g - 1) = c ∧ 0 < c ∧ c ≤ 5 ∧ c * (g - 1) = 2 * g + 1 := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h : (0 : ℝ) < g - 1 := by linarith
  exact ⟨_, rfl, by positivity, by rw [div_le_iff₀ h]; linarith, div_mul_cancel₀ _ h.ne'⟩

theorem both {p q r : ℕ → ∀ (F : Type) [Field F] [NumberField F], smooth_proper_integral_curve F → ℝ → ℝ → Prop} (hp : asymptotic_conjecture_framework p)
    (hq : asymptotic_conjecture_framework q) (h : ∀ g, 2 ≤ g → ∃ u > (0 : ℝ), ∃ v > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F]
      (C : smooth_proper_integral_curve F) N e e', p g F C N e → q g F C N e' → r g F C N (u * e + v * e')) : asymptotic_conjecture_framework r := by
  intro g d ε hg hε
  obtain ⟨u, u0, v, v0, h⟩ := h g hg
  obtain ⟨A, hA⟩ := hp g d (ε / (2 * u)) hg (by positivity)
  obtain ⟨B, hB⟩ := hq g d (ε / (2 * v)) hg (by positivity)
  refine ⟨u * A + v * B, fun F _ _ C S N hd hC hS hN => ?_⟩
  convert h F C N _ _ (hA F C S N hd hC hS hN) (hB F C S N hd hC hS hN) using 1
  field_simp
  ring

theorem digit_value (hD : counting_bound_height_one_spectrum_scheme_height_bounds) :
    asymptotic_conjecture_framework fun g _ _ _ C N e => frame_degree C 2 - frame_degree C 1 ≤ (2 * g - 2) * N + e := fun g d ε hg hε => by
  obtain ⟨B, hB⟩ := hD g d 2 ε hg le_rfl hε
  refine ⟨B, fun F _ _ C S N hd hC hS hN => ?_⟩
  have h1 := hB F C S (fun _ => 2 * g - 2) hd hC hS fun _ _ => Or.inl le_rfl
  rw [← Finset.mul_sum, ← mul_add, ← hN] at h1
  push_cast at h1
  linarith

theorem genus_bound_with_log_discriminant (hE : height_bound_with_error_scheme_height_bounds) (f : finiteness_and_characterization_property) : asymptotic_conjecture_framework fun g F _ _ C _ e => frame_degree C 2 - frame_degree C 1 ≤
    (2 * g - 2) * Real.log |(discr F : ℝ)| +
      ∑ᶠ (l) (_ : count_in_N C l ≠ 0), minimal_height_bound C l * Real.log (Ideal.absNorm l.asIdeal) + e := fun g d ε hg hε => by
  obtain ⟨B, hB⟩ := hE g d ε hg hε
  refine ⟨B, fun F _ _ C S N hd hC hS hN => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  have h1 := hB F C hd hC
  change _ ≤ _ + ∑ᶠ l ∈ {l | count_in_N C l ≠ 0}, _ + _ at h1 ⊢
  rw [finsum_mem_eq_finite_toFinset_sum _ f1] at h1 ⊢
  simp only [add_mul _ ε, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 : ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by_contra fun h => f1.mem_toFinset.1 hl ((f2 l).2 (hS l h)))
      fun _ _ _ => Real.log_natCast_nonneg _
  rw [hN]
  linarith [mul_le_mul_of_nonneg_left h2 hε.le]

theorem scaled_genus_bound_result (hL : genus_bound_with_ratios) (hD : counting_bound_height_one_spectrum_scheme_height_bounds) : genus_bound_scaled_by_N := both hL (digit_value hD) fun g hg => by
  obtain ⟨c, e, c0, -, c1⟩ := ratio_mod_p hg
  refine ⟨1, one_pos, c, c0, fun F _ _ C N _ _ h1 h2 => mono h1 ?_⟩
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h2 c0.le, congrArg (· * N) c1]

theorem discriminant_prime_sum_genus_bound (hL : genus_bound_with_ratios) (hE : height_bound_with_error_scheme_height_bounds) (f : finiteness_and_characterization_property) : genus_bound_discriminant_plus_prime_sum :=
  both hL (genus_bound_with_log_discriminant hE f) fun g hg => by
    obtain ⟨c, e, c0, -, c1⟩ := ratio_mod_p hg
    refine ⟨1, one_pos, c, c0, fun F _ _ C N _ _ h1 h2 => mono h1 ?_⟩
    rw [e]
    linarith [mul_le_mul_of_nonneg_left h2 c0.le, congrArg (· * Real.log |(discr F : ℝ)|) c1]

theorem linear_chaining_inequality {g : ℝ} (hg : 2 ≤ g) {x y D T e e' : ℝ} (h1 : 4 * (g - 1) * x ≤ g * y + e)
    (h2 : y ≤ (2 * g - 2) * D + T + e') :
    x ≤ g / 2 * D + g / (4 * (g - 1)) * T + (1 / (4 * (g - 1)) * e + g / (4 * (g - 1)) * e') := by
  have h : 0 < 4 * (g - 1) := by linarith
  have h' : g - 1 ≠ 0 := by linarith
  refine le_of_mul_le_mul_left
    (h1.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h2 (by linarith)) e).trans_eq ?_)) h
  field_simp
  ring

theorem genus_bound_half_N_conclusion (hL : genus_bound_linear) (hD : counting_bound_height_one_spectrum_scheme_height_bounds) : genus_bound_half_N := both hL (digit_value hD) fun g hg => by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h : (0 : ℝ) < g - 1 := by linarith
  refine ⟨1 / (4 * (g - 1)), by positivity, g / (4 * (g - 1)), by positivity, fun F _ _ C N _ _ h1 h2 => ?_⟩
  simpa only [mul_zero, add_zero] using linear_chaining_inequality g2 (T := 0) h1 (by rwa [add_zero])

theorem genus_bound_discriminant_half_conclusion (hL : genus_bound_linear) (hE : height_bound_with_error_scheme_height_bounds) (f : finiteness_and_characterization_property) : genus_bound_discriminant_half :=
  both hL (genus_bound_with_log_discriminant hE f) fun g hg => by
    have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    have h : (0 : ℝ) < g - 1 := by linarith
    exact ⟨_, by positivity, _, by positivity, fun F _ _ C N _ _ h1 h2 => linear_chaining_inequality g2 h1 h2⟩

omit [NumberField F] in
theorem valuation_subring_implication_main_arithmetic_geometry_results {O : ValuationSubring F} (h : scheme_height_bound_property C O 0) : exists_bounded_formally_smooth_model C O 0 := by
  obtain ⟨ν, 𝒳, _, t, i, m, h, hm, -, hT⟩ := h
  refine ⟨𝒳, _, t, i, h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k _ o => ?_⟩
  rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro p hp
  have := hT k o {p} (by simpa using hp)
  rw [Finset.sum_singleton] at this
  exact this.not_gt (one_div_pos.2 (Nat.cast_pos.2 (hm _)))

omit [NumberField F] in
theorem self : smooth_proper_integral_curve.scheme_pullback_condition (𝟙 C.X) := by
  have e : Spec.map (CommRingCat.ofHom (algebraMap F F)) = 𝟙 _ := Spec.map_id _
  unfold smooth_proper_integral_curve.scheme_pullback_condition
  rw [e]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem curve_existence_from_height_condition_via_L_E_S (hL : genus_bound_discriminant_plus_prime_sum) (f : finiteness_and_characterization_property) (hS : finite_classification) : curve_existence_from_height_condition := by
  intro F _ _ g η hg hη
  obtain ⟨c, e, c0, -, c1⟩ := ratio_mod_p hg
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have g1 : (0 : ℝ) < g - 1 := by linarith
  obtain ⟨ε, ε0, rfl⟩ : ∃ ε > (0 : ℝ), η = (g - 1) * (2 * ε) := ⟨η / (2 * (g - 1)), by positivity, by field_simp⟩
  obtain ⟨A, hA⟩ := hL g (finrank ℚ F) ε hg ε0
  set D := Real.log |(discr F : ℝ)|
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (((4 * g + 2 + ε) * D + A) / ε))
  have fin : {l : HeightOneSpectrum (𝓞 F) | Ideal.absNorm l.asIdeal ≤ M}.Finite :=
    (Ideal.finite_setOf_absNorm_le M).preimage fun _ _ _ _ h => HeightOneSpectrum.ext h
  obtain ⟨n, T, hT⟩ := hS F fin.toFinset g hg
  refine ⟨n, T, fun C hC hν => hT C hC fun l hl => (f F C).2 l |>.1 (by_contra fun hb => hl ?_)⟩
  obtain ⟨f1, f2⟩ := f F C
  choose! k h1 h2 using hν
  have good : C.good_outside_finset f1.toFinset := fun l hl => (f2 l).1 (by simpa using hl)
  have a1 := hA F C _ _ le_rfl hC good rfl F C (𝟙 _) f1.toFinset k self fun l hl => h1 l (f1.mem_toFinset.1 hl)
  change _ ≤ _ * (_ + _ * ∑ᶠ l ∈ {l | count_in_N C l ≠ 0}, _ + _) at a1
  rw [finsum_mem_eq_finite_toFinset_sum _ f1, e, finrank_self, Nat.cast_one, one_mul] at a1
  have a3 : 2 * ε * ∑ l ∈ f1.toFinset, Real.log (Ideal.absNorm l.asIdeal) + c * ∑ l ∈ f1.toFinset,
      minimal_height_bound C l * Real.log (Ideal.absNorm l.asIdeal) ≤ ∑ l ∈ f1.toFinset, k l * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left ?_ g1) (Real.log_natCast_nonneg _)
    linarith [h2 l (f1.mem_toFinset.1 hl), congrArg (· * minimal_height_bound C l) c1]
  have a_le_t_minus_invR_times_J_with_Q := Finset.single_le_sum (f := fun l : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm l.asIdeal))
    (fun _ _ => Real.log_natCast_nonneg _) (f1.mem_toFinset.2 hb)
  rw [fin.mem_toFinset, Set.mem_setOf, ← Nat.cast_le (α := ℝ)]
  refine (Real.le_exp_of_log_le (a_le_t_minus_invR_times_J_with_Q.trans ?_)).trans hM
  rw [le_div_iff₀ ε0]
  linarith

theorem curve_existence_from_height_to_rational_height (hD : curve_existence_from_height_condition) : curve_existence_rational_height_condition := by
  intro F _ _ g m hg hm
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => by simp [h] at hm)
  have eta_pos : (0 : ℝ) < (g - 1) * m - (2 * g + 1) * 3 / m := by
    have := (Nat.cast_lt (α := ℝ)).2 hm
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at this
    rw [sub_pos, div_lt_iff₀ m0]
    linarith
  obtain ⟨n, T, hT⟩ := hD F g _ hg eta_pos
  refine ⟨n, T, fun C hC hν => hT C hC fun l hl => ?_⟩
  obtain ⟨ν, h1, h2⟩ := hν l hl
  have nu_nonzero_parabolic : (1 : ℝ) ≤ ν := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hl
    (le_antisymm (iInf₂_le 0 (valuation_subring_implication_main_arithmetic_geometry_results (by simpa [h] using h1))) bot_le))
  have a1 := ((uniform_measure_bound.minimal_height_bound_properties_thm F C l (hC ▸ hg)).2.2 _ h1).trans (uniform_measure_bound.bounds_formal_smoothness_and_integral_closure (hC ▸ hg) (by positivity)).2
  have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
  have a3 := mul_le_mul_of_nonneg_left nu_nonzero_parabolic eta_pos.le
  refine ⟨_, h2, ?_⟩
  rw [div_eq_mul_inv] at a2 a3 ⊢
  push_cast
  linarith

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results
