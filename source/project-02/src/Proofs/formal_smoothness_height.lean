import Proofs.valuation_smoothness
import Proofs.minimal_height_bound

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.uniform_measure_bound

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain smooth_proper_integral_curve

theorem implies_realizable {F : Type} [Field F] {C : smooth_proper_integral_curve F} {O : ValuationSubring F} {ν : ℕ}
    (h : exists_bounded_formally_smooth_model C O ν) : scheme_height_bound_property C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, ‹_›, t, i, fun _ => 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => Or.inl rfl⟩
  · have := (Set.encard_le_encard (s := (T : Set _)) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem realizable_value_nonneg {F : Type} [Field F] {C : smooth_proper_integral_curve F} {O : ValuationSubring F} {s : ℝ}
    (h : scheme_height_bound_property C O s) : 0 ≤ s := by
  obtain ⟨_, 𝒳, _, t, i, m, -, -, -, h⟩ := h
  simpa using h F (Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem bounds_formal_smoothness_and_integral_closure {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ genus_slope_function g s ∧ genus_slope_function g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold genus_slope_function
  split_ifs with h
  · exact ⟨by linarith, le_rfl⟩
  · have h0 : 0 < 12 * s := by linarith
    rw [sub_nonneg, div_le_iff₀ h0, sub_le_comm, le_div_iff₀ h0]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]⟩

theorem minimal_height_bound_properties_thm : minimal_height_bound_properties := fun F _ _ C l hg => by
  have : (2 : ℝ) ≤ C.genus_2 := by exact_mod_cast hg
  have b : ∀ x ∈ insert (2 * C.genus_2 - 2 : ℝ)
      (genus_slope_function C.genus_2 '' {s | scheme_height_bound_property C (l.valuation F).valuationSubring s}), 0 ≤ x := by
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    exacts [by linarith, (bounds_formal_smoothness_and_integral_closure hg (realizable_value_nonneg hs)).1]
  have h1 : minimal_height_bound C l ≤ (2 * C.genus_2 - 2 : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    exact csInf_le ⟨0, b⟩ (Or.inl rfl)
  have h2 : ∀ s, scheme_height_bound_property C (l.valuation F).valuationSubring s → minimal_height_bound C l ≤ genus_slope_function C.genus_2 s := fun s hs =>
    csInf_le ⟨0, b⟩ (Or.inr ⟨s, hs, rfl⟩)
  refine ⟨Real.sInf_nonneg b, ?_, h2⟩
  obtain t | ⟨ν, hν, t⟩ := generalized_permanent_either_attained_or_zero C l
  · rwa [threshold_power, t, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
  · rw [show threshold_power C l = min (2 * C.genus_2 - 2) (3 * ν) by
      rw [threshold_power, t, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat], Nat.cast_min]
    exact le_min h1 ((h2 ν (implies_realizable hν)).trans (by exact_mod_cast (bounds_formal_smoothness_and_integral_closure hg ν.cast_nonneg).2))

theorem height_bound_with_error_thm (f : finiteness_and_characterization_property) (h : counting_bound_height_one_spectrum_scheme_height_bounds) : height_bound_with_error_scheme_height_bounds := fun g d ε hg hε => by
  obtain ⟨A, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  refine ⟨A, fun F _ _ C hd e => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.genus_2 - 2 : ℝ) (genus_slope_function C.genus_2 '' {s | scheme_height_bound_property C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < minimal_height_bound C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (minimal_height_bound C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | count_in_N C l ≠ 0}, _ + _
  linarith

end bounded_height_framework.scheme_height_bounds.uniform_measure_bound
