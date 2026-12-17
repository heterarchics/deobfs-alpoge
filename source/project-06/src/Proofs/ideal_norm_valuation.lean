module
public import Proofs.residue_char_valuation
public import Proofs.valuation_ramification_sum
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds Real NumberField IsDedekindDomain Module
open scoped Classical

namespace modular_forms_core.F
noncomputable section

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem log_norm_ideal_factorization {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) : ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    (multiplicity w.asIdeal I : ℝ) * log (Ideal.absNorm w.asIdeal) = log (Ideal.absNorm I) := by
  have hf := finite_multiplicity_height_one hI
  have h2 := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  rw [finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw] at h2
  have h3 := congrArg (fun J => log (Ideal.absNorm J : ℕ)) h2
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] at h3
  rw [log_prod fun w _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))] at h3
  simp only [log_pow] at h3
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun w hw => by
    simp only [Set.Finite.coe_toFinset]
    intro h
    simp [h] at hw, h3]

theorem abs_norm_principal_ideal_valuation_ideal_factorization_2 (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 L)}) = n ^ finrank ℚ L := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 L)), Algebra.norm_algebraMap,
    RingOfIntegers.rank]
  simp

theorem residue_char_height_one_lower_bound : 1 ≤ residue_char_at_height_one w := by
  have n : w.valuation L (frobenius_power_apply w : L) ≠ 0 := by simp [(residue_char_prime w).ne_zero]
  have h := valuation_of_char_lt_one w
  rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [residue_char_at_height_one, valuation_log_at]
  change 1 ≤ -WithZero.log (w.valuation L (frobenius_power_apply w : L))
  omega

theorem residue_char_le_finite_rank : residue_char_at_height_one w ≤ finrank ℚ L := by
  rw [ramification_index_eq_multiplicity, Nat.cast_le, ← Nat.pow_dvd_pow_iff_le_right (residue_char_prime w).one_lt, ← abs_norm_principal_ideal_valuation_ideal_factorization_2]
  refine (pow_dvd_pow_of_dvd ((mem_ideal_iff_dvd_char w _).1 (Ideal.absNorm_mem _)) _).trans ?_
  rw [← map_pow]
  exact map_dvd _ (pow_multiplicity_dvd _ _)

theorem sum_valuation_log_prime {l : ℕ} (hl : l.Prime) :
    weighted_log_norm_sum_modular_forms_core (fun w : HeightOneSpectrum (𝓞 L) => if valuation_log_at w (l : L) = 0 then 0 else residue_char_at_height_one w) = log l := by
  have relative_measure_of_cell_submodule : (l : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have d : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h := log_norm_ideal_factorization (Ideal.span_singleton_eq_bot.not.2 relative_measure_of_cell_submodule)
  rw [abs_norm_principal_ideal_valuation_ideal_factorization_2, Nat.cast_pow, log_pow] at h
  rw [weighted_log_norm_sum_modular_forms_core, div_eq_iff d, mul_comm (log l), ← h]
  refine finsum_congr fun w => ?_
  congr 1
  have e := degree_at_finite_is_root_multiplicity w relative_measure_of_cell_submodule
  rw [map_natCast] at e
  split_ifs with c
  · exact_mod_cast c.symm.trans e
  · have : frobenius_power_apply w = l := by
      refine (Nat.prime_dvd_prime_iff_eq (residue_char_prime w) hl).1 ((mem_ideal_iff_dvd_char w l).1 ?_)
      by_contra n
      have := valuation_eq_one_of_not_mem w n
      rw [map_natCast] at this
      simp [valuation_log_at, this] at c
    rw [ramification_index_eq_multiplicity, this]
    simp

variable {K : Type} [Field K] [NumberField K] [Algebra K L]

theorem valuation_sum_invariance_under_extension {u : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K)} (hu : ∀ w, lies_over_height_one w (u w))
    {g : HeightOneSpectrum (𝓞 K) → ℝ} (hg : g.support.Finite) :
    weighted_log_norm_sum_modular_forms_core (fun w => ramification_index_of_height_one (F := K) w * g (u w)) = weighted_log_norm_sum_modular_forms_core g := by
  have : FiniteDimensional K L := Module.Finite.right ℚ K L
  have iff (w v) : lies_over_height_one w v ↔ u w = v :=
    ⟨fun h => HeightOneSpectrum.ext ((hu w).symm.trans h), fun h => h ▸ hu w⟩
  have h (v : HeightOneSpectrum (𝓞 K)) := height_one_spectrum_degree_sum_formula (L := L) {v} (Set.finite_singleton v)
  simp only [Set.mem_singleton_iff, exists_eq_left, finsum_eq_if, iff] at h
  have e (w) : ramification_index_of_height_one (F := K) w * g (u w) * log (Ideal.absNorm w.asIdeal) = ∑ v ∈ hg.toFinset,
      g v * if u w = v then (ramification_index_of_height_one (F := K) w : ℝ) * log (Ideal.absNorm w.asIdeal) else 0 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
    split_ifs with c
    · ring
    · have : g (u w) = 0 := by simpa using c
      simp [this]
  rw [weighted_log_norm_sum_modular_forms_core, weighted_log_norm_sum_modular_forms_core, finsum_congr e, finsum_sum_comm, finsum_eq_sum_of_support_subset _ (s := hg.toFinset)
    (by simpa using Function.support_mul_subset_left _ _), Finset.sum_div, Finset.sum_div]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_finsum, mul_div_assoc, h, finsum_eq_single _ v fun x hx => if_neg hx, if_pos rfl, mul_div_assoc]
  · intro v _
    refine (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))) ?_).subset fun w hw => ?_
    · exact (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).not.2 v.ne_bot
    · have : u w = v := by
        by_contra c
        simp [c] at hw
      exact (divisibility_map_iff_under w K _).2 (dvd_of_eq ((iff w v).2 this))

theorem weighted_sum_preserved_under_algebra_map (p : ℕ) (j : K) : binomial_poly_def p (algebraMap K L j) = binomial_poly_def p j := by
  have hu : ∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 K), lies_over_height_one w v := fun w =>
    have := w.isPrime
    ⟨⟨w.asIdeal.comap (algebraMap _ _), inferInstance, mt Ideal.eq_bot_of_under_eq_bot w.ne_bot⟩, rfl⟩
  choose u hu using hu
  rw [binomial_poly_def, binomial_poly_def, ← valuation_sum_invariance_under_extension hu]
  · congr 1
    funext w
    have o := valuation_compatibility_algebra_map (hu w)
    have r : frobenius_power_apply w = frobenius_power_apply (u w) := by
      refine (Nat.prime_dvd_prime_iff_eq (residue_char_prime w) (residue_char_prime _)).1 ((mem_ideal_iff_dvd_char w _).1 ?_)
      have := (mem_ideal_iff_dvd_char (u w) _).2 dvd_rfl
      rwa [← hu w, Ideal.mem_comap, map_natCast] at this
    have e : residue_char_at_height_one w = ramification_index_of_height_one (F := K) w * residue_char_at_height_one (u w) := by
      rw [residue_char_at_height_one, residue_char_at_height_one, ← o, map_natCast]
      exact congrArg (fun n : ℕ => valuation_log_at w (n : L)) r
    have e0 : (0 : ℤ) < ramification_index_of_height_one (F := K) w := by
      refine (Nat.cast_nonneg _).lt_of_ne fun h => ?_
      have := residue_char_height_one_lower_bound w
      rw [e, ← h] at this
      simp at this
    have a : (6 * p : L) = algebraMap K L (6 * p) := by simp [map_ofNat]
    rw [a, o, o, e, mul_ite, mul_zero]
    push_cast
    refine if_congr (and_congr ⟨fun h => ?_, fun h => ?_⟩ (mul_eq_zero_iff_left e0.ne')) rfl rfl <;> nlinarith
  · refine (HeightOneSpectrum.Support.finite (𝓞 K) j).subset fun v boolean_component_weight => ?_
    have h : valuation_log_at v j < 0 := by
      by_contra c
      simp [c] at boolean_component_weight
    have n : v.valuation K j ≠ 0 := fun n ↦ by simp [valuation_log_at, n] at h
    change 1 < v.valuation K j
    rw [← WithZero.exp_log n, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    simpa [valuation_log_at] using h

theorem valuation_subring_existence_valuation_ideal_factorization_2 (ι : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1) := by
  let V := (w.valuation L).valuationSubring
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp V.subtype)
  have a (x) : ι x ∈ O ↔ w.valuation L x ≤ 1 := by
    refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
    rcases V.mem_or_inv_mem x with m | m
    · exact m
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    obtain ⟨y, hy⟩ := (loc.map_nonunit ⟨_, m⟩ (IsUnit.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext (by
      simp [x0])))).exists_right_inv
    have : x⁻¹ * y = 1 := congrArg Subtype.val hy
    rw [(inv_mul_eq_one₀ x0).1 this]
    exact y.2
  have e : (O.valuation.comap ι).IsEquiv (w.valuation L) :=
    Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ (O.valuation_le_one_iff _).trans (a x)
  exact ⟨O, fun x => ⟨a x, O.mem_nonunits_iff.trans e.lt_one_iff_lt_one⟩⟩

theorem scale_factor : ultrafilter_approximation := fun _ _ _ => ⟨fun w => ⟨residue_char_height_one_lower_bound w, residue_char_le_finite_rank w⟩, fun _ => sum_valuation_log_prime,
  fun _ _ _ f p j => letI := f.toAlgebra; weighted_sum_preserved_under_algebra_map p j, fun ι w => valuation_subring_existence_valuation_ideal_factorization_2 w ι⟩

end
end modular_forms_core.F
