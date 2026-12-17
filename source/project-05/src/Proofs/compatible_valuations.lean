module
public import Proofs.galois_height_averaging
public import Proofs.padic_valuation_agreement

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.product_absolute_values_2
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]

def is_upper_bound_valuation (σ : F →ₐ[ℚ] L) (w : well_typed_assignment L) (P : well_typed_assignment F) : Prop :=
  ∃ e : ℕ, e ≠ 0 ∧ ∀ y, P.valuation F y ^ e = w.valuation L (σ y)

theorem exists_valuation_compatible (σ : F →ₐ[ℚ] L) (w : well_typed_assignment L) : ∃ P : well_typed_assignment F, is_upper_bound_valuation σ w P := by
  letI : Algebra F L := σ.toRingHom.toAlgebra
  haveI : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  exact ⟨w.under (𝓞 F), _,
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal (w.under (𝓞 F)).ne_bot,
    fun y => HeightOneSpectrum.valuation_liesOver L (w.under (𝓞 F)) w y⟩

theorem over_iff_prime_val_lt_one {w : well_typed_assignment L} {q : ℕ} : Over w q ↔ q.Prime ∧ w.valuation L (q : L) < 1 := by
  rw [Over, ← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]

variable {σ : F →ₐ[ℚ] L} {w : well_typed_assignment L} {P : well_typed_assignment F} {q : ℕ}

theorem is_upper_bound_valuation.compatible_val_lt_one_iff (h : is_upper_bound_valuation σ w P) (y : F) : P.valuation F y < 1 ↔ w.valuation L (σ y) < 1 := by
  obtain ⟨e, he, h⟩ := h
  rw [← h, pow_lt_one_iff_of_nonneg zero_le' he]

theorem is_upper_bound_valuation.compatible_val_eq_one_iff (h : is_upper_bound_valuation σ w P) (y : F) : P.valuation F y = 1 ↔ w.valuation L (σ y) = 1 := by
  obtain ⟨e, he, h⟩ := h
  rw [← h, pow_eq_one_iff_of_nonneg zero_le' he]

theorem is_upper_bound_valuation.over (h : is_upper_bound_valuation σ w P) (hw : Over w q) : Over P q := by
  rw [over_iff_prime_val_lt_one] at hw ⊢
  exact ⟨hw.1, (h.compatible_val_lt_one_iff _).2 (by rw [map_natCast]; exact hw.2)⟩

theorem is_upper_bound_valuation.compatible_valuation_order_eq (h : is_upper_bound_valuation σ w P) (q : ℕ) (y : F) : normalized_valuation_ratio_core_diophantine_approximation P q y = normalized_valuation_ratio_core_diophantine_approximation w q (σ y) := by
  obtain ⟨e, he, h⟩ := h
  have key : ∀ z, (to_fin_conversion w (σ z) : ℝ) = e * to_fin_conversion P z := fun z => by
    rw [to_fin_conversion, to_fin_conversion, ← h, WithZero.log_pow]
    simp
  have hq := key q
  rw [map_natCast] at hq
  rw [normalized_valuation_ratio_core_diophantine_approximation, normalized_valuation_ratio_core_diophantine_approximation, key, hq, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 he)]

theorem over_prime_positive_valuation (hw : Over w q) : 0 < to_fin_conversion w (q : L) := by
  have h0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have := (WithZero.log_lt_log h0 one_ne_zero).2 (over_iff_prime_val_lt_one.1 hw).2
  rw [WithZero.log_one] at this
  rw [to_fin_conversion]
  omega

theorem val_eq_one_implies_order_zero {y : L} (hy : w.valuation L y = 1) : normalized_valuation_ratio_core_diophantine_approximation w q y = 0 := by
  simp [normalized_valuation_ratio_core_diophantine_approximation, to_fin_conversion, hy]

theorem over_nat_val_eq_padic (hw : Over w q) {m : ℕ} (hm : m ≠ 0) : normalized_valuation_ratio_core_diophantine_approximation w q (m : L) = padicValNat q m := by
  have h0 : (to_fin_conversion w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (over_prime_positive_valuation hw).ne'
  rw [normalized_valuation_ratio_core_diophantine_approximation, div_eq_iff h0, to_fin_conversion, to_fin_conversion, Loc.valuation_of_nat_via_padic hw hm, WithZero.log_pow]
  simp

theorem exists_over_prime (hq : q.Prime) : ∃ w : well_typed_assignment L, Over w q := by
  by_contra hno
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have hle : ∀ w : well_typed_assignment L, w.valuation L (q : L)⁻¹ ≤ 1 := fun w => by
    have h1 : ¬ w.valuation L (q : L) < 1 := fun h => hno ⟨w, over_iff_prime_val_lt_one.2 ⟨hq, h⟩⟩
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 h1)
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L _ hle
  have hint : IsIntegral ℤ (algebraMap ℚ L (q : ℚ)⁻¹) := by
    rw [map_inv₀, map_natCast, ← hz]
    exact z.isIntegral_coe
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 hint)
  have integral_valued_implies_bounded_denominator : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have : (q : ℤ) * a = 1 := by
    have h : (q : ℚ) * (a : ℚ) = 1 := by
      rw [show (a : ℚ) = (q : ℚ)⁻¹ from ha, mul_inv_cancel₀ integral_valued_implies_bounded_denominator]
    exact_mod_cast h
  have h2 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg q) this
  exact hq.ne_one (by exact_mod_cast h2)

theorem primes_with_nonunit_val_finite {y : L} (hy : y ≠ 0) :
    {q : Nat.Primes | ∃ w : well_typed_assignment L, Over w q ∧ w.valuation L y ≠ 1}.Finite := by
  have hfin := (HeightOneSpectrum.Support.finite (𝓞 L) y).union (HeightOneSpectrum.Support.finite (𝓞 L) y⁻¹)
  refine (hfin.biUnion (t := fun w => {q : Nat.Primes | Over w q}) fun w _ => Set.Subsingleton.finite ?_).subset ?_
  · intro q hq q' hq'
    by_contra kernel_nonzero
    have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => kernel_nonzero (Subtype.ext h)
    exact (over_iff_prime_val_lt_one.1 hq').2.ne (Loc.valuation_coprime_eq_one hq hc)
  · rintro q ⟨w, hw, h1⟩
    refine Set.mem_biUnion (x := w) ?_ hw
    have h0 : 0 < w.valuation L y := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
    rcases lt_or_gt_of_ne h1 with h | h
    · refine Or.inr ?_
      change 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ h0).2 h
    · exact Or.inl h

theorem root_of_unity_fixed_by_automorphism {γ : L ≃ₐ[ℚ] L} {ζ : L} {N : ℕ} (hw : Over w q) (hc : Nat.Coprime q N) (hN : N ≠ 0)
    (hζ : ζ ^ N = 1) (hγ : valuation_approximately_fixed w γ) : γ ζ = ζ := by
  have h1 : w.valuation L ζ = 1 := (pow_eq_one_iff_of_nonneg zero_le' hN).1 (by rw [← map_pow, hζ, map_one])
  have h0 : ζ ≠ 0 := by
    rintro rfl
    simp at h1
  by_contra kernel_nonzero
  set μ := γ ζ / ζ with hμ
  have h_log_house_bound_27 : μ ^ N = 1 := by rw [hμ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hμ1 : μ - 1 ≠ 0 := fun h => kernel_nonzero ((div_eq_one_iff_eq h0).1 (sub_eq_zero.1 h))
  have boolean_component_weight : w.valuation L μ = 1 := (pow_eq_one_iff_of_nonneg zero_le' hN).1 (by rw [← map_pow, h_log_house_bound_27, map_one])
  have hlt : w.valuation L (μ - 1) < 1 := by
    have := hγ ζ h1.le
    rwa [show γ ζ - ζ = (μ - 1) * ζ by rw [hμ]; field_simp, map_mul, h1, mul_one] at this
  have house_pow_le_pow_house : ∀ j : ℕ, w.valuation L (1 - μ ^ j) < 1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 1 - μ ^ (j + 1) = μ * (1 - μ ^ j) - (μ - 1) by ring]
      exact Valuation.map_sub_lt _ (by rwa [map_mul, boolean_component_weight, one_mul]) hlt
  have hsum : ∑ j ∈ Finset.range N, μ ^ j = 0 :=
    (mul_eq_zero.1 ((geom_sum_mul μ N).trans (by rw [h_log_house_bound_27, sub_self]))).resolve_right hμ1
  have hN' : (N : L) = ∑ j ∈ Finset.range N, (1 - μ ^ j) := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have := Valuation.map_sum_lt (w.valuation L) (s := Finset.range N) one_ne_zero fun j _ => house_pow_le_pow_house j
  rw [← hN', Loc.valuation_coprime_eq_one hw hc] at this
  exact lt_irrefl _ this

theorem val_expression_formula (v : L → ℝ) (y : L) : truncated_valuation_sum v y = v y + max (v (1 - y)) 0 := by
  rw [truncated_valuation_sum]
  rcases le_total (v y) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

theorem exists_absolute_value_proportional_to_order (hw : Over w q) :
    ∃ (index_map_fin2_to_fin7 : AbsoluteValue L ℝ) (c : ℝ), Real.log 2 ≤ c ∧ ∀ y, -Real.log (index_map_fin2_to_fin7 y) = c * normalized_valuation_ratio_core_diophantine_approximation w q y := by
  have hb : (1 : NNReal) < 2 := one_lt_two
  have he : (1 : ℝ) ≤ to_fin_conversion w (q : L) := by exact_mod_cast over_prime_positive_valuation hw
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨w.adicAbv hb, to_fin_conversion w (q : L) * Real.log 2, by nlinarith, fun y => ?_⟩
  have he0 : (to_fin_conversion w (q : L) : ℝ) ≠ 0 := by linarith
  rcases eq_or_ne y 0 with rfl | hy
  · simp [normalized_valuation_ratio_core_diophantine_approximation, to_fin_conversion]
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have : w.adicAbv hb y = (2 : ℝ) ^ WithZero.log (w.valuation L y) := by
    change ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (w.valuation L y) : NNReal) : ℝ) = _
    rw [WithZeroMulInt.toNNReal_neg_apply _ h0, WithZero.toAdd_unzero_eq_log]
    simp
  rw [this, Real.log_zpow, normalized_valuation_ratio_core_diophantine_approximation]
  field_simp
  simp [to_fin_conversion]

open Classical in
def total_cost_group_permutation_cost_bounds (P : well_typed_assignment F) (q : ℕ) (x₀ : F) : ℝ :=
  if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (to_fin_conversion P (q : F) : ℝ) else 1

theorem valuation_correction_factor_nonneg_compatible_valuations_and_height_bounds (hP : Over P q) (x₀ : F) : 0 ≤ total_cost_group_permutation_cost_bounds P q x₀ := by
  have he : (1 : ℝ) ≤ to_fin_conversion P (q : F) := by exact_mod_cast over_prime_positive_valuation hP
  rw [total_cost_group_permutation_cost_bounds]
  split_ifs
  · rw [sub_nonneg, div_le_one (by linarith)]
    exact he
  · exact zero_le_one

theorem galois_finrank_le_galois_group_card [IsGalois ℚ L] (σ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤ Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := σ.toLinearMap) σ.toRingHom.injective

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.product_absolute_values_2
