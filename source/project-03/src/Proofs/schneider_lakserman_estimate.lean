module
public import Proofs.frame_integrality_submodule
public import Proofs.finite_place_height_bound_3

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem avoid_height_one_prime {c : 𝓞 F} (hc : c ≠ 0) (l : HeightOneSpectrum (𝓞 F)) :
    ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ ∀ l' : HeightOneSpectrum (𝓞 F), l' ≠ l →
      l'.valuation F (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F c) ≤ 1 := by
  classical
  have hI : Ideal.span {c} ≠ ⊥ := by simpa using hc
  obtain ⟨Q, hQ, mat_vec_eq_delta⟩ := Ideal.eq_prime_pow_mul_coprime hI l.asIdeal
  have hQl : ¬ Q ≤ l.asIdeal := fun h => l.isMaximal.ne_top (by rwa [sup_eq_left.mpr h] at hQ)
  obtain ⟨a, h_log_deriv, implies_hecke_eigenvec_and_sl2_triple_3⟩ := SetLike.not_le_iff_exists.mp hQl
  refine ⟨a, implies_hecke_eigenvec_and_sl2_triple_3, fun l' hl' => ?_⟩
  have hle : ¬ l.asIdeal ^ Multiset.count l.asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c})) ≤ l'.asIdeal := fun h =>
    hl' (HeightOneSpectrum.ext (l.isMaximal.eq_of_le l'.isPrime.ne_top (l'.isPrime.le_of_pow_le h)).symm)
  obtain ⟨p, hpe, h_main_result_11⟩ := SetLike.not_le_iff_exists.mp hle
  obtain ⟨d, hd⟩ : c ∣ a * p := by
    rw [← Ideal.mem_span_singleton, mat_vec_eq_delta, mul_comm a]
    exact Ideal.mul_mem_mul hpe h_log_deriv
  have hc' : l'.valuation F (algebraMap (𝓞 F) F c) ≠ 0 := by simpa using hc
  have hp : l'.valuation F (algebraMap (𝓞 F) F p) = 1 := (l'.valuation_eq_one_iff_notMem).mpr h_main_result_11
  have boolean_component_weight := congrArg (fun x => l'.valuation F (algebraMap (𝓞 F) F x)) hd
  simp only [map_mul, hp, mul_one] at boolean_component_weight
  rw [map_div₀, boolean_component_weight, mul_div_cancel_left₀ _ hc']
  exact l'.valuation_le_one d

theorem clear_denominator_in_intersection (A : HeightOneSpectrum (𝓞 F) → Submodule (𝓞 F) K)
    (hA : ∀ l (c : F), l.valuation F c ≤ 1 → ∀ s ∈ A l, c • s ∈ A l) {l : HeightOneSpectrum (𝓞 F)} {s : K}
    (hs : s ∈ A l) {c : 𝓞 F} (hc : c ≠ 0) (hcs : c • s ∈ ⨅ l, A l) :
    ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ a • s ∈ ⨅ l, A l := by
  obtain ⟨a, implies_hecke_eigenvec_and_sl2_triple_3, ha⟩ := avoid_height_one_prime hc l
  refine ⟨a, implies_hecke_eigenvec_and_sl2_triple_3, (Submodule.mem_iInf _).mpr fun l' => ?_⟩
  rw [← algebraMap_smul F a s]
  by_cases hl' : l' = l
  · subst hl'
    exact hA _ _ (l'.valuation_le_one a) s hs
  · have hc' : algebraMap (𝓞 F) F c ≠ 0 := by simpa using hc
    rw [← div_mul_cancel₀ (algebraMap (𝓞 F) F a) hc', mul_smul, algebraMap_smul]
    exact hA _ _ (ha l' hl') _ ((Submodule.mem_iInf _).mp hcs l')

private theorem radical_ideal_power_in_span {x y : WithZero (Multiplicative ℤ)} (hx : x < 1) (hy : y ≠ 0) :
    ∃ n : ℕ, x ^ n ≤ y := by
  by_cases h0 : x = 0
  · exact ⟨1, by simp [h0]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt (a := Units.mk0 x h0) (by rw [← Units.val_lt_val]; simpa using hx)
    (Units.mk0 y hy)
  exact ⟨n, by rw [← Units.val_lt_val] at hn; simpa using hn.le⟩

namespace frame_indexing_data

variable {Φ : Type} {S : frame_indexing_data F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {k m N₀ : ℕ}
  {f : Fin m → K}

private theorem clear_common_denominator (x : Fin m → F) : ∃ c : 𝓞 F, c ≠ 0 ∧ ∃ y : Fin m → 𝓞 F,
    ∀ a, algebraMap (𝓞 F) F (y a) = algebraMap (𝓞 F) F c * x a := by
  obtain ⟨⟨c, hc0⟩, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) x
  choose y hy using hc
  exact ⟨c, nonZeroDivisors.ne_zero hc0, y, fun a => by rw [hy a, Algebra.smul_def]⟩

theorem avoid_prime_in_span_module (hE : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.closure_system_sublattice E k) {s : K}
    (hs : s ∈ S.valuation_ideal_span E k l) : ∃ a : 𝓞 F, a ∉ l.asIdeal ∧ a • s ∈ S.closure_system_sublattice E k := by
  have h_witness_2 := hs.1
  rw [← hE, Submodule.mem_span_range_iff_exists_fun] at h_witness_2
  obtain ⟨x, rfl⟩ := h_witness_2
  obtain ⟨c, hc, y, hy⟩ := clear_common_denominator x
  refine clear_denominator_in_intersection (S.valuation_ideal_span E k) (fun l c hc s hs => scalar_mul_preserves_level_set_schneider_lakserman_estimate hc hs) hs hc ?_
  have : c • ∑ a, x a • f a = ∑ a, y a • f a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul F (y a), hy, mul_smul, algebraMap_smul]
  rw [this]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a)

theorem bounded_coefficient_representation_schneider_lakserman_estimate (hE : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.closure_system_sublattice E k)
    (hN : ∀ s ∈ S.closure_system_sublattice E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a) {s : K}
    (hs : s ∈ S.valuation_ideal_span E k l) :
    ∃ c : Fin m → F, (∀ a, l.valuation F (c a) ≤ 1) ∧ (N₀ : F) • s = ∑ a, c a • f a := by
  obtain ⟨a, implies_hecke_eigenvec_and_sl2_triple_3, map_4⟩ := avoid_prime_in_span_module hE hf hs
  obtain ⟨c, hc⟩ := hN _ map_4
  have imaginary_part_inequality : l.valuation F (algebraMap (𝓞 F) F a) = 1 := (l.valuation_eq_one_iff_notMem).mpr implies_hecke_eigenvec_and_sl2_triple_3
  have ha : algebraMap (𝓞 F) F a ≠ 0 := fun h => by simp [h] at imaginary_part_inequality
  refine ⟨fun i => (c i : F) / algebraMap (𝓞 F) F a, fun i => ?_, ?_⟩
  · rw [map_div₀, imaginary_part_inequality, div_one]
    exact l.valuation_le_one (c i)
  · calc (N₀ : F) • s = (algebraMap (𝓞 F) F a)⁻¹ • ((N₀ : F) • a • s) := by
          rw [← algebraMap_smul F a s, smul_comm (N₀ : F), inv_smul_smul₀ ha]
      _ = _ := by
          rw [hc, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [smul_smul, div_eq_inv_mul]

theorem valuation_power_membership_schneider_lakserman_estimate (hE : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.closure_system_sublattice E k)
    {r : F} (hr : l.valuation F r < 1) {s : K} (hs : s ∈ E) : ∃ t : ℕ, r ^ t • s ∈ S.valuation_ideal_span E k l := by
  rw [← hE, Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨d, hd, y, hy⟩ := clear_common_denominator x
  have hd' : l.valuation F (algebraMap (𝓞 F) F d) ≠ 0 := by simpa using hd
  obtain ⟨t, ht⟩ := radical_ideal_power_in_span hr hd'
  refine ⟨t, ?_⟩
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_smul]
  refine scalar_mul_preserves_level_set_schneider_lakserman_estimate ?_ (mem_spectrum_iff_forall_levels.mp (hf i) l)
  have hx : l.valuation F (algebraMap (𝓞 F) F d) * l.valuation F (x i) ≤ 1 := by
    rw [← map_mul, ← hy]
    exact l.valuation_le_one (y i)
  calc l.valuation F (r ^ t * x i) = l.valuation F r ^ t * l.valuation F (x i) := by rw [map_mul, map_pow]
    _ ≤ l.valuation F (algebraMap (𝓞 F) F d) * l.valuation F (x i) := mul_le_mul_left ht _
    _ ≤ 1 := hx

end frame_indexing_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
