import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {g : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {C : step_function_structure_matrix_step_filtration_foundations R g}

theorem span_range_f_mul_closed (hC : C.good_hypotheses) {x z : R⸨X⸩} (hx : x ∈ Submodule.span R (range C.f))
    (hz : z ∈ Submodule.span R (range C.f)) : x * z ∈ Submodule.span R (range C.f) := by
  induction hx, hz using Submodule.span_induction₂ with
  | mem_mem x z hx hz =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hz
    exact hC.mul i j
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left x x' z _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
  | add_right x z z' _ _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul_left r x z _ _ h => rw [smul_mul_right_hahn_series]; exact Submodule.smul_mem _ _ h
  | smul_right r x z _ _ h => rw [mul_smul_right_hahn_series]; exact Submodule.smul_mem _ _ h

theorem ring_eq_span_range_f (hC : C.good_hypotheses) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R _ r), algebra_map_mul_hahn_series_eq_smul, ← hC.one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
    | mul x z _ _ hx hz => exact span_range_f_mul_closed hC hx hz
  · induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add x z _ _ hx hz => exact C.ring.add_mem hx hz
    | smul r x _ hx => exact scalar_closure_of_R r hx

theorem eventually_eq_finite_expansion (hC : C.good_hypotheses) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    ∀ᶠ N in atTop, y = ∑ j ∈ Finset.range N, y.coeff (-(j : ℤ)) • C.f j := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    by_cases hi : i ∈ C.cardinality_delta_norm_bounds
    · simp [hC.zero i hi]
    · filter_upwards [eventually_gt_atTop i] with N hN
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hN), hC.valuation_subring_span_decomposition i hi i hi, ite_eq_left rfl, one_smul]
      intro j _ kernel_nonzero
      by_cases hj : j ∈ C.cardinality_delta_norm_bounds
      · rw [hC.zero j hj, smul_zero]
      · rw [hC.valuation_subring_span_decomposition i hi j hj, ite_eq_right kernel_nonzero, zero_smul]
  | zero => simp
  | add x z _ _ hx hz =>
    filter_upwards [hx, hz] with N hx hz
    simp only [HahnSeries.coeff_add, add_smul, Finset.sum_add_distrib, ← hx, ← hz]
  | smul r x _ hx =>
    filter_upwards [hx] with N hx
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← hx]

theorem finite_expansion_in_ring (hC : C.good_hypotheses) {y : R⸨X⸩} (hy : y ∈ C.ring) {m : ℕ} (hm : pole_bound_property m y) :
    y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
  obtain ⟨N, h, hN⟩ := ((eventually_eq_finite_expansion hC ((ring_eq_span_range_f hC y).1 hy)).and
    (eventually_ge_atTop (m + 1))).exists
  refine h.trans (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
  rw [hm _ (by have := Finset.mem_range.not.1 hj; omega), zero_smul]

theorem curve_f_j_coefficients_vanish_low (hC : C.good_hypotheses) (j : ℕ) (n : ℤ) (hj : n < -(j : ℤ)) (hg : n ≤ -(2 * g : ℕ)) :
    (C.f j).coeff n = 0 := by
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
  obtain rfl : n = -(i : ℤ) := by omega
  by_cases h : j ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero j h, HahnSeries.coeff_zero]
  · rw [hC.valuation_subring_span_decomposition j h i fun h' => by have := (hC.range i h').2; omega, ite_eq_right (by omega)]

theorem ring_shift_characterization (hC : C.good_hypotheses) {k : ℕ} (hk : 2 * g ≤ k) (y : R⸨X⸩) :
    (y ∈ C.ring ∧ leading_term_at_k k y) ↔ ∃ a, y = shift C k a := by
  have hf : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  refine ⟨fun ⟨hy, hm⟩ => ⟨fun j => y.coeff (-(j : ℕ)), ?_⟩, ?_⟩
  · refine (finite_expansion_in_ring hC hy hm.unit_series_implies_valuation).trans ?_
    rw [Finset.sum_range_succ, hm.1, one_smul, add_comm, Finset.sum_range]
    rfl
  · rintro ⟨a, rfl⟩
    have hk' : k ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range k h).2; omega
    refine ⟨C.ring.add_mem (hf k) (C.ring.sum_mem fun j _ => scalar_closure_of_R _ (hf j)), leading_term_at_k.has_finite_support_add
      ⟨by rw [hC.valuation_subring_span_decomposition k hk' k hk', ite_eq_left rfl], fun n hn => curve_f_j_coefficients_vanish_low hC k n hn (by omega)⟩
      (pole_bound_property.growth_bound_finset_sum fun j _ => pole_bound_property.smul _ fun n hn => curve_f_j_coefficients_vanish_low hC j n ?_ (by omega))⟩
    have := j.2
    omega

theorem map_preserves_span_valuation_power_approximation (ρ : R →+* R') {y : R⸨X⸩} (hy : y ∈ Submodule.span R (range C.f)) :
    map_data ρ y ∈ Submodule.span R' (range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [hahn_series_map_ring_hom_smul]; exact Submodule.smul_mem _ _ hx

theorem map_preserves_surjectivity (hC : C.good_hypotheses) (ρ : R →+* R') : (C.map ρ).good_hypotheses where
  card := hC.card
  range := hC.range
  one := (congrArg (map_data ρ) hC.one).trans (map_one _)
  zero j hj := (congrArg (map_data ρ) (hC.zero j hj)).trans (map_zero _)
  valuation_subring_span_decomposition j hj i hi := by
    refine (HahnSeries.map_coeff (C.f j) ρ _).trans ?_
    rw [hC.valuation_subring_span_decomposition j hj i hi, apply_ite ρ, map_one, map_zero]
  mul i j := (map_mul (map_data ρ) (C.f i) (C.f j)) ▸ map_preserves_span_valuation_power_approximation ρ (hC.mul i j)

theorem lattice_reduction_axioms_instance : conjecture_bundle_reduced_basis_valuation := by
  intro g R _ C hC
  exact ⟨ring_eq_span_range_f hC, fun _ hy _ hm => finite_expansion_in_ring hC hy hm, curve_f_j_coefficients_vanish_low hC,
    fun _ hk => ring_shift_characterization hC hk, fun _ _ ρ => ⟨map_preserves_surjectivity hC ρ, fun y hy =>
      (ring_eq_span_range_f (map_preserves_surjectivity hC ρ) _).2 (map_preserves_span_valuation_power_approximation ρ ((ring_eq_span_range_f hC y).1 hy))⟩⟩

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
