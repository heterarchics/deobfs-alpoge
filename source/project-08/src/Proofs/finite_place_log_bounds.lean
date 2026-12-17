module
public import Proofs.local_height_estimates

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module

namespace finite_place_log_bounds

variable {L : Type} [Field L] [NumberField L]

lemma finite_place_value_nonneg (w : HeightOneSpectrum (𝓞 L)) : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
  log_natCast_nonneg _

lemma log_finite_place_formula_finite_place_log_bounds (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    log (FinitePlace.mk w x) = -(local_deficiency w x : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
  have boolean_component_weight : w.valuation L x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight]
  push_cast
  rw [Real.log_zpow]
  have key : ∀ (y : WithZero (Multiplicative ℤ)) (hy : y ≠ 0), Multiplicative.toAdd (WithZero.unzero hy) = WithZero.log y := by
    intro y hy
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd rfl hy
    | coe n => rfl
  rw [key, local_deficiency]
  push_cast
  ring

lemma posLog_finite_place_eq_val_times_log_absNorm (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    posLog (FinitePlace.mk w x) = -(min 0 (local_deficiency w x) : ℤ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [local_deficiency]
  simp only [posLog_def, Pi.sup_apply, Pi.zero_apply]
  rw [log_finite_place_formula_finite_place_log_bounds w hx]
  have h := finite_place_value_nonneg w
  rcases le_total 0 (local_deficiency w x) with h0 | h0
  · rw [min_eq_left h0]; simp only [Int.cast_zero, neg_zero, zero_mul]
    exact max_eq_left (by nlinarith [(by exact_mod_cast h0 : (0:ℝ) ≤ local_deficiency w x)])
  · rw [min_eq_right h0]; exact max_eq_right (by nlinarith [(by exact_mod_cast h0 : (local_deficiency w x : ℝ) ≤ 0)])

lemma product_formula_sum_places_zero {x : L} (hx : x ≠ 0) :
    ∑ v : InfinitePlace L, v.mult * log (v x) + ∑ᶠ v : FinitePlace L, log (v x) = 0 := by
  have hpos : ∀ v : FinitePlace L, v x ≠ 0 := fun v => (FinitePlace.pos_iff.mpr hx).ne'
  have hfin : (Function.mulSupport fun v : FinitePlace L => v x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun v : FinitePlace L => log (v x)) ⊆ hfin.toFinset := by
    intro v boolean_component_weight
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact boolean_component_weight (by simp [h1])
  have h := congrArg Real.log (prod_abs_eq_one hx)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp), Real.log_mul, Real.log_prod,
    Real.log_prod, Real.log_one] at h
  · rw [finsum_eq_sum_of_support_subset _ hsub, ← h]
    simp [Real.log_pow]
  all_goals simp [Finset.prod_ne_zero_iff, hpos, hx]

lemma finite_place_log_support_finite_finite_place_log_bounds {x : L} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace L => log (v x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun v boolean_component_weight => ?_
  rw [Function.mem_mulSupport]
  intro h1
  exact boolean_component_weight (by simp [h1])

lemma posLog_finite_place_support_finite_finite_place_log_bounds (x : L) :
    (Function.support fun v : FinitePlace L => posLog (v x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun v boolean_component_weight => ?_
  rw [Function.mem_mulSupport]
  intro h1
  exact boolean_component_weight (by simp [h1])

lemma finite_place_weighted_bound {φ j : L} {p : ℕ} (hφ : φ ≠ 0) (hp : (p : L) ≠ 0) {g : HeightOneSpectrum (𝓞 L) → ℕ}
    (hg : ∀ w, 3 * min 0 (local_deficiency w j) - 144 * local_deficiency w (p : L) + g w ≤ local_deficiency w φ) (v : FinitePlace L) :
    (g (FinitePlace.maximalIdeal v) : ℝ) * log (Ideal.absNorm (FinitePlace.maximalIdeal v).asIdeal : ℝ) ≤
      -log (v φ) + 3 * posLog (v j) - 144 * log (v p) := by
  set w := FinitePlace.maximalIdeal v
  have boolean_component_weight : FinitePlace.mk w = v := FinitePlace.mk_maximalIdeal v
  rw [← boolean_component_weight, log_finite_place_formula_finite_place_log_bounds w hφ, log_finite_place_formula_finite_place_log_bounds w hp, posLog_finite_place_eq_val_times_log_absNorm w j]
  have hN := finite_place_value_nonneg w
  have h' : ((3 * min 0 (local_deficiency w j) - 144 * local_deficiency w (p : L) + g w : ℤ) : ℝ) ≤ local_deficiency w φ := by
    exact_mod_cast hg w
  have h'' := mul_le_mul_of_nonneg_right h' hN
  push_cast at h'' ⊢
  linarith

omit [NumberField L] in
lemma infinite_place_nat_cast_valuation_height_bounds_5 (v : InfinitePlace L) (p : ℕ) : v (p : L) = p := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField L] in
lemma infinite_place_log_bound_from_complex {φ j : L} {p : ℕ} (hφ : φ ≠ 0) (hp : 1 ≤ p)
    (h : ∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) (v : InfinitePlace L) :
    log (v φ) ≤ 300 * log p + 3 * posLog (v j) := by
  have hb := h v.embedding
  rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at hb
  have hpos : 0 < v φ := InfinitePlace.pos_iff.mpr hφ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  calc log (v φ) ≤ log ((p : ℝ) ^ 300 * max 1 (v j) ^ 3) := log_le_log hpos hb
    _ = 300 * log p + 3 * posLog (v j) := by
        rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
          posLog_eq_log_max_one (by positivity)]
        push_cast
        ring

end finite_place_log_bounds

open finite_place_log_bounds in
theorem auxiliary_summation_bound_instance : finite_place_log_bounds := by
  intro L _ _ φ j p g hφ hp hg hσ
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hn, ← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := L))]
  simp only [FinitePlace.equivHeightOneSpectrum_apply]
  have hle := finite_place_weighted_bound hφ hp0 hg
  have h_top_val_bound : (Function.support fun v : FinitePlace L =>
      -log (v φ) + 3 * posLog (v j) - 144 * log (v p)).Finite := by
    refine (((finite_place_log_support_finite_finite_place_log_bounds hφ).union (posLog_finite_place_support_finite_finite_place_log_bounds j)).union
      (finite_place_log_support_finite_finite_place_log_bounds hp0)).subset fun v boolean_component_weight => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact boolean_component_weight (by dsimp only; rw [hc.1.1, hc.1.2, hc.2]; ring)
  have hsub : (Function.support fun v : FinitePlace L => (g (FinitePlace.maximalIdeal v) : ℝ) *
      log (Ideal.absNorm (FinitePlace.maximalIdeal v).asIdeal : ℝ)) ⊆
      Function.support fun v : FinitePlace L => -log (v φ) + 3 * posLog (v j) - 144 * log (v p) := by
    intro v boolean_component_weight hR
    apply boolean_component_weight
    have h0 := hle v
    dsimp only at hR ⊢
    rw [hR] at h0
    exact le_antisymm h0 (mul_nonneg (Nat.cast_nonneg _) (finite_place_value_nonneg _))
  have hsum := finsum_le_finsum (h_top_val_bound.subset hsub) h_top_val_bound hle
  rw [finsum_sub_distrib, finsum_add_distrib, finsum_neg_distrib, ← mul_finsum, ← mul_finsum] at hsum
  · have h_vanishing_factor := product_formula_sum_places_zero hφ
    have pp := product_formula_sum_places_zero hp0
    have hH := NumberField.logHeight₁_eq j
    have hinf : ∑ v : InfinitePlace L, (v.mult : ℝ) * log (v φ) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * (300 * log p + 3 * posLog (v j)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (infinite_place_log_bound_from_complex hφ hp hσ v) (Nat.cast_nonneg _)
    have h_nonzero_conductor : ∑ v : InfinitePlace L, (v.mult : ℝ) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hpp : ∑ v : InfinitePlace L, (v.mult : ℝ) * log (v (p : L)) = finrank ℚ L * log p := by
      simp only [infinite_place_nat_cast_valuation_height_bounds_5, ← Finset.sum_mul, h_nonzero_conductor]
    have log_height_bound : ∀ v : InfinitePlace L, (v.mult : ℝ) * (300 * log p + 3 * posLog (v j)) =
        300 * log p * v.mult + 3 * (v.mult * posLog (v j)) := fun v => by ring
    have hsplit : ∑ v : InfinitePlace L, (v.mult : ℝ) * (300 * log p + 3 * posLog (v j)) =
        300 * log p * finrank ℚ L + 3 * ∑ v : InfinitePlace L, (v.mult : ℝ) * posLog (v j) := by
      simp only [log_height_bound, Finset.sum_add_distrib, ← Finset.mul_sum, h_nonzero_conductor]
    have h_approx_bound_10 : ht j * finrank ℚ L = Height.logHeight₁ j := by
      rw [ht]
      field_simp
    have key : (3 * ht j + 444 * log p) * finrank ℚ L =
        3 * Height.logHeight₁ j + 444 * (finrank ℚ L * log p) := by
      rw [← h_approx_bound_10]
      ring
    rw [key]
    linarith
  all_goals
    refine Set.Finite.subset (((finite_place_log_support_finite_finite_place_log_bounds hφ).union (posLog_finite_place_support_finite_finite_place_log_bounds j)).union
      (finite_place_log_support_finite_finite_place_log_bounds hp0)) fun v boolean_component_weight => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact boolean_component_weight (by simp [hc])

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
