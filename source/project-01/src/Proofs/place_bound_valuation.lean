module
public import Proofs.place_norm_weight_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.distance_completeness.product_formula_axiom
open NumberField Module bounded_height_framework_2.distance_completeness

variable {F : Type} [Field F] [NumberField F]
private lemma finite_place_bounded_on_naturals (v : FinitePlace F) (n : ℕ) : v (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one F v.maximalIdeal (n : 𝓞 F)

private lemma finite_place_positive_on_naturals (v : FinitePlace F) (N : ℕ+) : 0 < v ((N : ℕ) : F) :=
  FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr N.ne_zero)

private lemma bound_infinite_place (v : InfinitePlace F) (N : ℕ+) :
    surjective_valuation_structure.bound (Sum.inl v : surjective_valuation_structure F) N = ((N : ℕ) : ℝ) ^ v.mult := by
  have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  simp only [surjective_valuation_structure.bound, surjective_valuation_structure.norm, InfinitePlace.map_natCast]
  exact max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)

private lemma bound_finite_place (v : FinitePlace F) (N : ℕ+) :
    surjective_valuation_structure.bound (Sum.inr v : surjective_valuation_structure F) N = (v ((N : ℕ) : F))⁻¹ := by
  have h0 := finite_place_positive_on_naturals v N
  have h1 := finite_place_bounded_on_naturals v (N : ℕ)
  simp only [surjective_valuation_structure.bound, surjective_valuation_structure.norm]
  exact max_eq_right (h1.trans (one_le_inv₀ h0 |>.mpr h1))

theorem bound_ge_one (w : surjective_valuation_structure F) (N : ℕ+) : 1 ≤ w.bound N := by
  rcases w with v | v
  · rw [bound_infinite_place]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  · rw [bound_finite_place]
    exact (one_le_inv₀ (finite_place_positive_on_naturals v N)).mpr (finite_place_bounded_on_naturals v _)

theorem bound_mul_height_and_place_bounds_2 (w : surjective_valuation_structure F) (N N' : ℕ+) : w.bound (N * N') = w.bound N * w.bound N' := by
  rcases w with v | v
  · simp only [bound_infinite_place, PNat.mul_coe, Nat.cast_mul, mul_pow]
  · simp only [bound_finite_place, PNat.mul_coe, Nat.cast_mul, map_mul, mul_inv]

theorem norm_nonneg_number_field_main_result (w : surjective_valuation_structure F) : 0 ≤ w.mean_log_abs_norm := by
  rcases w with v | v
  · exact le_rfl
  · exact Real.log_natCast_nonneg _

theorem valuation_le_log_bound (w : surjective_valuation_structure F) (N : ℕ+) (h : w.bound N ≠ 1) : w.mean_log_abs_norm ≤ Real.log (w.bound N) := by
  rcases w with v | v
  · exact Real.log_nonneg (bound_ge_one _ N)
  · rw [bound_finite_place] at h ⊢
    have hN : ((N : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have key := FinitePlace.apply_mul_absNorm_pow_eq_one v hN
    simp only [map_natCast] at key
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {((N : ℕ) : 𝓞 F)})
    have hm : m ≠ 0 := by
      rintro hm
      rw [hm, pow_zero, mul_one] at key
      exact h (by rw [key, inv_one])
    have hinv : (v ((N : ℕ) : F))⁻¹ = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m :=
      inv_eq_of_mul_eq_one_right key
    have hA : (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    rw [hinv]
    exact Real.log_le_log (by linarith) (le_self_pow₀ hA hm)
end bounded_height_framework_2.distance_completeness.product_formula_axiom
