import Proofs.pair_height_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.approximation_teichmuller
open _root_.NumberField Height Module diophantine_approximation_height_bounds MvPolynomial

namespace ring_hom_extension_data
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.ring_hom_extension_data K F)

theorem val_agrees_on_domain {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [bounded_height_framework.V.ring_hom_extension_data.val, hx]

theorem val_zero_gray_code_binary_enumeration_2 : z.val 0 = 0 :=
  (val_agrees_on_domain z z.A.zero_mem).trans (map_zero z.φ)

theorem val_maps_to_zero : z.val 1 = 1 :=
  (val_agrees_on_domain z z.A.one_mem).trans (map_one z.φ)

theorem add_preserves_val {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y :=
    by
  rw [val_agrees_on_domain z (add_mem hx hy), val_agrees_on_domain z hx, val_agrees_on_domain z hy, ← map_add]
  rfl

theorem val_mul_degree_bound {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y :=
    by
  rw [val_agrees_on_domain z (mul_mem hx hy), val_agrees_on_domain z hx, val_agrees_on_domain z hy, ← map_mul]
  rfl

theorem val_preserves_inv_valuation_ring_hom_properties_4 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [val_zero_gray_code_binary_enumeration_2]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← val_mul_degree_bound z hx hx', mul_inv_cancel₀ h0, val_maps_to_zero]

theorem val_nonzero_on_A {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 := by
  intro h
  have := val_mul_degree_bound z hy hy'
  rw [mul_inv_cancel₀ h0, val_maps_to_zero, h, zero_mul] at this
  exact one_ne_zero this

theorem val_nat_cast_valuation_ring_hom_properties_4 (n : ℕ) : z.val (n : K) = n :=
  (val_agrees_on_domain z (natCast_mem z.A n)).trans (map_natCast z.φ n)

theorem valuation_nonzero_integer_eq_one (a : ℤ) : z.val (a : K) = a :=
  (val_agrees_on_domain z (intCast_mem z.A a)).trans (map_intCast z.φ a)

theorem val_rat_cast [CharZero K] [CharZero F] (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
  have h := val_mul_degree_bound z hr (natCast_mem z.A r.den)
  rw [e, valuation_nonzero_integer_eq_one, val_nat_cast_valuation_ring_hom_properties_4] at h
  rw [show (r : F) = r.num / r.den from Rat.cast_def r, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz),
    ← h]

theorem val_aeval_mv_poly {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, valuation_nonzero_integer_eq_one z a⟩
  | add p q hp hq => simpa using ⟨add_mem hp.1 hq.1, by rw [add_preserves_val z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp => simpa using ⟨mul_mem hp.1 (he i), by rw [val_mul_degree_bound z hp.1 (he i), hp.2]⟩

end ring_hom_extension_data

section Height
variable {F : Type} [Field F] [NumberField F]

theorem normalized_log_height_nonneg_number_field_log_height_bounds (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_zero_height_bound_transcendence : ht (0 : F) = 0 := by
  rw [ht, logHeight₁_zero, zero_div]

theorem height_of_one_is_zero_height_bound_existence : ht (1 : F) = 0 := by
  rw [ht, logHeight₁_one, zero_div]

theorem ht_add_le_height_bound_existence (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← mul_div_cancel_left₀ (Real.log 2) hd.ne', ← add_div, ← add_div]
  gcongr

theorem ht_mul_le_height_bound_existence (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem ht_inv_height_bound_existence (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, logHeight₁_inv]

theorem ht_neg_height_bound_existence (x : F) : ht (-x) = ht x := by
  rw [ht, ht, logHeight₁_neg]

theorem ht_nat_le (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp [height_zero_height_bound_transcendence]
  | succ n ih =>
    have h := ht_add_le_height_bound_existence (n : F) 1
    rw [height_of_one_is_zero_height_bound_existence] at h
    push_cast
    linarith

theorem ht_int_le (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩ <;> simpa [ht_neg_height_bound_existence] using ht_nat_le n

theorem ht_rat_le (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  have h := ht_mul_le_height_bound_existence (r.num : F) (r.den : F)⁻¹
  rw [ht_inv_height_bound_existence, ← div_eq_mul_inv, ← Rat.cast_def] at h
  have := ht_int_le (F := F) r.num
  have := ht_nat_le (F := F) r.den
  linarith

theorem log_abs_discr_nonneg_height_bound_existence (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem pair_weight_nonneg_height_bound_existence (P : Pair) (z : bounded_height_framework.V.ring_hom_extension_data P.K F) : 0 ≤ pair_log_height P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

end Height

end multivariate_polynomial_homogeneous.approximation_teichmuller
