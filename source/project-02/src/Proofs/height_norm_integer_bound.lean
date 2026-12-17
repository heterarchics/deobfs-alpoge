module
public import Proofs.p_adic_val_height_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.height_norm_existence_bounds
open entropy_decomposition_determinant NumberField Module bounded_height_framework.V.number_field_p_adic_transfer.p_adic_valuation_height_identities
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

theorem ring_int_coe_ne_zero {F : Type} [Field F] [NumberField F] {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by
  first
  | exact_mod_cast hx
  | simpa using hx

theorem exists_theta_satisfying_condition (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (theorem_b_approximate_element_in_ideal : approximate_element_in_ideal) {F : Type} [Field F] [NumberField F] (D : 𝓞 F)
    (hD : D ≠ 0) : ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ log_house (ζ * D) ≤ log_house D + 2 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F ∧
      finrank ℚ F * (log_house D - 2 * finrank ℚ F * discr_log_bound_height_bound_monomial_system F) ≤ negation_vector (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with d_finrank
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [d_finrank, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => log_house D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor, ← norm_val_sum_places f_is_additive D hD]
    have := norm_bounded_by_height_number_field_approximation_and_witt_vectors f_is_additive D
    linarith
  obtain ⟨ζ, -, zeta_nonneg, hζ⟩ := theorem_b_approximate_element_in_ideal F ⊤ top_ne_bot t hsum
  have h_log_d_le_e : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := ring_int_coe_ne_zero hD
  have hζ' : (ζ : F) ≠ 0 := ring_int_coe_ne_zero zeta_nonneg
  have nonvanishing_log_representation : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F, log_house D - 2 * d * discr_log_bound_height_bound_monomial_system F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ log_house D + 2 * d * discr_log_bound_height_bound_monomial_system F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [nonvanishing_log_representation]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have h_zeta_d_ne_zero : ζ * D ≠ 0 := mul_ne_zero zeta_nonneg hD
  refine ⟨ζ, zeta_nonneg, ?_, ?_⟩
  · have hL : 0 ≤ log_house D + 2 * d * discr_log_bound_height_bound_monomial_system F := by
      have := height_nonneg_number_field_approximation_and_witt_vectors_2 f_is_additive D
      positivity
    refine (height_le_iff_place_bound f_is_additive _ _ hL).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (ring_int_coe_ne_zero h_zeta_d_ne_zero)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [norm_val_sum_places f_is_additive _ h_zeta_d_ne_zero]
    calc d * (log_house D - 2 * d * discr_log_bound_height_bound_monomial_system F) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (log_house D - 2 * d * discr_log_bound_height_bound_monomial_system F) := by
          rw [← Finset.sum_mul, h_nonzero_conductor]
      _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem exists_nat_log_bound (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

theorem exists_growth_sequence_bound (A W r : ℝ) (d : ℕ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hr : 0 < r) :
    ∃ G : ℕ → ℕ, ∀ j, A + W * d * ∑ i ∈ Finset.range j, (G i : ℝ) ≤ r / 4 * G j := by
  set B : ℕ := ⌈4 * A / r⌉₊
  set Q : ℕ := ⌈1 + 4 * W * d / r⌉₊
  refine ⟨fun j => B * Q ^ j, fun j => ?_⟩
  have hB : 4 * A / r ≤ B := Nat.le_ceil _
  have hQ : 1 + 4 * W * d / r ≤ Q := Nat.le_ceil _
  have hB' : A ≤ r / 4 * B := by
    rw [div_le_iff₀ hr] at hB
    linarith
  have hQ' : W * d ≤ r / 4 * ((Q : ℝ) - 1) := by
    have : 4 * W * d / r ≤ (Q : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hr] at this
    linarith
  have h_geom_sum : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have h_b_nonneg : (0 : ℝ) ≤ B := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        gcongr
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, h_geom_sum]
        ring

end bounded_height_framework.V.number_field_p_adic_transfer.height_norm_existence_bounds
