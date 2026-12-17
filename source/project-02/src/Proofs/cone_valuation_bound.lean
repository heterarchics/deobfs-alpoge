import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace dominant_valuation_power_bounds

theorem power_bound_from_valuation_inequality {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b Y V D : Γ} {m e L : ℕ}
    (hY : 1 ≤ Y) (hA : a * (Y * b) ≤ V ^ m) (hD : D ≤ Y ^ e) (h_cast_ne_zero : e ≤ L) :
    a ^ L * (b ^ L * D) ≤ V ^ (m * L) :=
  calc a ^ L * (b ^ L * D) ≤ a ^ L * (b ^ L * Y ^ L) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hD.trans (pow_le_pow_right' hY h_cast_ne_zero)))
    _ = (a * (Y * b)) ^ L := by rw [mul_pow, mul_pow]; ac_rfl
    _ ≤ (V ^ m) ^ L := pow_le_pow_left' hA L
    _ = V ^ (m * L) := (pow_mul _ _ _).symm

theorem extended_power_bound {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b Y D p W W' W₀ : Γ}
    {m e n k : ℕ} (hk : k = e + 2 * n * m) (hA : a * (Y * b) ≤ W' ^ m)
    (hD : a * (D * b) ≤ Y ^ e) (h3 : p * W' ≤ W₀) (hx : p ^ (k + 1) * W ≠ 0)
    (h4 : (p ^ (k + 1) * W)⁻¹ ≤ Y ^ (2 * n)) (h5 : p * W ≤ W₀) :
    a ^ (k + 1) * (b ^ (k + 1) * D) ≤ W₀ ^ (m * (k + 1)) := by
  have h1 : 1 ≤ Y ^ (2 * n) * (p ^ (k + 1) * W) := by
    calc (1 : Γ) = (p ^ (k + 1) * W)⁻¹ * (p ^ (k + 1) * W) := (inv_mul_cancel₀ hx).symm
      _ ≤ Y ^ (2 * n) * (p ^ (k + 1) * W) := mul_le_mul' h4 le_rfl
  have hX : 1 ≤ (Y ^ (2 * n) * p ^ k * W₀) ^ m := by
    apply one_le_pow_of_one_le'
    calc (1 : Γ) ≤ Y ^ (2 * n) * (p ^ (k + 1) * W) := h1
      _ = Y ^ (2 * n) * p ^ k * (p * W) := by rw [pow_succ]; ac_rfl
      _ ≤ Y ^ (2 * n) * p ^ k * W₀ := mul_le_mul' le_rfl h5
  have reindexed_eq : Y ^ k = Y ^ e * Y ^ (2 * n * m) := by rw [hk, pow_add]
  have e1 : (Y ^ (2 * n) * p ^ k * W₀) ^ m = Y ^ (2 * n * m) * p ^ (m * k) * W₀ ^ m := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k m]
  have e2 : (a * (Y * b)) ^ k = a ^ k * Y ^ e * Y ^ (2 * n * m) * b ^ k := by
    rw [mul_pow, mul_pow, reindexed_eq]; ac_rfl
  calc a ^ (k + 1) * (b ^ (k + 1) * D) = (a * b) ^ k * (a * (D * b)) := by
        rw [pow_succ, pow_succ, mul_pow]; ac_rfl
    _ ≤ (a * b) ^ k * Y ^ e := mul_le_mul' le_rfl hD
    _ = (a * b) ^ k * Y ^ e * 1 := (mul_one _).symm
    _ ≤ (a * b) ^ k * Y ^ e * (Y ^ (2 * n) * p ^ k * W₀) ^ m := mul_le_mul' le_rfl hX
    _ = (a * (Y * b)) ^ k * ((p ^ m) ^ k * W₀ ^ m) := by
        rw [e1, e2, ← pow_mul p m k, mul_pow a b]; ac_rfl
    _ ≤ (W' ^ m) ^ k * ((p ^ m) ^ k * W₀ ^ m) := mul_le_mul' (pow_le_pow_left' hA k) le_rfl
    _ = (p * W') ^ (m * k) * W₀ ^ m := by
        rw [← mul_assoc, ← mul_pow, ← mul_pow, ← pow_mul, mul_comm W' p]
    _ ≤ W₀ ^ (m * k) * W₀ ^ m := mul_le_mul' (pow_le_pow_left' h3 _) le_rfl
    _ = W₀ ^ (m * (k + 1)) := by rw [← pow_add, mul_add, mul_one]

theorem exists_dominant_valuation_element {n : ℕ} (P : cone_cover_data n) (C : reduction_problem_data P.B) (O : ValuationSubring C.Y.K) :
    ∃ i, 1 ≤ O.valuation (C.ι (P.y i)) ∧
      ∀ l, O.valuation (C.Y.τ l) ≤ O.valuation (C.ι (P.y i)) := by
  have : Nonempty (Fin P.N) := by
    obtain ⟨i, _⟩ := P.one
    exact ⟨i⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => O.valuation (C.ι (P.y j)))
  refine ⟨i, ?_, fun l => ?_⟩
  · obtain ⟨j, hj⟩ := P.one
    have := hi j
    rwa [hj, map_one, map_one] at this
  · obtain ⟨j, hj⟩ := P.basis l
    have := hi j
    rw [hj] at this
    rw [← C.map]
    exact this

end dominant_valuation_power_bounds

theorem dominant_valuation_power_bounds : cone_main_implication_cone_fundamental_theory_4 := by
  intro hDL n e P b Δ hb hΔ
  refine ⟨fun C hC O h_ring_element h_nonvanish_4 => ?_, fun C hC O h_ring_element h_nonvanish_4 => ?_⟩
  · obtain ⟨i, hi1, h_dom_val⟩ := dominant_valuation_power_bounds.exists_dominant_valuation_element P C O
    obtain ⟨u, hu⟩ := (hb i).1 C hC O h_ring_element h_nonvanish_4
    have hD := (hΔ C hC O h_nonvanish_4).1 _ hi1 h_dom_val
    refine ⟨u, ?_⟩
    unfold transcendence_cone_data.Le at hu ⊢
    simp only [map_mul, map_pow] at hu hD ⊢
    exact dominant_valuation_power_bounds.power_bound_from_valuation_inequality hi1 hu hD (by omega)
  · obtain ⟨i, hi1, h_dom_val⟩ := dominant_valuation_power_bounds.exists_dominant_valuation_element P C O
    have h_span_ideal := P.sub hC
    have hD1 := (hΔ C h_span_ideal O h_nonvanish_4).1 _ hi1 h_dom_val
    have local_cont_diff_congruence_2 := (hΔ C h_span_ideal O h_nonvanish_4).2 _ hi1 h_dom_val
    obtain ⟨u, hu, hle | ⟨π, h_level_bound_2, pi_ne_zero_2, h_intro_hypothesis_2⟩⟩ := (hb i).2 C hC O h_nonvanish_4
    · refine ⟨u, hu, ?_⟩
      unfold transcendence_cone_data.Le at hle ⊢
      simp only [map_mul, map_pow] at hle hD1 ⊢
      exact dominant_valuation_power_bounds.power_bound_from_valuation_inequality hi1 hle hD1 (by omega)
    · have aeval_ne_zero_7 : π ≠ 0 := by
        rintro rfl
        simp at pi_ne_zero_2
      obtain ⟨u₀, h_u0_le_u, h0⟩ := (hDL n C.Y O).2.2 π aeval_ne_zero_7 h_ring_element h_level_bound_2
      obtain ⟨u', hu'⟩ := (hb i).1 C h_span_ideal O h_ring_element h_nonvanish_4
      refine ⟨u₀, h_u0_le_u, ?_⟩
      have h3 := h0 u'
      have h5 := h0 u
      have h4 := h_intro_hypothesis_2 _ hi1 h_dom_val
      have hx : O.valuation (π ^ (e + 2 * n * P.m + 1) * log_sum_over_places C.Y.D u) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 pi_ne_zero_2
      unfold transcendence_cone_data.Le at hu' h3 h5 ⊢
      simp only [map_mul, map_pow, map_inv₀, pow_one] at hu' h3 h5 h4 hx local_cont_diff_congruence_2 ⊢
      exact dominant_valuation_power_bounds.extended_power_bound rfl hu' local_cont_diff_congruence_2 h3 hx h4 h5

end bounded_height_framework.height_bound_conjectures_2.Cone
