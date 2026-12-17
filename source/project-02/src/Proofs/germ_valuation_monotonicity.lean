import Proofs.germ_height_bound
import Proofs.size_tower_growth_bounds

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open NumberField bounded_height_framework.distance_completeness

namespace germ_implication_d

private theorem germ_monotonicity_germ_valuation_monotonicity {F : Type} [Field F] (𝒢 : Germ F) {a X L k L' k' : ℕ}
    (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (hL : L ≤ L') (hc : L' + threshold_power a k' ≤ L + threshold_power a k) :
    𝒢.valuation_compatibility_state_machine_expansion a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (property_monotone_in_b (by have := h.2.2.1; omega) le_rfl (size_monotone_inductive_step_arithmetic hc) hs)⟩

private theorem val_inverse {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [pointed_stalk_hom.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

private theorem bound_monotone_in_divisor_germ_valuation_monotonicity (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F]
    (w : valuation_subring_data_reduced_basis_valuation F) {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) : w.bound N ≤ w.bound M := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => M.ne_zero (by rw [hc, h₀, mul_zero])
  have hM : M = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hM, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

private theorem lcm_dvd_under_bound {S S' : ℕ} (h : S ≤ S') : ((lift_scale_factor 1 S : ℕ+) : ℕ) ∣ (lift_scale_factor 1 S' : ℕ) := by
  change (1 * (2 ^ S).factorial) ^ S ∣ (1 * (2 ^ S').factorial) ^ S'
  rw [one_mul, one_mul]
  exact (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial
    (Nat.pow_le_pow_right (n := 2) two_pos h)) S).trans (pow_dvd_pow _ h)

private theorem sum_range_succ_le (a L : ℕ) : L + 1 + threshold_power a 4 ≤ L + threshold_power a 5 := by
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h₁ : 1 ≤ (1000 * (a + 1)) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h₂ : (1000 * (a + 1)) ^ 4 * 2 ≤ (1000 * (a + 1)) ^ 5 := by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  simp only [threshold_power]
  omega

end germ_implication_d

open germ_implication_d in
theorem main_result_height_bound_roth_theorem_5 : germ_implication_d := by
  intro hL hR hT F _ _ 𝒢 a L q s t h_val_compat_4 hq ht hO w
  obtain ⟨i₁, -⟩ := hO ⊤ fun c => ValuationSubring.mem_top _
  rcases isEmpty_or_nonempty (Fin s) with hs | hs
  · exact ⟨i₁, fun j => isEmptyElim j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (𝒢.z.val (t i j))
  have h₀ : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 0 :=
    germ_monotonicity_germ_valuation_monotonicity 𝒢 h_val_compat_4 le_rfl (by simp only [threshold_power, pow_zero, pow_one]; omega)
  have h₁ : 𝒢.valuation_compatibility_state_machine_expansion a 2 (L + 1) 0 :=
    germ_monotonicity_germ_valuation_monotonicity 𝒢 h_val_compat_4 (by omega) (by simp only [threshold_power, pow_zero, pow_one]; omega)
  have analyticity_hyp := fun i => (hR F 𝒢 a 2 L).2.2.2.2.1 (t i (φ i)) h₀ (ht i (φ i)).2
  obtain ⟨i₀, -, hi₀⟩ := hT F Empty (Fin q) 𝒢 a (L + 1) Empty.elim (fun i => (t i (φ i))⁻¹) h₁
    (by simpa using hq) (fun l => l.elim) (fun i => (analyticity_hyp i).2)
    (fun O h_comap_bound => by
      obtain ⟨i, hi⟩ := hO O h_comap_bound.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi.2 _)
      calc (1 : _) = O.valuation (t i (φ i) * (t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (ht i (φ i)).1, map_one]
        _ = O.valuation (t i (φ i)) * O.valuation (t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    w 1 (fun l => l.elim)
  have kernel_nonzero : 𝒢.z.val (t i₀ (φ i₀)) ≠ 0 := (analyticity_hyp i₀).1 (ht i₀ (φ i₀)).1
  have complex_sign_to_zmod2 : 𝒢.z.val (t i₀ (φ i₀))⁻¹ = (𝒢.z.val (t i₀ (φ i₀)))⁻¹ :=
    val_inverse 𝒢.z (ht i₀ (φ i₀)).2.1 (analyticity_hyp i₀).2.1 (ht i₀ (φ i₀)).1
  obtain ⟨-, h_inv_weight_norm, house_nonneg_house_function_and_theta_polynomials, house_zero_eq_zero_house_function_and_theta_polynomials, -⟩ := (hL F).1 w (𝒢.z.val (t i₀ (φ i₀))) 0
  have hpos : 0 < w.norm (𝒢.z.val (t i₀ (φ i₀))) :=
    lt_of_le_of_ne house_nonneg_house_function_and_theta_polynomials fun h => kernel_nonzero (house_zero_eq_zero_house_function_and_theta_polynomials.1 h.symm)
  rw [complex_sign_to_zmod2, h_inv_weight_norm, ← div_eq_mul_inv, one_le_div hpos] at hi₀
  refine ⟨i₀, fun j => (hφ i₀ j).trans (hi₀.trans ?_)⟩
  exact bound_monotone_in_divisor_germ_valuation_monotonicity hL w (lcm_dvd_under_bound (size_monotone_inductive_step_arithmetic (sum_range_succ_le a L)))

end bounded_height_framework.V.height_bound_roth_theorem
