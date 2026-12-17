module

public import Proofs.power_series_evaluation
public import Proofs.power_series_vanishing

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

private lemma zmodp_generator_order_p : std_add_char_instance p ^ p = 1 := by
  apply Subtype.ext
  have h : (p • (1 : ZMod p)) = 0 := by simp
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
  rw [← AddChar.map_nsmul_eq_pow, h, AddChar.map_zero_eq_one]

private lemma zmodp_generator_pow_mod_p (n : ℕ) : std_add_char_instance p ^ n = std_add_char_instance p ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, zmodp_generator_order_p, one_pow, one_mul]

private lemma zmodp_aut_equiv_pow_action (σ : teichmuller_ring p ≃+* teichmuller_ring p) {s : ZMod p}
    (hσ : σ (std_add_char_instance p) = std_add_char_instance p ^ s.val) (b : ZMod p) :
    σ (std_add_char_instance p ^ b.val) = std_add_char_instance p ^ (s * b).val := by
  rw [map_pow, hσ, ← pow_mul, ZMod.val_mul, ← zmodp_generator_pow_mod_p]

private lemma good_coefficient_system.conjugation_invariance_of_coefficient_valuation_height_bounds_5 {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
    {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p} (H : good_coefficient_system t N₀ m₀ c F)
    (hψ : ψ.submodule_predicate_via_naturals t) {s : ZMod p} (hs : s ≠ 0) (a : ℤ) (b : ZMod p) (d : ℤ) :
    cocycle_eval c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (s * b) d =
      cocycle_eval c ψ a b d := by
  have hconj := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2
  let u : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s], by
    simp [Matrix.one_fin_two, inv_mul_cancel₀ hs], by simp [Matrix.one_fin_two, mul_inv_cancel₀ hs]⟩
  have distance_triangle_ineq : matrix_entry_valuation_height_bounds_5 a (s * b) d = !![1, 0; 0, s⁻¹] * matrix_entry_valuation_height_bounds_5 a b d * !![1, 0; 0, s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5] <;> field_simp
  rw [cocycle_eval, cocycle_eval, distance_triangle_ineq]
  exact hconj u _ _

private lemma good_coefficient_system.map_sigma_power_series_conjugation {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
    {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p} (H : good_coefficient_system t N₀ m₀ c F)
    (hψ : ψ.submodule_predicate_via_naturals t) (σ : teichmuller_ring p ≃+* teichmuller_ring p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (std_add_char_instance p) = std_add_char_instance p ^ s.val) :
    MvPowerSeries.map σ.toRingHom (eisenstein_product_def c ψ m₀) =
      eisenstein_product_def c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ := by
  simp only [eisenstein_product_def, map_prod]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.mulLeft₀ s hs) _ _ fun b => ?_
  have hb : s * b = 0 ↔ b = 0 := by simp [hs]
  simp only [Equiv.mulLeft₀_apply, hb, H.conjugation_invariance_of_coefficient_valuation_height_bounds_5 hψ hs]
  split_ifs
  · exact map_one _
  · rw [← zmodp_aut_equiv_pow_action σ hσ b]
    simp [MvPowerSeries.map_X, MvPowerSeries.map_C]

theorem good_coefficient_system.power_series_ring_hom_identity (H : good_coefficient_system t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.submodule_predicate_via_naturals t)
    {A : ℕ}
    (σ : teichmuller_ring p ≃+* teichmuller_ring p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (std_add_char_instance p) = std_add_char_instance p ^ s.val) {S S' : MvPowerSeries (Fin 2) (teichmuller_ring p)}
    (hS : q_expansion_convergence A (main_formula c ψ m₀ N₀) S)
    (hS' : q_expansion_convergence A (main_formula c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀) S') :
    MvPowerSeries.map σ.toRingHom S = S' := by
  have hbdd : ∃ k : ℕ, ∀ φ : subgroup_type p, φ.submodule_predicate_via_naturals t → ∀ i, exponent_b i c φ m₀ N₀ ≤ (A + k : ℕ) := by
    obtain ⟨B, hB⟩ := (Set.finite_range
      fun x : subgroup_type p × Fin 2 => exponent_b x.2 c x.1 m₀ N₀).bddAbove
    refine ⟨B.toNat, fun φ _ i => ?_⟩
    have h := hB ⟨(φ, i), rfl⟩
    simp only at h
    omega
  obtain ⟨k, hk⟩ := hbdd
  obtain ⟨G, hG, witness_7⟩ := H.existence_of_equivariant_power_series ht hk
  have hψ' : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : subgroup_type p).submodule_predicate_via_naturals t := hψ.conj hs
  have h₁ := (hS.power_series_shift_preserves_property k).unique_2 (hG ψ hψ)
  have h₂ := (hS'.power_series_shift_preserves_property k).unique_2 (hG _ hψ')
  have h₃ := congrArg (MvPowerSeries.map σ.toRingHom) h₁
  rw [map_mul, map_mul, H.map_sigma_power_series_conjugation hψ σ hs hσ, witness_7 σ s hs hσ ψ hψ, ← h₂,
    MvPowerSeries.map_monomial, map_one] at h₃
  ext1 e
  have h₄ := congrArg
    (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 k + e)) h₃
  simpa only [MvPowerSeries.coeff_add_monomial_mul, one_mul] using h₄

end modular_forms_core.E
