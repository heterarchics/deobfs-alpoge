module
public import Proofs.wronskian_dual_height_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.derivations_and_power_series_independence

open MvPolynomial

theorem transcendence_extension_with_valuation {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {ρ : K}
    (hρ : ¬ IsIntegral A ρ) :
    ∃ (s : ℕ) (T : Fin s → K) (q : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K))
      (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
      IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T ∧ Prime q ∧ 1 < v ρ ∧
      v (aeval T q) < 1 ∧
      (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K),
        ¬ q ∣ b ∧ x * aeval T b = aeval T a) ∧
      (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
      (∀ b ∈ B, v b ≤ 1) ∧ (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) ∧
      ∀ a ∈ A, a ∈ B := by
  classical
  obtain ⟨S, hS⟩ := hA
  set κ : IntermediateField ℚ K := ⊥
  have analytic_bound : A ≤ (Algebra.adjoin κ (S : Set K)).restrictScalars ℚ := by
    rw [← hS, Algebra.adjoin_le_iff]
    intro x hx
    exact (Subalgebra.mem_restrictScalars _).mpr (Algebra.subset_adjoin hx)
  have htop : IntermediateField.adjoin κ (S : Set K) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨p, hp, r, hr, rfl⟩ := hK x
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (analytic_bound hp))
      (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (analytic_bound hr))
  have hfg : (⊤ : IntermediateField κ K).FG := ⟨S, htop⟩
  let subalg_def_2 : Subalgebra κ K :=
    { carrier := A
      mul_mem' := A.mul_mem
      add_mem' := A.add_mem
      algebraMap_mem' := fun r => by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp r.2
        change (r : K) ∈ A
        rw [← hc]
        exact A.algebraMap_mem c }
  have h_weight_membership_2 : subalg_def_2.FG := by
    refine ⟨S, le_antisymm ?_ fun x hx => analytic_bound hx⟩
    rw [Algebra.adjoin_le_iff]
    intro x hx
    change x ∈ A
    rw [← hS]
    exact Algebra.subset_adjoin hx
  have h_not_integral : ¬ IsIntegral subalg_def_2 ρ := fun h =>
    hρ (bounded_height_framework.V.derivation_logarithmic_matrix.integral_subalgebra_monotone (fun x hx => hx) h)
  obtain ⟨s, T, hT, h_transpose_eq, h_nonneg_product_7⟩ := bounded_height_framework.V.derivation_logarithmic_matrix.iterate_map_j_property K κ hfg subalg_def_2 h_weight_membership_2 ρ h_not_integral
  obtain ⟨q, v, R, B, e, hq, h_weight_cond, h_val_pos, hR, hB, hBe, h_mu_prop_2, hunit⟩ :=
    bounded_height_framework.V.derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_2 K κ hfg s T hT ρ h_nonneg_product_7
  refine ⟨s, T, q, v, R, B, e, hT, hq, h_weight_cond, h_val_pos, hR, hB, hBe, h_mu_prop_2, hunit, fun a ha => ?_⟩
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
    intro x hx
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    refine (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), ?_⟩
    rw [map_one, mul_one]
    rfl
  exact (hB a).mpr (bounded_height_framework.V.derivation_logarithmic_matrix.integral_subalgebra_monotone hsub (h_transpose_eq a ha))

end valuation_height_bounds_3.derivations_and_power_series_independence
