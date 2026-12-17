import Proofs.eigenvalue_decomposition
import Proofs.laurent_series_valuation_3
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

namespace log_cubed_bound_multiplicative

theorem valuation_mul_pow (x : ℝ≥0) (m : ℤ) : neg_log (x ^ m) = m * neg_log x := by
  simp [neg_log, NNReal.coe_zpow, Real.log_zpow]

end log_cubed_bound_multiplicative

theorem main_result_18 : prop_implication_a_lattice_reduction_main_3 := by
  intro hC hA hB L Ω F _ _ _ _ _ _ t hb hg C b r hr
  obtain ⟨admissible_norm_applied, -, ⟨r', e, h_deformation, hli, hinv, log_height_rational_bound, -⟩, -, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.h_finite_dim_7 Ω F _
  have total_coeff_degree : ((2 : ℤ) • C.X.K + 0 : divisor_data Ω F).degree_2 = 4 * (genus_2 Ω F : ℤ) - 4 := by
    rw [add_zero, divisor_data.divisor_smul_coeff, hC.rank_formula_3 Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r := by
    have h1 := hC.finrank_degree Ω F ((2 : ℤ) • C.X.K + 0) (by rw [total_coeff_degree]; omega)
    rw [total_coeff_degree] at h1
    show finrank Ω (bounded_element_submodule Ω ((2 : ℤ) • C.X.K + 0)) = r
    omega
  have hr' : r' = r := by
    rw [← hdim, ← h_deformation, finrank_span_eq_card hli, Fintype.card_fin]
  subst hr'
  obtain ⟨g, c, h_g_le_n, hon⟩ := (hA.degree L Ω t hb F F F).lift_relation_to_base_field C.N (C.ν 2) r' e b hli log_height_rational_bound
    (by rw [h_deformation]; exact admissible_norm_applied.1 b)
  obtain ⟨hu, ⟨w, h_eval_eq_one, h_log_height_10⟩, -⟩ := (hA.mean L Ω t hb).pair_AD_satisfies C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, valuation_zero_eq_zero_reduced_basis_valuation] at h_log_height_10; linarith
  have indicator_ratio_in_p : ∀ k, e k ∈ C.X.R 2 0 := fun k => h_deformation ▸ Submodule.subset_span ⟨k, rfl⟩
  set S : Fin r' → F := fun i => ∑ k, g i k • e k with hS
  have s_in_sublattice : ∀ i, S i ∈ C.X.R 2 0 := fun i =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (indicator_ratio_in_p k)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := hon.apply i
    rw [h, zero_smul, hon.witt_map_zero] at h1
    exact zero_ne_one h1
  set n : Fin r' → ℤ := fun i => ⌊neg_log (b.1 (c i)) / b.stdBasis_x C.N⌋ with hn
  have hcs : ∀ i, (c i * w ^ (-n i)) • (w ^ n i • S i) = c i • S i := fun i => by
    rw [smul_smul, mul_assoc, ← zpow_add₀ hw0, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨fun i => (w ^ n i) • S i, fun i => c i * w ^ (-n i), ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (s_in_sublattice i)
    · have h_lin_indep_22 := hon.linear_independent_preserved
      have hle : Submodule.span Ω (Set.range fun i => c i • S i) ≤ C.X.R 2 0 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (s_in_sublattice i)
      have heq := Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card h_lin_indep_22, Fintype.card_fin, hdim])
      rw [← heq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show c i • S i ∈ _
      rw [← hcs i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro γ i
    have hfix : ∀ a ∈ C.N.1, γ a = a := fun a ha => γ.commutes ⟨a, ha⟩
    have term_nqxpzj : ∀ (a : Ω) (f : F), C.ρ γ (a • f) = γ a • C.ρ γ f := fun a f => by
      rw [Algebra.smul_def, map_mul, C.aeval_intertwining, ← Algebra.smul_def]
    show C.ρ γ (w ^ n i • ∑ k, g i k • e k) = w ^ n i • ∑ k, g i k • e k
    rw [term_nqxpzj, map_zpow₀, hfix w h_eval_eq_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [term_nqxpzj, hfix _ (h_g_le_n i k), hinv γ k]
  · have h3 : (fun i => (c i * w ^ (-n i)) • (w ^ n i • S i)) = fun i => c i • S i := funext hcs
    rw [h3]; exact hon
  · intro i
    have hbc : b.1 (c i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hc0 i)
    have hbw : b.1 w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
    rw [map_mul, map_zpow₀, log_mul_nonneg hbc (zpow_ne_zero _ hbw), log_cubed_bound_multiplicative.valuation_mul_pow, h_log_height_10]
    have h1 := Int.floor_le (neg_log (b.1 (c i)) / b.stdBasis_x C.N)
    have h2 := Int.lt_floor_add_one (neg_log (b.1 (c i)) / b.stdBasis_x C.N)
    rw [le_div_iff₀ hu] at h1
    rw [div_lt_iff₀ hu] at h2
    simp only [hn]
    push_cast
    constructor <;> nlinarith

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
