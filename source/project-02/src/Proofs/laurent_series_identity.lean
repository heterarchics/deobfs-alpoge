import Proofs.hensel_dvr_implications
import Proofs.hahn_series_ring_hom_4
import Proofs.hahn_series_linear_map_3
import Proofs.valuation_subalgebra_homogeneous
import Proofs.valuation_ring_aeval

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle hahn_series_ring_hom_transfer hahn_series_linear_map valuation_order_homogeneous_existence valuation_ring_aeval

private theorem identity_map_on_laurent_series {F : Type} [Field F] (y : F⸨X⸩) : y.map (RingHom.id F) = y := by
  ext n
  rfl

private theorem monic_laurent_series_property_subalgebra_extension_existence {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : leading_term_at_k k y := by
  have hy : y ≠ 0 := by
    intro h
    simp [h] at hl
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho])⟩
  rw [← ho, ← hl, HahnSeries.leadingCoeff_eq]

theorem module_main_result_4 : eight_hypotheses_implies_extended_curve_data := by
  intro cells pair_step_hensel position implies_valuation_transcendence integral_closure_clearing smooth_discriminant number_field_subalgebra_property_holds δ Δ hδ hΔ F _ _ G x hG aeval_homogeneous_scaling_span_integrality_transcendence hx hx0
  obtain ⟨G₀, X₀, X, ρ, l, hpos, hX, hl, h_le_bound, hreg⟩ :=
    homogeneous_polynomial_zero_decomposition pair_step_hensel position G x hG aeval_homogeneous_scaling_span_integrality_transcendence hx hx0
  have h_minkowski_eq : special_subalgebra X = special_subalgebra X₀ := by
    simpa only [identity_map_on_laurent_series] using (hreg F (RingHom.id F)).1
  have hA : smooth_subalgebra_with_pole_count (genus_2 δ) (special_subalgebra X) := by
    rw [h_minkowski_eq]
    exact degree_at_least_three_implies_property cells pair_step_hensel implies_valuation_transcendence integral_closure_clearing smooth_discriminant hδ hpos
  have hg : 0 < genus_2 δ := Nat.choose_pos (by omega)
  refine ⟨X, ρ, hX, hA, fun w a hw ha h_weight_eq_one_2 => main_valuation_result pair_step_hensel position number_field_subalgebra_property_holds
    (fun h => existence_of_discriminant_like_element pair_step_hensel implies_valuation_transcendence integral_closure_clearing h) hδ hΔ hG aeval_homogeneous_scaling_span_integrality_transcendence hx hx0 hX w a hw ha h_weight_eq_one_2, ?_⟩
  intro E _ _ v ι μ hι
  set φ : F →+* E := algebraMap F E with hφ
  obtain ⟨C, h_proportionality, hCe, cramer_rule_det⟩ := (cells.height_with_iff.h_order_valuation F (genus_2 δ) (special_subalgebra X)).1 hA.2.1 hA.2.2
  obtain ⟨μ', Φ, hμ', hΦ, h_equiv_2⟩ := existence_of_unit_and_equiv cells C h_proportionality hCe cramer_rule_det v ι μ hι
  set exponent_sum : Fin 3 → E⸨X⸩ := fun i => (X i).map φ with hXE
  have h_height_bounds_mapped : hensel_lift_data (map φ G) (φ ∘ x) exponent_sum (ρ.map φ) := ((pair_step_hensel δ F G hG).2 x X ρ hX).2.1 E φ
  obtain ⟨h_obtained_component, ρ', h_bound_42, h_one_le_rho⟩ := ((pair_step_hensel δ E (map φ G) (hG.map φ)).2 (φ ∘ x) exponent_sum (ρ.map φ) h_height_bounds_mapped).2.2.1 μ' Φ hΦ
  obtain ⟨D, h_etale_chart_2, -, norm_quotient_ge_one⟩ := existence_of_discriminant_like_element pair_step_hensel implies_valuation_transcendence integral_closure_clearing hpos
  have hDF : D.ring = special_subalgebra X₀ := by
    have map_id_eq_x : D.map (RingHom.id F) = D := by
      cases D
      simp only [step_function_structure_matrix_step_filtration_foundations.map, identity_map_on_laurent_series]
    simpa only [map_id_eq_x, identity_map_on_laurent_series] using norm_quotient_ge_one F (RingHom.id F)
  have h_reg_eq : special_subalgebra exponent_sum = special_subalgebra (fun i => (X₀ i).map φ) := (hreg E φ).1
  have hDE : (D.map φ).ring = special_subalgebra exponent_sum := by rw [h_reg_eq, norm_quotient_ge_one E φ]
  have hmem : ∀ f ∈ special_subalgebra X, f.map φ ∈ special_subalgebra exponent_sum := by
    intro f hf
    rw [← hDE]
    exact ((cells.height_with_iff.ring_span_char F (genus_2 δ) D h_etale_chart_2).2.2.2.2.2.1 E φ).2.2.2.1 f (by rwa [hDF, ← h_minkowski_eq])
  have h_deformation : ∀ y ∈ Submodule.span E (Set.range ι), y ∈ special_subalgebra (Φ ∘ exponent_sum) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, rfl⟩ := h
      rw [h_equiv_2 f, ← h_obtained_component]
      exact Subalgebra.mem_map.2 ⟨_, hmem f.1 f.2, rfl⟩
    | zero => exact Subalgebra.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
    | smul a _ _ h =>
      exact subalgebra_closed_under_smul_from_base _ a h
  have hk : ∀ k ∈ Set.Icc (2 * genus_2 δ) (4 * genus_2 δ), ∃ y ∈ special_subalgebra (Φ ∘ exponent_sum), leading_term_at_k k y ∧
      bounded_support_step {w | v w ≤ 1} y := by
    intro k hk
    obtain ⟨y, hy, ho, hl, frame_derivative_formula⟩ := hι.2.2 k hk
    exact ⟨y, h_deformation y hy, monic_laurent_series_property_subalgebra_extension_existence ho hl, frame_derivative_formula⟩
  obtain ⟨y, hyr, integrality_result, hyv⟩ := hk (2 * genus_2 δ) ⟨le_rfl, by omega⟩
  obtain ⟨z, hzr, obtain_decomp, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := hk (2 * genus_2 δ + 1) ⟨by omega, by omega⟩
  obtain ⟨C', orbit_separation_bound, -, hc_exists_2⟩ := (cells.automorphism_ext_field E (genus_2 δ) (D.map φ)
    μ' (((cells.height_with_iff.ring_span_char F (genus_2 δ) D h_etale_chart_2).2.2.2.2.2.1 E φ).1)).2.1 Φ hΦ
  have c_prime_subset_range : C'.ring = special_subalgebra (Φ ∘ exponent_sum) := by rw [← hc_exists_2.2, hDE, h_obtained_component]
  have h_series_prop := hahn_series_property_preserved_under_map pair_step_hensel hpos φ
  obtain ⟨c, hc0, hc⟩ := (integral_closure_clearing δ E _ _ h_series_prop).2
  have c_le_x : ∀ j, Φ c * (Φ ∘ exponent_sum) j ∈ special_subalgebra (Φ ∘ exponent_sum) := by
    intro j
    have h₁ := (hreg E φ).2 c hc j
    rw [← h_reg_eq] at h₁
    rw [Function.comp_apply, ← map_mul, ← h_obtained_component]
    exact Subalgebra.mem_map.2 ⟨_, h₁, rfl⟩
  have h_log_bound_5 : ∑ i, φ (l i) * (φ ∘ x) i = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, hl, map_zero]
  have h_sum_ne_zero : ∑ i, φ (l i) • (Φ ∘ exponent_sum) i ≠ 0 := by
    have h₁ : ∑ i, φ (l i) • exponent_sum i = (∑ i, l i • X i).map φ := by
      ext n
      simp [hXE, Fin.sum_univ_three, map_add, map_mul]
    have h₂ : ∑ i, φ (l i) • (Φ ∘ exponent_sum) i = Φ (∑ i, φ (l i) • exponent_sum i) := by
      simp only [Function.comp_apply, map_sum, alg_equiv_smul]
    rw [h₂, h₁]
    intro h
    apply h_le_bound
    have h' : (∑ i, l i • X i).map φ = 0 := (map_eq_zero_iff Φ Φ.injective).1 h
    ext n
    have h₃ : φ (∑ i, l i * (X i).coeff n) = 0 := by
      simpa [map_sum, map_mul] using congrArg (fun s => s.coeff n) h'
    simpa using (map_eq_zero φ).1 h₃
  obtain ⟨c', n, H, H', hc', term_uauygn, hH, h_apply_27, kernel_nonzero, heq⟩ := homogeneous_pair_existence_valuation_order_homogeneous_existence cells hg h_bound_42 C'
    orbit_separation_bound c_prime_subset_range (fun i => φ (l i)) h_log_bound_5 h_sum_ne_zero (Φ c) ((map_ne_zero_iff Φ Φ.injective).2 hc0) c_le_x y z hyr hzr integrality_result obtain_decomp
  refine ⟨Φ ∘ exponent_sum, ρ', c', y, z, n, H, H', h_bound_42, ?_, integrality_result, obtain_decomp, hyv, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, hc', term_uauygn, hH, h_apply_27, kernel_nonzero, heq⟩
  rw [h_one_le_rho, hμ']
  rfl

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
