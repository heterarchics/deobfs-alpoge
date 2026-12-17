module
public import Proofs.support_approximation
public import Proofs.galois_approximation_main
public import Proofs.move_group_energy_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem main_field_estimate (hI : isometry_on_units w.tomasking_structure) {Γ type_2 : Type} [Fintype Γ] [Fintype type_2] (Θ : transcendental_witness L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (transcendental_witness L))
    (param_index_for_constant : (saturation_set → Γ) → w.W.M.F) (h_diag_eq_pow : Eqv param_index_for_constant) (h_ring_int_ne_zero : ∀ X, proper_analytic_action_data X → is_nonpositive_on_special_set (param_index_for_constant X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, proper_analytic_action_data X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (param_index_for_constant X) ≤ ε' ∧ p_adic_norm_formula (proj_onto_set y₀) ≤ δ) (hζ : ∀ X, proper_analytic_action_data X → p_adic_norm_formula (param_index_for_constant X) ≤ ζ)
    (t : transcendental_witness L → (saturation_set → Γ × type_2) → w.W.M.F) (ht : ∀ p, eqv_and_measurable_structure (t p))
    (htp : ∀ p E, proper_analytic_action_data E → field_surj_onto w.tomasking_structure (t p E))
    (r : (p : transcendental_witness L) → (saturation_set → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, proper_analytic_action_data G → is_nonpositive_on_special_set (r p G)) (γ ϱ : transcendental_witness L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : saturation_set → Γ) (Rx : saturation_set → type_2) (G : saturation_set → Θ p), proper_analytic_action_data (pair_height_add (pair_height_add X Rx) G) →
      γ p ≤ (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (param_index_for_constant X) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (t p (pair_height_add X Rx) ⊞₂ r p G)))
    (h_kernel_cond : ∀ p ∈ Ps, ∀ (X : saturation_set → Γ) (Rx : saturation_set → type_2) (G : saturation_set → Θ p), proper_analytic_action_data (pair_height_add (pair_height_add X Rx) G) →
      p_adic_norm_formula (t p (pair_height_add X Rx) ⊞₂ r p G) ≤ ϱ p ∧ p_adic_norm_formula (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (is_bounded_element_bounded_integer_matrix_constructions : Fin N → saturation_set → Γ) (h_matrix_map : Fin N → saturation_set → type_2)
    (hU : proper_analytic_action_data fun ω i => (is_bounded_element_bounded_integer_matrix_constructions i ω, h_matrix_map i ω))
    (I : Fin N → Finset pair_index_type_entropy_decomposition_determinant) (hIn : ∀ i, DependsOn (pair_height_add (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)) (I i : Set pair_index_type_entropy_decomposition_determinant))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.geometric_data) (hν : ν.supp = Ps)
    (h_pos_pow : ∀ p ∈ Ps, ν.n p = (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (span_of_finset_pairwise Finset.univ fun i => t p (pair_height_add (is_bounded_element_bounded_integer_matrix_constructions i) (h_matrix_map i)))) :
    let S : ℝ := N * (R + 2)
    let error_term_def : ℝ := N * w.supported_by_K_only * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + error_term_def) ∧
      dist y (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √N * ε' + 5 * N * δ ∧
      w.corrected_integral_def ν y ≤ N * D - ∑ p ∈ Ps, w.normalized_log_norm_field_ext_galois_submodule p *
        (N * (γ p - ε' * ϱ p) - (√N * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) + error_term_def := by
  intro S error_term_def
  obtain ⟨y, x, rho_pos_3, hy, -, hyb, hb, hx0, hxb, hxn, scale_step_eq⟩ := main_approximation_theorem_field_galois_approximation_2 w hI Θ Ps param_index_for_constant h_diag_eq_pow h_ring_int_ne_zero hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ h_kernel_cond hN is_bounded_element_bounded_integer_matrix_constructions h_matrix_map hU I hIn hId ν h_pos_pow
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_sqrt_pos : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have h_sqrt_sq : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by positivity)
  have c_le_sq : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  set ε₁ : ℝ := ε' + √(N : ℝ) * δ with hε₁
  have h_transfer_6 : ε' ≤ ε₁ := by rw [hε₁]; have := mul_nonneg h_sqrt_pos hδ.le; linarith
  have h_j_yb_ne_zero : dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ fun i => param_index_for_constant (is_bounded_element_bounded_integer_matrix_constructions i)) ≤ √(N : ℝ) * ε₁ := by
    rw [hε₁, mul_add, ← mul_assoc, h_sqrt_sq]; exact hyb
  have h_abv_pos : ∀ p ∈ Ps, ∀ i, γ p - ε₁ * ϱ p ≤ (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (y i) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (x p)) := by
    intro p hp i
    have := hxb p hp i
    have := mul_le_mul_of_nonneg_right h_transfer_6 (rho_pos_3 p hp)
    linarith
  obtain ⟨v, boolean_component_weight, h_val_lt_one_6, h_denominator_one⟩ := support_approximation_bound w hN Ps ν hν hR hδ hδ1 γ ϱ rho_pos_3 _ y hy h_j_yb_ne_zero hb x hx0 h_abv_pos hxn scale_step_eq
  refine ⟨v, boolean_component_weight, ?_, ?_⟩
  · have : √(N : ℝ) * ε₁ + 4 * N * δ = √(N : ℝ) * ε' + 5 * N * δ := by
      rw [hε₁, mul_add, ← mul_assoc, h_sqrt_sq]; ring
    linarith
  · refine h_denominator_one.trans ?_
    have log_height_bound_2 : ∀ p ∈ Ps, w.normalized_log_norm_field_ext_galois_submodule p * (N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p) ≤
        w.normalized_log_norm_field_ext_galois_submodule p * (N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p) := by
      intro p hp
      have hl : 0 ≤ w.normalized_log_norm_field_ext_galois_submodule p :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P.2.one_lt).le)) (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hl
      have h_r_lt_poly_f := rho_pos_3 p hp
      have hn_apply : (N : ℝ) * √(N : ℝ) ≤ N ^ 2 := by nlinarith
      have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have hk : 0 ≤ δ * ϱ p := mul_nonneg hδ.le h_r_lt_poly_f
      have e1 : N * (γ p - ε₁ * ϱ p) - (√(N : ℝ) * (ζ + ε₁) + 16 * N ^ 2 * δ) * ϱ p =
          N * (γ p - ε' * ϱ p) - (√(N : ℝ) * (ζ + ε') + 32 * N ^ 2 * δ) * ϱ p
            + (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) := by
        rw [hε₁]; linear_combination (-(δ * ϱ p)) * h_sqrt_sq
      rw [e1]
      have : 0 ≤ (16 * N ^ 2 - N * √(N : ℝ) - N) * (δ * ϱ p) :=
        mul_nonneg (by nlinarith) hk
      linarith
    have := Finset.sum_le_sum log_height_bound_2
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
