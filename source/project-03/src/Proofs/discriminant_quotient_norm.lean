module
public import Proofs.iterated_growth_bounds
public import Proofs.minkowski_torsion_module

@[expose] public section

noncomputable section

open NumberField Module
open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

private lemma geometric_series_upper_bound (d D : ℕ) (hD : 1 ≤ D) :
    1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤
      ((d * 2 ^ ((d + 1) * d) + 1 : ℕ) : ℝ) * (D : ℝ) ^ (d * 2 ^ ((d + 1) * d) + 1) := by
  set c := d * 2 ^ ((d + 1) * d) + 1 with hc
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdc : d ≤ c := by
    have : d ≤ d * 2 ^ ((d + 1) * d) := Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)
    omega
  have log_height_bound_2 : ∀ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤ 2 ^ ((d + 1) * d) * (D : ℝ) ^ c := by
    intro i hi
    have fiber_product_construction : i < d := Finset.mem_range.mp hi
    rw [mul_pow, ← pow_mul]
    gcongr
    · exact one_le_two
    · omega
  calc 1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i
      ≤ (D : ℝ) ^ c + ∑ _i ∈ Finset.range d, 2 ^ ((d + 1) * d) * (D : ℝ) ^ c :=
        add_le_add (one_le_pow₀ hD1) (Finset.sum_le_sum log_height_bound_2)
    _ = (c : ℝ) * (D : ℝ) ^ c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc]
        push_cast
        ring

private lemma iterate_growth_bound_quotient_norm_decomposition {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b d : ℕ} (hd : d ≤ G^[i] b) :
    d * 2 ^ ((d + 1) * d) + 1 ≤ G^[i + 5] b := by
  have h1 : d + 1 ≤ G^[i + 1] b := hG.iterate_succ_strict_growth hd
  have h2 : (d + 1) * d ≤ G^[i + 2] b := hG.dual_scalar_mul_le h1 (hG.up hd (by omega))
  have h3 : 2 ^ ((d + 1) * d) ≤ G^[i + 3] b := hG.two_pow_le_next_iterate h2
  have h4 : d * 2 ^ ((d + 1) * d) ≤ G^[i + 4] b := hG.dual_scalar_mul_le (hG.up hd (by omega)) h3
  exact hG.iterate_succ_strict_growth h4

theorem number_field_discriminant_bound_quotient_norm_decomposition {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} (K : Type) [Field K] [NumberField K]
    (hd : finrank ℚ K ≤ G^[i] b) :
    ∃ κ : ℝ, 1 ≤ κ ∧ κ ≤ (G^[i + 6] b : ℕ) * ((discr K).natAbs : ℝ) ^ G^[i + 6] b ∧ approximation_property_quotient_norm_decomposition K κ ∧
      bounded_denominator_approximation_quotient_norm_decomposition K (⌈8 * κ⌉₊ ^ finrank ℚ K) := by
  obtain ⟨θ, hθ, hH⟩ := power_of_two_generator_bound K
  have hD1 : (1 : ℝ) ≤ (discr K).natAbs := discriminant_natAbs_at_least_one K
  have hD : 1 ≤ (discr K).natAbs := by exact_mod_cast hD1
  set d := finrank ℚ K
  set c := d * 2 ^ ((d + 1) * d) + 1
  have hc : c ≤ G^[i + 6] b := hG.up (iterate_growth_bound_quotient_norm_decomposition hG hd) (by omega)
  refine ⟨1 + ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j, ?_, ?_,
    opaque_height_bound_implies_lattice_bound embeddings_span_power_basis_alias K θ _ hθ hH,
    height_bound_implies_pow_bound_main embeddings_span_power_basis_alias K θ _ hθ hH⟩
  · have : 0 ≤ ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  · refine (geometric_series_upper_bound d _ hD).trans ?_
    have hc' : (c : ℝ) ≤ (G^[i + 6] b : ℕ) := by exact_mod_cast hc
    gcongr

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
