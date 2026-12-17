import Proofs.moment_matrix_scaling
import Proofs.matrix_map_lattice_preservation
import Proofs.matrix_determinant_degree_bound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_moment_matrix

variable {A : adelic_structure} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : witt_vector_structure_algebraic_number_theory_minkowski A F} {e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F)}

private theorem log_factorial_multiplication_bound (m n : ℕ) (hn : 0 < n) :
    entropy_bound_m (m * (2 * n)) ≤ 2 * n * (entropy_bound_m m + m * (1 + Real.log n)) := by
  unfold entropy_bound_m
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have nonvanishing_log_representation : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [nonvanishing_log_representation]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]

private theorem matrix_coefficient_nat_abs_bound (he : house_bound_for_basis e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, log_house (t k i) ≤ c) (k : κ × integral_data F) (i : ι × integral_data F) :
    (scaled_repr_matrix e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (log_house (t k.1 i.1)) := by
    rw [log_house, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (coeff_height_bound_number_field_moment_matrix e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((scaled_repr_matrix e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'

private theorem log_ceil_exp_upper_bound {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]

theorem degree_bound_preservation_under_admissible_scaling (d : entropy_structure A) (power_2 : graded_module_with_power_structure (ω := ω) B) (he : house_bound_for_basis e) :
    degree_bound_condition_algebraic_number_theory_minkowski (admissible_family_scaled power_2.tostructure_with_basis_and_compatibility e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set valuation_frame_bundle := power_2.tostructure_with_basis_and_compatibility
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := extend_submodule_to_product valuation_frame_bundle e S
  have hY : A.sub_module_closure_inductive Y := transfer_preserves_finite_index valuation_frame_bundle e hS
  have hsum := d.summable (scaled_repr_matrix e t) Y hY
  have hidx : ∀ ℓ, A.local_relation_at_prime ℓ (scaled_repr_matrix e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.relation_defect ℓ t S) := fun ℓ => by
    rw [doubling_identity_for_A, rank_times_B_equals_A power_2]
  have hfin : ∀ ℓ, B.relation_defect ℓ t S ≠ ∞ := fun ℓ htop => adelic_structure.bilinear_pairing_finite ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have finrank_eq_2 : ∀ ℓ, A.local_relative_measure ℓ (scaled_repr_matrix e t) Y = 2 * finrank ℚ F * (B.relation_defect ℓ t S).toReal := fun ℓ => by
    rw [adelic_structure.smith_invariant_to_real, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (scaled_repr_matrix e t) Y ≤ A.galois_action_hom (scaled_repr_matrix e t) Y :=
    (adelic_structure.summable_log_adic_invariant hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (scaled_repr_matrix e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.relation_defect ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [finrank_eq_2]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := integer_matrix_height_bounds.lower_bound_on_limit d hY hq (matrix_coefficient_nat_abs_bound he t ht)
  rw [entropy_structure.atom_2, ← sub_module_inf_map_commute valuation_frame_bundle e t S, ← map_commutes_with_reduction_mod_p valuation_frame_bundle e t S, volume_scaling_by_finrank_number_field_moment_matrix_3] at hvol
  have nonvanishing_log_representation := log_ceil_exp_upper_bound hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have h_log_inverse_eq : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + log_discr_bound F := by
    unfold log_discr_bound
    linarith
  have hlg := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) : B.M.Sub κ)
  have H_product_rule := mul_le_mul_of_nonneg_left h_log_inverse_eq (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × integral_data F) + Fintype.card (κ × integral_data F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have filter_eval_clear_denominator := log_factorial_multiplication_bound (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at filter_eval_clear_denominator
  push_cast at filter_eval_clear_denominator
  simp only [admissible_family_scaled_deg]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.relation_defect ℓ t S).toReal
  set R := finite_strict_complete_distance.log_cubed_bound (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) : B.M.Sub κ) * (c + log_discr_bound F) +
      2 * (entropy_bound_m (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (extend_submodule_to_product valuation_frame_bundle e (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) ⊥)) / (2 * D) -
      d.deg (extend_submodule_to_product valuation_frame_bundle e (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (extend_submodule_to_product valuation_frame_bundle e (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) ⊥)) / (2 * D) -
        d.deg (extend_submodule_to_product valuation_frame_bundle e (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t))) / (2 * D) + σ) = d.deg Y -
        d.deg (extend_submodule_to_product valuation_frame_bundle e (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) ⊥)) -
        d.deg (extend_submodule_to_product valuation_frame_bundle e (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have inverse_complexity_factor : 2 * D * R = 2 * D * finite_strict_complete_distance.log_cubed_bound (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) : B.M.Sub κ) * (c + log_discr_bound F) +
        2 * (2 * D * (entropy_bound_m (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [inverse_complexity_factor]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end number_field_moment_matrix

end bounded_height_framework.algebraic_number_theory_minkowski
