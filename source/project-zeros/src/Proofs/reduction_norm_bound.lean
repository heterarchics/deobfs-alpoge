module

public import Proofs.approximation_map_existence_3
public import Proofs.cone_module_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.reduction_norm_bound_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)
theorem reduction_bound_le_T {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) : norm_from_origin (R.sieve_map_definition a q X) ≤ sc.T := by
  classical
  obtain ⟨-, hIn, hn⟩ := approximation_map_existence.std_consequences ha
  have hmn : m ≤ sc.n := ha.2.1
  obtain ⟨-, -, g, ⟨-, -, -, supported_by_k_3⟩, -, h_main_implication_2⟩ := id ha
  obtain ⟨-, -, h_ae_nonsingular⟩ := approximation_map_existence.main_approximation_existence_approximation_map_existence_2 R ha hq hX
  obtain ⟨P, h_weighted_homog_sum, hP⟩ := prime_weight_structure.weight_exception_sum_bound.exists (sieve_parameter_context.depth sc m).ω h_ae_nonsingular (by norm_num)
  have scaled_eval_bound : P ∈ sc.ω.S := h_weighted_homog_sum
  rw [hn] at hP
  obtain ⟨E, hE⟩ := approximation_map_existence.exists_error_correction hc ha hq hX P scaled_eval_bound
  have hτ := sc.tau_positive_2
  have h_k_exists_2 : w.evasion_condition_field_sieve_construction_2 P m (sieve_parameter_context.depth sc m).τ E (fun _ => w.twisted_module_map 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by show sc.τ / 4 ≤ sc.τ; linarith)⟩
  have hd : dist (w.residual_map P (R.sieve_map_definition a q X)) (w.omega_is_good.cone_module_from_family P m (fun p => a p.2) E) ≤ sc.e := hP E h_k_exists_2
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P scaled_eval_bound
  have h_red := w.omega_is_good.cone_norm_bound P h7 (a := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (ϱ := 1)
    (fun p => (h_main_implication_2 p.2).1) (fun p μ _ => (h_main_implication_2 p.2).2.2 0 μ) (E := E) (by convert hE.1)
  have h_main_bound_3 : norm_from_origin (w.residual_map P (R.sieve_map_definition a q X)) = norm_from_origin (R.sieve_map_definition a q X) := (w.projection_preserves_norm_and_component (hIn scaled_eval_bound) _).2
  have distance_triangle_ineq : norm_from_origin (R.sieve_map_definition a q X) ≤ sc.e + norm_from_origin (w.omega_is_good.cone_module_from_family P m (fun p => a p.2) E) := by
    rw [← h_main_bound_3]
    calc norm_from_origin (w.residual_map P (R.sieve_map_definition a q X)) = dist (w.residual_map P (R.sieve_map_definition a q X)) 0 := rfl
      _ ≤ dist (w.residual_map P (R.sieve_map_definition a q X)) (w.omega_is_good.cone_module_from_family P m (fun p => a p.2) E) +
          dist (w.omega_is_good.cone_module_from_family P m (fun p => a p.2) E) 0 := dist_triangle _ _ _
      _ ≤ sc.e + norm_from_origin (w.omega_is_good.cone_module_from_family P m (fun p => a p.2) E) := add_le_add hd le_rfl
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_prod, Fintype.card_unit, one_mul, w.card_D_eq_finrank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hT := sc.sc_T_lower_bound
  have four_le_pow_d : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.supported_by_K_only 25 with h | h
    · linarith
    · have h2 : w.supported_by_K_only ^ 2 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have h_card_bound_8 : (7 : ℝ) ≤ P := by exact_mod_cast h7
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P scaled_eval_bound).2
  have log_witness_bound : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have h_log_bound_7 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_diag
  have h_log_norm_bound : (m : ℝ) * Real.log P ≤ sc.T := by
    have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    calc (m : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul hm' h_log_bound_7 log_witness_bound (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_bound_34
  have opaque_X_property_from_group_data : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P ≤ (sc.T / 2) ^ 2 := by
    rw [hcard, mul_assoc]
    calc (Fintype.card w.D : ℝ) * (m * Real.log P) ≤ (sc.T / 4) * sc.T :=
          mul_le_mul (by linarith) h_log_norm_bound (mul_nonneg (Nat.cast_nonneg _) log_witness_bound) (by linarith)
      _ ≤ (sc.T / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P) ≤ sc.T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    exact opaque_X_property_from_group_data
  have hC : norm_from_origin (w.omega_is_good.cone_module_from_family P m (fun p => a p.2) E) ≤ sc.T / 2 := by
    have := h_red
    simp only [NNReal.coe_one, one_mul] at this
    exact this.trans hsq
  have he1 : sc.e ≤ 1 := by
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.linear_log_cubic_bound]
  linarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.reduction_norm_bound_2
