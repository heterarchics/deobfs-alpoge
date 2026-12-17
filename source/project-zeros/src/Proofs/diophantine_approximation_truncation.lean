module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.continuous_lub_selection
public import Proofs.kernel_equivariance_local
public import Proofs.equidistribution_density
public import Proofs.projection_orth_decomp
public import Proofs.lattice_step_functions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.truncation_and_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem diophantine_approximation_bound_truncation_and_approximation_bounds : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r q : ℕ) [NeZero q] (t : ℝ) (X : product_finite_type → vec_mod_q E.w.D q), 1 ≤ m → (r : ℝ) ≤ E.Z → 0 ≤ t →
      t ≤ E.g.β * E.Z → E.size_condition_diophantine_approximation_main_10_3 m r q → uniform_random_variable X →
      E.S.lub_value (E.S.base_point (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X))) = 0 ∧
        dist (E.S.base_point (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X))) filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ 2 := by
  refine ⟨0, fun E _ m r q _ t X _ hr ht h_good_limit_3 _ hX => ⟨(E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound _ 0).2.1, ?_⟩⟩
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have hloc : Loc (E.lift_to_power r X) := hX.1.pair_relation_base fun ω ω' h => by
    simp only [main_structure_spectral_character_approximation.lift_to_power, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]
  have hH : H (E.lift_to_power r X) ≤ Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ r))) :=
    entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.entropy_bound_local hloc
  have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
  have hcard : (Fintype.card (vec_mod_q E.w.D (E.P ^ r)) : ℝ) = ((E.P : ℝ) ^ Fintype.card E.w.D) ^ r := by
    rw [show Fintype.card (vec_mod_q E.w.D (E.P ^ r)) = (E.P ^ r) ^ Fintype.card E.w.D by
      simp [vec_mod_q, Fintype.card_fun, ZMod.card]]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_log_bound_166 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
    Real.log_le_log (pow_pos hP _) E.pow_le
  have h_log_nonneg_39 : 0 ≤ Real.log E.Z := Real.log_nonneg one_point_weighted_sum_probabilistic_independence_bounds
  have h_l_ne_zero_2 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have nonvanishing_log_representation : Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ r))) ≤ E.Z ^ 2 := by
    rw [hcard, Real.log_pow]
    calc (r : ℝ) * Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ E.Z * Real.log E.Z :=
          mul_le_mul hr h_log_bound_166 (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast E.p.1.P.prop.one_lt.le)))
            (by linarith)
      _ ≤ E.Z * E.Z := mul_le_mul_of_nonneg_left h_l_ne_zero_2 (by linarith)
      _ = E.Z ^ 2 := by ring
  have h1 : norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power r X)) ^ 2 ≤ E.Z ^ 2 := by
    rw [norm_sq_W_eq_H hloc]
    exact hH.trans nonvanishing_log_representation
  have h0 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction E.w.W (E.lift_to_power r X))
  have hn : norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power r X)) ≤ E.Z := by nlinarith
  have hc' : norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power r X)).is_rat_of ≤ norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power r X)) := by
    have h2 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp (by rw [finite_strict_complete_distance.val_eq_M_val]; exact E.w.W.mass) (kernel_quotient_path_construction E.w.W (E.lift_to_power r X))
    have h3 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction E.w.W (E.lift_to_power r X)).is_rat_of
    nlinarith [sq_nonneg (kernel_quotient_path_construction E.w.W (E.lift_to_power r X)).step_mean]
  have htA : t ≤ (E.A : ℝ) := by
    simp only [main_structure_spectral_character_approximation.A, Real.coe_toNNReal']
    exact h_good_limit_3.trans (le_max_left _ _)
  calc dist (E.S.base_point (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X))) filtration_data_field_galois_approximation.o
        = norm_from_origin (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r X)).is_rat_of := E.S.pair_equiv_fin_mul.dist_projection_to_origin_eq_norm _
    _ = t * norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power r X)).is_rat_of := by rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal, Real.coe_toNNReal _ ht]
    _ ≤ t * E.Z ^ 2 := mul_le_mul_of_nonneg_left (hc'.trans (hn.trans (by nlinarith))) ht
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_right htA (by positivity)

end spectral_character_approximation.main_structure_spectral_character_approximation.truncation_and_approximation_bounds

end
