module
public import Proofs.depth_function_bounds
import Proofs.valuation_continuity_isometry

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

private theorem lam_squared_log_bound {u : ℕ → ℕ} (h : (transcendental_witness.inf u).base_change_data R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < (transcendental_witness.inf u).depth R := h.2.2 u rfl
  have lim := (h.2.1.log_limit_convergence).1
  have h_kernel_mono := R.left_kernel_of_one_minus_eps.mono_left R.hU
  refine ⟨2 / (transcendental_witness.inf u).depth R, ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pos)), R.hU S.lambda_bounded_by_D,
    h_kernel_mono.eventually_ge_atTop 1] with i nonvanishing_log_representation is_homogeneous_2 left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : (0 : ℝ) < R.J i := by linarith
  have tower_one_lower_bound : (transcendental_witness.inf u).depth R / 2 * R.J i < Real.log (u i) := (lt_div_iff₀ j_squared_eq_neg_one).1 nonvanishing_log_representation
  have sq : (S.lam i : ℝ) ^ 2 ≤ R.J i := by
    calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
      _ = R.J i ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one.le]
        norm_num
      _ ≤ R.J i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (by norm_num)
      _ = R.J i := Real.rpow_one _
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith

private theorem nonempty_d : Nonempty (S.d.ultrafilter_limit_structure_height_and_prime_bounds R.U (fun i => 2 ^ S.lam i ^ 2) S.lam) := by
  refine S.d.ultrafilter_witness_nonempty R.U R.hU _ S.lam (S.lam_tendsto_atTop_asymptotic_bounds_and_scaling.mono_left R.hU)
    ⟨1 / Real.log 2, .of_forall fun i => ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_pow]
  field_simp
  rfl

theorem exists_and (u : ℕ → ℕ) : ∃ v : S.embedding_data_witness_weighted_valuation_2, (transcendental_witness.inf u).base_change_data R → v.entropy_admissibility ∧ height_pairing_axioms u v := by
  by_cases h : (transcendental_witness.inf u).base_change_data R
  · obtain ⟨c, hc⟩ := lam_squared_log_bound S h
    obtain ⟨P⟩ := S.d.ultrafilter_witness_nonempty R.U R.hU u S.lam (S.lam_tendsto_atTop_asymptotic_bounds_and_scaling.mono_left R.hU) ⟨c, hc⟩
    obtain ⟨ι, hι, is_rat_of, val⟩ := exists_isometric_cls_embedding P
    exact ⟨def_from_map P ι, fun _ => ⟨property_witness_weighted_valuation_2 hι is_rat_of val, property_witness_weighted_valuation_3 hι val⟩⟩
  · obtain ⟨P⟩ := nonempty_d S
    exact ⟨def_from_map P (exists_isometric_cls_embedding P).choose, fun h' => absurd h' h⟩

end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
