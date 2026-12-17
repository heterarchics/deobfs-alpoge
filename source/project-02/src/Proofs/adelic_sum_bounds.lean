module

public import Proofs.degree_truncation_shift
public import Proofs.log_absval_padic_sum
import Proofs.orthogonal_pair_projection

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace valuation_subring_data_reduced_basis_valuation
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : valuation_subring_data_reduced_basis_valuation 𝔏)

theorem busemann_b_zero_left (n : v.T.tonorm_structure_entropy_decomposition_determinant.X) : v.b 0 n = 0 := by
  simpa using v.b_scalar_linearity 0 0 0 n

theorem embed_is_lipschitz (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.scale_selection y) (v.scale_selection y') ≤ dist y y' :=
  (v.norm_map_lipschitz_and_bilinear_bounds y y').1.trans (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance v.sub_unit_has_trivial_valuation y y')

theorem b_lipschitz_estimate (y y' z z' : step_function_structure_entropy_decomposition_determinant 𝔏) :
    v.b y (v.scale_selection z) - v.b y' (v.scale_selection z') ≤ dist y y' * norm_from_origin z + norm_from_origin y' * dist z z' := by
  have atom_2 : ∀ w, v.atom_2 (v.scale_selection w) = 0 := fun w => (v.norm_map_lipschitz_and_bilinear_bounds w w).2.1
  have h₁ := (v.norm_map_lipschitz_and_bilinear_bounds y y').2.2.2.2 (v.scale_selection z) chain_of_boxes.o (atom_2 z) v.rank_of_zero_is_zero
  have h₂ := (v.norm_map_lipschitz_and_bilinear_bounds y' 0).2.2.2.2 (v.scale_selection z) (v.scale_selection z') (atom_2 z) (atom_2 z')
  rw [v.bilinear_form_at_zero, v.bilinear_form_at_zero, v.norm_map_distance_to_origin] at h₁
  rw [v.busemann_b_zero_left, v.busemann_b_zero_left] at h₂
  have e₁ : dist y.shift_by_neg_mean y'.shift_by_neg_mean * norm_from_origin z.shift_by_neg_mean ≤ dist y y' * norm_from_origin z :=
    mul_le_mul (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance v.sub_unit_has_trivial_valuation y y') (step_function_structure_entropy_decomposition_determinant.projective_height_bound v.sub_unit_has_trivial_valuation z) (norm_nonneg_normed_cone_structure_2 _) dist_nonneg
  have e₂ : dist y'.shift_by_neg_mean (0 : step_function_structure_entropy_decomposition_determinant 𝔏).shift_by_neg_mean * dist (v.scale_selection z) (v.scale_selection z') ≤ norm_from_origin y' * dist z z' :=
    mul_le_mul (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance v.sub_unit_has_trivial_valuation y' 0) (v.embed_is_lipschitz z z') dist_nonneg (norm_nonneg_normed_cone_structure_2 _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end valuation_subring_data_reduced_basis_valuation

namespace adelic_structure
variable {A : adelic_structure}

theorem adelic_term_vanishes_unramified {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.local_log_bilinear_form ℓ u y z = 0 := by
  rw [local_log_bilinear_form, h, Nat.cast_zero, ((A.pl ℓ).norm_map_lipschitz_and_bilinear_bounds z z).2.2.2.1, valuation_subring_data_reduced_basis_valuation.bilinear_form_at_zero, mul_zero]

theorem adelic_sum_converges (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.local_log_bilinear_form ℓ u y z) (A.modified_energy_functional u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.local_log_bilinear_form ℓ 0 y z = 0 := fun ℓ => adelic_term_vanishes_unramified (padicValInt.zero) y z
    simpa only [modified_energy_functional, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [adelic_pairing_prime_decomposition hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    adelic_term_vanishes_unramified (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z

theorem adelic_sum_lipschitz_bound (u : ℤ) (y y' z z' : A.M.F) :
    A.modified_energy_functional u y z - A.modified_energy_functional u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * norm_from_origin z + norm_from_origin y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((adelic_sum_converges u y z).sub (adelic_sum_converges u y' z'))
    ((log_absval_as_sum_padic_valuations u).mul_right _)
  have h := (A.pl ℓ).b_lipschitz_estimate y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [norm_smul_normed_cone_structure, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast] at h
  rw [local_log_bilinear_form, local_log_bilinear_form, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)

theorem adelic_sum_vanishes_at_zero (u : ℤ) (z : A.M.F) : A.modified_energy_functional u 0 z = 0 := by
  simp only [modified_energy_functional, local_log_bilinear_form, valuation_subring_data_reduced_basis_valuation.busemann_b_zero_left, mul_zero, finsum_zero]

theorem adelic_sum_absolute_bound (u : ℤ) (y z : A.M.F) : |A.modified_energy_functional u y z| ≤ Real.log |(u : ℝ)| * (norm_from_origin y * norm_from_origin z) := by
  have h₁ := adelic_sum_lipschitz_bound u y 0 z z
  have h₂ := adelic_sum_lipschitz_bound u 0 y z z
  rw [adelic_sum_vanishes_at_zero, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [norm_from_origin]; linarith, by rw [norm_from_origin]; linarith⟩

theorem adelic_sum_power_approximation {v' u : ℤ} (frame_derivative_formula : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.modified_energy_functional (v' * u ^ r) y z - A.modified_energy_functional u y w| ≤
      Real.log |(v' : ℝ)| * (norm_from_origin y * norm_from_origin z) + Real.log |(u : ℝ)| * (norm_from_origin y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.local_log_bilinear_form ℓ (v' * u ^ r) y z - A.local_log_bilinear_form ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (norm_from_origin y * norm_from_origin z) +
        Real.log ℓ * padicValInt ℓ u * (norm_from_origin y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul frame_derivative_formula (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [local_log_bilinear_form, local_log_bilinear_form, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have of_target : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * norm_from_origin z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, ← mul_smul, dist_smul_eq, dist_comm _ w, norm_from_origin]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).b_lipschitz_estimate y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).b_lipschitz_estimate y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left of_target (norm_nonneg_normed_cone_structure_2 y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (adelic_sum_converges (v' * u ^ r) y z).sub (adelic_sum_converges u y w)
  have bound := ((log_absval_as_sum_padic_valuations v').mul_right (norm_from_origin y * norm_from_origin z)).add
    ((log_absval_as_sum_padic_valuations u).mul_right (norm_from_origin y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end adelic_structure

end entropy_decomposition_determinant
