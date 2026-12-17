module

public import Proofs.step_function_degree_bounds
public import Proofs.padic_val_log_sum
import Proofs.projection_orth_decomp

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace theory_with_continuous_lub
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem prime_pl_coeff_zero (n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : v.b 0 n = 0 := by
  have h := v.b_scales_linearly 0 0 0 n
  rwa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, NNReal.coe_zero, zero_mul] at h

theorem is_lipschitz_continuous_lub_embedding (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.nonunit_iff_valuation_lt_one y) (v.nonunit_iff_valuation_lt_one y') ≤ dist y y' :=
  (v.g_lipschitz_and_bilinear_bound y y').1.trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist v.sub_unit_trivial y y')

private theorem b_lipschitz_in_second_arg_continuous_lub_embedding (y z z' : step_function_structure_entropy_decomposition_determinant 𝔏) :
    |v.b y (v.nonunit_iff_valuation_lt_one z) - v.b y (v.nonunit_iff_valuation_lt_one z')| ≤ p_adic_norm_formula y * dist z z' := by
  have h := (v.g_lipschitz_and_bilinear_bound y 0).2.2.2.2 (v.nonunit_iff_valuation_lt_one z) (v.nonunit_iff_valuation_lt_one z') (v.g_lipschitz_and_bilinear_bound z z).2.1
    (v.g_lipschitz_and_bilinear_bound z' z').2.1
  rw [v.prime_pl_coeff_zero, v.prime_pl_coeff_zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist v.sub_unit_trivial y 0) (v.is_lipschitz_continuous_lub_embedding z z') dist_nonneg
    dist_nonneg)

theorem b_joint_continuity_bound (y y' z z' : step_function_structure_entropy_decomposition_determinant 𝔏) :
    v.b y (v.nonunit_iff_valuation_lt_one z) - v.b y' (v.nonunit_iff_valuation_lt_one z') ≤ dist y y' * p_adic_norm_formula z + p_adic_norm_formula y' * dist z z' := by
  have h₁ := (v.g_lipschitz_and_bilinear_bound y y').2.2.2.2 (v.nonunit_iff_valuation_lt_one z) chain_of_boxes.o (v.g_lipschitz_and_bilinear_bound z z).2.1 v.rank_zero_eq_zero
  rw [v.b_at_origin_is_zero, v.b_at_origin_is_zero, sub_zero, sub_zero, v.dist_projection_to_origin_eq_norm] at h₁
  have h₂ := (le_abs_self _).trans (v.b_lipschitz_in_second_arg_continuous_lub_embedding y' z z')
  have h₃ : dist y.is_rat_of y'.is_rat_of * p_adic_norm_formula z.is_rat_of ≤ dist y y' * p_adic_norm_formula z :=
    mul_le_mul (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist v.sub_unit_trivial y y') (step_function_structure_entropy_decomposition_determinant.le_R v.sub_unit_trivial z) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)
      dist_nonneg
  linarith [(le_abs_self _).trans h₁]

end theory_with_continuous_lub

namespace matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem local_factor_vanishes_unramified {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.local_log_bilinear_form ℓ u y z = 0 := by
  rw [local_log_bilinear_form, h, Nat.cast_zero, ((A.pl ℓ).g_lipschitz_and_bilinear_bound z z).2.2.2.1, (A.pl ℓ).b_at_origin_is_zero, mul_zero]

private theorem local_factor_finite_support (u : ℤ) (y z : A.M.F) :
    (Function.support fun ℓ => A.local_log_bilinear_form ℓ u y z).Finite := by
  refine (u.natAbs.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
    fun ℓ hℓ => ?_
  have boolean_component_weight : padicValNat ℓ u.natAbs ≠ 0 := fun h => hℓ (local_factor_vanishes_unramified h y z)
  exact Nat.mem_primeFactors.2 ⟨ℓ.2, dvd_of_one_le_padicValNat (by omega),
    fun h => boolean_component_weight (by rw [h, padicValNat_zero_right])⟩

theorem local_factors_has_sum (u : ℤ) (y z : A.M.F) :
    HasSum (fun ℓ => A.local_log_bilinear_form ℓ u y z) (A.power_param u y z) := by
  rw [power_param, finsum_eq_sum _ (local_factor_finite_support u y z)]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by simpa using hℓ

private theorem abs_le_of_dominated_has_sum {f g : Nat.Primes → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (h : ∀ ℓ, |f ℓ| ≤ g ℓ) : |a| ≤ b :=
  abs_le.2 ⟨hasSum_le (fun ℓ => (neg_le_neg (h ℓ)).trans (neg_abs_le (f ℓ))) hg.neg hf,
    hasSum_le (fun ℓ => (le_abs_self _).trans (h ℓ)) hf hg⟩

theorem global_factor_continuity_bound (u : ℤ) (y y' z z' : A.M.F) :
    A.power_param u y z - A.power_param u y' z' ≤
      Real.log |(u : ℝ)| * (dist y y' * p_adic_norm_formula z + p_adic_norm_formula y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((local_factors_has_sum u y z).sub (local_factors_has_sum u y' z'))
    ((has_sum_log_padic_val_int u).mul_right _)
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h := (A.pl ℓ).b_joint_continuity_bound y y' ((padicValInt ℓ u : ℝ≥0) • z)
    ((padicValInt ℓ u : ℝ≥0) • z')
  rw [normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal] at h
  simp only [local_log_bilinear_form, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) hl
  push_cast
  ring

theorem adelic_sum_vanishes_at_zero (u : ℤ) (z : A.M.F) : A.power_param u 0 z = 0 := by
  simp only [power_param, local_log_bilinear_form, theory_with_continuous_lub.prime_pl_coeff_zero, mul_zero, finsum_zero]

theorem global_factor_absolute_bound (u : ℤ) (y z : A.M.F) :
    |A.power_param u y z| ≤ Real.log |(u : ℝ)| * (p_adic_norm_formula y * p_adic_norm_formula z) := by
  have h₁ := global_factor_continuity_bound u y 0 z z
  have h₂ := global_factor_continuity_bound u 0 y z z
  rw [adelic_sum_vanishes_at_zero, sub_zero] at h₁
  rw [adelic_sum_vanishes_at_zero, dist_comm (0 : A.M.F)] at h₂
  simp only [dist_self, mul_zero, add_zero, normed_smul_metric_space.norm_zero_normed_cone_structure_3] at h₁ h₂
  change _ ≤ Real.log |(u : ℝ)| * (p_adic_norm_formula y * p_adic_norm_formula z) at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem evaluate_at_flat_scaled_argument_difference_bound {v' u : ℤ} (boolean_component_weight : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.power_param (v' * u ^ r) y z - A.power_param u y w| ≤
      Real.log |(v' : ℝ)| * (p_adic_norm_formula y * p_adic_norm_formula z) +
        Real.log |(u : ℝ)| * (p_adic_norm_formula y * dist w ((r : ℝ≥0) • z)) := by
  refine abs_le_of_dominated_has_sum ((local_factors_has_sum _ y z).sub (local_factors_has_sum u y w))
    (((has_sum_log_padic_val_int v').mul_right _).add ((has_sum_log_padic_val_int u).mul_right _))
    fun ℓ => ?_
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have hk : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + r * padicValInt ℓ u := by
    rw [padicValInt.mul boolean_component_weight (pow_ne_zero r hu), padicValInt, padicValInt, Int.natAbs_pow,
      padicValNat.pow]
    rfl
  set a := padicValInt ℓ v'
  set c := padicValInt ℓ u
  have e : ((r * c : ℕ) : ℝ≥0) • z = (c : ℝ≥0) • (r : ℝ≥0) • z := by
    rw [← mul_smul, Nat.cast_mul, mul_comm]
  have hd : dist (((a + r * c : ℕ) : ℝ≥0) • z) ((c : ℝ≥0) • w) ≤
      a * p_adic_norm_formula z + c * dist w ((r : ℝ≥0) • z) := by
    refine (dist_triangle _ (((r * c : ℕ) : ℝ≥0) • z) _).trans_eq ?_
    rw [normed_smul_metric_space.dist_smul_eq, e, normed_smul_metric_space.dist_smul_nnreal, dist_comm w]
    push_cast
    rw [add_sub_cancel_right, abs_of_nonneg (by positivity)]
    rfl
  simp only [local_log_bilinear_form, hk, ← mul_sub, abs_mul, abs_of_nonneg hl]
  calc _ ≤ Real.log ℓ * (p_adic_norm_formula y * (a * p_adic_norm_formula z + c * dist w ((r : ℝ≥0) • z))) :=
        mul_le_mul_of_nonneg_left (((A.pl ℓ).b_lipschitz_in_second_arg_continuous_lub_embedding y _ _).trans
          (mul_le_mul_of_nonneg_left hd (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _))) hl
    _ = _ := by ring

end matroid_structure_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
