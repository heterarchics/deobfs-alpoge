module

public import Proofs.stepped_point_degree_decomposition
public import Proofs.binomial_weighted_filtration
public import Proofs.poly_degree_bounds_2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem diagonal_coefficient_bound {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

structure triple_complementary_flag (M : finite_strict_complete_distance.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  is_step_fn_filtration : is_step_function_matrix_step_filtration_foundations x₀ R
  pair_snd_has_int_bound : is_step_function_matrix_step_filtration_foundations x' R
  is_step_fn_2 : is_step_function_matrix_step_filtration_foundations x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace triple_complementary_flag
variable (T : triple_complementary_flag M)

def sl3_generators (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem generator_det_one (v : Fin 3) : (sl3_generators K v).det ≠ 0 := by fin_cases v <;> simp [sl3_generators, Matrix.det_fin_two]

theorem pairwise_cross_product_nondegenerate : Pairwise fun v w => sl3_generators K v 0 0 * sl3_generators K w 0 1 ≠ sl3_generators K v 0 1 * sl3_generators K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [sl3_generators]

theorem x_values_in_radius (v : Fin 3) : is_step_function_matrix_step_filtration_foundations (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.is_step_fn_filtration, T.pair_snd_has_int_bound, T.is_step_fn_2]

def subtype_structure_instance : bounded_degree_polynomial_system M 3 := ⟨sl3_generators K, generator_det_one, pairwise_cross_product_nondegenerate, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.x_values_in_radius⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem A_monotone_effective_complexity_bounds : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem A_prime_monotone : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
theorem dimension_equals_three_R : T.subtype_structure_instance.total_rank_sum = 3 * T.R := by simp [bounded_degree_polynomial_system.total_rank_sum, subtype_structure_instance]

theorem A_A_prime_intersect_trivial {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem x0_xprime_sum_zero : T.x₀.step_mean + T.x'.step_mean = 0 := by
  have h₀ := T.is_step_fn_filtration.F_image_has_zero_mean
  have h' := T.pair_snd_has_int_bound.F_image_has_zero_mean
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), log_cubed_bound (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), log_cubed_bound (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * M.top_val := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.top_val) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← modular_law, h.sup_eq_top, h.inf_eq_bot, val_bot_eq_zero_matroid_filtration_valuation, add_zero, finite_strict_complete_distance.top_val]
  linarith

theorem reversal_action_on_matrix (e : ℕ) (y : Fin e → M.W) (i : Fin e) : base_tag_true M.W (matrix_to_companion_matrix (sl3_generators K 1) e) y i = y i.rev := by
  rw [mulVec_apply_x, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [matrix_to_companion_matrix, matrix_row_to_poly, sl3_generators, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [matrix_to_companion_matrix, matrix_row_to_poly, sl3_generators, coeff_X_pow, this]

theorem scalar_inverse_property (e : ℕ) : binomial_matrix_filtration_bounds_and_binomial_weights K e * matrix_to_companion_matrix (sl3_generators K 2) e = 1 := by
  ext j k
  have bas : pair_valuation_existence.basis_repr_decomposition (sl3_generators K 2) e k = (X - C 1) ^ (k : ℕ) := by simp [pair_valuation_existence.basis_repr_decomposition, matrix_row_to_poly, sl3_generators, sub_eq_add_neg]
  have h := pair_valuation_existence.linear_map_coeff_expansion_polynomial_basis_filtration_scaling (taylor (1 : K)) (pair_valuation_existence.basis_poly_degree_lt_e (sl3_generators K 2) k.2) j
  have h_taylor_eq_pow : taylor (1 : K) (pair_valuation_existence.basis_repr_decomposition (sl3_generators K 2) e k) = X ^ (k : ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [h_taylor_eq_pow, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem rank_three_height_bound (e : ℕ) : T.subtype_structure_instance.atom_collection e ≤ poly_degree_bound_structure T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v, ∃ y : Fin e → M.W, (∀ j : Fin e, y j ∈ le_shift_bound ((T.subtype_structure_instance.z v).step (T.R - j))) ∧
      base_tag_true M.W (matrix_to_companion_matrix (sl3_generators K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (singletons_iInf fun j : Fin e =>
      (T.subtype_structure_instance.z v).step (T.subtype_structure_instance.R v - j)).map (matrix_to_companion_matrix (T.subtype_structure_instance.g v) e)) v hf
    exact ⟨y, (pi_sub_mem_iff _ _).1 hy, h⟩
  refine ⟨(pi_sub_mem_iff _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show sl3_generators K 0 = 1 from rfl, charpoly_one_x, mulVec_one_x]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [reversal_action_on_matrix, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_coe, SetLike.mem_coe, Submodule.mem_comap, matrix_apply_mul, scalar_inverse_property, mulVec_one_x]
    refine (pi_sub_mem_iff _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

def mod_index (s d : ℕ) : ℝ := log_cubed_bound (T.P (T.R - s)) - log_cubed_bound (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem nonneg_three_step_matrix_construction_2 (s d : ℕ) : 0 ≤ T.mod_index s d := sub_nonneg.2 (rank_mono_2 (val_leq_P_l _ _))

def set_closed_under_vanishing_equivalence (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, log_cubed_bound (T.x₁.step ((3 * T.R : ℕ) - j)) - log_cubed_bound (T.subtype_structure_instance.atom_collection e)

theorem partial_sum_nonneg_three_step_matrix_construction {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.set_closed_under_vanishing_equivalence e := by
  have := rank_mono_2 (T.rank_three_height_bound e)
  rw [constrained_submodule_trivial fun i hi => T.A_A_prime_intersect_trivial he hi, val_bot_eq_zero_matroid_filtration_valuation] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => rank_nonneg_matrix_rank_submodule _))

theorem sum_le_partial_sum (t : ℕ) : ∑ s ∈ Finset.range t, T.mod_index s (t - s) ≤ T.set_closed_under_vanishing_equivalence (2 * T.R + t) := by
  have h := (rank_mono_2 (T.rank_three_height_bound (2 * T.R + t))).trans
    (weight_bound_for_shifted_sequence T.A_monotone_effective_complexity_bounds T.A_prime_monotone (fun i hi => T.A_A_prime_intersect_trivial le_rfl hi) t T.R)
  simp only [mod_index, Finset.sum_sub_distrib, set_closed_under_vanishing_equivalence, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => rank_nonneg_matrix_rank_submodule _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

variable [Infinite K]

theorem double_sum_closed_form_three_step_matrix_construction_2 {z : M.F} {ρ : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), log_cubed_bound (z.step (ρ - j)) =
      (norm_from_origin z ^ 2 + (2 * ρ + 1) * z.step_mean + ρ * (ρ + 1) * M.top_val) / 2 := by
  let D : bounded_degree_polynomial_system M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp : ((1, 1) : K × K) ≠ 0 := by simp
  have hR : D.total_rank_sum = ρ := by simp [bounded_degree_polynomial_system.total_rank_sum, D]
  have h := D.quadratic_sum_formula hp
  simp only [D.degree_as_sum_of_steps_step_submodule_rank_defects hp, eval_equals_component_dim1 D _ hp, hR, Fin.sum_univ_one] at h
  exact h

theorem partial_sum_telescoping_identity {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.set_closed_under_vanishing_equivalence (e + 1) = (norm_from_origin T.x₁ ^ 2 - norm_from_origin (T.subtype_structure_instance.mk_step_function_data.ef q) ^ 2) / 2 := by
  have h := T.subtype_structure_instance.quadratic_sum_formula hq
  have hm : ∑ v, (T.subtype_structure_instance.z v).step_mean = T.x₁.step_mean := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.step_mean) T.x0_xprime_sum_zero).trans (zero_add _)
  rw [T.dimension_equals_three_R, hm] at h
  simp only [set_closed_under_vanishing_equivalence, Finset.sum_sub_distrib]
  rw [h, double_sum_closed_form_three_step_matrix_construction_2 (T.is_step_fn_2.mono (by omega : T.R ≤ 3 * T.R))]
  ring

theorem existence_small {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.mod_index (s₀ + a) (u + 1) ≤ (norm_from_origin T.x₁ ^ 2 - norm_from_origin (T.subtype_structure_instance.mk_step_function_data.ef q) ^ 2) / 2 := by
  refine diagonal_coefficient_bound T.nonneg_three_step_matrix_construction_2 hW hT ?_
  rw [← T.partial_sum_telescoping_identity hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.partial_sum_nonneg_three_step_matrix_construction (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.sum_le_partial_sum (t + 1)

end triple_complementary_flag
end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
