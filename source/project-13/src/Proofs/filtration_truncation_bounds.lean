module

public import Proofs.sl3_matrix_construction
public import Proofs.subunit_filtration_bounds
public import Proofs.binomial_mod_p_factorization
public import Proofs.step_complement_related
public import Proofs.graded_ring_sl2_structure

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem binomial_coefficient_congruence_mod_p {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = binomial_coefficient_sequence K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have log_height_division_bound : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [binomial_coefficient_sequence, ← ring_choose_periodic_mod_pJ K p _ hn k, ← log_height_division_bound, ← ring_choose_pJ_factor, Ring.choose_natCast, Int.cast_natCast]

variable (T : triple_complementary_flag M) (G : orthogonal_decomposition_probabilistic_independence_bounds M) {ge_pow_two : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem valuation_bound_for_binomial (h₁ : ∀ i, G.lower_tail_sup i ≤ ge_pow_two i) (h₂ : ∀ i, ge_pow_two i ≤ G.lower_tail_sup (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (independent_on_Z : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.upper_tail_sup (H + 1))
    (h_covering_condition : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ ge_pow_two H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).map_algEndo (G.over_of_apply (binomial_coefficient_sequence K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ submodule_bound_def G ge_pow_two N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := val_membership_iff.1 (mem_iff_eval_at_unit.1 hy)
  obtain ⟨hf, co_intertwining⟩ := constrained_submodule_membership_filtration_bounds_and_binomial_weights.1 hf
  have option_condition : (G.over_of_apply (binomial_coefficient_sequence K (-1) (-1) n)).1 (∑ i, f i) - co (p ^ q * n) f ∈ submodule_of_sub (submodule_bound_def G ge_pow_two N) := by
    refine weighted_sum_remainder_bound G h₁ h₂ fun H hH i => ?_
    have h_witness_10 : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (sub_unit_le_implies_mem ((T.x₀.anti (by exact_mod_cast hi)).trans (independent_on_Z H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (sub_unit_le_implies_mem ((T.x'.anti ?_).trans (h_covering_condition H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (binomial_coefficient_congruence_mod_p p hn (by linarith) (by linarith)))
  have := add_mem (sub_unit_le_implies_mem (le_sup_left (b := submodule_bound_def G ge_pow_two N)) (co_intertwining (p ^ q * n))) (sub_unit_le_implies_mem le_sup_right option_condition)
  rwa [add_sub_cancel, hy] at this
end Integer

theorem mul_rel_monotone (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.map_algEndo f ≤ P' ⊔ B) :
    valued_lattice.rel (P.map_algEndo f : M.Sub Unit) P' ≤ log_cubed_bound P - log_cubed_bound Y + log_cubed_bound B := by
  refine (valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 (L := M.Sub Unit) _ (Y.map_algEndo f) _).trans (add_le_add ?_ ?_)
  · rw [valued_lattice.rel, inf_eq_right.2 (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le f hY)]
    exact rank_map_sub_le f hY
  · refine (valued_lattice.rel_mono_left_modular_lattice_metric_2 h _).trans ?_
    rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, sup_right_comm, sup_idem, val_unfold, val_unfold]
    linarith [rank_sup_le_sum P' B]

theorem truncated_step_explicit (R : ℕ) (z : M.F) (m : ℤ) :
    (step_function_truncate R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast

theorem truncated_step_upper_bound {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (step_function_truncate R z).step m ≤ z.step m := by
  rw [truncated_step_explicit, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]

theorem truncated_step_lower_bound {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (step_function_truncate R z).step m := by
  rw [truncated_step_explicit, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]

structure full_setup_structure (M : finite_strict_complete_distance.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : orthogonal_decomposition_probabilistic_independence_bounds M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.upper_tail_sup i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.lower_tail_sup i = L'.step (-(i * h))

namespace full_setup_structure
variable (S : full_setup_structure M)

theorem step_functions_is_compl {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((step_function_truncate R (Λ • S.L₀)).step m) ((step_function_truncate R ((Λ • S.L').is_unit_translation 1)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, truncated_step_explicit, truncated_step_explicit]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate,
      step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ, show (((1 - m : ℤ) : ℝ) - 1) / Λ = -(m / Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def approximation_step_frobenius_approximation_convergence {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : triple_complementary_flag M :=
  ⟨step_function_truncate R (Λ • S.L₀), step_function_truncate R ((Λ • S.L').is_unit_translation 1), step_function_truncate R (Λ • S.L₁), R, exists_bounded_of_nat _ _,
    exists_bounded_of_nat _ _, exists_bounded_of_nat _ _, S.step_functions_is_compl hΛ R⟩

def ge_pow_two (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem main_auxiliary_estimate_scaled_filtration_estimates {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (h_min_model : 0 < W) (subgroup_le : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (boolean_component_weight : v ≠ 0) :
    valued_lattice.rel ((S.L₁.step β).map_algEndo (S.G.over_of_apply (binomial_coefficient_sequence K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (norm_from_origin (S.approximation_step_frobenius_approximation_convergence hΛ R).x₁ ^ 2 - norm_from_origin ((S.approximation_step_frobenius_approximation_convergence hΛ R).subtype_structure_instance.mk_step_function_data.ef v) ^ 2) / 2 / W ^ 2 + log_cubed_bound (submodule_bound_def S.G (S.ge_pow_two θ) N) := by
  have lambda_pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have h_theta_nonneg : 0 ≤ θ := (mul_nonneg_iff_of_pos_left lambda_pos).1 (hW ▸ W.cast_nonneg)
  have h_theta_le_s : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast subgroup_le) lambda_pos
  have h_pow_pos_4 : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast h_min_model.trans_le subgroup_le
  have w_le_pow : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast subgroup_le
  obtain ⟨hβ₁, h_remaining_11⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.approximation_step_frobenius_approximation_convergence hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.existence_small boolean_component_weight (s₀ := s₀) h_min_model (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := valuation_bound_for_binomial p T S.G (ge_pow_two := S.ge_pow_two θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (truncated_step_lower_bound (Λ • S.L₁) (by omega))
      rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ]
      refine S.L₁.anti ((div_le_iff₀' lambda_pos).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (truncated_step_upper_bound (Λ • S.L₁) (by omega)).trans ?_
      rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ]
      refine S.L₁.anti ((le_div_iff₀' lambda_pos).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (valued_lattice.rel_mono_left_modular_lattice_metric_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ low) _).trans ((valued_lattice.rel_antimono_right _ high).trans
      ((mul_rel_monotone _ (val_leq_P_l _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (truncated_step_upper_bound (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (truncated_step_upper_bound _ (by nlinarith)).trans (le_of_eq ?_)
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hΛ, ge_pow_two, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

end full_setup_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
