import Proofs.harmonic_transfer_structure
import Proofs.fast_growing_iterate_bounds
import Proofs.iterate_bound_estimates

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype matrix_quadratic_forms multivariable_power_series_bounds
open scoped Nat

namespace iterate_lift_bounds

variable {G : ℕ → ℕ}

theorem iterate_lift_compose (h : good_function_structure_probabilistic_independence_bounds G) {a : ℕ} (ha : 0 < a) : Lift G^[a] G^[a * 99] :=
  ⟨h.iterate ha, fun b => by rw [Function.iterate_mul]⟩

theorem iterate_bound_via_lift {G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {m : ℕ} (hm : m ≤ 10 ^ 9) (b : ℕ) :
    G^[m] b ≤ G' b :=
  (left_kernel_of_one_minus_eps.1.iterate_le_bounded_iterate (left_kernel_of_one_minus_eps.1.up (hm.trans (left_kernel_of_one_minus_eps.1.billion_le_triple_iterate b)) (by norm_num))).trans (left_kernel_of_one_minus_eps.2 b)

theorem iterate_G_upper_bound (h : good_function_structure_probabilistic_independence_bounds G) {x b : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (h.le_iterate_self i b)

theorem inf_step_bound {M₁ : ℕ → ℕ → ℕ} {N : ℕ → ℕ} {g n M : ℕ} (h₁ : 0 < M₁ g n) (hM : 0 < M)
    (hd : scaled_product_admissible_structure_main_existence M₁ N g n ∣ M) : M₁ g n ∣ M ∧ 4 ∣ M ∧ def_factorial_power_bound g ≤ M ∧
      4 * (128 * 4 ^ g * (n + 1) * (g + 1)! * N g) ≤ M := by
  have hle := Nat.le_of_dvd hM hd
  unfold scaled_product_admissible_structure_main_existence at hd hle
  refine ⟨(dvd_mul_right _ _).trans hd, ((dvd_mul_right 4 _).trans (dvd_mul_left _ _)).trans hd, ?_⟩
  have := Nat.le_mul_of_pos_left (4 * (def_factorial_power_bound g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g)) h₁
  generalize 128 * 4 ^ g * (n + 1) * (g + 1)! * N g = T at this hle ⊢
  generalize M₁ g n * (4 * (def_factorial_power_bound g + T)) = Z at this hle
  omega

end iterate_lift_bounds

open iterate_lift_bounds in
theorem base_lift_conditions_hold : iterate_lift_bounds := by
  intro h_le_hi h_main_13 h_norm_bound_4 h_module h_moment_condition M₁ N h_diff_implies_strict bound_result
  refine ⟨fun g n hg => ⟨Nat.mul_pos (h_diff_implies_strict g n hg).1 (by unfold def_factorial_power_bound; positivity),
    fun M hM hd => (h_diff_implies_strict g n hg).2 M hM ((dvd_mul_right _ _).trans hd)⟩, fun G G' left_kernel_of_one_minus_eps => ?_⟩
  have h := left_kernel_of_one_minus_eps.1
  have L₀ : Lift G G^[99] := ⟨h, fun _ => le_rfl⟩
  have L₁ : Lift G^[99] G^[99 * 99] := iterate_lift_compose h (by norm_num)
  have hF := h_le_hi G G^[99] L₀
  have hS := h_moment_condition G G^[99] L₀
  refine ⟨fun g n hg => ⟨Nat.mul_pos (h_diff_implies_strict g n hg).1 (by unfold def_factorial_power_bound; positivity), ?_⟩,
    fun g n hg => ⟨Nat.mul_pos (h_diff_implies_strict g n hg).1 (by unfold def_factorial_power_bound; positivity), ?_⟩⟩
  · intro M hM hd τ hτ L _ _ i y hy s D h_pow
    obtain ⟨-, h₄, group_action_jet_smoothness, -⟩ := inf_step_bound (h_diff_implies_strict g n hg).1 hM hd
    rcases Nat.eq_zero_or_pos (D * (g + 1) + 2 * s) with hk | hk
    · have hs : s = 0 := by omega
      have hD : D = 0 := by
        have : D * (g + 1) = 0 := by omega
        simpa using this
      subst hs hD
      refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, 1, RingHom.ext fun _ => rfl,
        ⟨1, funext fun q => by simp [product_over_groups]⟩, ?_⟩
      unfold normalized_log_height_gaussian_theta_transformations_3
      simp only [logHeight_one, Module.finrank_self, Nat.cast_one, div_one]
      exact add_nonneg (mul_nonneg (by positivity) (logHeight_nonneg y)) (by positivity)
    · obtain ⟨L', _, _, _, i', w, hi, hw, hh⟩ := h_main_13 G^[99] G^[99 * 99] L₁ hF g M (D * (g + 1) + 2 * s)
        (M ^ (g * D)) (G^[99] (g + M + s + D)) _ _ group_action_jet_smoothness h₄ hk ((h_module g M hM h₄).2 s D) ((hS g M hM).2 s D)
        τ hτ L i y hy
      refine ⟨L', _, _, _, i', w, hi, hw, hh.trans (add_le_add (le_of_eq (by push_cast; ring))
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))⟩
      have k₁ : D * (g + 1) + 2 * s ≤ G^[99] (g + n + M) :=
        h.up (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.dual_scalar_mul_le (iterate_G_upper_bound h (by omega) 3)
          (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (iterate_G_upper_bound h (by omega) 2) (bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterate_ge_thousand h (by norm_num) (by norm_num))))
          (h.dual_scalar_mul_le (bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation.iterate_ge_thousand h (by norm_num) (by norm_num)) (iterate_G_upper_bound h (by omega) 3)))
          (by norm_num)
      have k₂ : G^[99] (g + M + s + D) ≤ G^[99] (g + n + M) := h.lift_iterate_monotone le_rfl (by omega)
      have k₃ : g + M + (D * (g + 1) + 2 * s) + G^[99] (g + M + s + D) ≤ G^[101] (g + n + M) :=
        h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (iterate_G_upper_bound h (by omega) 99) k₁) (by norm_num)) (h.up k₂ (by norm_num))
      exact_mod_cast (h.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 (99 * 99) k₃).trans (iterate_bound_via_lift left_kernel_of_one_minus_eps (by norm_num) _)
  · intro M hM hd τ hτ L _ _ i y hy
    obtain ⟨-, h₄, group_action_jet_smoothness, hN⟩ := inf_step_bound (h_diff_implies_strict g n hg).1 hM hd
    have h_vanishing_graded := bound_result g M (by
      have : N g ≤ 128 * 4 ^ g * (n + 1) * (g + 1)! * N g :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega) h₄
    have h_error_bound_eq : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) < Real.pi / (32 * ((g + 1)! : ℝ)) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      have hf : (0 : ℝ) < ((g + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hQ : ((128 * 4 ^ g * (n + 1) * (g + 1)! * N g : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
        exact_mod_cast (by omega : 128 * 4 ^ g * (n + 1) * (g + 1)! * N g ≤ M).trans
          (Nat.le_self_pow two_ne_zero M)
      push_cast at hQ
      rw [lt_div_iff₀ (by positivity)]
      have e₁ : 4 ^ g * (n + 1 : ℝ) * (4 * (N g / M ^ 2 : ℝ)) * (32 * ((g + 1)! : ℝ)) =
          128 * 4 ^ g * (n + 1 : ℝ) * ((g + 1)! : ℝ) * N g / M ^ 2 := by
        field_simp
        ring
      rw [e₁]
      calc _ ≤ (1 : ℝ) := (div_le_one (by positivity)).2 hQ
        _ < Real.pi := by linarith [Real.pi_gt_three]
    obtain ⟨kernel_nonzero, ideal_restriction_norm_bound⟩ := h_norm_bound_4 G^[99] G^[99 * 99] L₁ hF g M (g + 2) (M ^ g) (G^[99] (g + M)) _
      (evaluated_family M) group_action_jet_smoothness h₄ (by omega) (h_module g M hM h₄).1 (hS g M hM).1 n _ h_vanishing_graded h_error_bound_eq τ hτ
    intro D
    refine ⟨kernel_nonzero, fun w hw => ?_⟩
    refine (le_of_eq (by push_cast; ring)).trans ((ideal_restriction_norm_bound L i y w hy hw).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    have k₁ : g + 2 ≤ G^[99] (g + n + M) :=
      h.up (i := 1) ((by omega : g + 2 ≤ g + n + M + 2).trans (h.g_lower_bound_linear _)) (by norm_num)
    have k₂ : G^[99] (g + M) ≤ G^[99] (g + n + M) := h.lift_iterate_monotone le_rfl (by omega)
    have k₃ : g + M + (g + 2) + G^[99] (g + M) + n ≤ G^[102] (g + n + M) :=
      h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (iterate_G_upper_bound h (by omega) 99) k₁) (h.up k₂ (by norm_num)))
        (iterate_G_upper_bound h (by omega) 101)
    exact_mod_cast (h.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 (99 * 99) k₃).trans (iterate_bound_via_lift left_kernel_of_one_minus_eps (by norm_num) _)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
