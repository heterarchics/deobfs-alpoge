module
public import Proofs.filtration_step_complementarity
public import Proofs.step_function_lattice_metric
public import Proofs.step_function_integral_3

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem dist_scaled_point_bound_filtration_bounds_and_binomial_weights (x : M.F) : dist (x.translate_step 1) x = √M.lift_sum_formula := by
  have h := dist_sq_expansion_normed_cone_structure (x.translate_step 1) x
  rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity,
      step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant] at h
  rw [← Real.sqrt_sq dist_nonneg, h, finite_strict_complete_distance.val_eq_M_val]
  congr 1
  ring

theorem dist_approx_eventually_bounded (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (trunc_id_of_bounded R z) z ≤ √M.lift_sum_formula + 1 := by
  filter_upwards [(step_function_structure_entropy_decomposition_determinant.shift_approximates_x z).eventually (gt_mem_nhds one_pos)] with R hR
  have h₁ : dist (trunc_id_of_bounded R z) (z.is_rat_trunc R) ≤ √M.lift_sum_formula := by
    rw [trunc_id_of_bounded, dist_comm]
    exact (step_function_structure_entropy_decomposition_determinant.approx_point_within_delta one_pos (z.is_rat_trunc R)).trans_eq (one_mul _)
  linarith [dist_triangle (trunc_id_of_bounded R z) (z.is_rat_trunc R) z, dist_comm z (z.is_rat_trunc R)]

theorem norm_difference_triangle_bound {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (p_adic_norm_formula x ^ 2 - p_adic_norm_formula y ^ 2) / 2 ≤ 4 * c * (p_adic_norm_formula z + 2 * c) := by
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h0 : ∀ w : M.F, 0 ≤ p_adic_norm_formula w := fun w => dist_nonneg
  have hx' : p_adic_norm_formula x ≤ p_adic_norm_formula z + c := by unfold p_adic_norm_formula; linarith [dist_triangle x z 0]
  have hy' : p_adic_norm_formula z - 3 * c ≤ p_adic_norm_formula y := by unfold p_adic_norm_formula; linarith [dist_triangle z y 0, dist_comm y z]
  have hsq := pow_le_pow_left₀ (h0 x) hx' 2
  rcases le_or_gt (p_adic_norm_formula z) (3 * c) with h | h
  · nlinarith [h0 z, sq_nonneg (p_adic_norm_formula y), mul_nonneg (h0 z) (sub_nonneg.2 h)]
  · nlinarith [h0 z, pow_le_pow_left₀ (by linarith) hy' 2]

namespace full_setup_structure
variable (S : full_setup_structure M)

theorem step_inf_bound_scaled_filtration_estimates {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    theta_log_map (S.G.upper_tail_sup H ⊓ S.covering_condition_weight_decomposition_proximity θ H) ≤ theta_log_map (S.L₀.step (H * S.h)) - theta_log_map (S.L₀.step (H * S.h + θ)) := by
  rw [S.ge, covering_condition_weight_decomposition_proximity]
  have hBA : S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) := S.L₀.anti (by linarith)
  have h0 : S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ)) ⊓ S.L₀.step (H * S.h + θ) = ⊥ :=
    eq_bot_iff.2
        ((inf_le_inf_right _ inf_le_right).trans
        (by rw [inf_comm]; exact (S.compl _).inf_eq_bot.le))
  have hm := rank_modular_law_matroid_filtration_valuation (S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ))) (S.L₀.step (H * S.h + θ))
  rw [h0, rank_bot_zero] at hm
  linarith [val_strictMono_x.monotone (sup_le inf_le_left hBA : _ ⊓ S.L'.step (-(H * S.h + θ)) ⊔ _ ≤ _)]

theorem eventually_small_measure (hh : 0 < S.h) (ha : ∀ a, S.L₀.measure_m_equals_opaque_constant {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → theta_log_map (diophantine_triple_conditions S.G (S.covering_condition_weight_decomposition_proximity θ) N) ≤ ε := by
  have h_eps_cubed_le_eps : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨n, hn₀, hn'⟩ := (((step_function_structure_entropy_decomposition_determinant.step_tendsto_zero_orthogonal_pair_lattice_steps_5 S.L₀).eventually (gt_mem_nhds h_eps_cubed_le_eps)).and
    ((step_function_structure_entropy_decomposition_determinant.step_tendsto_zero_orthogonal_pair_lattice_steps_5 S.L').eventually (gt_mem_nhds h_eps_cubed_le_eps))).exists
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) / S.h)
  have h_nonneg_mul : (n : ℝ) ≤ N * S.h := by rwa [div_le_iff₀ hh] at hN
  refine ⟨N, ?_⟩
  let f : ℝ → ℝ := fun θ =>
    ∑ i ∈ Finset.Ico (-(N : ℤ)) N, (theta_log_map (S.L₀.step (i * S.h)) - theta_log_map (S.L₀.step (i * S.h + θ)))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have : Tendsto f (𝓝 0) (𝓝 (∑ i ∈ Finset.Ico (-(N : ℤ)) N,
        (theta_log_map (S.L₀.step (i * S.h)) - theta_log_map (S.L₀.step (i * S.h + 0))))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub ?_
      have hθ : Tendsto (fun θ : ℝ => (i : ℝ) * S.h + θ) (𝓝 0) (𝓝 ((i : ℝ) * S.h)) := by
        simpa using (continuous_id.const_add ((i : ℝ) * S.h)).tendsto (0 : ℝ)
      rw [add_zero]
      exact (step_function_structure_entropy_decomposition_determinant.step_continuous_at_nonjump S.L₀ (ha (i * S.h))).tendsto.comp hθ
    simpa using this
  filter_upwards [hf.eventually (gt_mem_nhds h_eps_cubed_le_eps)] with θ hθ hθ₀
  have hsum : ∑ i ∈ Finset.Ico (-(N : ℤ)) N, theta_log_map (S.G.upper_tail_sup i ⊓ S.covering_condition_weight_decomposition_proximity θ i) ≤ f θ :=
    Finset.sum_le_sum fun i _ => S.step_inf_bound_scaled_filtration_estimates hθ₀ i
  have h₁ : theta_log_map (S.G.upper_tail_sup N) ≤ theta_log_map (S.L₀.step n) := by
    rw [S.ge]; exact val_strictMono_x.monotone (S.L₀.anti (by push_cast; linarith))
  have h₂ : theta_log_map (S.G.lower_tail_sup (-N)) ≤ theta_log_map (S.L'.step n) := by
    rw [S.lt]; exact val_strictMono_x.monotone (S.L'.anti (by push_cast; linarith))
  change theta_log_map (S.L₀.step n) < ε / 3 at hn₀
  change theta_log_map (S.L'.step n) < ε / 3 at hn'
  linarith [telescoped_product_weight_bound S.G (covering_condition_weight_decomposition_proximity := S.covering_condition_weight_decomposition_proximity θ) (T := N)]

variable [Infinite K]

def is_good_element_predicate (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : triple_complementary_flag M, dist (T.choose_bounded_ideal_data.prime_power_vanishing.box_sum_over_finite_set v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem quadratic_form_bound_scaled_filtration_estimates (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.is_good_element_predicate v Λ → ∀ᶠ R in atTop,
    (p_adic_norm_formula (S.scaled_ker_projection hΛ R).x₁ ^ 2 - p_adic_norm_formula ((S.scaled_ker_projection hΛ R).choose_bounded_ideal_data.prime_power_vanishing.box_sum_over_finite_set v) ^ 2) / 2 ≤ E * Λ := by
  have hm : 0 ≤ √M.lift_sum_formula := Real.sqrt_nonneg _
  refine ⟨4 * (2 * √M.lift_sum_formula + 1) * (p_adic_norm_formula S.L₁ + 2 * (2 * √M.lift_sum_formula + 1)), fun Λ hΛ h_lambda1 hfix => ?_⟩
  filter_upwards [dist_approx_eventually_bounded (Λ • S.L₀), dist_approx_eventually_bounded (Λ • S.L₁),
    dist_approx_eventually_bounded ((Λ • S.L').translate_step 1)] with R h₀ h₁ h'
  have hf := hfix (S.scaled_ker_projection hΛ R)
  have e₀ : (S.scaled_ker_projection hΛ R).x₀ = trunc_id_of_bounded R (Λ • S.L₀) := rfl
  have e₁ : (S.scaled_ker_projection hΛ R).x₁ = trunc_id_of_bounded R (Λ • S.L₁) := rfl
  have e' : (S.scaled_ker_projection hΛ R).x' = trunc_id_of_bounded R ((Λ • S.L').translate_step 1) := rfl
  rw [e₀, e₁, e'] at hf
  have ht := dist_triangle (trunc_id_of_bounded R ((Λ • S.L').translate_step 1)) ((Λ • S.L').translate_step 1) (Λ • S.L')
  have ha := dist_scaled_point_bound_filtration_bounds_and_binomial_weights (Λ • S.L')
  have hx : dist (S.scaled_ker_projection hΛ R).x₁ (Λ • S.L₁) ≤ 2 * √M.lift_sum_formula + 1 := by rw [e₁]; linarith
  have hy : dist ((S.scaled_ker_projection hΛ R).choose_bounded_ideal_data.prime_power_vanishing.box_sum_over_finite_set v) (Λ • S.L₁) ≤ 3 * (2 * √M.lift_sum_formula + 1) := by linarith
  have h_lambda_nonneg_3 : (1 : ℝ) ≤ Λ := by exact_mod_cast h_lambda1
  refine (norm_difference_triangle_bound hx hy).trans ?_
  rw [norm_smul_nnreal]
  nlinarith
      [mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg (2 * √M.lift_sum_formula + 1))) (sub_nonneg.2 h_lambda_nonneg_3),
    (dist_nonneg : 0 ≤ p_adic_norm_formula S.L₁)]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem step_relation_bound {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (boolean_component_weight : v ≠ 0) (hfix : ∀ e, S.is_good_element_predicate v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    valued_lattice.rel ((S.L₁.step β).sub_map_by_endomorphism (S.G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ theta_log_map (diophantine_triple_conditions S.G (S.covering_condition_weight_decomposition_proximity (1 / p ^ (j + a))) N) := by
  have hp : p.Prime := Fact.out
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨E, hE⟩ := S.quadratic_form_bound_scaled_filtration_estimates v
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, n < p ^ J := ⟨n, Nat.lt_pow_self hp.one_lt⟩
  have key : ∀ m : ℕ, valued_lattice.rel ((S.L₁.step β).sub_map_by_endomorphism (S.G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)) : M.Sub
      Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤
        theta_log_map (diophantine_triple_conditions S.G (S.covering_condition_weight_decomposition_proximity (1 / p ^ (j + a))) N) + max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by
    intro m
    have hΛ : (p : ℝ≥0) ^ (j + a + m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hE _ hΛ (one_le_pow₀
        (by exact_mod_cast hp.one_lt.le)) (hfix _))
    set k := R₀ + N.natAbs + (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^
        (a + m) * n
      with hk
    have h_k_le_d : k ≤ p ^ (a + m) * (p ^ J * k) :=
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
    have hQ : ((p ^ (a + m) : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * S.h := by
      rw [hh]
      push_cast
      field_simp
      ring
    have hW : ((p ^ m : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * (1 / p ^ (j + a)) := by
      push_cast
      field_simp
      ring
    have hN : ((p ^ (a + m) : ℕ) : ℤ) * N ≤ ((p ^ (a + m) * (p ^ J * k) : ℕ) : ℤ) := by
      have : N.natAbs ≤ p ^ J * k :=
        (by omega : N.natAbs ≤ k).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
      rw [Nat.cast_mul (p ^ (a + m))]
      exact mul_le_mul_of_nonneg_left (Int.le_natAbs.trans (by exact_mod_cast this)) (by positivity)
    have hβ : (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^ (a + m) * n ≤
        p ^ (a + m) * (p ^ J * k) := by omega
    have hrel := S.rel_le_E4 p hΛ hQ hW (pow_pos hp.pos m) (Nat.pow_le_pow_right hp.pos
        (by omega)) left_kernel_of_one_minus_eps rfl hN
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast hβ) boolean_component_weight
    have lift_zeros_mod_nilpotent := hR₀ (p ^ (a + m) * (p ^ J * k)) (by omega)
    have h₂ : E * (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) / ((p ^ m : ℕ) : ℝ) ^ 2 ≤
        max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m :=
      calc _ = E * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by push_cast; field_simp; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    linarith [div_le_div_of_nonneg_right lift_zeros_mod_nilpotent (by positivity : (0 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) ^ 2)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max E 0 * (p : ℝ) ^ (j + a) / ε)
  have pm_intertwining : (m : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.lt_pow_self hp.one_lt
  have hle : max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m ≤ ε := by
    rw [div_le_iff₀ (pow_pos hp₀ m)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith [mul_lt_mul_of_pos_left pm_intertwining hε]
  linarith [key m]

theorem local_contribution {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.measure_m_equals_opaque_constant {a} = 0) {v : K × K} (boolean_component_weight : v ≠ 0)
    (hfix : ∀ e, S.is_good_element_predicate v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).sub_map_by_endomorphism (S.G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : p.Prime := Fact.out
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have theta_pos_x : ∀ a : ℕ, 0 < 1 / (p : ℝ) ^ (j + a) := fun a => one_div_pos.2
      (pow_pos (by linarith) _)
  have hh₀ : 0 < S.h := by simpa [hh] using theta_pos_x 0
  have hθ : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hp₁).comp (tendsto_atTop_mono (Nat.le_add_left · j) tendsto_id))
  refine valued_lattice.le_of_rel_nonpos_modular_lattice_metric_3 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.eventually_small_measure hh₀ ha (half_pos hε)
  have hleft : Tendsto (fun a : ℕ => β - n * S.h - 1 / (p : ℝ) ^ (j + a)) atTop
      (𝓝[<] (β - n * S.h)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := β - n * S.h)).sub hθ,
      Eventually.of_forall fun a => by simpa using theta_pos_x a⟩
  have complex_sign_to_zmod2 := (step_function_structure_entropy_decomposition_determinant.step_val_left_continuous_dual_step_coupling_integrals S.L₁ _).comp hleft
  obtain ⟨a, ha₁, ha₂⟩ := ((hθ.eventually hN).and
    (complex_sign_to_zmod2.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  have h_combined_3 : theta_log_map (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) < theta_log_map (S.L₁.step (β - n * S.h)) + ε /
      2 := ha₂
  have independent_on_Z : S.L₁.step (β - n * S.h) ≤ S.L₁.step (β - n * S.h - 1 / p ^ (j + a)) :=
    S.L₁.anti (by linarith [theta_pos_x a])
  have reduce_polynomial_identity_to_S : valued_lattice.rel (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h)) =
      theta_log_map (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) - theta_log_map (S.L₁.step (β - n * S.h)) := by
    rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, sup_eq_left.2 independent_on_Z]
    rfl
  have distance_triangle_ineq := valued_lattice.rel_triangle_ineq (((S.L₁.step β).sub_map_by_endomorphism (S.G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)) : M.Sub
      Unit))
    (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h))
  linarith [S.step_relation_bound p hh boolean_component_weight hfix n a β N, ha₁ (theta_pos_x a).le]

end full_setup_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
