module

public import Proofs.filtration_truncation_bounds
public import Proofs.modular_lattice_step_metric
public import Proofs.path_step_valuation

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem dist_bound_by_sqrt_constant (x : M.F) : dist (x.bounded_shift 1) x = √M.top_val := by
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_formula_geodesic_square_embedding, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, step_function_structure_entropy_decomposition_determinant.pairing_add_const_right, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left,
    step_function_structure_entropy_decomposition_determinant.pairing_add_const_right, step_function_structure_entropy_decomposition_determinant.mass_add_const]
  congr 1
  rw [show entropy_decomposition_determinant.top_val (M.Sub Unit) = M.top_val from rfl]
  ring

theorem approx_eventually_close (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (step_function_truncate R z) z ≤ √M.top_val + 1 := by
  filter_upwards [(step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.truncate_step R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound one_pos _).trans_eq (one_mul _)

theorem squared_function_difference_bound {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (norm_from_origin x ^ 2 - norm_from_origin y ^ 2) / 2 ≤ 4 * c * (norm_from_origin z + 2 * c) := by
  have h₁ : norm_from_origin x ≤ dist x z + norm_from_origin z := dist_triangle x z 0
  have h₂ : norm_from_origin y ≤ dist y z + norm_from_origin z := dist_triangle y z 0
  have h₃ : norm_from_origin z ≤ dist y z + norm_from_origin y := dist_comm y z ▸ dist_triangle z y 0
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h₄ : (norm_from_origin x - norm_from_origin y) * (norm_from_origin x + norm_from_origin y) ≤ 4 * c * (2 * norm_from_origin z + 4 * c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (norm_nonneg_normed_cone_structure_2 x) (norm_nonneg_normed_cone_structure_2 y)) (by positivity)
  linarith

namespace full_setup_structure
variable (S : full_setup_structure M)

theorem measure_of_meet_bounded_by_step_difference {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    log_cubed_bound (S.G.upper_tail_sup H ⊓ S.ge_pow_two θ H) ≤ log_cubed_bound (S.L₀.step (H * S.h)) - log_cubed_bound (S.L₀.step (H * S.h + θ)) := by
  have h := modular_law (S.G.upper_tail_sup H ⊓ S.ge_pow_two θ H) (S.L₀.step (H * S.h + θ))
  have bot : S.G.upper_tail_sup H ⊓ S.ge_pow_two θ H ⊓ S.L₀.step (H * S.h + θ) = ⊥ := by
    rw [inf_assoc, inf_comm (S.ge_pow_two θ H), ge_pow_two, (S.compl _).inf_eq_bot, inf_bot_eq]
  have le : S.G.upper_tail_sup H ⊓ S.ge_pow_two θ H ⊔ S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot, val_bot_eq_zero_matroid_filtration_valuation] at h
  linarith [rank_mono_x le]

theorem measure_converges_to_zero_near_zero (hh : 0 < S.h) (ha : ∀ a, S.L₀.C_measure_equals {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → log_cubed_bound (submodule_bound_def S.G (S.ge_pow_two θ) N) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₀, h'⟩ := (((step_function_structure_entropy_decomposition_determinant.step_val_tendsto_zero_at_infinity S.L₀).eventually_le_const h3).and
    ((step_function_structure_entropy_decomposition_determinant.step_val_tendsto_zero_at_infinity S.L').eventually_le_const h3)).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (n / S.h)
  have hN : (n : ℝ) ≤ N * S.h := (div_le_iff₀ hh).1 hN
  have lim : Tendsto (fun θ : ℝ => ∑ H ∈ Finset.Ico (-N : ℤ) N,
      (log_cubed_bound (S.L₀.step (H * S.h)) - log_cubed_bound (S.L₀.step (H * S.h + θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N : ℤ) N, 0)) := by
    refine tendsto_finsetSum _ fun H _ => ?_
    have : Tendsto (fun θ : ℝ => H * S.h + θ) (𝓝 0) (𝓝 (H * S.h)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (H * S.h)
    have := ((S.L₀.continuous_at_step_when_no_atom (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H * S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N, (lim.eventually_le_const h3).mono fun θ hθ h => (composite_submodule_weight_bound _).trans ?_⟩
  have t₀ : log_cubed_bound (S.G.upper_tail_sup N) ≤ ε / 3 := by
    rw [S.ge]; exact (rank_mono_x (S.L₀.anti (by simpa using hN))).trans h₀
  have t' : log_cubed_bound (S.G.strict_growth (-N)) ≤ ε / 3 := by
    rw [S.lt]; exact (rank_mono_x (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_ : H ∈ Finset.Ico (-N : ℤ) N) => S.measure_of_meet_bounded_by_step_difference h H]

variable [Infinite K]

def is_trivial_element (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : triple_complementary_flag M, dist (T.subtype_structure_instance.mk_step_function_data.support_pair v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem quadratic_difference_linear_bound (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.is_trivial_element v Λ → ∀ᶠ R in atTop,
    (norm_from_origin (S.approximation_step_frobenius_approximation_convergence hΛ R).x₁ ^ 2 - norm_from_origin ((S.approximation_step_frobenius_approximation_convergence hΛ R).subtype_structure_instance.mk_step_function_data.support_pair v) ^ 2) / 2 ≤ E * Λ := by
  set c : ℝ := 2 * √M.top_val + 1 with hc
  have μ := Real.sqrt_nonneg M.top_val
  refine ⟨4 * c * (norm_from_origin S.L₁ + 2 * c), fun Λ hΛ h₁ hfix => ?_⟩
  filter_upwards [approx_eventually_close (Λ • S.L₀), approx_eventually_close (Λ • S.L₁),
    approx_eventually_close ((Λ • S.L').bounded_shift 1)] with R d₀ d₁ d'
  have d'' := dist_triangle (step_function_truncate R ((Λ • S.L').bounded_shift 1)) ((Λ • S.L').bounded_shift 1) (Λ • S.L')
  rw [dist_bound_by_sqrt_constant] at d''
  have hx : dist (S.approximation_step_frobenius_approximation_convergence hΛ R).x₁ (Λ • S.L₁) ≤ c := d₁.trans (by linarith)
  have hy : dist ((S.approximation_step_frobenius_approximation_convergence hΛ R).subtype_structure_instance.mk_step_function_data.support_pair v) (Λ • S.L₁) ≤ 3 * c :=
    (hfix _).trans ((add_le_add (add_le_add d₀ d₁) d'').trans (by linarith))
  refine (squared_function_difference_bound hx hy).trans ?_
  have : (1 : ℝ) ≤ Λ := h₁
  rw [norm_smul_normed_cone_structure, mul_assoc (4 * c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem relation_bound_via_measure {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (boolean_component_weight : v ≠ 0) (hfix : ∀ e, S.is_trivial_element v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    valued_lattice.rel ((S.L₁.step β).map_algEndo (S.G.over_of_apply (binomial_coefficient_sequence K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ log_cubed_bound (submodule_bound_def S.G (S.ge_pow_two (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := S.quadratic_difference_linear_bound v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + log_cubed_bound (submodule_bound_def S.G (S.ge_pow_two (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (S.main_auxiliary_estimate_scaled_filtration_estimates p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ boolean_component_weight).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

theorem local_contribution {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.C_measure_equals {a} = 0) {v : K × K} (boolean_component_weight : v ≠ 0)
    (hfix : ∀ e, S.is_trivial_element v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).map_algEndo (S.G.over_of_apply (binomial_coefficient_sequence K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => valued_lattice.le_of_rel_nonpos_modular_lattice_metric_2 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.measure_converges_to_zero_near_zero (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (valued_lattice.rel_antimono_right _ (S.L₁.anti (by linarith))).trans
    ((S.relation_bound_via_measure p hh boolean_component_weight hfix n a β N).trans (h₁ (by positivity)))

end full_setup_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
