import Proofs.sieve_approximation_bounds_2
import Proofs.probabilistic_independence_bounds_6
import Proofs.schanuel_growth_parameters
import Proofs.local_pair_decomposition
import Proofs.modular_form_bundle
import Proofs.diophantine_approx_bounds_2

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.bounded_height_framework.schanuel_constants_2.approximation_monotone_in_parameters_sieve_approximation_bounds_2 {s : Sc} {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_approximation_from_rat_sieve_approximation_bounds_2_2
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s) x (y : A.M.F) (L : product_finite_type → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (kernel_quotient_path_construction (𝒮 p).W)) → s.sc_log_nat_ceil_bound n C₀ ≤ z → distribution_approximation s.J z L → IsRat d y ((bounded_height_framework.schanuel_constants_2.scale_param s) + 1) D →
    bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς e y x L → ς ≤ ε → e + s.sc_inv_lam_pow_c 1 ≤ ε → bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 x z ε D := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.approximation_weight_change (A := A) (n := n) h₀ 1 (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_bounded_z_implies n (C₀ := C₀) (by omega)]
    with s of_target implies_sieve_eventually 𝒮 x y L z ς e ε D hx hz hL hy hl h_mono_2 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (of_target 𝒮 ς e _ x _ L' hx (implies_sieve_eventually z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.implies_loc g)).mono h_mono_2 he⟩
theorem _root_.bounded_height_framework.schanuel_constants_2.approximation_degree_bound_sieve_approximation_bounds_2 (C₁ : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 30 * C₁ + 79 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : product_finite_type → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.sc_log_nat_ceil_bound n C₀ ≤ z → distribution_approximation s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (almost_every_def ς fun p => dist (A.res_functorial_map p.1 w) ((𝒮 p).map_2 (u p)) ≤ e) →
    (∀ p E, zmod_equidistribution_main s E L → dist (proj_onto_config_range L (u p)) ((𝒮 p).T.interpolation j α E) ≤ s.sc_inv_lam_pow_c 1) →
    ς + s.sc_inv_lam_pow_c 1 ≤ ε → e + 4 * s.sc_inv_lam_pow_c 1 ≤ ε → ε ≤ 1 / 2 →
    bounded_height_framework.schanuel_constants_2.rat_approx_at_scale d 𝒮 (fun p => (𝒮 p).T.interpolation j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', normalized_approx, h_vf_bound⟩ := bounded_height_framework.schanuel_constants_2.existence_of_good_approximation_point (n := n) hA h₀ (C₁ + 1) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_vf_bound,
    bounded_height_framework.schanuel_constants_2.rational_point_approximation_refinement (n := n) hA h₀ 1 (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_approximation_from_rat_sieve_approximation_bounds_2_2 (n := n) hA h₀,
    bounded_height_framework.schanuel_constants_2.eventually_bounded_z_implies n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.seqs_positive_antitone,
    bounded_height_framework.schanuel_constants_2.eventually_parameter_conditions,
    bounded_height_framework.schanuel_constants_2.t_power_times_seq_decay n 0 1 (bounded_height_framework.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))]
    with s h_vf_bound equivariant_data pred_trace implies_sieve_eventually ⟨_, sc_inv_t_pow_a, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL log_height_rational_bound hD of_target hu h_mono_2 he hε
  clear h_shift_bound normalized_approx
  have sc_inv_lam_pow_c : s.sc_inv_lam_pow_c (C₁ + 1) ≤ s.sc_inv_lam_pow_c 1 := anti (by omega)
  have hw₀ : 0 ≤ eval_option_pl_u (bounded_height_framework.schanuel_constants_2.inv_sq s) := by linarith [hw.h_eta_bound_5, hw.pos]
  obtain ⟨w', w_exists, -, h_main_bound_2⟩ := h_vf_bound 𝒮 L w _ D u hL.implies_loc log_height_rational_bound (pow_le_pow_right₀ hl (by omega)) hD
  have lift : bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 (ς + s.sc_inv_lam_pow_c 1) (e + 2 * s.sc_inv_lam_pow_c 1) w' (fun p => (𝒮 p).T.interpolation j α) L :=
    (of_target.ramsey_and h_main_bound_2).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).map_preserves_distance_core_morphism_isometry_2] at h₃
      linarith [dist_triangle (A.res_functorial_map p.1 w') ((𝒮 p).map_2 (proj_onto_config_range L (u p))) ((𝒮 p).map_2 ((𝒮 p).T.interpolation j α E))]
  have unit : √(n * eval_option_pl_u (bounded_height_framework.schanuel_constants_2.inv_sq s)) ≤ 1 := by
    have h₁ : (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) 1 ≤ 1 := by simpa [bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a] using sc_inv_t_pow_a (Nat.zero_le 1)
    have h₂ : n * eval_option_pl_u (bounded_height_framework.schanuel_constants_2.inv_sq s) ≤ n * (bounded_height_framework.schanuel_constants_2.sc_inv_t_pow_a s) 2 := by gcongr; exact hw.le_eta
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := equivariant_data 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.convex_comb_T_G_bounds j hj α hα E hE).1,
    (T_E_norm_bound _ hj hα hw₀ hE).trans unit, ((T_satisfies _ hj hα).phi_satisfies_property E hE).step_mean⟩) (implies_sieve_eventually z L hz hL) (by linarith)
    (by linarith [pos 1]) w_exists lift
  exact pred_trace 𝒮 _ y L z _ _ ε _ (fun p => ⟨(T_satisfies _ hj hα).eqv, T_le_W _ hj hα⟩) hz hL hy hlift h_mono_2 (by linarith)
end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
