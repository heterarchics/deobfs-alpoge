module

public import Proofs.zmod_approximation_equidistribution
public import Proofs.admissible_density_projection
import Proofs.riemann_sum_norm_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ}

private theorem sequence_ratio_bounds (k : ℝ) (c : ℕ) :
    ∀ᶠ s : Sc in good_filter, 0 < s.sc_inv_lam_pow_c (c + 1) ∧ k * s.sc_inv_lam_pow_c (c + 1) ≤ s.sc_inv_lam_pow_c c ∧ s.sc_inv_lam_pow_c c ≤ 1 := by
  filter_upwards [c_lam_pow_b_w_succ_le_w k 0 c, eventually_c_le_lam 1, g_and_w_positive_antitone] with s h h1 ⟨_, _, h0, _⟩
  exact ⟨h0 _, (by simpa using h),
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1)⟩
private theorem eventually_function_bound {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ) : ∀ᶠ s : Sc in good_filter,
    ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p : product_dimension_structure C₀ s.J => s.lam ^ b * f p.1 ≤ s.sc_inv_lam_pow_c c ^ 2 := by
  filter_upwards [eventually_J9_le h₀, lam_pow_a_le_j_eventually 2 (b + 3 * c), eventually_c_le_J 1, eventually_c_le_lam 1, g_and_w_positive_antitone]
    with s hn left_kernel_of_one_minus_eps hJ1 l_ne_one ⟨_, _, h0, _⟩ f hf hT
  have := h0 c
  have hx : s.sc_inv_lam_pow_c c * s.sc_inv_lam_pow_c c ^ 2 * s.lam ^ (b + 3 * c) = s.lam ^ b := by
    rw [Sc.sc_inv_lam_pow_c, inv_pow]; field_simp; ring
  refine weight_exception_sum_bound.dense_from_weighted_sum_bound (fun P => s.lam ^ b * f P) (fun P => mul_nonneg (by positivity) (hf P))
    (B := s.lam ^ b * s.J ^ 6) (by positivity) (fun T => ?_) ?_
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hT T) (by positivity)
  have := mul_le_mul_of_nonneg_left (left_kernel_of_one_minus_eps.trans (le_self_pow₀ hJ1 (by norm_num : 3 ≠ 0)))
    (by positivity : 0 ≤ s.sc_inv_lam_pow_c c * s.sc_inv_lam_pow_c c ^ 2 * s.J ^ 6)
  have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ s.sc_inv_lam_pow_c c * s.sc_inv_lam_pow_c c ^ 2)
  rw [← hx]
  linarith
private theorem triangle_inequality_gsm {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {a b c x : X} {e f : ℝ}
    (h : dist a (b ⊞₂ x) ≤ e) (h' : dist b c ≤ f) : dist a (c ⊞₂ x) ≤ e + f := by
  linarith [dist_triangle a (b ⊞₂ x) (c ⊞₂ x), shift_preserves_distance_orthogonal_shift_algebra b x c x, dist_self x]
variable (hA : good_curve_structure d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem rational_approximation_single (c : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.exact_normal_structure →
    p_adic_norm_formula (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [eventually_dist_bound (c + 1), eventually_c_le_t 400, aeval_bind1_substitution_eq 1 2, aeval_bind1_substitution_eq (2 * C) 1, sequence_ratio_bounds 2 c,
    eventually_c_le_lam 1] with s equivariant_data ht linear_le_tower h_kernel_5 ⟨hδ, h2, h1⟩ l_ne_one x hx hn
  have hC := hA.nonneg
  have quadratic_form_real_part_nonnegativity := norm_nonneg_normed_cone_structure_3 (A.F x)
  have hn' : p_adic_norm_formula (A.F x) ≤ s.t := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have hsq : √s.t ≤ s.t / 20 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have cl := equivariant_data (A.F x) a (W_F_satisfies hx)
    (by linarith [le_self_pow₀ (n := c + 1) l_ne_one (by omega)])
    (calc 10 * √s.t * p_adic_norm_formula (A.F x) ≤ 10 * (s.t / 20) * s.t := by gcongr
      _ ≤ a := by nlinarith)
  obtain ⟨fin, hD⟩ := hA.ring_component_def x _ 0 hδ a hx
  have hr := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := 0) hδ (A.F x)
  rw [submodule_index_one A, Real.sqrt_one, mul_one] at hr
  set y := (A.F x).quantize_step _ 0 hδ
  have l := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a).dist_le_mul y (A.F x)
  rw [NNReal.coe_one, one_mul] at l
  have hm := proj_dist_le_dist (submodule_index_one A) (y.is_rat_trunc a) (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes hx).1
  have hy : dist (y.is_rat_trunc a) (A.F x) ≤ 2 * s.sc_inv_lam_pow_c (c + 1) := by
    linarith [dist_triangle (y.is_rat_trunc a) ((A.F x).is_rat_trunc a) (A.F x), dist_comm (A.F x) y,
      dist_comm (A.F x) ((A.F x).is_rat_trunc a)]
  refine ⟨_, (IsRat.is_rat_of hA fin (trunc_satisfies_truncation_predicate a _)).mono (by linarith [hm.2])
    (hD.trans (by nlinarith)), hm.1.trans (by linarith)⟩
theorem eventually_rational_approximation_of_loc (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ {Γ : Type} (Z : saturation_set → Γ), Loc Z →
    H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ s.sc_inv_lam_pow_c c := by
  exact ⟨1, (rational_approximation_single hA c).mono fun s hs _ Z one_point_weighted_sum_probabilistic_independence_bounds hH =>
    hs _ (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds) ((norm_sq_W_eq_H (W := A.toadmissible_structure_entropy_decomposition_determinant) one_point_weighted_sum_probabilistic_independence_bounds).trans_le hH)⟩
theorem eventually_rational_approximation_finite_set (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ I : Finset pair_index_type_entropy_decomposition_determinant, H (coordinate_projection_probabilistic_independence_bounds I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) ≤ s.sc_inv_lam_pow_c c := by
  exact ⟨1, (rational_approximation_single hA c).mono fun s hs I hI =>
    hs _ (top_level_finset_satisfies_property I) ((satisfies_with_energy (W := A.toadmissible_structure_entropy_decomposition_determinant) I).2.trans_le hI)⟩
include h₀
private theorem binary_sum_approximation (c : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.sc_inv_lam_pow_c (c + 1) ∧ dist z' z ≤ 2 * s.sc_inv_lam_pow_c (c + 1) ∧ A.finite_step_range_condition (y' ⊞₂ z') ∧
      step_function_threshold_probabilistic_independence_bounds (y' ⊞₂ z') (R + R' + 4 * s.sc_inv_lam_pow_c (c + 1)) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c (c + 1)) fun p : product_dimension_structure C₀ s.J =>
        dist (A.field_map p.1 (y' ⊞₂ z')) (A.field_map p.1 y' ⊞₂ A.field_map p.1 z') ≤ s.sc_inv_lam_pow_c (c + 1) ∧
        dist y' z' ≤ dist (A.field_map p.1 y') (A.field_map p.1 z') + s.sc_inv_lam_pow_c (c + 1) := by
  filter_upwards [eventually_function_bound h₀ (c + 1) (c + 1), eventually_c_le_lam (18 * C + 24), lam_pow_a_le_j_eventually 1 (3 * c + 2),
    eventually_c_le_J 2, sequence_ratio_bounds 1 c] with s hM hl left_kernel_of_one_minus_eps hJ2 ⟨hδ, h1, h_coeff_eq_15⟩ y z R R' B B' hy hz hR hR' hB hB'
  have hC := hA.nonneg
  have l_ne_one : 1 ≤ s.lam := by linarith
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ l_ne_one
  have hX : (0 : ℝ) ≤ s.lam ^ (3 * c + 1) := by positivity
  obtain ⟨y', z', f, vanishing_on_invertible_R_matrices, mk_derivative_from_leibniz, fin, height_range_card, hD, f_i_nonzero, fs, hf⟩ :=
    product_approximation_with_prime_weights hA hy hz hδ (S := 3 * s.lam ^ c) (by linarith) (by linarith)
  have hH : C * (3 * s.lam ^ c) * (2 * (3 * s.lam ^ c) / s.sc_inv_lam_pow_c (c + 1)) ≤ s.lam ^ (3 * c + 2) := by
    rw [Sc.sc_inv_lam_pow_c, inv_pow, div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hl hX, show C * (3 * s.lam ^ c) *
      (2 * (3 * s.lam ^ c) * s.lam ^ (c + 1)) = 18 * C * s.lam ^ (3 * c + 1) by ring,
      show s.lam ^ (3 * c + 2) = s.lam * s.lam ^ (3 * c + 1) by ring]
  have modular_estimates_2 : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨y', z', vanishing_on_invertible_R_matrices, mk_derivative_from_leibniz, fin, height_range_card, hD.trans (by linarith), (hM f f_i_nonzero fun T => (fs T).trans
    (by nlinarith [pow_le_pow_left₀ (by norm_num) hJ2 3])).mono le_rfl fun p hp => ?_⟩
  obtain ⟨e1, e2⟩ := hf p.1
  have h_sub_ne_zero := (mul_le_mul_of_nonneg_right (show 8 * (3 * s.lam ^ c) ≤ s.lam ^ (c + 1) by
    rw [pow_succ]; nlinarith) (f_i_nonzero p.1)).trans hp
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg hδ.le two_ne_zero).1 (e1.trans h_sub_ne_zero),
    by nlinarith [dist_nonneg (x := y') (y := z'), dist_nonneg (x := A.field_map p.1 y') (y := A.field_map
      p.1 z')]⟩
theorem binary_sum_rational_existence (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.sc_inv_lam_pow_c c ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p : product_dimension_structure C₀ s.J => dist (A.field_map p.1 w) (A.field_map p.1 y ⊞₂ A.field_map p.1 z)
        ≤ s.sc_inv_lam_pow_c c := by
  refine ⟨3 * c + 2, ?_⟩
  filter_upwards [binary_sum_approximation hA h₀ c, sequence_ratio_bounds 9 c] with s hs ⟨hδ, h_sub_ne_zero, h1⟩ y z R R' B B' hy hz hR hR'
    hB hB'
  obtain ⟨y', z', vanishing_on_invertible_R_matrices, mk_derivative_from_leibniz, fin, height_range_card, hD, hM⟩ := hs y z R R' B B' hy hz hR hR' hB hB'
  have m : |(y' ⊞₂ z').step_mean| ≤ 4 * s.sc_inv_lam_pow_c (c + 1) := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
    linarith [abs_add_le y'.step_mean z'.step_mean, (proj_dist_le_dist (submodule_index_one A) y' hy.mean).2,
      (proj_dist_le_dist (submodule_index_one A) z' hz.mean).2]
  have sh : dist (y' ⊞₂ z').is_rat_of (y' ⊞₂ z') ≤ 4 * s.sc_inv_lam_pow_c (c + 1) :=
    ((step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 (submodule_index_one A) _ _).trans (abs_neg _)).le.trans m
  refine ⟨_, (IsRat.is_rat_of hA fin height_range_card).mono (by linarith) hD, ?_, hM.mono (by linarith) fun p hp => ?_⟩
  · linarith [dist_triangle (y' ⊞₂ z').is_rat_of (y' ⊞₂ z') (y ⊞₂ z), shift_preserves_distance_orthogonal_shift_algebra y' z' y z]
  · refine (dist_triangle4 _ (A.field_map p.1 (y' ⊞₂ z')) (A.field_map p.1 y' ⊞₂ A.field_map p.1 z') _).trans ?_
    linarith [hp.1, (map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans sh, (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans
      (add_le_add ((map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans vanishing_on_invertible_R_matrices) ((map_is_lipschitz_one_lattice_configuration_box_element p.1 _ _).trans mk_derivative_from_leibniz))]
private theorem rational_approximation_with_scaled_error (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧
      dist w (average_in_convex_set u N) ≤ N * s.sc_inv_lam_pow_c (2 * c + 1) ∧
      weight_exception_sum_bound (N * s.sc_inv_lam_pow_c (2 * c + 1)) fun p : product_dimension_structure C₀ s.J =>
        dist (A.field_map p.1 w) (average_in_convex_set (fun i => A.field_map p.1 (u i)) N) ≤ N * s.sc_inv_lam_pow_c (2 * c + 1) := by
  obtain ⟨C', hC'⟩ := binary_sum_rational_existence hA h₀ (2 * c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_c_le_lam 2, lam_pow_a_le_j_eventually 4 c, lam_pow_a_le_j_eventually 2 (c + C'), eventually_c_le_J 1] with s hs hl conjecture_main_3 hJ2 hJ1
    u N R B hu hN hR hB
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have modular_estimates_2 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  induction N with
  | zero =>
    refine ⟨0, (by simpa using IsRat.integrable_zero_2 hA), (by simp [average_in_convex_set]),
      weight_exception_sum_bound.ramsey_of_always (by simp) fun p => ?_⟩
    simp only [average_in_convex_set, Nat.cast_zero, zero_mul]
    exact ((map_preserves_lattice_configuration_box_element_3 p.1 0).2.trans (dist_self _)).le
  | succ n ih =>
    have hn' : (n : ℝ) + 1 ≤ s.lam ^ c := by exact_mod_cast hN
    obtain ⟨w, hw, downward_map, complement_wrt_subalgebra_sup⟩ := ih (fun i hi => hu i (by omega)) (by linarith)
    have hu' := hu n (by omega)
    have r_nonneg : 0 ≤ R := hu'.range.power_six_bound (submodule_index_one A)
    have hB0 : 0 ≤ B := (d.D_nonneg_witness_weighted_valuation hu'.fin).trans hu'.ht
    obtain ⟨w', hw', h_exists_15, h_remainder_12⟩ := hs w (u n) _ R _ B hw hu'
      (by rw [pow_succ, two_mul, pow_add, mul_assoc]; gcongr <;>
        linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)])
      (hR.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (calc (n : ℝ) * (B + s.lam ^ C')
            ≤ s.lam ^ c * (2 * s.J ^ 2 + s.lam ^ C') := by gcongr; linarith
        _ ≤ s.J ^ 3 := by
          linarith [pow_add s.lam c C', mul_le_mul_of_nonneg_right conjecture_main_3 (sq_nonneg s.J)])
      (by linarith [mul_le_mul_of_nonneg_right (show 2 ≤ s.J by linarith) (sq_nonneg s.J)])
    refine ⟨w', hw'.mono (by push_cast; linarith) (by push_cast; linarith), ?_,
      (h_remainder_12.tower_le_prod complement_wrt_subalgebra_sup).mono (by push_cast; linarith) fun p hp => ?_⟩ <;>
      simp only [average_in_convex_set] <;> push_cast
    · linarith [triangle_inequality_gsm h_exists_15 downward_map]
    · linarith [triangle_inequality_gsm hp.1 hp.2]
theorem finite_sum_single_rational_existence (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (scaled_partial_sum_probabilistic_independence_bounds_3 u N) ≤ s.sc_inv_lam_pow_c c ∧
      weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p : product_dimension_structure C₀ s.J => dist (A.field_map p.1 w) (scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => A.field_map p.1 (u i)) N) ≤
        s.sc_inv_lam_pow_c c := by
  obtain ⟨C', hC'⟩ := rational_approximation_with_scaled_error hA h₀ c
  refine ⟨C', ?_⟩
  filter_upwards [hC', c_lam_pow_b_w_succ_le_w 1 c c, g_and_w_positive_antitone] with s hs hti ⟨_, _, hpos, anti⟩ u N R B hN hu log_abs_ideal_bound
    hR hB
  obtain ⟨w, hw, downward_map, complement_wrt_subalgebra_sup⟩ := hs u N R B hu log_abs_ideal_bound hR hB
  have e : ((N : ℝ≥0)⁻¹ : ℝ≥0) * (N : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (Nat.cast_pos.2 hN).ne'
  have sc : ∀ x : ℝ, x ≤ N * s.sc_inv_lam_pow_c (2 * c + 1) → ((N : ℝ≥0)⁻¹ : ℝ≥0) * x ≤ s.sc_inv_lam_pow_c c := fun x hx =>
    (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (by rw [← mul_assoc, e, one_mul]; exact anti (by omega))
  refine ⟨_, (hw.smul hA (N : ℝ≥0)⁻¹).mono (by rw [← mul_assoc, e, one_mul])
    (by rw [← mul_assoc, e, one_mul]), (normed_smul_metric_space.dist_smul_nnreal _ _ _).trans_le (sc _ downward_map),
    complement_wrt_subalgebra_sup.mono (by rw [two_mul]; nlinarith [hpos (c + c + 1)]) fun p hp => ?_⟩
  rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x]
  exact (normed_smul_metric_space.dist_smul_nnreal _ _ _).trans_le (sc _ hp)
theorem distance_lower_bound_via_projection (c : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B →
    IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p : product_dimension_structure C₀ s.J => dist y z ≤ dist (A.field_map p.1 y) (A.field_map p.1 z) + s.sc_inv_lam_pow_c c := by
  filter_upwards [binary_sum_approximation hA h₀ c, sequence_ratio_bounds 9 c] with s hs ⟨hδ, h_sub_ne_zero, _⟩ y z R B hy hz hR hB
  obtain ⟨y', z', vanishing_on_invertible_R_matrices, mk_derivative_from_leibniz, -, -, -, hM⟩ := hs y z R R B B hy hz hR hR hB hB
  refine hM.mono (by linarith) fun p hp => ?_
  linarith [hp.2, dist_triangle4 y y' z' z, dist_comm y y', dist_comm z z', map_is_lipschitz_one_lattice_configuration_box_element p.1 y' y,
    map_is_lipschitz_one_lattice_configuration_box_element p.1 z z', dist_triangle4 (A.field_map p.1 y') (A.field_map p.1 y) (A.field_map p.1 z) (A.field_map p.1 z')]
theorem elliptic_curve_point_approximation_probabilistic_independence_bounds_5 (c : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k), (E.is_real_vector : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.is_real_vector) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p : product_dimension_structure C₀ s.J => ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.res p.1).M k, E.matrix_family_local_compat p.1 E' →
      ∀ x : ℤ × ℤ, E'.bounded_prime_predicate (x.1, x.2) →
      dist (A.field_map p.1 (E.box_sum_over_finite_set (imag_det_def x))) (E'.box_sum_over_finite_set (x.1, x.2)) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [eventually_function_bound h₀ (c + 1) c, eventually_c_le_lam 4, lam_pow_a_le_j_eventually 4 c, lam_pow_a_le_j_eventually (4 * C) (4 * c), eventually_c_le_J 2,
    g_and_w_positive_antitone] with s hM hl left_kernel_of_one_minus_eps hJC hJ2 ⟨_, _, hti, _⟩ k E hR nonvanishing_log_representation hD
  obtain ⟨energy_minus_max_def, e0, twisted_eval_hom, scaled_lambda⟩ := hA.goodReduction E
  have hC := hA.nonneg
  refine (hM energy_minus_max_def e0 fun T => (twisted_eval_hom T).trans ?_).mono le_rfl fun p hp E' h_k_exists_3 x hx =>
    (pow_le_pow_iff_left₀ dist_nonneg (hti c).le two_ne_zero).1
      (((scaled_lambda p.1 E' h_k_exists_3).2 x hx).trans (le_trans ?_ hp))
  · have h1 : C * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c :=
      (mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)).trans (by gcongr)
    have := mul_le_mul_of_nonneg_left (add_le_add hD h1) (by positivity : 0 ≤ 2 * (E.is_real_vector : ℝ))
    have := mul_le_mul_of_nonneg_right (show 2 * (E.is_real_vector : ℝ) ≤ 2 * s.lam ^ c by linarith)
      (by positivity : 0 ≤ s.J ^ 4 + C * (s.lam ^ c) ^ 2 * s.lam ^ c)
    have := mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps (by positivity : 0 ≤ s.J ^ 4)
    have := mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ s.J ^ 5)
    have := le_self_pow₀ (n := 5) (by linarith : 1 ≤ s.J) (by norm_num)
    linarith [show C * (s.lam ^ c) ^ 2 * s.lam ^ c * s.lam ^ c = C * s.lam ^ (4 * c) by ring,
      show s.J ^ 6 = s.J ^ 5 * s.J by ring]
  · refine mul_le_mul_of_nonneg_right ?_ (e0 _)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)]
end entropy_decomposition_determinant.probabilistic_independence_bounds
