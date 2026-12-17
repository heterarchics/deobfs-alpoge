module

public import Proofs.energy_decomposition_bound_2
public import Proofs.equidistribution_relabeling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : finite_strict_complete_distance.{0} K} {hM : M.lift_sum_formula = 1} {L : term_znkbkc M hM} {u : ℕ → step_function_structure_entropy_decomposition_determinant L.S} {R D : ℝ}

theorem zero_is_bounded_equidistribution_approximation {S : Type*} [valued_complete_lattice S] : step_function_threshold_probabilistic_independence_bounds (0 : step_function_structure_entropy_decomposition_determinant S) 0 :=
  ⟨by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset], fun _ ha => by simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, not_le.2 ha]⟩

theorem shift_of_zero_is_zero (L : term_znkbkc M hM) (s : K) : L.eval_at_point_integrated_degree_energy s 0 = 0 := by
  simpa only [zero_smul'] using L.shift_nsmul_compat s 0 0

theorem norm_of_zero_is_zero_integrated_degree_energy (L : term_znkbkc M hM) : L.integrated_degree 0 = 0 := by
  simpa only [zero_smul', ENNReal.coe_zero, zero_mul] using L.norm_nsmul_homogeneity 0 0

theorem iterate_bound_equidistribution_approximation (hR : 0 ≤ R)
    (hu : ∀ l, step_function_threshold_probabilistic_independence_bounds (u l) R ∧ L.integrated_degree (u l) ≠ ∞ ∧ (L.integrated_degree (u l)).toReal ≤ D) (k : ℕ) :
    step_function_threshold_probabilistic_independence_bounds (average_in_convex_set u k) (k * R) ∧ L.integrated_degree (average_in_convex_set u k) ≠ ∞ ∧
      (L.integrated_degree (average_in_convex_set u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [average_in_convex_set, norm_of_zero_is_zero_integrated_degree_energy] using zero_is_bounded_equidistribution_approximation
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    have le : (k : ℝ) * R ≤ (k + 1 : ℕ) * R := by gcongr; simp
    have sum := energy_subadditive (ih.1.mono le)
      (r.mono (show R ≤ (k + 1 : ℕ) * R by push_cast; nlinarith)) ih.2.1 f
    simp only [average_in_convex_set]
    refine ⟨by simpa [add_mul] using ih.1.box r, sum.1, ?_⟩
    push_cast; linarith [sum.2, ih.2.2]

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem approx_kth_mean_bound (hν : ultraproduct_transfer_framework ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, step_function_threshold_probabilistic_independence_bounds (u l) R ∧ L.integrated_degree (u l) ≠ ∞ ∧ (L.integrated_degree (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    root_mean_square (fun i => dist (L.eval_at_point_integrated_degree_energy (ν i) (average_in_convex_set u k)) (average_in_convex_set (fun l => L.eval_at_point_integrated_degree_energy (ν i) (u l)) k)) ≤
      k * ε := by
  induction k with
  | zero => simp [average_in_convex_set, shift_of_zero_is_zero, l2_norm_const]
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    obtain ⟨r', f', d'⟩ := iterate_bound_equidistribution_approximation hR hu k
    have hN : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans d
    have s : (L.integrated_degree (average_in_convex_set u k)).toReal + (L.integrated_degree (u k)).toReal ≤ N * D := by nlinarith
    have one := approximate_additivity_of_evaluation (R := N * R) hν (by positivity) (r'.mono (by nlinarith))
      (r.mono (by nlinarith)) f' f hε₀ <| by
        nlinarith [mul_le_mul_of_nonneg_left s (by positivity : (0 : ℝ) ≤ 4 * π * N * R)]
    refine (rms_perturbation_bound le_rfl (fun _ => dist_nonneg) fun i => ?_).trans
      ((add_le_add (ih (by omega)) (add_le_add le_rfl one)).trans (by push_cast; linarith))
    have := shift_preserves_distance_orthogonal_shift_algebra (L.eval_at_point_integrated_degree_energy (ν i) (average_in_convex_set u k)) (L.eval_at_point_integrated_degree_energy (ν i) (u k))
      (average_in_convex_set (fun l => L.eval_at_point_integrated_degree_energy (ν i) (u l)) k) (L.eval_at_point_integrated_degree_energy (ν i) (u k))
    rw [dist_self, add_zero] at this
    simp only [average_in_convex_set]
    linarith [dist_triangle (L.eval_at_point_integrated_degree_energy (ν i) (average_in_convex_set u k ⊞₂ u k))
      (L.eval_at_point_integrated_degree_energy (ν i) (average_in_convex_set u k) ⊞₂ L.eval_at_point_integrated_degree_energy (ν i) (u k))
      (average_in_convex_set (fun l => L.eval_at_point_integrated_degree_energy (ν i) (u l)) k ⊞₂ L.eval_at_point_integrated_degree_energy (ν i) (u k))]

theorem approx_Nth_mean_bound (hν : ultraproduct_transfer_framework ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, step_function_threshold_probabilistic_independence_bounds (u l) R ∧ L.integrated_degree (u l) ≠ ∞ ∧ (L.integrated_degree (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N)
    (hε₀ : 0 ≤ ε) (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) :
    L.integrated_degree (scaled_partial_sum_probabilistic_independence_bounds_3 u N) ≠ ∞ ∧ (L.integrated_degree (scaled_partial_sum_probabilistic_independence_bounds_3 u N)).toReal ≤ D ∧
    root_mean_square (fun i => dist (L.eval_at_point_integrated_degree_energy (ν i) (scaled_partial_sum_probabilistic_independence_bounds_3 u N)) (scaled_partial_sum_probabilistic_independence_bounds_3 (fun l => L.eval_at_point_integrated_degree_energy (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, f, d⟩ := iterate_bound_equidistribution_approximation hR hu N
  have multiplicative_theta_operator_algebra := approx_kth_mean_bound hν hπ hR hu hε₀ hε le_rfl
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [scaled_partial_sum_probabilistic_independence_bounds_3, term_znkbkc.shift_nsmul_compat, term_znkbkc.norm_nsmul_homogeneity, dist_smul_eq_mul_dist_v2, rms_scalar_multiplication (NNReal.coe_nonneg _)]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top f, ?_, ?_⟩
  · rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ pos]
  · rwa [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]

end Sums

variable {W : admissible_structure_entropy_decomposition_determinant K}

theorem pi_group_action_lift (L : term_znkbkc W.M W.mass) (g : equiv_relabeling_as_monodromy_matrix) : ∃ Ψ : step_function_structure_entropy_decomposition_determinant L.S → step_function_structure_entropy_decomposition_determinant L.S,
    (∀ ζ s, L.eval_at_point_integrated_degree_energy s (Ψ ζ) = g • L.eval_at_point_integrated_degree_energy s ζ) ∧ (∀ ζ, L.integrated_degree (Ψ ζ) ≤ L.integrated_degree ζ) ∧
    (∀ ζ R, step_function_threshold_probabilistic_independence_bounds ζ R → step_function_threshold_probabilistic_independence_bounds (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : step_function_structure_entropy_decomposition_determinant L.S),
      0 ≤ ϑ → L.quadratic_energy_minimizer ν ϑ z ζ → L.quadratic_energy_minimizer ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, ev, dg, range, min⟩ := L.equivariant_isometry_uniqueness (W.act.hom g) (W.act.hom g⁻¹) (W.log_bound_invariant g)
    (W.log_bound_invariant g⁻¹) fun A => by rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, ev, dg, range, min⟩

variable [W.IsDense] {Γ Δ : Type} {E : saturation_set → Γ} {Z : saturation_set → Δ}

omit [Infinite K] in
theorem dist_truncated_mean_bound {joint_eigenvector : ℕ → saturation_set → Γ} {g : ℕ → equiv_relabeling_as_monodromy_matrix} (h : independent_shift_structure Z joint_eigenvector g) (hi : Indep (joint_eigenvector 0) Z)
    {x z : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring (joint_eigenvector 0) x) (hz : stabilizer_of_coloring Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (scaled_partial_sum_probabilistic_independence_bounds_3 (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ p_adic_norm_formula (x ⊞₂ z) ^ 2 / N := by
  have fix : stabilizer_of_coloring (pair_height_add Z (joint_eigenvector 0)) (x ⊞₂ z) := predicate_closed_under_addition_sieve_projection_bounds (hx.mono fun _ _ e => congrArg Prod.snd e)
      (hz.mono fun _ _ e => congrArg Prod.fst e)
  have Z_satisfies_relation := (independent_shift_averaging_convergence h fix).1 N hN₀
  rwa [projection_ignores_independent_summand hi (fun _ _ e => e) hN hx hz, fixed_point_implies_projection_identity hz] at Z_satisfies_relation

theorem congr_ae_exp [Fintype Γ] (L : term_znkbkc W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x witt_index_inr_inr_inr_inl z : ι → W.M.F} {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hν : ultraproduct_transfer_framework ν π) (hπ : 0 ≤ π)
    (h_threshold_pos : 0 ≤ ϑ) (hR : 0 ≤ R) (hE : proper_analytic_action_data E) (hi : Indep E Z)
    (hx : ∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_coloring E (x i) ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ τ) (hz : ∀ i, stabilizer_of_coloring Z (z i))
    (hA : ∀ i, p_adic_norm_formula (witt_index_inr_inr_inr_inl i ⊞₂ z i) ≤ A) (h : L.quadratic_energy_minimizer ν ϑ (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ) (hξ : step_function_threshold_probabilistic_independence_bounds ξ R)
    {N : ℕ} (hN : 0 < N) (h_second_component_11 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.integrated_degree ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.integrated_degree ζ ≠ ∞ ∧
      L.commutant_of_J ν ϑ z ζ ≤ L.commutant_of_J ν ϑ (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨joint_eigenvector, g, rfl, h_equiv_exists⟩ := exists_shifted_independent hE hi
  choose Ψ ev dg range _ using fun l => pi_group_action_lift L (g l)
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  obtain ⟨fin, deg, fib⟩ := approx_Nth_mean_bound (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  simp only [ev, dist_comm (L.eval_at_point_integrated_degree_energy _ _)] at fib
  refine ⟨_, fin, ?_⟩
  have val_power_bound : val_power_bound L ν z (scaled_partial_sum_probabilistic_independence_bounds_3 (fun l => Ψ l ξ) N) ≤
      val_power_bound L ν (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (rms_perturbation_bound (by positivity) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add le_rfl (add_le_add le_rfl fib))
    obtain ⟨n, f, d⟩ := hx i
    have move : dist (x i ⊞₂ z i) (witt_index_inr_inr_inr_inl i ⊞₂ z i) ≤ τ := by
      simpa [dist_comm] using (shift_preserves_distance_orthogonal_shift_algebra (x i) (z i) (witt_index_inr_inr_inr_inl i) (z i)).trans
          (by simpa [dist_comm] using d)
    have nsmul_2 := dist_truncated_mean_bound h_equiv_exists hi n f (hz i) hN
    have ball_bounds : p_adic_norm_formula (x i ⊞₂ z i) ≤ A + τ := by
      linarith [norm_le_dist_add_norm (x i ⊞₂ z i) (witt_index_inr_inr_inr_inl i ⊞₂ z i), hA i]
    have first : dist (scaled_partial_sum_probabilistic_independence_bounds_3 (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := (abs_le_of_sq_le_sq'
      (nsmul_2.trans <| (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) ball_bounds 2)
        (Nat.cast_nonneg N)).trans hκ) h_second_component_11).2
    have second := partial_sum_dist_bound (fun l => g l • (x i ⊞₂ z i)) (fun l => g l • L.eval_at_point_integrated_degree_energy (ν i) ξ) N
      (δ := τ + dist (witt_index_inr_inr_inr_inl i ⊞₂ z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ)) (by positivity) fun l _ => by
        rw [_root_.dist_smul]; linarith [dist_triangle (x i ⊞₂ z i) (witt_index_inr_inr_inr_inl i ⊞₂ z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ)]
    rw [dist_comm] at first
    linarith [dist_triangle4 (z i) (scaled_partial_sum_probabilistic_independence_bounds_3 (fun l => g l • (x i ⊞₂ z i)) N)
      (scaled_partial_sum_probabilistic_independence_bounds_3 (fun l => g l • L.eval_at_point_integrated_degree_energy (ν i) ξ) N) (L.eval_at_point_integrated_degree_energy (ν i) (scaled_partial_sum_probabilistic_independence_bounds_3 (fun l => Ψ l ξ) N))]
  have G := (energy_bounds_from_pointwise h h_threshold_pos hA).1
  rw [energy_decomposition, energy_decomposition]
  nlinarith [pow_le_pow_left₀ (l2_norm_nonneg _) val_power_bound 2, mul_le_mul_of_nonneg_left deg h_threshold_pos,
    mul_le_mul_of_nonneg_right G (by positivity : 0 ≤ τ + κ + ε)]
end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
