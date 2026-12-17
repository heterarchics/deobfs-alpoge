module

public import Proofs.transport_cost_energy_bounds
public import Proofs.coloring_equivariance_stability

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
open normed_smul_metric_space

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} {L : valuation_extension_structure M hM} {u : ℕ → step_function_structure_entropy_decomposition_determinant L.S} {R D : ℝ}

theorem zero_in_ball {S : Type*} [valued_complete_lattice S] : step_function_bounded_support_probabilistic_independence_bounds (0 : step_function_structure_entropy_decomposition_determinant S) 0 :=
  ⟨step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le neg_zero.le, fun _ ha => step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt ha⟩

theorem zero_integrated_degree_energy_3 (L : valuation_extension_structure M hM) (s : K) : L.eval_at_point_integrated_degree_energy s 0 = 0 := by simpa using L.smul_integrated_degree_energy s 0 0

theorem zero_integrated_degree_energy_4 (L : valuation_extension_structure M hM) : L.integrated_degree 0 = 0 := by simpa using L.norm_homogeneous 0 0

theorem scaled_sum_valuation_bound (hR : 0 ≤ R) (hu : ∀ l, step_function_bounded_support_probabilistic_independence_bounds (u l) R ∧ L.integrated_degree (u l) ≠ ∞ ∧ (L.integrated_degree (u l)).toReal ≤ D) (k : ℕ) :
    step_function_bounded_support_probabilistic_independence_bounds (partial_sum_in_set u k) (k * R) ∧ L.integrated_degree (partial_sum_in_set u k) ≠ ∞ ∧ (L.integrated_degree (partial_sum_in_set u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [partial_sum_in_set, zero_integrated_degree_energy_4] using zero_in_ball
  | succ k ih =>
    have h_k_le_d : 0 ≤ k * R := by positivity
    have dg := energy_subadditivity_equidistribution_approximation (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [partial_sum_in_set, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem distance_approximation_bound_equidistribution_approximation_2 (hν : ultraproduct_transfer_framework ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, step_function_bounded_support_probabilistic_independence_bounds (u l) R ∧ L.integrated_degree (u l) ≠ ∞ ∧ (L.integrated_degree (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    root_mean_square (fun i => dist (L.eval_at_point_integrated_degree_energy (ν i) (partial_sum_in_set u k)) (partial_sum_in_set (fun l => L.eval_at_point_integrated_degree_energy (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [partial_sum_in_set, zero_integrated_degree_energy_3, root_mean_square]
  | succ k ih =>
    have transition_bound : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := scaled_sum_valuation_bound hR hu k
    have step := approximate_additivity_bound (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.integrated_degree (partial_sum_in_set u k)).toReal + (L.integrated_degree (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((l2_norm_monotone (fun _ => dist_nonneg) fun i => ?_).trans (l2_norm_triangle_ineq _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (L.eval_at_point_integrated_degree_energy (ν i) (partial_sum_in_set u k) ⊞₂ L.eval_at_point_integrated_degree_energy (ν i) (u k)) _).trans (add_le_add le_rfl ?_)
    simpa [partial_sum_in_set] using shift_isometry (L.eval_at_point_integrated_degree_energy (ν i) (partial_sum_in_set u k)) (L.eval_at_point_integrated_degree_energy (ν i) (u k))
      (partial_sum_in_set (fun l => L.eval_at_point_integrated_degree_energy (ν i) (u l)) k) (L.eval_at_point_integrated_degree_energy (ν i) (u k))

theorem n_fold_approximation_bound (hν : ultraproduct_transfer_framework ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, step_function_bounded_support_probabilistic_independence_bounds (u l) R ∧ L.integrated_degree (u l) ≠ ∞ ∧ (L.integrated_degree (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.integrated_degree (scaled_partial_sum_probabilistic_independence_bounds_2 u N) ≠ ∞ ∧ (L.integrated_degree (scaled_partial_sum_probabilistic_independence_bounds_2 u N)).toReal ≤ D ∧
    root_mean_square (fun i => dist (L.eval_at_point_integrated_degree_energy (ν i) (scaled_partial_sum_probabilistic_independence_bounds_2 u N)) (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => L.eval_at_point_integrated_degree_energy (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := scaled_sum_valuation_bound hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [scaled_partial_sum_probabilistic_independence_bounds_2, L.norm_homogeneous, L.smul_integrated_degree_energy, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [l2_norm_smul_const (by positivity), inv_mul_le_iff₀ hN']
  exact distance_approximation_bound_equidistribution_approximation_2 hν hπ hR hu hε₀ hε le_rfl
end Sums

variable {W : admissible_structure_entropy_decomposition_determinant K}

theorem exists_action_lift (L : valuation_extension_structure W.M W.mass) (g : equiv_relabeling_as_monodromy_matrix) : ∃ Ψ : step_function_structure_entropy_decomposition_determinant L.S → step_function_structure_entropy_decomposition_determinant L.S,
    (∀ ζ s, L.eval_at_point_integrated_degree_energy s (Ψ ζ) = g • L.eval_at_point_integrated_degree_energy s ζ) ∧ (∀ ζ, L.integrated_degree (Ψ ζ) ≤ L.integrated_degree ζ) ∧ (∀ ζ R, step_function_bounded_support_probabilistic_independence_bounds ζ R → step_function_bounded_support_probabilistic_independence_bounds (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : step_function_structure_entropy_decomposition_determinant L.S), 0 ≤ ϑ →
      L.quadratic_energy_minimizer ν ϑ z ζ → L.quadratic_energy_minimizer ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.unique_isometry_with_inverse (W.act.hom g) (W.act.hom g⁻¹) (W.log_bound_invariant g) (W.log_bound_invariant g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩

variable [W.IsDense] {Γ Δ : Type} {E : product_finite_type → Γ} {Z : product_finite_type → Δ}

omit [Infinite K] in
theorem single_stream_concentration_bound {artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation : ℕ → product_finite_type → Γ} {g : ℕ → equiv_relabeling_as_monodromy_matrix} (h : moving_independent_sequence Z artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation g) (hi : Indep (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation 0) Z) {x z : W.M.F}
    (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation 0) x) (hz : stabilizer_of_fixed_point Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ norm_from_origin (x ⊞₂ z) ^ 2 / N := by
  have fix : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation 0)) (x ⊞₂ z) :=
    cond_set_closed_add (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (moving_independent_avg_convergence h fix).1 N hN₀
  rwa [proj_add_independent_right hi (fun _ _ e => e) hN hx hz, fixed_point_implies_projection_identity hz] at mean

theorem interval_index_set [Fintype Γ] (L : valuation_extension_structure W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x witt_index_inr_inr_inr_inl z : ι → W.M.F} {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hν : ultraproduct_transfer_framework ν π) (hπ : 0 ≤ π) (h_threshold_pos : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : uniform_random_variable E) (hi : Indep E Z) (hx : ∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_fixed_point E (x i) ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ τ) (hz : ∀ i, stabilizer_of_fixed_point Z (z i))
    (hA : ∀ i, norm_from_origin (witt_index_inr_inr_inr_inl i ⊞₂ z i) ≤ A) (h : L.quadratic_energy_minimizer ν ϑ (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ) (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) {N : ℕ}
    (hN : 0 < N) (h_second_component_7 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.integrated_degree ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.integrated_degree ζ ≠ ∞ ∧
      L.quadratic_energy_functional ν ϑ z ζ ≤ L.quadratic_energy_functional ν ϑ (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation, g, rfl, h_equiv_exists⟩ := shift_equivalence_existence hE hi
  choose Ψ ev dg range _ using fun l => exists_action_lift L (g l)
  obtain ⟨fin, h_bound_43, fib⟩ := n_fold_approximation_bound (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have shift_isometry_applied : ∀ i, dist (x i ⊞₂ z i) (witt_index_inr_inr_inr_inl i ⊞₂ z i) ≤ τ := fun i =>
    (shift_isometry _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have triangular_map : distance_p1X_2L L ν z (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => Ψ l ξ) N) ≤ distance_p1X_2L L ν (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (l2_norm_add_error_bound (add_nonneg hτ h_second_component_7) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : norm_from_origin (x i ⊞₂ z i) ≤ A + τ := by linarith [norm_bound_by_dist (x i ⊞₂ z i) (witt_index_inr_inr_inr_inl i ⊞₂ z i), shift_isometry_applied i, hA i]
    have pair_from_finset : dist (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((single_stream_concentration_bound h_equiv_exists hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) h_second_component_7).2
      gcongr
      exact norm_nonneg_normed_cone_structure_2 _
    have fiber_cardinality_bound_weierstrass_curve_lattice_embedding : dist (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => g l • (x i ⊞₂ z i)) N) (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => L.eval_at_point_integrated_degree_energy (ν i) (Ψ l ξ)) N) ≤
        τ + dist (witt_index_inr_inr_inr_inl i ⊞₂ z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) := barycenter_lipschitz_probabilistic_independence_bounds _ _ _ (by positivity) fun l _ => by
      rw [ev, _root_.dist_smul]
      linarith [dist_triangle (x i ⊞₂ z i) (witt_index_inr_inr_inr_inl i ⊞₂ z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ), shift_isometry_applied i]
    beta_reduce
    linarith [dist_triangle4_left (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => g l • (x i ⊞₂ z i)) N) (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => L.eval_at_point_integrated_degree_energy (ν i) (Ψ l ξ)) N) (z i)
      (L.eval_at_point_integrated_degree_energy (ν i) (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => Ψ l ξ) N)), dist_comm (L.eval_at_point_integrated_degree_energy (ν i) (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => Ψ l ξ) N))
      (scaled_partial_sum_probabilistic_independence_bounds_2 (fun l => L.eval_at_point_integrated_degree_energy (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (l2_norm_nonneg _) triangular_map 2
  have cross := mul_le_mul_of_nonneg_right (cost_and_regularization_bounds h h_threshold_pos hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have h_mul_le_mul_8 := mul_le_mul_of_nonneg_left h_bound_43 h_threshold_pos
  rw [loss_decomposition, loss_decomposition]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
