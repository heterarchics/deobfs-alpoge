module

public import Proofs.valuation_cone_z_function
public import Proofs.column_stochastic_transport

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_discrepancy_bounds
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def filtration_matroid (x : ρ → path_x pair_index_type_entropy_decomposition_determinant) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).loc_scale ξ) fun _ => path_x.zero_2, filtration_shift_parameters n b ξ ϑ⟩

def exp_as_nonneg_real (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem exponential_factor_nonzero (t : ℝ) : exp_as_nonneg_real t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

variable {Z : normalization_structure} {x : ρ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ j, (x j).is_admissible_path_admissible_path_inner_product) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : filtration_structure_filtration_discrepancy_bounds (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (h_threshold_pos : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem configuration_satisfies_admissibility_property (t : ℝ) : (filtration_matroid x b v (Real.exp t) ϑ).is_basis_x path_x.is_admissible_path_admissible_path_inner_product := by
  refine ⟨?_, from_cols_identity_property v⟩
  rintro (j | i)
  · exact is_closed_entropy_decomposition_determinant_3.scale (hx j) (Real.exp_pos t)
  · exact is_closed_entropy_decomposition_determinant_3.zero

omit [Fintype ρ] in
include hx in
theorem coordinate_function_decomposition (t : ℝ) :
    (fun i => Z.F ((filtration_matroid x b v (Real.exp t) ϑ).x i)) = scaled_filtration_vectors n (fun j => Z.F (x j)) (exp_as_nonneg_real t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 Z.model (hx j) (exponential_factor_nonzero t)
  · exact Z.rep.zero

section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.modular_action_structure ℓ)

def matrix_discrepancy_sum (D : Z.modular_action_structure ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.T_structure_bundle.map_stab (S (i + 1)))
    (D.R.T.shift_join ϑ (D.T_structure_bundle.map_stab (S i) ⊔ Sub_scaled (fun j => v j i) D.R.T.o))

def tail_error_sum (D : Z.modular_action_structure ℓ) (x : ρ → path_x pair_index_type_entropy_decomposition_determinant) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.valuation_sub_level_set (x j) (b j) t) (D.R.T.shift_join φ (D.R.upper_set (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tail_error_tends_to_zero (φ : ℝ) : Tendsto (tail_error_sum D x b φ) atTop (𝓝 0) := by
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.valuation_sub_level_set (x j) (b j) t) (D.R.T.shift_join φ (D.R.upper_set (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (ring_like_structure_on_relation.antitone_family_converges_to_sup (fun t => (D.R.T.C Unit).inf_mem pow_in_class (D.R.T.power_in_span _ _
      (D.R.T.pointwise_bound _ (D.R.unit_in_M (is_closed_entropy_decomposition_determinant_3.scale (hx j) (Real.exp_pos t))))))
      (D.R.antitone_tangent_valuation_rate_functionals_3 is_closed_entropy_decomposition_determinant_3 (Z.model.prime_power_valuation_bound hℓ).f_is_additive (Z.delta_satisfies_condition_modular_action_jacobian_2 hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem matrix_discrepancy_limit : Tendsto (matrix_discrepancy_sum D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.T_structure_bundle.map_stab (S (i + 1)))
    (D.T_structure_bundle.map_stab (S i) ⊔ Sub_scaled (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (ring_like_structure_on_relation.rel_tendsto_under_translation (D.T_structure_bundle.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.T_structure_bundle.pure (S i)).1.1 (valuation_preserves_cone _ pow_in_class))).congr fun φ => ?_
  rw [ring_like_structure_on_relation.shift_join, sup_comm]
  exact D.R.T.todistance_structure_entropy_decomposition_determinant.rel_sup_left_simplify le_sup_right _

include hx h in
theorem lower_bound_by_tail_error (h_threshold_pos : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((matrix_image (filtration_matroid x b v (Real.exp t) ϑ).v fun i => D.R.T.power_2 (-(filtration_matroid x b v (Real.exp t) ϑ).β i)
        (D.R.U ((filtration_matroid x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.T_structure_bundle.map_stab (S 0)) (fun i : Fin n => Sub_scaled (fun j => v j i) D.R.T.o) ϑ) ≤ tail_error_sum D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.power_2 (ϑ * ((i : ℕ) + 1)) (Sub_scaled (fun j => v j i) D.R.T.o) with hY
  have y_in_orbit : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.infl_bound_via _ (by positivity) _ (valuation_preserves_cone _ pow_in_class)).trans (valuation_le_pow_mixed_sub_approximation_convergence _ _)
  have e : (matrix_image (filtration_matroid x b v (Real.exp t) ϑ).v fun i => D.R.T.power_2 (-(filtration_matroid x b v (Real.exp t) ϑ).β i)
      (D.R.U ((filtration_matroid x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ matrix_image 1 fun j => D.R.valuation_sub_level_set (x j) (b j) t := by
    simp only [filtration_matroid, from_cols_decomp, filtration_shift_parameters, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have mv_polynomial_split_var_equiv : (matrix_image v fun i : Fin n => D.R.T.power_2 (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, transform_commutes_with _ _ pow_in_class, matrix_image]
    rw [mv_polynomial_split_var_equiv, sup_comm, sup_inf_assoc_of_le _ y_in_orbit, identity_column_span_inf_pow]
    rfl
  have trace_zero_x : Y ≤ low (D.T_structure_bundle.map_stab (S 0)) (fun i : Fin n => Sub_scaled (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.todistance_structure_entropy_decomposition_determinant.rel_sup_left_simplify trace_zero_x]
  refine (rel_matrix_span_bound _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.todistance_structure_entropy_decomposition_determinant.rel_antimono_right _ ?_) (D.R.T.todistance_structure_entropy_decomposition_determinant.rel_le_of_monotone_val_preserving _ _ _)
  rw [ring_like_structure_on_relation.shift_join, matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2, sub_pow_unit_eq_id]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.uniform_avg_eq_upper _ _ (hx j)]
    refine (valuation_sub_multiplicative D.T_structure_bundle _ _).trans (D.T_structure_bundle.map_stab.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (column_span_le_sup (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (Sub_scaled · _) (from_cols_identity_coeq v j)
  · rw [ring_like_structure_on_relation.eval_commutes_with_pow _ pow_in_class]
    exact valuation_le_pow_mixed_sub_approximation_convergence _ _

include hx h h_threshold_pos hℓ in
theorem discrepancy_upper_bound (t : ℝ) : matrix_discrepancy_sum D v S ϑ ≤
    ENNReal.ofReal (Z.J (filtration_matroid x b v (Real.exp t) ϑ) - Z.Δ ℓ (filtration_matroid x b v (Real.exp t) ϑ)) +
      tail_error_sum D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := integral_exists_in_L hℓ D (configuration_satisfies_admissibility_property hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [coordinate_function_decomposition hx] at hB
  have hpure := fun k => (D.T_structure_bundle.pure (S k)).1
  have h₁ := sum_rel_bounded_by_low_filtration_discrepancy_bounds_2 (P := fun k => D.T_structure_bundle.map_stab (S k))
    (V := fun i : Fin n => Sub_scaled (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.T_structure_bundle.map_stab.monotone (h.mono hik hk)) (fun i => valuation_preserves_cone _ pow_in_class) (fun i => ?_) h_threshold_pos.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.todistance_structure_entropy_decomposition_determinant.rel_triangle_inequality_modular_lattice_metric_3 _ _ _).trans (add_le_add ?_ (lower_bound_by_tail_error hx h D h_threshold_pos.le t)))
    exact (D.R.T.todistance_structure_entropy_decomposition_determinant.rel_meet_le _ _ _).trans hrel.le
  · have ho : D.T_structure_bundle.map_stab (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.T_structure_bundle.map_top_is_identity Z.rep.mass).trans (sub_pow_unit_eq_id _)
    rw [← ho]
    exact (valuation_sub_multiplicative D.T_structure_bundle _ _).trans (D.T_structure_bundle.map_stab.monotone (h.filtration_contains_column i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((ring_like_structure_on_relation.shift_le_iff _ (hpure k).1 (D.T_structure_bundle.pure _).1.1).2
      (D.T_structure_bundle.map_stab.monotone (h.filtration_step_bound_filtration_rank_increments (exponential_factor_nonzero t) h_threshold_pos hk le_rfl))).trans h₂
  · exact (D.R.T.infl_bound_via _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h h_threshold_pos in
theorem prime_sum_bound_filtration_discrepancy_bounds (D : ∀ ℓ : Nat.Primes, Z.modular_action_structure ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ column_stochastic_matrix_set (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => finite_strict_complete_distance.log_cubed_bound ((Z.F (x j)).step (b j)))
        (fun i : Fin n => finite_strict_complete_distance.log_cubed_bound (S (i + 1)) - finite_strict_complete_distance.log_cubed_bound (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * matrix_discrepancy_sum (D ℓ) v S ϑ ≤
        ENNReal.ofReal (entropy_like_sum (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have h_dense : ∀ᶠ t in atTop, ∀ j, finite_strict_complete_distance.log_cubed_bound ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      finite_strict_complete_distance.log_cubed_bound ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (tendsto_step_rank_at_top _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have hv_snd : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * tail_error_sum (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (tail_error_tends_to_zero hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (h_dense.and hv_snd).exists
  have hs := configuration_satisfies_admissibility_property hx (b := b) (v := v) (ϑ := ϑ) t
  set s := filtration_matroid x b v (Real.exp t) ϑ with h_sigma_over_sqrt_m
  obtain ⟨sh, w, h_approx_cond, hw, hle⟩ := Z.model.limit_of_primewise_limit.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have h_component_weight : ∀ β', integrated_counting_function (Matrix.fromCols 1 v) (scaled_filtration_vectors n (fun j => Z.F (x j)) (exp_as_nonneg_real t)) (filtration_shift_parameters n b (exp_as_nonneg_real t) ϑ) +
      ∑ i, sh i * (β' i - filtration_shift_parameters n b (exp_as_nonneg_real t) ϑ i) ≤
      integrated_counting_function (Matrix.fromCols 1 v) (scaled_filtration_vectors n (fun j => Z.F (x j)) (exp_as_nonneg_real t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.replace_coefficients_basis_system_property_preservation β') := h_approx_cond β'
    rw [z_function_decomposition hs, z_function_decomposition (s := s.replace_coefficients_basis_system_property_preservation β') hs] at this
    rw [← coordinate_function_decomposition hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, transport_set_upper_bound_membership hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.dual_bound_initial_step (exponential_factor_nonzero t) h_threshold_pos Z.rep.mass h_component_weight j).trans (h₁ j)
    · exact (h.dual_bound_filtration_increment (exponential_factor_nonzero t) h_threshold_pos Z.rep.mass h_component_weight i).trans (le_add_of_nonneg_right hε.le)
  · have nonvanishing_log_representation : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have left_kernel_of_one_minus_eps : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.limit_of_primewise_limit.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * tail_error_sum (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (nonvanishing_log_representation ℓ), ← mul_add]
          exact mul_le_mul_right (discrepancy_upper_bound hx h h_threshold_pos ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (entropy_like_sum s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (nonvanishing_log_representation ℓ) (left_kernel_of_one_minus_eps ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end filtration_discrepancy_bounds
end entropy_decomposition_determinant
