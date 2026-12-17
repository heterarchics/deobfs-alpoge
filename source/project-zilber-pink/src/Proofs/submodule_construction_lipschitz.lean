module

public import Proofs.filtration_cover_decomposition
public import Proofs.doubly_stochastic_compactness

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_discrepancy_bounds
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def filtration_matroid (x : ρ → path_x pair_index_type_entropy_decomposition_determinant) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).scaling ξ) fun _ => path_x.integrable_zero_2, theta_bound_existence n b ξ ϑ⟩

def exp_as_nonneg_real (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem exponential_factor_nonzero (t : ℝ) : exp_as_nonneg_real t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

private theorem rel_inf_le_rel {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] (A B C : T.Sub ι) :
    T.rel (A ⊓ C) (B ⊓ C) ≤ T.rel A B := by
  refine le_of_eq_of_le (T.todistance_structure_entropy_decomposition_determinant.rel_meet_congr ?_) (T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 inf_le_left B)
  rw [inf_comm B C, ← inf_assoc, inf_right_idem]

private theorem rel_scaled_left_eq {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] (φ : ℝ) (A B : T.Sub ι) :
    T.rel (T.holds_for_small_eta φ A) (T.holds_for_small_eta φ B) = T.rel A (T.holds_for_small_eta φ B) := by
  rw [ring_like_structure_on_relation.holds_for_small_eta, sup_comm]
  exact T.todistance_structure_entropy_decomposition_determinant.rel_sup_of_le_right (le_sup_right : _ ≤ B ⊔ _) A
variable {Z : normalization_structure} {x : ρ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ j, (x j).exact_normal_structure) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : filtration_structure_filtration_discrepancy_bounds (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (h_threshold_pos : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem exp_t_construction_property (t : ℝ) : (filtration_matroid x b v (Real.exp t) ϑ).is_basis_x path_x.exact_normal_structure := by
  refine ⟨?_, from_cols_preserves_condition v⟩
  rintro (j | i)
  · exact is_entropy_decomposition_determinant_3.scale (hx j) (Real.exp_pos t)
  · exact is_entropy_decomposition_determinant_3.zero
omit [Fintype ρ] in
include hx in
theorem exp_t_function_decomposition (t : ℝ) :
    (fun i => Z.F ((filtration_matroid x b v (Real.exp t) ϑ).x i)) = scaled_filtration_vectors n (fun j => Z.F (x j)) (exp_as_nonneg_real t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.F_map_scaling is_entropy_decomposition_determinant_3 Z.model (hx j) (exponential_factor_nonzero t)
  · exact Z.rep.zero
section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.modular_action_structure ℓ)

def matrix_discrepancy_sum (D : Z.modular_action_structure ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.T_structure_bundle.conjugate_tau (S (i + 1)))
    (D.R.T.holds_for_small_eta ϑ (D.T_structure_bundle.conjugate_tau (S i) ⊔ vec_single_of_vanishing (fun j => v j i) D.R.T.o))

def tail_error_sum (D : Z.modular_action_structure ℓ) (x : ρ → path_x pair_index_type_entropy_decomposition_determinant) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.valuation_sub_level_set (x j) (b j) t) (D.R.T.holds_for_small_eta φ (D.R.zero_t (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem error_term_tendsto_zero (φ : ℝ) : Tendsto (tail_error_sum D x b φ) atTop (𝓝 0) := by
  unfold tail_error_sum
  have hj := tendsto_finset_sum Finset.univ fun j _ =>
    (ring_like_structure_on_relation.antitone_chain_sup_and_limit (fun t => (D.R.T.C Unit).inf_mem pow_in_class
      (D.R.T.power_in_span _ _ (D.R.mem _ (is_entropy_decomposition_determinant_3.scale (hx j) (Real.exp_pos t)))))
      (D.R.ray_antitone is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive (Z.delta_satisfies_condition_modular_action_jacobian_3 hℓ D.R)
        (hx j) (b j))).2 φ
  rw [Finset.sum_const_zero] at hj
  exact hj
omit [DecidableEq ρ] in
theorem main_sum_tendsto_limit : Tendsto (matrix_discrepancy_sum D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.T_structure_bundle.conjugate_tau (S (i + 1)))
    (D.T_structure_bundle.conjugate_tau (S i) ⊔ vec_single_of_vanishing (fun j => v j i) D.R.T.o))) := by
  unfold matrix_discrepancy_sum
  refine tendsto_finset_sum _ fun i _ => ?_
  refine (ring_like_structure_on_relation.rel_tendsto_at_top (D.T_structure_bundle.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.T_structure_bundle.pure _).1.1
    (unit_sub_cover_maps_to_rho_cover _ pow_in_class))).congr fun φ => rel_scaled_left_eq φ _ _
include hx h in
theorem rel_bound_by_error_term (h_threshold_pos : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((matrix_image (filtration_matroid x b v (Real.exp t) ϑ).v fun i =>
        D.R.T.nat_poly_bound_growth_bound_predicates (-(filtration_matroid x b v (Real.exp t) ϑ).β i)
        (D.R.U ((filtration_matroid x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.T_structure_bundle.conjugate_tau (S 0)) (fun i : Fin n => vec_single_of_vanishing (fun j => v j i) D.R.T.o) ϑ) ≤
        tail_error_sum D x b (ϑ * (n + 1)) t := by
  have ho : D.R.T.o ∈ D.R.T.C Unit := pow_in_class
  set A₁ := matrix_image (1 : Matrix ρ ρ ℤ) fun j =>
    D.R.T.nat_poly_bound_growth_bound_predicates (Real.exp t * b j) (D.R.U ((x j).scaling (Real.exp t))) with hA₁
  set A₂ := matrix_image v fun i : Fin n => D.R.T.nat_poly_bound_growth_bound_predicates (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
  set L := low (D.T_structure_bundle.conjugate_tau (S 0)) (fun i : Fin n => vec_single_of_vanishing (fun j => v j i) D.R.T.o) ϑ
  have h_submodule_bound : A₂ ≤ D.R.T.o.pow ρ := span_t_le_R_one fun i => (sub_vector_le_pow _ _).trans
    ((ring_like_structure_on_relation.power_le_exp_ge_two _ ho).symm.le.trans (D.R.T.infl_bound_via _ (by positivity) _ ring_like_structure_on_relation.pow_in_class))
  have a2_le_l : A₂ ≤ L := span_t_le_R_one fun i => by
    rw [← scaling_commutes_with_vmap _ _ ho]
    exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))
  calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
        congr 2
        refine (from_cols_span_eq_sup _ _ _).trans ?_
        simp only [hA₁, hA₂, filtration_matroid, theta_bound_existence, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    _ ≤ D.R.T.rel (A₁ ⊓ D.R.T.o.pow ρ) L + D.R.T.rel A₂ L :=
        (D.R.T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 (le_of_eq (by
          rw [sup_comm A₁ A₂, sup_inf_assoc_of_le A₁ h_submodule_bound, sup_comm])) _).trans
          (rel_subadditive _ _ _ _)
    _ = D.R.T.rel (matrix_image 1 fun j => D.R.valuation_sub_level_set (x j) (b j) t) L := by
        rw [D.R.T.rel_zero_of_le a2_le_l, add_zero, hA₁, span_identity_inf_pow_eq_inf]
        rfl
    _ ≤ _ := (rel_matrix_sub_bound _ _ _ _).trans (Finset.sum_le_sum fun j _ => by
        refine (D.R.T.todistance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ ?_).trans
          ((D.R.T.todistance_structure_entropy_decomposition_determinant.rel_map_both_sides _ _ _).trans_le
            (D.R.T.todistance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ le_sup_left))
        rw [ring_like_structure_on_relation.holds_for_small_eta, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
        refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
        · rw [← D.uniform_avg_eq_upper _ _ (hx j)]
          refine (vmap_le_eval_bound D.T_structure_bundle (fun j' => (1 : Matrix ρ ρ ℤ) j' j) _).trans
            (D.T_structure_bundle.conjugate_tau.monotone ?_)
          rw [h.zero]
          simpa [Matrix.one_apply] using
            column_bound_single (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j
        · rw [ring_like_structure_on_relation.sub_pow_unit_eq_id, ring_like_structure_on_relation.power_le_exp_ge_two _ ho]
          exact sub_vector_le_pow _ _)
include hx h h_threshold_pos hℓ in
theorem main_bound_decomposition_filtration_discrepancy_bounds (t : ℝ) : matrix_discrepancy_sum D v S ϑ ≤
    ENNReal.ofReal (Z.J (filtration_matroid x b v (Real.exp t) ϑ) - Z.Δ ℓ (filtration_matroid x b v (Real.exp t) ϑ)) +
      tail_error_sum D x b (ϑ * (n + 1)) t := by
  have hs : (filtration_matroid x b v (Real.exp t) ϑ).is_basis_x path_x.exact_normal_structure := exp_t_construction_property hx t
  obtain ⟨B, bound_monotone_exponent, hB⟩ := zj_minus_delta_bound hℓ D hs
  rw [exp_t_function_decomposition hx t] at bound_monotone_exponent
  have scaled_eval_bound : ∀ k, D.R.T.is_admissible_sub (D.T_structure_bundle.conjugate_tau (S k)) := fun k => (D.T_structure_bundle.pure _).1
  have v_dvd_p : ∀ i : Fin n, vec_single_of_vanishing (fun j => v j i) D.R.T.o ≤ D.T_structure_bundle.conjugate_tau (S (i + 1)) := fun i => by
    rw [← sub_pow_unit_eq_id D.R.T.o, ← D.T_structure_bundle.matrix_sub_top_eq_pow Z.rep.mass]
    exact (vmap_le_eval_bound D.T_structure_bundle _ _).trans (D.T_structure_bundle.conjugate_tau.monotone (h.span_le_submodule i))
  have hB' : ∀ k ≤ n, D.R.T.nat_poly_bound_growth_bound_predicates (ϑ * k) (D.T_structure_bundle.conjugate_tau (S k)) ≤ B ⊓ D.R.T.o.pow ρ := fun k hk => by
    have hk₀ : (0 : ℝ) ≤ ϑ * k := by positivity
    refine le_inf ?_ ((D.R.T.infl_bound_via _ hk₀ _ (scaled_eval_bound k).1).trans (scaled_eval_bound k).2.1)
    have hk₁ := bound_monotone_exponent (-(ϑ * k))
    rw [neg_neg] at hk₁
    refine le_trans ((ring_like_structure_on_relation.strict_mono_iff _ (scaled_eval_bound k).1 (D.T_structure_bundle.pure _).1.1).2
      (D.T_structure_bundle.conjugate_tau.monotone (h.partial_sum_lower_bound_via_matrix_construction (exponential_factor_nonzero t) h_threshold_pos hk le_rfl))) hk₁
  have hle := sum_rel_bounded_by_low_filtration_discrepancy_bounds_3 scaled_eval_bound (fun i k hik hk => D.T_structure_bundle.conjugate_tau.monotone (h.mono hik hk))
    (fun _ => unit_sub_cover_maps_to_rho_cover _ pow_in_class) v_dvd_p h_threshold_pos.le hB'
  exact hle.trans ((D.R.T.todistance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _).trans
    (add_le_add ((rel_inf_le_rel _ _ _).trans hB.le) (rel_bound_by_error_term (D := D) hx h h_threshold_pos.le t)))
end Local

include hx h h_threshold_pos in
theorem prime_sum_bound_existence (D : ∀ ℓ : Nat.Primes, Z.modular_action_structure ℓ) (P : Finset Nat.Primes) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w ∈ constrained_stochastic_matrix_set (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => finite_strict_complete_distance.theta_log_map ((Z.F (x j)).step (b j)))
        (fun i : Fin n => finite_strict_complete_distance.theta_log_map (S (i + 1)) - finite_strict_complete_distance.theta_log_map (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * matrix_discrepancy_sum (D ℓ) v S ϑ ≤
        ENNReal.ofReal (entropy_like_sum (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  have h_dense := (tendsto_order.1 (tendsto_finset_sum P fun ℓ _ => ENNReal.Tendsto.const_mul
    (a := .ofReal (Real.log ℓ)) (error_term_tendsto_zero (D := D ℓ) (b := b) hx ℓ.2 (ϑ * (n + 1)))
      (Or.inr ENNReal.ofReal_ne_top))).2
      (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)
  obtain ⟨t, ht₁, ht₂⟩ := (h_dense.and (Filter.eventually_all.2 fun j => (tendsto_order.1
    (step_tendsto_atTop (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
      (lt_add_of_pos_right _ hε))).exists
  set s := filtration_matroid x b v (Real.exp t) ϑ
  have hs : s.is_basis_x path_x.exact_normal_structure := exp_t_construction_property hx t
  obtain ⟨sh, w, h_approx_cond_3, hw, height_bound_4⟩ := Z.model.limit_of_primewise_limit.star s hs (P.map (.subtype _))
    (fun _ hℓ => (Finset.mem_map.1 hℓ).elim fun p hp => hp.2 ▸ p.2) (ε / 2) hε₂
  have h_component_weight_2 : ∀ β', integrated_counting_function (Matrix.fromCols 1 v) (scaled_filtration_vectors n (fun j => Z.F (x j)) (exp_as_nonneg_real t))
      (theta_bound_existence n b (exp_as_nonneg_real t) ϑ) + ∑ i, sh i * (β' i - theta_bound_existence n b (exp_as_nonneg_real t) ϑ i) ≤
        integrated_counting_function (Matrix.fromCols 1 v) (scaled_filtration_vectors n (fun j => Z.F (x j)) (exp_as_nonneg_real t)) β' := fun β' => by
    have e := h_approx_cond_3 β'
    dsimp only at e
    rw [zj_decomposition hs, zj_decomposition (s := s.replace_coefficients_basis_system_property_preservation β') hs] at e
    rw [← exp_t_function_decomposition hx t]
    exact e
  refine ⟨w, mem_doubly_stochastic_set_of_le hw fun k => ?_, ?_⟩
  · rcases k with j | i
    · exact (h.sh_inl_le_step (exponential_factor_nonzero t) h_threshold_pos Z.rep.mass h_component_weight_2 j).trans (ht₂ j).le
    · exact (h.sh_inr_le_step_diff (exponential_factor_nonzero t) h_threshold_pos Z.rep.mass h_component_weight_2 i).trans (le_add_of_nonneg_right hε.le)
  calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
        ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * tail_error_sum (D ℓ) x b (ϑ * (n + 1)) t := by
        rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ => mul_nonneg
          (Real.log_natCast_nonneg _) (sub_nonneg.2 (Z.model.limit_of_primewise_limit.le ℓ ℓ.2 _ hs)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ← mul_add]
        gcongr
        exact main_bound_decomposition_filtration_discrepancy_bounds (D := D ℓ) hx h h_threshold_pos ℓ.2 t
    _ ≤ ENNReal.ofReal (entropy_like_sum _ w + ε / 2) +
        ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
          ((Finset.sum_map P (.subtype _) fun ℓ : ℕ => Real.log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
            height_bound_4)) ht₁.le
    _ ≤ _ := by
        refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
        rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
        rfl
end filtration_discrepancy_bounds
end entropy_decomposition_determinant
