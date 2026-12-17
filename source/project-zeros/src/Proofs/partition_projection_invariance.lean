module
public import Proofs.zmod_lift_equidistribution
public import Proofs.action_distance_zmod_shift
public import Proofs.zmod_sieve_equidistribution
public import Proofs.carry_truncation_partition
public import Proofs.free_lattice_independence
public import Proofs.product_sieve_decomposition
public import Proofs.sieve_zeta_extension

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.partition_projection_main_lemma

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section cone_module_product_expansion

def equiv_sigma_zmod_to_sigma_times_fin_one (σ : Type) (Q : ℕ) : (σ → ZMod Q) ≃ (σ × Fin 1 → ZMod Q) where
  toFun B p := B p.1
  invFun C α := C (α, 0)
  left_inv _ := rfl
  right_inv C := funext fun p => by
    obtain ⟨α, l⟩ := p
    rw [Fin.fin_one_eq_zero l]

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem le_monotone_in_action_and_delta {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ}
    {y y' : approximation_data_field_sieve_construction w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X h_mul_le_16 => ?_⟩
  rw [← hy X]
  exact (h2 A X h_mul_le_16).trans hδ

theorem partition_equal_iff_injective_on_pairs {Γ Δ Δ' : Type} (X : product_finite_type → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f' (X o)) := by
  unfold kernel_quotient_path_construction
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem injective_map_preserves_weighted_sum {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : product_finite_type → Γ) :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X :=
  partition_equal_iff_injective_on_pairs X f id fun _ _ => hf.eq_iff

theorem invariant_under_injective_map {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : product_finite_type → Γ)
    (u : w.A.M.F) : preserves_truncation (fun o => f (X o)) u = preserves_truncation X u := by
  unfold preserves_truncation
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring]
  refine forall_congr' fun g => imp_congr_left ⟨fun h => funext fun o => hf ?_, fun h => funext fun o => ?_⟩
  · have := congrFun h o
    simpa [loc_action] using this
  · have := congrFun h o
    simp only [loc_action, Function.comp_apply] at this ⊢
    rw [this]

theorem empty_range_zero (u : ℕ → w.A.M.F) : span_of_finset_pairwise (Finset.range 0) u = 0 := by
  simp [span_of_finset_pairwise]

theorem compatibility_of_projection_maps {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q' : ℕ} [NeZero Q] [NeZero Q']
    (y : approximation_data_field_sieve_construction w (σ → ZMod Q')) (X : product_finite_type → (σ → ZMod Q)) :
    (matrix_word_data.preimage_2 (equiv_sigma_zmod_to_sigma_times_fin_one σ Q) (matrix_word_data.equiv_is_valid (equiv_sigma_zmod_to_sigma_times_fin_one σ Q))
        (sieve_equidistribution.indicator_map (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (matrix_word_data.preimage_2 (equiv_sigma_zmod_to_sigma_times_fin_one σ Q').symm (matrix_word_data.equiv_is_valid (equiv_sigma_zmod_to_sigma_times_fin_one σ Q').symm) y))).Y X =
      (matrix_word_data.injective_reindex 1 (fun _ : σ => Q) y).Y X := by
  dsimp only [matrix_word_data.preimage_2, approximation_data_field_sieve_construction.preimage_2, sieve_equidistribution.indicator_map, matrix_word_data.injective_reindex]
  by_cases hU : ∃ U' : product_finite_type → (σ → ZMod Q'), uniform_random_variable (shifted_pair X U')
  · obtain ⟨U', hU'⟩ := hU
    have threshold_bound_indexing_construction : uniform_random_variable (shifted_pair (fun o => equiv_sigma_zmod_to_sigma_times_fin_one σ Q (X o)) (fun o => equiv_sigma_zmod_to_sigma_times_fin_one σ Q' (U' o))) :=
      matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid ((equiv_sigma_zmod_to_sigma_times_fin_one σ Q).prodCongr (equiv_sigma_zmod_to_sigma_times_fin_one σ Q'))) _ hU'
    rw [matrix_word_data.push_y_evaluates_component _ _ _ threshold_bound_indexing_construction, matrix_word_data.push_y_evaluates_component _ _ _ hU', invariant_under_injective_map (equiv_sigma_zmod_to_sigma_times_fin_one σ Q).injective]
    congr 1
    dsimp only [sieve_equidistribution.mk_lifted_product_field, sieve_equidistribution.lifted_mean_field, matrix_word_data.product_structure_qprime_q, matrix_word_data.preimage_2, approximation_data_field_sieve_construction.preimage_2, shifted_pair]
    rw [empty_range_zero, midpoint_zero_left, injective_map_preserves_weighted_sum (equiv_sigma_zmod_to_sigma_times_fin_one σ Q').injective U']
    congr 2
    funext o α
    simp [equiv_sigma_zmod_to_sigma_times_fin_one, sieve_equidistribution.add_int_to_zmod, sieve_equidistribution.apply_sieve_equidistribution, spectral_character_approximation.Filter.filter_transform, sieve_equidistribution.lift, zmod_shift_add]
  · have threshold_bound_indexing_construction : ¬ ∃ U : product_finite_type → (σ × Fin 1 → ZMod Q'), uniform_random_variable (shifted_pair (fun o => equiv_sigma_zmod_to_sigma_times_fin_one σ Q (X o)) U) := by
      rintro ⟨U, h_cubic⟩
      exact hU ⟨fun o => (equiv_sigma_zmod_to_sigma_times_fin_one σ Q').symm (U o),
        matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid ((equiv_sigma_zmod_to_sigma_times_fin_one σ Q).prodCongr (equiv_sigma_zmod_to_sigma_times_fin_one σ Q')).symm) _ h_cubic⟩
    change matrix_word_data.pushforward_map_predicate_height_bounds _ (fun o => equiv_sigma_zmod_to_sigma_times_fin_one σ Q (X o)) = matrix_word_data.pushforward_map_predicate_height_bounds _ X
    unfold matrix_word_data.pushforward_map_predicate_height_bounds
    rw [dif_neg threshold_bound_indexing_construction, dif_neg hU]

theorem lower_bound_on_power_of_T {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {x : ℝ} (hx : 1 ≤ 5000 * x) : (10 : ℝ) ≤ sc.T ^ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : (10 : ℝ) ^ (5000 * x) = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := by
    rw [Real.rpow_mul (by norm_num)]
    norm_cast
  calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
    _ ≤ (10 : ℝ) ^ (5000 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := h1
    _ ≤ sc.T ^ x := Real.rpow_le_rpow (by positivity) hT.1 hx0

theorem sqrt_bound_via_T {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ sc.T ^ (1 / 1000 : ℝ)) :
    zmod_equidistribution_main.sieve_decay_power sc 5 + 2 * (zmod_equidistribution_main.sieve_decay_power sc 1 * √s) ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) (lower_bound_on_power_of_T hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have bounded_height_and_index_main_implication : zmod_equidistribution_main.sieve_decay_power sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold zmod_equidistribution_main.sieve_decay_power; norm_num
  have nonzero_weight_existence_main_implication_chains_2 : zmod_equidistribution_main.sieve_decay_power sc 6 = sc.T ^ (2 / 729 : ℝ) * sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold zmod_equidistribution_main.sieve_decay_power; rw [← Real.rpow_add h_t_pos_2]; norm_num
  have e1 : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold zmod_equidistribution_main.sieve_decay_power; norm_num
  have hsq : √s ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc √s ≤ √(sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hs
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_t_pos_2.le]; norm_num
  have h13 : sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 243 : ℝ)) := by
    calc sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = sc.T ^ (-(1 / 3 : ℝ) + 1 / 2000) := (Real.rpow_add h_t_pos_2 _ _).symm
      _ ≤ sc.T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h3 : (3 : ℝ) ≤ sc.T ^ (2 / 729 : ℝ) := le_trans (by norm_num) (lower_bound_on_power_of_T hT (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(1 / 243 : ℝ)) := by positivity
  rw [bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, e1]
  nlinarith


theorem main_lemma_with_explicit_judges {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q Q' : ℕ) [NeZero Q]
    [NeZero Q'] (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2) (h_transpose_mul_inv : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (h_det_is_unit : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (J' : ∀ α, w.field_sieve_data sc Q' (p α))
    (J : ∀ α, w.field_sieve_data sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (sieve_equidistribution.scaled_transform_bundle (w := w) ρ t) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) (lower_bound_on_power_of_T hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have ha0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_log_nonneg_7 : 0 ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have log_q_nonneg_3 : 0 ≤ Real.log (Q' : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q'))
  have prime_le_pb : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcell := fun α => zmod_equidistribution_main.exists_zeta_with_given_properties hT prime_le_pb (J α)
  choose ζ closure_eq_2 h_zeta_6 using hcell
  have sub_prod_eq : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) = approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
    congr 1
    funext α
    exact closure_eq_2 α
  have hN1 := zmod_equidistribution_main.large_sieve_bound (w := w) (sc := sc) (qs := fun _ : σ => Q) (Qs := fun _ : σ => Q')
    (fun _ => h_transpose_mul_inv) (fun _ => h_det_is_unit) hT hσ J' h_zeta_6
  rw [sub_prod_eq] at hN1
  have hq : Real.log (∏ _α : σ × Fin (0 + 1), (Q' : ℝ)) + Real.log (∏ _α : σ × Fin (0 + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one,
      Real.log_pow]
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add h_t_pos_2]; norm_num
    have hsplit : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (1 / 125 : ℝ) * sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add h_t_pos_2]; norm_num
    have eval_sum_result : (10 : ℝ) ≤ sc.T ^ (1 / 125 : ℝ) := lower_bound_on_power_of_T hT (by norm_num)
    have corollary_Q : 0 ≤ sc.T ^ (1 / 500 : ℝ) := by positivity
    have h_sigma_exists : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have e1 : (Fintype.card σ : ℝ) * Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ h_det_is_unit log_q_nonneg_3 ha0
    have e2 : (Fintype.card σ : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ prime_le_pb h_log_nonneg_7 ha0
    rw [hsplit]
    push_cast
    nlinarith
  have h_step_infimum_3 : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hΓ.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have hnm : (Fintype.card (σ × Fin (0 + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa [Fintype.card_prod] using hσ
  have hE := sieve_equidistribution.main_le_bound_with_shifted (w := w) (Φ := σ) (r := 0) (q := fun _ : σ × Fin (0 + 1) => Q')
    (q' := fun _ : σ × Fin (0 + 1) => Q) (Γ := Γ) hT none 1 (by push_cast; linarith)
    (matrix_word_data.preimage_2 (equiv_sigma_zmod_to_sigma_times_fin_one σ Q').symm (matrix_word_data.equiv_is_valid (equiv_sigma_zmod_to_sigma_times_fin_one σ Q').symm)
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
    (fun γ p => t γ p.1) (fun γ p => ht γ p.1) hq h_step_infimum_3 hnm
  have hL := matrix_word_data.le_equiv_reindex hE (equiv_sigma_zmod_to_sigma_times_fin_one σ Q)
  have hN2 : matrix_word_data.corner_distance_structure (matrix_word_data.preimage_2 (equiv_sigma_zmod_to_sigma_times_fin_one σ Q) (matrix_word_data.equiv_is_valid (equiv_sigma_zmod_to_sigma_times_fin_one σ Q))
        (sieve_equidistribution.indicator_map (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (matrix_word_data.preimage_2 (equiv_sigma_zmod_to_sigma_times_fin_one σ Q').symm (matrix_word_data.equiv_is_valid (equiv_sigma_zmod_to_sigma_times_fin_one σ Q').symm)
            (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (zmod_equidistribution_main.sieve_decay_power sc 1 * √(Fintype.card σ)) := by
    intro X hX
    rw [compatibility_of_projection_maps]
    exact hN1 X hX
  have hL2 := matrix_word_data.le_approximate_triangle hL hN2
  have pade_approx_main : Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (sieve_equidistribution.scaled_transform_bundle (w := w) 1 t) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
    refine le_monotone_in_action_and_delta hL2 ?_ ?_ ?_
    · funext B γ
      funext α
      rfl
    · intro X
      show ((((0 : ℕ) : ℝ≥0) + 1) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (fun p : σ × Fin (0 + 1) => t (X o) p.1)) =
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => t (X o)
      rw [partition_equal_iff_injective_on_pairs X (fun γ (p : σ × Fin (0 + 1)) => t γ p.1) t fun a a' =>
        ⟨fun h => funext fun α => congrFun h (α, 0), fun h => by rw [h]⟩]
      simp
    · exact sqrt_bound_via_T hT (Nat.cast_nonneg _) hσ
  have analytic_coord_subalg := matrix_word_data.le_monotone_under_add_right pade_approx_main (sieve_equidistribution.scaled_transform_bundle (w := w) (ρ - 1) t)
  refine le_monotone_in_action_and_delta analytic_coord_subalg rfl (fun X => ?_) le_rfl
  show (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => t (X o)) ⊞₂ (ρ - 1) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => t (X o)) =
    ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => t (X o))
  rw [op_smul_add, add_tsub_cancel_of_le hρ]

end cone_module_product_expansion

theorem main_lemma_with_existential_judges {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q : ℕ) [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    (a_mem_q : Real.log Q + 11 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hex : ∀ (Q' : ℕ) [NeZero Q'], Q ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      ∀ α, Nonempty (w.field_sieve_data sc Q' (p α)))
    (J : ∀ α, w.field_sieve_data sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (sieve_equidistribution.scaled_transform_bundle (w := w) ρ t) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have delta_pow_lower : (1024 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1024 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have h_pos_n : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr h_t_pos_2
  haveI : NeZero (Q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ h_pos_n.ne')⟩
  have h_transpose_mul_inv : (Q : ℝ) * sc.T ^ 10 ≤ ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hQQ' : Q ≤ Q * ⌈sc.T⌉₊ ^ 10 := Nat.le_mul_of_pos_right _ (pow_pos h_pos_n _)
  have nonvanishing_log_representation : Real.log ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have q_pos_3 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
    have term_cyqaoq : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := Nat.cast_pos.mpr h_pos_n
    have hN2 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) h_t_pos_2.ne']
      apply Real.log_le_log term_cyqaoq
      have := Nat.ceil_lt_add_one h_t_pos_2.le
      linarith
    have linear_le_tower : 10 * Real.log 2 ≤ Real.log sc.T := by
      have h_nonneg_1024_a : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
      rw [← h_nonneg_1024_a]
      exact Real.log_le_log (by norm_num) delta_pow_lower
    push_cast
    rw [Real.log_mul q_pos_3.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  exact main_lemma_with_explicit_judges hT hσ hΓ Q (Q * ⌈sc.T⌉₊ ^ 10) hQ h_transpose_mul_inv nonvanishing_log_representation
    (fun α => Classical.choice (hex _ hQQ' nonvanishing_log_representation α)) J t ht ρ hρ

end spectral_character_approximation.Base.partition_projection_main_lemma
