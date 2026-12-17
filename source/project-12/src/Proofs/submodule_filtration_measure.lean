module

public import Proofs.step_subobject_valuation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_oscillation_discrepancy
open normed_smul_metric_space matrix_rank_step_function matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
universe u

variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem inf_le_pow_inf (w : ρ → K) (Z U : M.Sub Unit) : Sub_scaled w (Z ⊓ U) ≤ Z.pow ρ ⊓ Sub_scaled w U := by
  refine le_inf ?_ (valuation_mono_sub w inf_le_right)
  have h := sub_pow_map_le (Matrix.of fun j (_ : Unit) => w j) Z
  rw [sub_pow_unit_eq_id] at h
  exact (valuation_mono_sub w inf_le_left).trans h

theorem eq_card_mul (z : M.F) : (sub_module_finite_indexed ρ z).step_mean = Fintype.card ρ * z.step_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.value_equals_integral_of_step, step_function_structure_entropy_decomposition_determinant.value_equals_integral_of_step, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [sub_module_step_eq_pow_step, val_unfold, valuation_pow_gamma_ordered_group_construction, finite_strict_complete_distance.sub_rank_eq_card, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem step_le_step [DecidableEq ρ] (boolean_component_weight : has_standard_column_property v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (step_subobject boolean_component_weight (fun i => z ⊞₂ y i) β).step b ≤ (sub_module_finite_indexed ρ z ⊞₂ step_subobject boolean_component_weight y β).step b := by
  rw [step_function_structure_entropy_decomposition_determinant.add_step]
  refine le_iInf₂ fun c hc => (step_subobject_le_iff boolean_component_weight).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [step_function_structure_entropy_decomposition_determinant.add_step]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (valuation_mono_sub _ split).trans ((finite_strict_complete_distance.map_iSup_commutes _ _).trans_le (iSup_mono fun a => ?_))
  refine (inf_le_pow_inf _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (step_subobject_le_iff boolean_component_weight).1 le_rfl i

omit [Fintype κ] in
theorem map_le_map_x (d : submodule_morphism M M') (U : κ → M.Sub Unit) :
    weighted_sup_of_submodules v (fun i => d.full_step_window_sub Unit (U i)) ≤ d.full_step_window_sub ρ (weighted_sup_of_submodules v U) :=
  total_rank_le_of_columns fun i => (d.map_le _ (U i)).trans ((d.full_step_window_sub ρ).mono (column_rank_le_total_rank v U i))

omit [Fintype κ] in
theorem map_le_step_oscillation_discrepancy (d : submodule_morphism M M') (U : κ → M.Sub Unit) :
    log_cubed_bound (weighted_sup_of_submodules v fun i => d.full_step_window_sub Unit (U i)) ≤ log_cubed_bound (weighted_sup_of_submodules v U) :=
  (rank_mono_x (map_le_map_x d U)).trans_eq (d.length_preserved_by_graded ρ _)

theorem C_map_le_map {ι : Type} [Fintype ι] (C : M.filtration_x) {t : Matrix ρ ι K}
    (surjective_cover : ∀ N : finite_strict_complete_distance.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.filtration_order_embedding ρ (S.map t) ≤ (C.filtration_order_embedding ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.exists_hom_recovering_measure
  rw [← hφ, ← hφ]
  refine (φ.mono ((matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_order_preserving_iff.2 fun j => ?_).trans_eq (matroid_structure_entropy_decomposition_determinant_2.piLift_map_commute t _))).trans_eq (φ.graded_component_homomorphism_compat t _)
  rcases h j.castSucc with hj | hj
  · have top : quotient_subspace_map (C.chain_antitone j) ι S = ⊤ := by
      rw [← top_le_iff, ← map_preserves_top_matroid_filtration_valuation (C.chain_antitone j) ι, lift_le_iff_matroid_filtration_valuation, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((surjective_cover _).symm.trans (by rw [top]))
  · exact (lift_map_matrix_equality _ t hj).le

theorem measure_invariant_under_complement [DecidableEq ρ] (boolean_component_weight : has_standard_column_property v) (C : M.filtration_x) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    log_cubed_bound (weighted_sup_of_submodules v fun i => C.filtration_order_embedding Unit (U i)) = log_cubed_bound (weighted_sup_of_submodules v U) := by
  refine le_antisymm (map_le_step_oscillation_discrepancy C.map_gen_x U) ((C.map_gen_x.length_preserved_by_graded ρ _).ge.trans (rank_mono_x ?_))
  have image : ∀ {N : finite_strict_complete_distance.{u} K} (V : κ → N.Sub Unit),
      weighted_sup_of_submodules v V = (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => sup_span_matrix_eq_map (matrix_map_int_to_ring K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ => c := fun c =>
    matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => by
      rw [mem_sub_pow, mem_sub_iSup]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (C_map_le_map C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.map_gen_x.projection_commutes_with_pi_sub U))
  · rw [← submodule_iinf_top, ← image]
    exact total_rank_top_of_full_rank boolean_component_weight
  · rw [pow]
    exact (h j).imp submodule_iinf_mono submodule_iinf_mono

theorem measure_difference_bound_step_oscillation_discrepancy [DecidableEq ρ] (boolean_component_weight : has_standard_column_property v) (C : M.filtration_x) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    log_cubed_bound (weighted_sup_of_submodules v U) - log_cubed_bound (weighted_sup_of_submodules v fun i => C.filtration_order_embedding Unit (U i)) ≤ Fintype.card κ * (log_cubed_bound A - log_cubed_bound B) := by
  have up : log_cubed_bound (weighted_sup_of_submodules v U) - log_cubed_bound (weighted_sup_of_submodules v fun _ => B) ≤ Fintype.card κ * (log_cubed_bound A - log_cubed_bound B) := by
    refine (matrix_weight_monotone_subtraction v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (rank_mono_x (hA i)) _
  have keep := measure_invariant_under_complement boolean_component_weight C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : log_cubed_bound (weighted_sup_of_submodules v fun _ => C.filtration_order_embedding Unit B) ≤ log_cubed_bound (weighted_sup_of_submodules v fun i => C.filtration_order_embedding Unit (U i)) :=
    rank_mono_x (total_rank_monotone v fun i => (C.filtration_order_embedding Unit).mono (hB i))
  linarith

end entropy_decomposition_determinant.step_oscillation_discrepancy
