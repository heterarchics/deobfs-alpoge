module
public import Proofs.shifted_step_subobject

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_oscillation_discrepancy
open normed_smul_metric_space matrix_rank_step_function matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
universe u

variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem valuation_inf_le_pow_inf_valuation (w : ρ → K) (Z U : M.Sub Unit) : Sub_scaled w (Z ⊓ U) ≤ Z.pow ρ ⊓ Sub_scaled w U := by
  have one_point_weighted_sum_probabilistic_independence_bounds : Sub_scaled w Z ≤ Z.pow ρ := by
    have := matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (Matrix.of fun i (_ : Unit) => w i) Z
    rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at this
  exact le_inf ((image_monotone_subset w inf_le_left).trans one_point_weighted_sum_probabilistic_independence_bounds) (image_monotone_subset w inf_le_right)

theorem valuation_of_scalar_mul (z : M.F) : (rank_of_pow_sub_def ρ z).step_mean = Fintype.card ρ * z.step_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps, ← integral_const_mul]
  congr 1 with a
  simp only [sub_module_step_eq_pow_step, val_unfold, sub_measure_pow_scaling, finite_strict_complete_distance.entropy_sub_fintype_card, Fintype.card_unit, Nat.cast_one]
  split_ifs <;> ring

theorem step_function_subadditivity [DecidableEq ρ] (boolean_component_weight : has_standard_column_property v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (step_subobject boolean_component_weight (fun i => z ⊞₂ y i) β).step b ≤ (rank_of_pow_sub_def ρ z ⊞₂ step_subobject boolean_component_weight y β).step b := by
  rw [step_subobject_eval]
  refine total_rank_le_of_columns fun i => ?_
  rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D, step_function_structure_entropy_decomposition_determinant.add_step_in_D]
  refine le_iInf₂ fun b' hb' => ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (image_monotone_subset _ (iInf₂_le _ hc)).trans ?_
  show matroid_structure_entropy_decomposition_determinant_4.Sub.map _ (⨆ a, _) ≤ _
  rw [finite_strict_complete_distance.map_sup_commutes]
  refine iSup_le fun a => le_iSup_of_le a ((valuation_inf_le_pow_inf_valuation _ _ _).trans (inf_le_inf le_rfl ?_))
  rw [step_subobject_eval]
  convert column_rank_leq_total v (fun k => (y k).step (b' - a - β k)) i using 3
  ring

private theorem convex_measure_subadditivity_on_join {ι : Type} [Fintype ι] (C : M.filtration_x) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) (T : M.Sub ι) :
    C.chain_order_hom ι (S ⊔ T) ≤ C.chain_order_hom ι S ⊔ C.chain_order_hom ι T := by
  have rep_level_set : ∀ j : Fin C.n, (S ⊔ T) ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤
      (S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι) ⊔ (T ⊓ (C.c j.castSucc).pow ι ⊔ (C.c
          j.succ).pow ι) := by
    intro j
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    rcases h j.castSucc with hj | hj
    · exact le_sup_of_le_left (le_sup_of_le_left (inf_le_right.trans (le_inf hj le_rfl)))
    · rw [sup_inf_assoc_of_le T hj]
      exact sup_le_sup (le_sup_of_le_left (le_inf le_rfl hj)) le_sup_left
  refine strict_complete_distance.lift_le_of_uniform_bound.1 ?_
  refine le_of_le_of_eq ?_ (strict_complete_distance.lift_preserves_sup_product_matroid_lift _ _).symm
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_
  have := fun j => Submodule.mem_sup.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (rep_level_set j) ((C.lift_chain_hom_mem _ x).1 hx j))
  choose a ha b hb hab using this
  refine Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, (C.lift_chain_hom_mem S _).2 ha,
    fun p => b p.2.2 p.1, (C.lift_chain_hom_mem T _).2 hb, funext fun p => ?_⟩
  obtain ⟨i, u, j⟩ := p
  cases u
  exact congrFun (hab j) i

omit [Fintype κ] in
theorem map_le_map_x (d : chain_transfer_class M M') (U : κ → M.Sub Unit) :
    weighted_sup_of_submodules v (fun i => d.to_onnf_abbrev Unit (U i)) ≤ d.to_onnf_abbrev ρ (weighted_sup_of_submodules v U) :=
  total_rank_le_of_columns fun i => (d.map_le _ (U i)).trans ((d.to_onnf_abbrev ρ).mono (column_rank_leq_total v U i))

omit [Fintype κ] in
theorem map_le_step_oscillation_discrepancy (d : chain_transfer_class M M') (U : κ → M.Sub Unit) :
    is_pow_of_succ (weighted_sup_of_submodules v fun i => d.to_onnf_abbrev Unit (U i)) ≤ is_pow_of_succ (weighted_sup_of_submodules v U) :=
  (rank_monotone_in_naturals (map_le_map_x d U)).trans_eq (d.length_preserved_by_graded ρ _)

theorem convex_measure_map_inequality {ι : Type} [Fintype ι] (C : M.filtration_x) {t : Matrix ρ ι K}
    (curry_factorizes_through_a : ∀ N : finite_strict_complete_distance.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.chain_order_hom ρ (S.map t) ≤ (C.chain_order_hom ι S).map t := by
  have h_log_cubed_bound_3 : ∀ {μ : Type} [Fintype μ] (A : M.Sub μ), is_pow_of_succ (C.chain_order_hom μ
      A) = is_pow_of_succ A := fun A => C.map_gen_x.length_preserved_by_graded _ A
  have f_prime_limit_eq : ∀ {N : finite_strict_complete_distance.{u} K} {A B : N.Sub ρ}, A ≤ B → is_pow_of_succ B ≤ is_pow_of_succ A → A = B :=
    fun l e => eq_of_le_of_not_lt l fun hlt => (val_strictMono_x hlt).not_ge e
  have ker : ∀ N : finite_strict_complete_distance.{u} K,
      is_pow_of_succ ((⊥ : N.Sub ρ).preimage_2 t) = Fintype.card ι * N.top_val - Fintype.card ρ * N.top_val := by
    intro N
    have := finite_strict_complete_distance.rank_map_decomposition t (⊤ : N.Sub ι)
    rw [curry_factorizes_through_a N, top_inf_eq, rank_top_formula, rank_top_formula] at this
    linarith
  have hbot : C.chain_order_hom ρ ⊥ = ⊥ := (f_prime_limit_eq bot_le (by rw [h_log_cubed_bound_3, rank_bot_zero, rank_bot_zero])).symm
  have top_val_eq : C.to_onnf_abbrev.top_val = M.top_val := by rw [finite_strict_complete_distance.top_val, ← C.map_gen_x.map_top_is_top Unit]; exact h_log_cubed_bound_3 _
  have hY := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq t S
  have h_map_reindex : ((S.map t).preimage_2 t).map t = S.map t := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, curry_factorizes_through_a M, top_inf_eq]
  have h_log_cubed := finite_strict_complete_distance.rank_map_decomposition t ((S.map t).preimage_2 t)
  rw [h_map_reindex, inf_eq_right.2 (le_sup_right.trans hY.ge)] at h_log_cubed
  have h_fiberwise_renaming := finite_strict_complete_distance.rank_map_decomposition t (C.chain_order_hom ι ((S.map t).preimage_2 t))
  have hi : is_pow_of_succ (C.chain_order_hom ι ((S.map t).preimage_2 t) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) ≤ is_pow_of_succ ((⊥ : C.to_onnf_abbrev.Sub ρ).preimage_2 t) :=
    rank_monotone_in_naturals inf_le_right
  rw [ker, top_val_eq, ← ker M] at hi
  have hle : (C.chain_order_hom ι ((S.map t).preimage_2 t)).map t ≤ C.chain_order_hom ρ (S.map t) :=
    (C.chain_hom_map_le t _).trans_eq (by rw [h_map_reindex])
  rw [← f_prime_limit_eq hle (by rw [h_log_cubed_bound_3] at h_fiberwise_renaming ⊢; linarith), hY]
  have hK : C.chain_order_hom ι ((⊥ : M.Sub ρ).preimage_2 t) ≤ (⊥ : C.to_onnf_abbrev.Sub ρ).preimage_2 t := by
    simpa [hbot] using C.chain_hom_comap_le t (⊥ : M.Sub ρ)
  refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t (convex_measure_subadditivity_on_join C h _)).trans ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
  exact sup_le le_rfl ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t hK).trans ((matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le t ⊥).trans bot_le))

theorem convex_measure_product_invariance [DecidableEq ρ] (boolean_component_weight : has_standard_column_property v) (C : M.filtration_x) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    is_pow_of_succ (weighted_sup_of_submodules v fun i => C.chain_order_hom Unit (U i)) = is_pow_of_succ (weighted_sup_of_submodules v U) := by
  refine le_antisymm (map_le_step_oscillation_discrepancy C.map_gen_x U) ?_
  have h_deformation : ∀ {N : finite_strict_complete_distance.{u} K} (W : κ → N.Sub Unit),
      weighted_sup_of_submodules v W = (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x W).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
    fun W => sup_diagonal_map_eq_map_pi (Matrix.of fun k i => (v k i : K)) W
  have curry_factorizes_through_a : ∀ N : finite_strict_complete_distance.{u} K,
      (⊤ : N.Sub (Unit × κ)).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 :
          K)) = ⊤ := fun N => by
    convert rank_full_implies_surjective (M := N) boolean_component_weight using 1
    rw [h_deformation]
    exact congrArg _ matroid_structure_entropy_decomposition_determinant_4.Sub.pi_top_eq_top.symm
  have hcomp : ∀ j, (C.c j).pow (Unit × κ) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U ∨ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U ≤ (C.c j).pow (Unit ×
      κ) := fun j =>
    (h j).imp (fun hj x hx => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun i => hj i (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.1 hx ((), i)))
      (fun hj x hx => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.2 fun p => hj p.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hx p.2))
  have hpi : C.chain_order_hom (Unit × κ) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun i => C.chain_order_hom Unit (U i) := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_eq_inf_comap (fun i => C.chain_order_hom Unit (U i))]
    refine Finset.le_inf fun i _ => ((C.chain_order_hom _).mono ?_).trans (C.chain_hom_comap_le _ _)
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_eq_inf_comap U).le.trans (Finset.inf_le (Finset.mem_univ i))
  rw [h_deformation, h_deformation]
  exact (C.map_gen_x.length_preserved_by_graded ρ _).symm.le.trans
    ((rank_monotone_in_naturals (convex_measure_map_inequality C curry_factorizes_through_a hcomp)).trans (rank_monotone_in_naturals (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hpi)))

theorem convex_measure_product_gap_bound [DecidableEq ρ] (boolean_component_weight : has_standard_column_property v) (C : M.filtration_x) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    is_pow_of_succ (weighted_sup_of_submodules v U) - is_pow_of_succ (weighted_sup_of_submodules v fun i => C.chain_order_hom Unit (U i)) ≤ Fintype.card κ * (is_pow_of_succ A - is_pow_of_succ B) := by
  have hconst := convex_measure_product_invariance (v := v) boolean_component_weight C (U := fun _ : κ => B)
    fun j => (h j).imp (fun l _ => l) (fun l _ => l)
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i => is_pow_of_succ (U i) - is_pow_of_succ B) _
    fun i _ => sub_le_sub_right (rank_monotone_in_naturals (hA i)) _
  rw [Finset.card_univ, nsmul_eq_mul] at hsum
  linarith [norm_diff_bound_by_size_diff v U (fun _ => B) hB,
    rank_monotone_in_naturals (rank_monotone_in_submodules v fun i => (C.chain_order_hom Unit).mono (hB i))]

end entropy_decomposition_determinant.step_oscillation_discrepancy
