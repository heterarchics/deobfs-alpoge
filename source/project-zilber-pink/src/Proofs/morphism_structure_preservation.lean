module

public import Proofs.floor_disagreement

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}
theorem approx_pair_structure_probabilistic_independence_bounds.exists_ultra_limit_morphism {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : matrix_step_filtration_foundations.pair_with_step_bound M}
    (he : approx_pair_structure_probabilistic_independence_bounds V V' κ θ R e) (hκ : κ ≠ 0) (d : finite_strict_complete_distance.chain_transfer_class M N)
    (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map V) (d.to_module_map V')) : ∃ e' : matrix_step_filtration_foundations.pair_with_step_bound N, approx_pair_structure_probabilistic_independence_bounds (d.to_module_map V) (d.to_module_map V') κ θ R e' ∧
      e'.z = d.to_module_map e.z ∧ e'.z' = d.to_module_map e.z' := by
  obtain ⟨e', coroot_commutes_with_other_e⟩ := exists_approx_pair hd hκ θ R
  have hz : e'.z = d.to_module_map e.z := by rw [coroot_commutes_with_other_e.z, he.z]; exact (approx_pair_commutes_with_map _ _ _ R κ θ V).symm
  have val_D_L := relation_triple_preserved_under_embedding d hd he.phi_from_scaled.2
  have hip : fin_sum_inclusion (d.to_module_map e.z) (d.to_module_map e.z') = fin_sum_inclusion e.z e.z' :=
    step_function_structure_entropy_decomposition_determinant.step_preservation_orthogonal_pair_lattice_steps _ _ _ (by rw [hermitian_trace_form_symmetric]; exact (val_D_L.2.1.trans (hermitian_trace_form_symmetric _ _)).le)
      (he.approx_pair_step_trichotomy hκ)
  have weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair e'.z (d.to_module_map e.z') := by
    rw [hz]; exact (d.equivariant_map_additive hip).symm.trans ((congrArg d.to_module_map e.weight_inverse_exists).trans d.determinant_zero)
  exact ⟨e', coroot_commutes_with_other_e, hz, coroot_commutes_with_other_e.approx_pair_z_prime_unique weight_inverse_exists val_D_L.1⟩
theorem meet_commutes_with_morphism_probabilistic_independence_bounds_3 {e : matrix_step_filtration_foundations.pair_with_step_bound M} {e' : matrix_step_filtration_foundations.pair_with_step_bound N} (d : finite_strict_complete_distance.chain_transfer_class M N) (hR : e'.R = e.R)
    (hz : e'.z = d.to_module_map e.z) (hz' : e'.z' = d.to_module_map e.z') {S : M.Sub Unit}
    (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S)
    (hS' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e'.z e'.z' (d.to_onnf_abbrev Unit S)) {m : ℤ} (hm : m ∈ height_range_card e') :
    d.to_onnf_abbrev Unit S ⊓ span_power e' m = d.to_onnf_abbrev Unit (S ⊓ span_power e m) := by
  have g := (d.to_onnf_abbrev Unit).mono
  have le : ∀ m, d.to_onnf_abbrev Unit (S ⊓ span_power e m) ≤ d.to_onnf_abbrev Unit S ⊓ span_power e' m := fun m => by
    unfold span_power; rw [hz, hz']
    exact le_inf (g inf_le_left)
      (le_inf (g (inf_le_right.trans inf_le_left)) (g (inf_le_right.trans inf_le_right)))
  have hr : height_range_card e' = height_range_card e := by rw [height_range_card, height_range_card, hR]
  have sum : ∑ m ∈ height_range_card e, val (d.to_onnf_abbrev Unit (S ⊓ span_power e m)) =
      ∑ m ∈ height_range_card e, val (d.to_onnf_abbrev Unit S ⊓ span_power e' m) := by
    rw [← hr, ← val_eq_sum_proj_meets hS', hr, show val (d.to_onnf_abbrev Unit S) = val S from d.length_preserved_by_graded Unit S,
      val_eq_sum_proj_meets hS]
    exact Finset.sum_congr rfl fun m _ => d.length_preserved_by_graded Unit _
  exact (valued_lattice.antisymmetry_of_val (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le m)).1 sum m (hr ▸ hm)).ge).symm
theorem sum_invariance_under_bireindexing {ι : Type} [Fintype ι] {e : matrix_step_filtration_foundations.pair_with_step_bound M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (x i)) (hy : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (y i))
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' z) {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ height_range_card e, ∀ t, (x i).step t ⊓ span_power e m = (y (σ m i)).step t ⊓ span_power e m) :
    ∑ i, fin_sum_inclusion (x i) z = ∑ i, fin_sum_inclusion (y i) z := by
  have step : ∀ a, ∑ i, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((x i).step a)) z = ∑ i, fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((y i).step a)) z :=
    fun a => by
    simp only [eval_eq_sum_proj_evals (hx _ a) hz, eval_eq_sum_proj_evals (hy _ a) hz]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun m hm => ?_).trans Finset.sum_comm)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Equiv.ofBijective _ (hσ m)).sum_comp fun i => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((y i).step a ⊓ span_power e m)) z)
    rw [h i m hm a, Equiv.ofBijective_apply]
  simp only [step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps (x _), step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps (y _)]
  rw [← integral_finsetSum _ fun i _ => step_function_structure_entropy_decomposition_determinant.inner_product_step_integrable _ _,
    ← integral_finsetSum _ fun i _ => step_function_structure_entropy_decomposition_determinant.inner_product_step_integrable _ _]
  congr 1
  ext a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, step]
private theorem fin_perm_between_subsets {J : ℕ} (left_kernel_of_one_minus_eps : 0 < J) (m : ℤ) :
    ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := by exact_mod_cast left_kernel_of_one_minus_eps
  have r : ∀ i : Fin J, 0 ≤ (((i : ℕ) : ℤ) - m) % J ∧ (((i : ℕ) : ℤ) - m) % J < J :=
    fun i => ⟨Int.emod_nonneg _ hJ'.ne', Int.emod_lt_of_pos _ hJ'⟩
  refine ⟨fun i => ⟨((((i : ℕ) : ℤ) - m) % J).toNat, by have := r i; omega⟩,
    Finite.injective_iff_bijective.1 fun i i' e => Fin.ext ?_, fun i => ?_⟩
  · have e' : Int.ModEq J (((i : ℕ) : ℤ) - m) (((i' : ℕ) : ℤ) - m) := by
      simp only [Fin.ext_iff] at e
      rw [Int.ModEq, ← Int.toNat_of_nonneg (r i).1, ← Int.toNat_of_nonneg (r i').1, e]
    have := e'.add_right m
    rw [sub_add_cancel, sub_add_cancel, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  · rw [show ((i : ℕ) : ℝ) - m = ((((i : ℕ) : ℤ) - m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (r i).1).symm
variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : chain_threshold_structure K} {α α' β β' : M.F}
theorem asymptotic_approximation_bound_probabilistic_independence_bounds (hM : M.lift_sum_formula = 1) (H : paired_relation α α' β β') (hβ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair β' β)
    (ξ : martingale_type_via_monotone_linear_growth Λ M) (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (α ⊞₂ β) (α' ⊞₂ β') (ξ.box_sum_over_finite_set t)) (s : OnePoint K)
    (d : finite_strict_complete_distance.chain_transfer_class M N) (hd : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (α ⊞₂ β)) (d.to_module_map (α' ⊞₂ β'))) (z : N.F)
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map (α ⊞₂ β)) (d.to_module_map (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ j_lower_bound : ℕ, ∀ ϱ ≥ j_lower_bound, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      fin_sum_inclusion (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p hβ j θ ϱ))) z - ε ≤
        fin_sum_inclusion (d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p H.orthogonality_pair j θ ϱ))) z := by
  have n0 := norm_nonneg_normed_cone_structure_3 z
  obtain ⟨j_lower_bound, J, left_kernel_of_one_minus_eps, Z_satisfies_relation⟩ := approximation_existence_probabilistic_independence_bounds_4 (p := p) hM H hβ ξ hξ s (ε := ε / (p_adic_norm_formula z + 1))
    (div_pos hε (by linarith))
  refine ⟨j_lower_bound, fun ϱ h_kernel_cond j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, convex_combination_probabilistic_independence_bounds_3, hsum⟩ := Z_satisfies_relation ϱ h_kernel_cond j
  obtain ⟨e', coroot_commutes_with_other_e, hz₁, hz₂⟩ := he.exists_ultra_limit_morphism hκ d hd
  have ke : ∀ {X}, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' X → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e'.z e'.z' (d.to_module_map X) := fun hX => by
    rw [hz₁, hz₂]; exact (relation_triple_preserved_under_embedding d (hz₁ ▸ hz₂ ▸ e'.weight_inverse_exists) hX).1
  have xi_comp_inl_eq : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (ξ.box_sum_over_finite_set t) := fun t => he.transitive_via (hξ t)
  have h_sym_transfer := fun τ => H.z_components_satisfy_approximation (p := p) he j τ ϱ
  have bilinear_form_g_invariance := fun {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c.z') =>
    ξ.preserves_relation_under_construction j s c e.weight_inverse_exists xi_comp_inl_eq hc.1 hc.2
  choose σ hσ hfr using fin_perm_between_subsets left_kernel_of_one_minus_eps
  have perm := sum_invariance_under_bireindexing (x := fun i => d.to_module_map (ξ.proj_map_x j s (c i)))
    (y := fun k : Fin J => d.to_module_map (ξ.proj_map_x j s (choose_valuation_data p H.orthogonality_pair j ((k : ℕ) / J) ϱ)))
    (fun i => ke (bilinear_form_g_invariance (convex_combination_probabilistic_independence_bounds_3 i).transitive_via)) (fun k => ke (bilinear_form_g_invariance (h_sym_transfer _))) (coroot_commutes_with_other_e.transitive_via hz) hσ fun i m hm t => by
      have gp := fun {c : matrix_step_filtration_foundations.pair_with_step_bound M} hc => meet_commutes_with_morphism_probabilistic_independence_bounds_3 d (coroot_commutes_with_other_e.range.trans he.range.symm) hz₁ hz₂
        (bilinear_form_g_invariance (c := c) hc t) (ke (bilinear_form_g_invariance hc) t) hm
      rw [finite_strict_complete_distance.chain_transfer_class.step_eval_eq, finite_strict_complete_distance.chain_transfer_class.step_eval_eq, gp (convex_combination_probabilistic_independence_bounds_3 i).transitive_via, gp (h_sym_transfer _),
        step_meet_congruence j s ξ xi_comp_inl_eq (convex_combination_probabilistic_independence_bounds_3 i).transitive_via (h_sym_transfer _)
          (fun t => by simpa only [hfr m i] using (convex_combination_probabilistic_independence_bounds_3 i).eq m t) t]
  have bound : ∀ x y, fin_sum_inclusion (d.to_module_map x) z ≤ fin_sum_inclusion (d.to_module_map y) z + p_adic_norm_formula z * dist y x := fun x y => by
    have := d.determinant_lipschitz_one.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    rw [hermitian_trace_form_symmetric, hermitian_trace_form_symmetric (d.to_module_map y)]
    nlinarith [inner_lipschitz_in_second_arg z (d.to_module_map x) (d.to_module_map y), dist_comm x y]
  have q : p_adic_norm_formula z * (J * (ε / (p_adic_norm_formula z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (by positivity)
  by_contra! hn
  have lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, left_kernel_of_one_minus_eps⟩, Finset.mem_univ _⟩ fun (i : Fin J) _ =>
    hn ((i : ℕ) / J) ⟨by positivity, (div_lt_one (by exact_mod_cast left_kernel_of_one_minus_eps)).2 (by exact_mod_cast i.2)⟩
  have hs := Finset.sum_le_sum fun (i : Fin J) (_ : i ∈ Finset.univ) =>
    bound (ξ.proj_map_x j s (choose_valuation_data p hβ j ((i : ℕ) / J) ϱ)) (ξ.proj_map_x j s (c i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, perm] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at lt
  linarith [mul_le_mul_of_nonneg_left hsum n0]
end entropy_decomposition_determinant.probabilistic_independence_bounds
