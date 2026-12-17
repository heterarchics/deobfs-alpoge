module

public import Proofs.zmod_coeff_map
public import Proofs.finsum_cone_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} 

section proper_analytic_action_data
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : product_finite_type → Γ} {E' w_target : product_finite_type → Δ}
theorem proper_analytic_action_data.conj (h₀ : proper_analytic_action_data E₀) (h : proper_analytic_action_data E) : ∃ g : equiv_relabeling_as_monodromy_matrix, probabilistic_independence_bounds.loc_rename g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm
theorem proper_analytic_action_data.congruence_pair_local (h₀ : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₀ w_target)) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, probabilistic_independence_bounds.loc_rename g E₀ = E ∧ probabilistic_independence_bounds.loc_rename g w_target = E' :=
  let ⟨g, hg⟩ := h₀.conj h
  ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
theorem proper_analytic_action_data.computable_fst_computable_function_closure_5 (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : proper_analytic_action_data E := (indep_pair_iff_probabilistic_independence_bounds_2.1 h).1
theorem proper_analytic_action_data.snd (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : proper_analytic_action_data E' := (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.1
theorem proper_analytic_action_data.indep_pair_indep (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : Indep E E' := (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.2
theorem proper_analytic_action_data.swap (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E' E) := h.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodComm Γ Δ))
theorem proper_analytic_action_data.shear_map (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) (e : Δ → Γ ≃ Γ) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => e (E' ω) (E ω)) E') :=
  h.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodCongrLeft e))
theorem proper_analytic_action_data.indep_pair_add_translation [AddCommGroup Γ] (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) (κ : Δ → Γ) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => E ω + κ (E' ω)) E') := h.shear_map fun c => Equiv.addRight (κ c)
theorem proper_analytic_action_data.indep_pair_vec_cons {E' : product_finite_type → Γ} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) : proper_analytic_action_data fun ω α => ![E, E'] α ω := by
  convert h.comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv Γ).symm) using 1
  ext ω α
  fin_cases α <;> rfl
theorem proper_analytic_action_data.indep_exists_basis (h : proper_analytic_action_data E) : ∃ B : partition_block, B.Is E := by
  obtain ⟨Z, -, ind⟩ := integer_module_rank_bound Unit h.1
  exact (h.indep_exists_block ind.symm).imp fun _ hB => hB.1

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {x y : (product_finite_type → Γ) → W.M.F}
theorem Eqv.up_n_eq_low_iff (hx : Eqv x) (hy : Eqv y) (h₀ : proper_analytic_action_data E₀) (h : proper_analytic_action_data E) : inner_product_def (x E) (y E) = inner_product_def (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, smul_invariant_pairing]
theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  rw [smul_comm, hx g E hE]
theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [smul_add_2, hx g E hE, hy g E hE]
theorem Le.submodule_smul_le_self [AddCommGroup Γ] (hx : Le x x) {ϱ bound_3 : ℝ≥0} (h_kernel_cond : ϱ ≤ bound_3) :
    Le (fun E => ϱ • x E) fun E => bound_3 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h_kernel_cond
  rw [← translation_additivity, ← translation_additivity, hx.smul ϱ E E' hE]
end proper_analytic_action_data

open scaled_grid_lattice
namespace digit_extraction_teichmuller_units
theorem zmod_cast_hom_zero_exp (x : ZMod (p ^ (j + 1))) :
    zmod_digit_extraction p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  simp [zmod_digit_extraction, ZMod.natCast_val]
theorem nonzero_on_basis (i : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p j) ≠ 0 := by simp [single_image]
theorem zmod_telemetry_indep (g : transfer_structure_congruence p j) (i : ℕ) : proper_analytic_action_data (lift_to_zmod_p_pow (adjugate_matrix_from_b g i)) := nonzero_a_gives_independent (eval_coeff_nonzero g i)
theorem zmod_nat_indep (i : ℕ) : proper_analytic_action_data (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p j)) := nonzero_a_gives_independent (nonzero_on_basis i)
theorem zmod_pair_indep (g : transfer_structure_congruence p j) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1))) :=
  (independent_family_from_embedding_probabilistic_independence_bounds_2 g Fin.valEmbedding).comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv _))
theorem linear_independent_pair_extension {a b : localization_at_prime_derivation_existence_localization p j} (h : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_2 a, reduce_mod_p_probabilistic_independence_bounds_2 b]) :
    ∃ g : transfer_structure_congruence p j, adjugate_matrix_from_b g 0 = a ∧ adjugate_matrix_from_b g 1 = b := by
  have e : (fun i => reduce_mod_p_probabilistic_independence_bounds_2 (![a, b] i)) = ![reduce_mod_p_probabilistic_independence_bounds_2 a, reduce_mod_p_probabilistic_independence_bounds_2 b] := by
    funext i
    fin_cases i <;> rfl
  exact (chain_factorization ![a, b] (e ▸ h) Fin.valEmbedding).imp fun _ hg => ⟨hg 0, hg 1⟩
end digit_extraction_teichmuller_units
open digit_extraction_teichmuller_units
theorem Eqv.smul_action_eq {x : reduction_structure_residue_map_module_structure W (j + 1)} (hx : Eqv x) (g : transfer_structure_congruence p j) {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) :
    sq_2 _ even_embedding g • x (lift_to_zmod_p_pow a) = x (lift_to_zmod_p_pow (g.1 a)) := by
  rw [hx _ _ (nonzero_a_gives_independent ha), renaming_hom_commutes_with_eval _ prime_pow_ge_two]
theorem Eqv.dense_support_separation [W.IsDense] {x : reduction_structure_residue_map_module_structure W (j + 1)} (hx : Eqv x) (g : transfer_structure_congruence p j) {i i' : ℕ} (h : i ≠ i') :
    (mk_pair_via_embedding even_embedding g i).exists_nonvanishing_homogeneous W (x (lift_to_zmod_p_pow (adjugate_matrix_from_b g i'))) := by
  rw [partition_block.exists_nonvanishing_homogeneous, ← hx.smul_action_eq g (nonzero_on_basis i'), mk_pair_via_embedding, inv_smul_smul]
  refine ((hx.holds_operator_norm_indicator_properties (zmod_nat_indep i')).atom_in_empty_support (I := {valuation_subring_not_mem_iff (p ^ (j + 1)) (even_embedding i')}) ?_).sqrt_2 ?_
  · rw [lift_to_zmod_p_pow, eval_single_basis]
    intro ω ω' e
    rw [coeff_in_W_of_sum_mem, coeff_in_W_of_sum_mem, e _ (by simp)]
  · rw [Finset.disjoint_singleton]
    exact fun e => h (even_embedding.injective (congrArg Prod.snd e))

namespace digit_extraction_teichmuller_units
theorem finset_sum_two_element {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [DecidableEq σ] {a b : σ}
    (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X} (hu : ∀ i ∉ s, u i = 0) :
    box_finset_sum s u = u a ⊞₂ u b := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · have perm := Finset.toList_insert (s := {b}) (Finset.notMem_singleton.2 hab)
    rw [Finset.toList_singleton, List.perm_pair] at perm
    rw [show s = {a, b} by grind, box_finset_sum]
    rcases perm with e | e <;> simp [e, add2_comm (u a)]
  · rw [show s = {a} by grind, independent_family_singleton, hu b hb, infop_zero_right]
  · rw [show s = {b} by grind, independent_family_singleton, hu a ha, midpoint_zero_left]
  · rw [show s = ∅ by grind, finsum_empty_is_zero, hu a ha, hu b hb, infop_zero_right]
theorem eq_smul {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (n n' : X) (c : ℝ≥0) : tag_of n n' c = c • n := by
  simp [tag_of, Real.toNNReal_of_nonpos]
theorem decomposition_single_support (g : transfer_structure_congruence p j) (a b : ℝ≥0) : V_sum W even_embedding g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
    a • algebraic_zeros_property W (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) ⊞₂ b • algebraic_zeros_property W (lift_to_zmod_p_pow (adjugate_matrix_from_b g 1)) := by
  rw [V_sum, finset_sum_two_element zero_ne_one, (truncation_is_of g 0).top, (truncation_is_of g 1).top]
  · simp [eq_smul]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (eq_smul _ _ 0).trans (normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 _)
theorem single_zero_zmod_telemetry_and_teichmuller_units_2 (g : transfer_structure_congruence p j) (a : ℝ≥0) : V_sum W even_embedding g (Finsupp.single 0 (a : ℝ)) = a • algebraic_zeros_property W (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0)) := by
  simpa using decomposition_single_support (W := W) g a 0
theorem single_neg_scalar_action (g : transfer_structure_congruence p j) (i : ℕ) : V_sum W even_embedding g (Finsupp.single i (-1)) = (mk_pair_via_embedding even_embedding g i).int_neg_primrec W := by
  rw [V_sum, Finsupp.support_single _ (by norm_num), independent_family_singleton]
  simp [tag_of, Real.toNNReal_of_nonpos]
end digit_extraction_teichmuller_units
theorem eventually_approximation_probabilistic_independence_bounds.mem_2 {G : reduction_structure_residue_map_module_structure W j} {g : transfer_structure_congruence p j} {β} {u : W.M.F} (hu : eventually_approximation_probabilistic_independence_bounds G g β u) : u ∈ closure_approximable_set G g :=
  subset_closure ⟨β, hu⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
