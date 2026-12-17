module
public import Proofs.measure_convolution_construction
public import Proofs.cone_sequence_construction
public import Proofs.cone_eval_mod_p
public import Proofs.cone_set_integrability
public import Proofs.low_filtration_height

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure.pairing_nonnegativity_and_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

variable {γ : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem dependent_elements_are_scalar_multiples {c c' : finsupp_zmod_p_pow p 0} (hc : is_initial_value c) (hc' : is_initial_value c')
    (h : ¬ LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_3 c, reduce_mod_p_probabilistic_independence_bounds_3 c']) :
    ∃ β : (ZMod (p ^ (0 + 1)))ˣ, c' = (β : ZMod (p ^ (0 + 1))) • c := by
  have hx := is_unit_iff_nonzero_invariant.1 hc
  have hy := is_unit_iff_nonzero_invariant.1 hc'
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, kernel_nonzero_2⟩ := h
  have ht : t ≠ 0 := by
    intro ht
    subst ht
    have hs : s ≠ 0 := fun h => kernel_nonzero_2 h rfl
    simp only [_root_.zero_smul, add_zero] at hst
    exact hx ((smul_eq_zero.1 hst).resolve_left hs)
  set b : ZMod p := -s / t with hb
  have hyb : reduce_mod_p_probabilistic_independence_bounds_3 c' = b • reduce_mod_p_probabilistic_independence_bounds_3 c := by
    have : t • reduce_mod_p_probabilistic_independence_bounds_3 c' = -(s • reduce_mod_p_probabilistic_independence_bounds_3 c) := eq_neg_of_add_eq_zero_right hst
    rw [hb, div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have corollary_Q : b ≠ 0 := by
    intro h0
    rw [h0, _root_.zero_smul] at hyb
    exact hy hyb
  have hbij := digit_bijective (p := p) (0 + 1)
  obtain ⟨h_beta_3, beta_ne_zero⟩ := hbij.2 fun _ => b
  have hd : tensor_decomposition_constrained p 0 h_beta_3 = b := congrFun beta_ne_zero 0
  have hinj : ∀ x y : ZMod (p ^ (0 + 1)), tensor_decomposition_constrained p 0 x = tensor_decomposition_constrained p 0 y → x = y := by
    intro x y hxy
    refine hbij.1 (funext fun i => ?_)
    have : i = 0 := Fin.ext (by omega)
    subst this
    exact hxy
  have hu : IsUnit h_beta_3 := (isUnit_iff_coeff_zero_ne (p := p) (n := 0) h_beta_3).2 (by rw [hd]; exact corollary_Q)
  refine ⟨hu.unit, ?_⟩
  ext l
  apply hinj
  have e1 := congrArg (fun v => v l) hyb
  simp only [reduce_mod_p_probabilistic_independence_bounds_3, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at e1
  rw [e1, IsUnit.unit_spec, Finsupp.smul_apply, smul_eq_mul, digit_zero_multiplicative_probabilistic_independence_bounds_3, hd]

omit [W.IsDense] in
private theorem independent_implies_indep {c c' : finsupp_zmod_p_pow p 0} (h : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_3 c, reduce_mod_p_probabilistic_independence_bounds_3 c']) :
    Indep (teichmuller_rep_eval ι c) (teichmuller_rep_eval ι c') := by
  have hu := independent_implies_convolution_surjective_mod_p_pow (p := p) (n := 0) (ι := ι) ![c, c'] (by
    convert h using 1
    funext i
    fin_cases i <;> rfl)
  have hu2 := independent_family_measure.indep_equiv_map hu (piFinTwoEquiv fun _ => ZMod (p ^ (0 + 1)))
  exact (indep_pair_iff_probabilistic_independence_bounds_3.1 hu2).2.2

omit [W.IsDense] in
private theorem inner_product_at_indicator_equals_integral {f : ℝ → ℝ≥0} (hf : approximation_transfer_3 p f) : inner_product_module_map_teichmuller p f (indicator_one_on_support p) = integral_single p f := by
  unfold inner_product_module_map_teichmuller integral_single
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp [indicator_one_on_support, Set.indicator_of_mem hμ]
  · simp [indicator_one_on_support, Set.indicator_of_notMem hμ, hf.2 μ hμ]

private theorem vanishing_pairing_of_orthogonal_functions {c c' : finsupp_zmod_p_pow p 0} (hc : is_initial_value c) (hc' : is_initial_value c') {f f' : ℝ → ℝ≥0} (hf : approximation_transfer_3 p f)
    (hf' : approximation_transfer_3 p f') (hff : inner_product_module_map_teichmuller p f f' = 0) :
    inner_product_form (S.G f 1 1 (teichmuller_rep_eval ι c)) (S.G f' 1 1 (teichmuller_rep_eval ι c')) = 0 := by
  have hE : uniform_random_variable (teichmuller_rep_eval ι c) := coordinate_of_element_is_polynomial hc
  have h_k_exists_2 : uniform_random_variable (teichmuller_rep_eval ι c') := coordinate_of_element_is_polynomial hc'
  by_cases hli : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_3 c, reduce_mod_p_probabilistic_independence_bounds_3 c']
  · have hi := independent_implies_indep (ι := ι) hli
    have hx := (S.cone_nonempty_and_members_in_E (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.cone_nonempty_and_members_in_E (n := 1) h_k_exists_2).2 _ (Cone.gen (Or.inl ⟨f', 1, hf', le_rfl, rfl⟩))
    exact inner_indep_families_zero hi hx.1 hx.2 hy.2
  · obtain ⟨β, rfl⟩ := dependent_elements_are_scalar_multiples hc hc' hli
    have e : teichmuller_rep_eval ι ((β : ZMod (p ^ (0 + 1))) • c) = fun ω => (β : ZMod (p ^ 1)) * teichmuller_rep_eval ι c ω := eval_smul_probabilistic_independence_bounds_3 ι _ _
    rw [e, S.g_invariant_under_unit_scaling hf' le_rfl β hE, S.gram f f' 1 1 1 _ hf hf' le_rfl le_rfl hE, hff, mul_zero]

private theorem pairing_nonnegativity_pairing_nonnegativity_and_independence {c c' : finsupp_zmod_p_pow p 0} (hc : is_initial_value c) (hc' : is_initial_value c') {f : ℝ → ℝ≥0} (hf : approximation_transfer_3 p f) :
    0 ≤ inner_product_form (S.G f 1 1 (teichmuller_rep_eval ι c)) (shift_erase D 1 (teichmuller_rep_eval ι c')) := by
  have hE : uniform_random_variable (teichmuller_rep_eval ι c) := coordinate_of_element_is_polynomial hc
  have h_k_exists_2 : uniform_random_variable (teichmuller_rep_eval ι c') := coordinate_of_element_is_polynomial hc'
  by_cases hli : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_3 c, reduce_mod_p_probabilistic_independence_bounds_3 c']
  · have hi := independent_implies_indep (ι := ι) hli
    have hx := (S.cone_nonempty_and_members_in_E (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.cone_nonempty_and_members_in_E (n := 1) h_k_exists_2).2 _ (Cone.gen (Or.inr (Or.inl rfl)))
    exact (inner_indep_families_zero hi hx.1 hx.2 hy.2).ge
  · obtain ⟨β, rfl⟩ := dependent_elements_are_scalar_multiples hc hc' hli
    have e : teichmuller_rep_eval ι c = fun ω => ((β⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) * teichmuller_rep_eval ι ((β : ZMod (p ^ (0 + 1))) • c) ω := by
      funext ω
      have h0 := congrFun (eval_smul_probabilistic_independence_bounds_3 ι (β : ZMod (p ^ (0 + 1))) c) ω
      show submodule_x _ ι c ω = _ * submodule_x _ ι ((β : ZMod (p ^ (0 + 1))) • c) ω
      rw [h0, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, S.g_invariant_under_unit_scaling hf le_rfl _ h_k_exists_2]
    have hK := (S.cone_nonempty_and_members_in_E (n := 1) h_k_exists_2).1
    have hGf : S.G f 1 1 (teichmuller_rep_eval ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.def_dense_subspace_set 1 (teichmuller_rep_eval ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩)
    have wronskian_valuation_bounds_2 : S.G (indicator_one_on_support p) 1 1 (teichmuller_rep_eval ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.def_dense_subspace_set 1 (teichmuller_rep_eval ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨indicator_one_on_support p, 1, property_of_base_function, le_rfl, rfl⟩)
    have hR : shift_erase D 1 (teichmuller_rep_eval ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.def_dense_subspace_set 1 (teichmuller_rep_eval ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inr (Or.inl rfl))
    have e2 := hK.add _ wronskian_valuation_bounds_2 _ hR _ hGf
    rw [S.g_at_n_plus_dual_equals_W h_k_exists_2, inner_symm_normed_cone_structure, S.inner_product_top_with_g_formula hf le_rfl h_k_exists_2, S.gram f (indicator_one_on_support p) 1 1 1 _ hf property_of_base_function le_rfl le_rfl h_k_exists_2,
      inner_product_at_indicator_equals_integral hf] at e2
    norm_num at e2
    linarith

private theorem convolution_decomposition_identity_pairing_nonnegativity_and_independence (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p γ lam) (d : ℕ) :
    (span_of_finset_pairwise (Finset.range d) fun l => S.co γ lam 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0))) =
      S.canonical_lift_to_function (lam • indicator_one_on_support p - γ) ι (low p 0 d) ⊞₂ lam • span_of_finset_pairwise (Finset.range d) fun l => shift_erase D 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0)) := by
  have hγ' : approximation_transfer_3 p (lam • indicator_one_on_support p - γ) := (approximation_transfer_3.smul property_of_base_function lam).comp_2 h_theta_param_2.pf.1.1
  have hU : uniform_random_variable fun ω (l : Fin d) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0) ω := by
    have h := measurable_split_coordinates (ι := ι) (1 : transfer_structure_congruence p 0) d
    have e : (fun ω (l : Fin d) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (1 : transfer_structure_congruence p 0) l) ω) =
        fun ω (l : Fin d) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0) ω := by
      funext ω l
      rw [scaled_grid_lattice.identity_coeff_at_index]
    rwa [e] at h
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun (l : Fin d) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0)) hU
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ l ∈ Finset.range d, S.Z (lam • indicator_one_on_support p - γ) 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.gen ?_)
    left
    exact ⟨lam • indicator_one_on_support p - γ, 1, hγ', le_rfl, (congrFun (S.G_diag_equals_Z (lam • indicator_one_on_support p - γ) 1) _).symm⟩
  have hR : ∀ l ∈ Finset.range d, lam • shift_erase D 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.smul lam (Cone.gen ?_))
    right; left; rfl
  have e1 : (span_of_finset_pairwise (Finset.range d) fun l => S.co γ lam 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0))) =
      span_of_finset_pairwise (Finset.range d) fun l =>
        S.Z (lam • indicator_one_on_support p - γ) 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0)) ⊞₂ lam • shift_erase D 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0)) := rfl
  rw [e1, convex_set_exists.finset_sum_distributes one_point_weighted_sum_probabilistic_independence_bounds hR, scalar_mul_sum_commutes, entropy_decomposition_determinant.module_map_teichmuller.low_filtration_decomposition.low_as_finset_sup S hγ' d]
  congr 1
  refine finset_sum_congr_modular_pair_constructions fun l _ => ?_
  exact (congrFun (S.G_diag_equals_Z (lam • indicator_one_on_support p - γ) 1) _).symm

omit [Fact p.Prime] in
private theorem element_in_low_set {l d : ℕ} (h : l < d) : (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0) ∈ entropy_decomposition_determinant.module_map_teichmuller.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem elements_satisfy_condition (l : ℕ) : is_initial_value (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0) := by
  rw [is_unit_iff_nonzero_invariant]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduce_mod_p_probabilistic_independence_bounds_3, tensor_decomposition_constrained] at h1

private def weighted_sum_construction_pairing_nonnegativity_and_independence (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : finsupp_zmod_p_pow p 0 :=
  ∑ l : Fin (r + 1), (binomial_lower_triangular_matrix r (v : ZMod (p ^ (0 + 1))) α l) • (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p 0)

omit [Fact p.Prime] in
private theorem weighted_sum_diagonal_value (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (weighted_sum_construction_pairing_nonnegativity_and_independence (p := p) r v α) (α : ℕ) = 1 := by
  unfold weighted_sum_construction_pairing_nonnegativity_and_independence
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [binomial_lower_triangular_matrix]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem weighted_sum_satisfies_condition_pairing_nonnegativity_and_independence (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : is_initial_value (weighted_sum_construction_pairing_nonnegativity_and_independence (p := p) r v α) := by
  rw [is_unit_iff_nonzero_invariant]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduce_mod_p_probabilistic_independence_bounds_3, Finsupp.mapRange_apply, weighted_sum_diagonal_value, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [tensor_decomposition_constrained] at h1

omit [Fact p.Prime] in
private theorem evaluation_in_low_set (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    weighted_sum_construction_pairing_nonnegativity_and_independence (p := p) r v α ∈ entropy_decomposition_determinant.module_map_teichmuller.low p 0 (r + 1) := by
  unfold weighted_sum_construction_pairing_nonnegativity_and_independence
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (element_in_low_set l.2)

omit [Fact p.Prime] in
private theorem evaluation_functional_identity (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => binomial_power_matrix (v : ZMod (p ^ 1)) (index_split ι r ω) α) = teichmuller_rep_eval ι (weighted_sum_construction_pairing_nonnegativity_and_independence (p := p) r v α) := by
  funext ω
  unfold weighted_sum_construction_pairing_nonnegativity_and_independence teichmuller_rep_eval
  rw [conditional_lift_independence.binary_form_sum]
  simp [integral_step_def, binomial_power_matrix, Matrix.mulVec, dotProduct, cone_separation_and_measure.index_split]

omit [W.IsDense] in
private theorem single_term_G_decomposition {b : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 b) (E : product_finite_type → ZMod (p ^ 1)) :
    additive_combinatorics_sieve.mollifier_function_construction S 1 b E = S.G (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b 0)) 1 1 E := by
  unfold additive_combinatorics_sieve.mollifier_function_construction
  rw [Finset.range_one, finprod_singleton]
  have h1 : b 1 = 0 := hb.2.2.2 1 le_rfl
  simp [h1]

omit [W.IsDense] in
private theorem existence_bijective_reindexing {a : mono_data r} (ha : all_satisfy_predicate 1 a) (w : option_int_type) :
    ∃ (c : Fin (r + 1) → finsupp_zmod_p_pow p 0) (σ : Fin (r + 1) → Fin (r + 1)), (∀ α, is_initial_value (c α)) ∧
      (∀ α, c α ∈ low p 0 (r + 1)) ∧ Function.Bijective σ ∧
      cone_family_by_option_int S 1 a (index_split ι r) w = span_of_finset_pairwise Finset.univ fun α => S.G (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a (σ α) 0)) 1 1 (teichmuller_rep_eval ι (c α)) := by
  cases w with
  | none =>
    refine ⟨fun α => single_finsupp_probabilistic_independence_bounds (α : ℕ), Fin.rev, fun α => elements_satisfy_condition α, fun α => element_in_low_set α.2,
      Fin.rev_bijective, ?_⟩
    show additive_combinatorics_sieve.Cone.cone_module_from_family S 1 (a ∘ Fin.rev) (index_split ι r) = _
    unfold additive_combinatorics_sieve.Cone.cone_module_from_family
    congr 1
    funext α
    simp only [Function.comp_apply]
    rw [single_term_G_decomposition S (ha (Fin.rev α))]
    rfl
  | some v =>
    refine ⟨weighted_sum_construction_pairing_nonnegativity_and_independence r v, id, weighted_sum_satisfies_condition_pairing_nonnegativity_and_independence r v, evaluation_in_low_set r v, Function.bijective_id, ?_⟩
    show additive_combinatorics_sieve.Cone.cone_module_from_family S 1 a (fun ω => binomial_power_matrix (v : ZMod (p ^ 1)) (index_split ι r ω)) = _
    unfold additive_combinatorics_sieve.Cone.cone_module_from_family
    congr 1
    funext α
    rw [single_term_G_decomposition S (ha α), evaluation_functional_identity v α]
    rfl

private theorem satisfies_pairing_nonnegativity_and_independence (l : ℕ) : is_initial_value (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0) := by
  rw [is_unit_iff_nonzero_invariant]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [reduce_mod_p_probabilistic_independence_bounds_3, tensor_decomposition_constrained] at h1

omit [Fact p.Prime] in
private theorem bounded_by_low {a : finsupp_zmod_p_pow p 0} {d : ℕ} (ha : a ∈ entropy_decomposition_determinant.module_map_teichmuller.low p 0 d) :
    entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element a 1 ≤ entropy_decomposition_determinant.module_map_teichmuller.low p 0 d := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [W.IsDense] in
private theorem double_sum_le_product_bound {σ τ : Type} (s : Finset σ) (t : Finset τ) (u : σ → W.M.F) (v : τ → W.M.F) :
    ∑ i ∈ s, ∑ j ∈ t, inner_product_form (u i) (v j) ≤ inner_product_form (span_of_finset_pairwise s u) (span_of_finset_pairwise t v) := by
  calc ∑ i ∈ s, ∑ j ∈ t, inner_product_form (u i) (v j) ≤ ∑ i ∈ s, inner_product_form (u i) (span_of_finset_pairwise t v) :=
        Finset.sum_le_sum fun i _ => entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum (u i) t v
    _ = ∑ i ∈ s, inner_product_form (span_of_finset_pairwise t v) (u i) := Finset.sum_congr rfl fun i _ => inner_symm_normed_cone_structure _ _
    _ ≤ inner_product_form (span_of_finset_pairwise t v) (span_of_finset_pairwise s u) := entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum _ s u
    _ = inner_product_form (span_of_finset_pairwise s u) (span_of_finset_pairwise t v) := inner_symm_normed_cone_structure _ _

omit [W.IsDense] in
private theorem disjoint_support_pairing_zero {f g : ℝ → ℝ≥0} (hf : ∀ μ ∈ U, f μ = 0) (hg : ∀ μ ∉ U, g μ = 0) :
    inner_product_module_map_teichmuller p f g = 0 := by
  have h : ∀ μ, ((f μ : ℝ) * (g μ : ℝ)) = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hf μ hμ]
    · simp [hg μ hμ]
  unfold inner_product_module_map_teichmuller
  simp [h]

omit [W.IsDense] in
private theorem pairing_with_complement_measure {f : ℝ → ℝ≥0} (hf : approximation_transfer_3 p f) (hfU : ∀ μ ∈ U, f μ = 0) :
    inner_product_module_map_teichmuller p f (lam • indicator_one_on_support p - combined_subspace U) = lam * integral_single p f := by
  have h : ∀ μ, ((f μ : ℝ) * ((lam • indicator_one_on_support p - combined_subspace U) μ : ℝ)) = (lam : ℝ) * (f μ : ℝ) := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hfU μ hμ]
    · by_cases hI : μ ∈ open_interval_one_to_p p
      · simp [combined_subspace, Set.indicator_of_notMem hμ, indicator_one_on_support, Set.indicator_of_mem hI, mul_comm]
      · simp [hf.2 μ hI]
  unfold inner_product_module_map_teichmuller integral_single
  simp_rw [h]
  exact integral_const_mul _ _

private theorem nonneg_cross_term_open_set (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    {a : mono_data r} (ha : all_satisfy_predicate 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : option_int_type) :
    0 ≤ inner_product_form (cone_family_by_option_int S 1 a (index_split ι r) w) (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) u) := by
  have hUT : all_satisfy_predicate 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) := open_subset_x hW hUo hUI
  obtain ⟨c, σ, hc, -, -, hz⟩ := existence_bijective_reindexing S (ι := ι) ha w
  obtain ⟨c', σ', hc', -, -, hT⟩ := existence_bijective_reindexing S (ι := ι) hUT u
  rw [hz, hT]
  refine le_trans (le_of_eq ?_) (double_sum_le_product_bound _ _ _ _)
  refine (Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_).symm
  refine vanishing_pairing_of_orthogonal_functions S (hc α) (hc' β) (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (ha _) 0) (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (hUT _) 0)
    (disjoint_support_pairing_zero (U := U) (fun μ hμ => ?_) (fun μ hμ => ?_))
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, haU _ 0 μ hμ]
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, vanishes_outside_U _ 0 μ hμ]

private theorem nonneg_with_S
    (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {a : mono_data r} (ha : all_satisfy_predicate 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : option_int_type) :
    0 ≤ inner_product_form (cone_family_by_option_int S 1 a (index_split ι r) w) (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) := by
  obtain ⟨c, σ, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hσ, hz⟩ := existence_bijective_reindexing S (ι := ι) ha w
  have hneg := cone_eval_pairing_lower_bound S ha (construction_cone_separation_and_measure_2 (ι := ι)) w (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1)))
  have h_tag_negate_eq_2 : (partition_block.identity_basis (character_set_range (p ^ (0 + 1)) ι (r + 1))).tag_negate W = indexed_module_construction W (character_set_range (p ^ (0 + 1)) ι (r + 1)) := by
    simp [partition_block.tag_negate, partition_block.identity_basis]
  rw [h_tag_negate_eq_2] at hneg
  set z := cone_family_by_option_int S 1 a (index_split ι r) w with z_def
  have h_poly_family_sub : approximation_transfer_3 p (lam • indicator_one_on_support p - combined_subspace U) := approximation_transfer_3.comp_2 (approximation_transfer_3.smul (property_of_base_function (p := p)) lam) h_theta_param_2.pf.1.1
  set R := span_of_finset_pairwise (Finset.range (r + 1)) fun l => shift_erase D 1 (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0)) with r_def
  have hR : 0 ≤ inner_product_form z R := by
    rw [hz]
    refine le_trans (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun l _ => ?_) (double_sum_le_product_bound _ _ _ _)
    exact pairing_nonnegativity_pairing_nonnegativity_and_independence S (hc α) (satisfies_pairing_nonnegativity_and_independence l) (additive_combinatorics_sieve.Cone.cone_vanishing_at_index (ha _) 0)
  set Z' := S.canonical_lift_to_function (lam • indicator_one_on_support p - combined_subspace U) ι (low p 0 (r + 1)) with h_fn
  have one_point_weighted_sum_probabilistic_independence_bounds : (lam : ℝ) * cone_self_pairing_sum p 1 a ≤ inner_product_form z Z' := by
    rw [hz, inner_symm_normed_cone_structure]
    refine le_trans (le_of_eq ?_) (entropy_decomposition_determinant.probabilistic_independence_bounds.pairing_finset_sum _ _ _)
    have e : ∀ α, inner_product_form Z' (S.G (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a (σ α) 0)) 1 1 (teichmuller_rep_eval ι (c α))) =
        (lam : ℝ) * integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a (σ α) 0)) := by
      intro α
      have hf : approximation_transfer_3 p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a (σ α) 0)) := additive_combinatorics_sieve.Cone.cone_vanishing_at_index (ha (σ α)) 0
      rw [inner_symm_normed_cone_structure, ← S.constructed_object_at_coordinate_equals_G hf (hc α) le_rfl, S.siegel_transform_pairing_with_low hf h_poly_family_sub (bounded_by_low (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat α)),
        distance_of_chain_step (hc α) le_rfl, pairing_with_complement_measure hf (fun μ hμ => by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, haU _ 0 μ hμ])]
      simp
    simp_rw [e, ← Finset.mul_sum]
    congr 1
    unfold cone_self_pairing_sum additive_combinatorics_sieve.Cone.top_val
    simp only [Finset.range_one, Finset.sum_singleton]
    exact (hσ.sum_comp fun i => integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i 0))).symm
  have hsplit := convolution_decomposition_identity_pairing_nonnegativity_and_independence S (ι := ι) h_theta_param_2 (r + 1)
  unfold zeta_measure_structure.weight_majorant_definition
  erw [hsplit]
  have h1 := additive_pairing z (Z' ⊞₂ lam • R) (lam • indexed_module_construction W (character_set_range (p ^ (0 + 1)) ι (r + 1)))
  have h2 := additive_pairing z Z' (lam • R)
  rw [inner_smul_right_normed_cone_structure] at h1 h2
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg _
  nlinarith [mul_nonneg hl hR, mul_nonneg hl (by linarith : (0:ℝ) ≤ inner_product_form z (indexed_module_construction W (character_set_range (p ^ (0 + 1)) ι (r + 1))) + cone_self_pairing_sum p 1 a)]

theorem nonneg_with (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    {a : mono_data r} (ha : all_satisfy_predicate 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : option_int_type) :
    0 ≤ inner_product_form (cone_family_by_option_int S 1 a (index_split ι r) w) (def_height_bounds_and_constructions_3 S U lam ι r u) := by
  have hT := nonneg_cross_term_open_set S (ι := ι) hW hUo hUI ha haU w u
  have hV := nonneg_with_S S (ι := ι) h_theta_param_2 ha haU w
  unfold def_height_bounds_and_constructions_3
  refine le_trans ?_ (additive_pairing _ _ _)
  rw [inner_smul_right_normed_cone_structure]
  have : (0 : ℝ) ≤ (((r : ℝ≥0) / 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  nlinarith

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure.pairing_nonnegativity_and_independence
