import Proofs.weighted_expansion_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2 bounded_height_framework.power_of_two_bounds_2.idempotent_and_weight_bounds
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup orthogonal_idempotent_decomposition_unitary_approximation_setup gen_set_at_j)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (grid_index_type tree_node_tree_pullback_submodule computable_with_exp_bound weighted_finsupp_weight_graded_ideal_witt_constructions indicator_function_graded_ideal_witt_constructions)

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2

section short_element_data
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : algebraic_framework p dep) (h : ℕ)
variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
private theorem weight_neg_antisymmetry {V : Type} [AddCommGroup V] (wt : tree_node_tree_pullback_submodule dep → V) (a : grid_index_type dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem weighted_sum_negation {V : Type} [AddCommGroup V] (wt : tree_node_tree_pullback_submodule dep → V)
    (S : Finset (tree_node_tree_pullback_submodule dep)) (t : tree_node_tree_pullback_submodule dep → ℕ) :
    complement_weight_sum_idempotent_and_weight_bounds (fun β => -wt β) S t = -complement_weight_sum_idempotent_and_weight_bounds wt S t := by
  simp [complement_weight_sum_idempotent_and_weight_bounds]

omit [Fact p.Prime] [Fintype ι] in
private theorem weight_function_weight_eq (a : grid_index_type dep) (l : ι) :
    Finsupp.weight (vertex_weight_fn p) a l = weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, vertex_weight_fn, weighted_finsupp_weight_graded_ideal_witt_constructions, Finset.sum_apply]

omit [Fact p.Prime] in
private theorem empty_finset_weight_sum (t : tree_node_tree_pullback_submodule dep → ℕ) (l : ι) :
    complement_weight_sum_idempotent_and_weight_bounds (vertex_weight_fn p) ∅ t l = ∑ β ∈ gen_set_at_j dep {l}, normalized_monomial_degree p t β := by
  simp only [complement_weight_sum_idempotent_and_weight_bounds, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, vertex_weight_fn, gen_set_at_j,
    Finset.sum_filter, normalized_monomial_degree, indicator_function_graded_ideal_witt_constructions]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype ι] in
private theorem weight_constant_on_support {β : tree_node_tree_pullback_submodule dep} {s : grid_index_type dep} (hs : s ∈ (Z.r β).support) :
    Finsupp.weight (vertex_weight_fn p) s = vertex_weight_fn p β := by
  funext l
  rw [weight_function_weight_eq]
  have hb := (Z.support_coefficient β s hs).2
  simp only [weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [vertex_weight_fn, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.support_coefficient β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fact p.Prime] [Fintype ι] in
private theorem weight_nonneg_on_element (β : tree_node_tree_pullback_submodule dep) : 0 ≤ vertex_weight_fn p β := fun l =>
  div_nonneg (by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num) (by positivity)

omit [Fact p.Prime] [Fintype ι] in
private theorem weight_nonneg_on_finsupp (a : grid_index_type dep) : 0 ≤ Finsupp.weight (vertex_weight_fn p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (weight_nonneg_on_element β) _

omit [Fact p.Prime] in
private theorem weighted_sum_nonneg_power_of_two_bounds (S : Finset (tree_node_tree_pullback_submodule dep)) (t : tree_node_tree_pullback_submodule dep → ℕ) :
    0 ≤ complement_weight_sum_idempotent_and_weight_bounds (vertex_weight_fn p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (weight_nonneg_on_element β) _

omit [Fact p.Prime] [Fintype ι] in
private theorem singleton_weight_le_full (a : grid_index_type dep) (l : ι) : weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) a ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a := by
  simp only [weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> simp

private theorem singleton_weight_equals_sum (a : grid_index_type dep) (t : tree_node_tree_pullback_submodule dep → ℕ)
    (kernel_nonzero : (dual_pairing_element Z h).coeff a * Z.G.π t ≠ 0) (l : ι) :
    weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) a = ∑ β ∈ gen_set_at_j dep {l}, normalized_monomial_degree p t β := by
  obtain ⟨t', ht'⟩ : ∃ t', Z.G.π t' * (dual_pairing_element Z h).coeff a * Z.G.π t ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    exact kernel_nonzero (right_annihilation_by_idempotents_implies_zero Z.G fun t' => not_not.1 fun h' => cubic_diophantine_bound_for_helper_fn ⟨t', h'⟩)
  have h₁ := filtration_full_univ Z h (vertex_weight_fn p)
    (fun β s hs => (weight_constant_on_support Z hs).ge) a t t' ht'
  have h₂ := filtration_full_univ Z h (fun β => -vertex_weight_fn p β)
    (fun β s hs => by rw [weight_neg_antisymmetry, weight_constant_on_support Z hs]) a t t' ht'
  rw [complement_weight_sum_univ_zero, add_zero, add_zero] at h₁ h₂
  rw [weighted_sum_negation, weight_neg_antisymmetry, neg_le_neg_iff] at h₂
  rw [← weight_function_weight_eq, ← empty_finset_weight_sum]
  exact congrFun (le_antisymm h₂ h₁) l

private theorem coeff_mul_X_eq_shift (β : tree_node_tree_pullback_submodule dep) (a : grid_index_type dep) (ha : weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a ≤ h) :
    (dual_pairing_element Z h).coeff a * Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (dual_pairing_element Z h).coeff (a - Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (sorted_list_mem β)
  have hnd : (l₁ ++ β :: l₂).Nodup := hL ▸ sorted_list_nodup
  have map_prod_eq_finprod : (l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ sorted_list_pairwise_le
  have h_not_diff := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at h_not_diff
  have hdisj := List.disjoint_of_nodup_append h_not_diff.2
  have hl₂ : l₂.Nodup := h_not_diff.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at map_prod_eq_finprod
  have h_choose_witness_2 : ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => map_prod_eq_finprod.2.2 j hj β (by simp)
  set T := weighted_power_bound_idempotent_and_weight_bounds p h β
  set F := weighted_expansion Z h
  have hcomm : Commute (list_product Z F l₁) (single_zero_ring_hom Z (Z.ϱ (MvPolynomial.X β))) :=
    prod_commute_element Z _ _ l₁ fun j hj =>
      commute_divided_power_and_x_generator Z h (fun e => h_not_diff.1.1 (e ▸ hj)) (h_choose_witness_2 j hj)
  have log_bound : dual_pairing_element Z h * single_zero_ring_hom Z (Z.ϱ (MvPolynomial.X β)) =
      var_as_single Z β * dual_pairing_element Z h - list_product Z F l₂ *
        ((var_as_single Z β - single_zero_ring_hom Z (total_degree_idempotent_and_weight_bounds Z β)) ^ (T + 1) *
          (single_zero_ring_hom Z (slice Z β T) * list_product Z F l₁)) := by
    have H_product_rule : dual_pairing_element Z h = list_product Z F l₂ * F β * list_product Z F l₁ := by
      rw [dual_pairing_element, hL, prod_list_append_reversal]; rfl
    rw [H_product_rule, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (list_product Z F l₂), divided_power_x_commute_relation,
      mul_sub, sub_mul, ← mul_assoc (list_product Z F l₂) (var_as_single Z β),
      ← (base_element_commutes_all Z β _).eq]
    simp only [mul_assoc]
    rfl
  have hE : (list_product Z F l₂ * ((var_as_single Z β - single_zero_ring_hom Z (total_degree_idempotent_and_weight_bounds Z β)) ^ (T + 1) *
      (single_zero_ring_hom Z (slice Z β T) * list_product Z F l₁))).coeff a = 0 := by
    refine annihilation_by_all_idempotents_implies_zero Z.G fun t t' => not_not.1 fun kernel_nonzero => ?_
    set S' := insert β l₁.toFinset
    have h_gamma_bound_2 : ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => h_choose_witness_2 γ (by simpa using hγ)
    have hd := fun s hs => support_disjoint_from_insert Z h_gamma_bound_2 (β := β) (s := s) hs
    have hA := (filtration_step_single_element Z (vertex_weight_fn p) β S').sub_2
      (filtration_step_weight_bound Z (vertex_weight_fn p) hd fun s hs => (weight_constant_on_support Z hs).ge)
    have hG := weight_zero_cost (G := Z.G) (weight_nonneg_on_finsupp (p := p))
      (weighted_sum_nonneg_power_of_two_bounds (p := p) S') (single_zero_ring_hom Z (slice Z β T) * list_product Z F l₁)
    have hL₂ := filtration_induction_over_list Z (vertex_weight_fn p) F
      (fun γ _ hγ hS => filtration_step_h_element Z h _ (fun s hs => (weight_constant_on_support Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [h_not_diff.1.2 hγ, hdisj (by simpa using hmem) hγ])
      map_prod_eq_finprod.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [map_prod_eq_finprod.2.1.1 b hb, map_prod_eq_finprod.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T + 1)).mul hG)) a t t' kernel_nonzero
    have hU : S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := sorted_list_mem γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, complement_weight_sum_univ_zero] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, weight_function_weight_eq, vertex_weight_fn] at hl
    have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have complex_sign_to_zmod2 : ((T + 1) • (indicator_function_graded_ideal_witt_constructions {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) : ℝ) =
        h + 1 / (p : ℝ) ^ β.1.2 := by
      simp only [T, weighted_power_bound_idempotent_and_weight_bounds, indicator_function_graded_ideal_witt_constructions, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [complex_sign_to_zmod2] at hl
    have := (singleton_weight_le_full a β.1.1).trans ha
    have : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) log_bound
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [single_zero_eq_single, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, var_as_single]
  split_ifs with h_add_pow_bound
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [h_add_pow_bound] at this
  · have hle : Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h_add_pow_bound)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a - Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]

omit [Fintype ι] in
private theorem support_weight_lower_bound_power_of_two_bounds {β : tree_node_tree_pullback_submodule dep} {s : grid_index_type dep} (hs : s ∈ (Z.r β).support) :
    (1 : ℝ) + 1 ≤ Finsupp.weight (fun _ : tree_node_tree_pullback_submodule dep => (1 : ℝ)) s := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (by linarith) _
  have hle : weighted_finsupp_weight_graded_ideal_witt_constructions p 1 s ≤
      Finsupp.weight (fun _ : tree_node_tree_pullback_submodule dep => (1 : ℝ)) s / (p : ℝ) ^ (β.1.2 + 1) := by
    simp only [weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (support_component_order Z hs hγ))
  rw [(Z.support_coefficient β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]

private theorem weight_empty_eq_sum (t : tree_node_tree_pullback_submodule dep → ℕ) :
    complement_weight_sum_idempotent_and_weight_bounds (fun _ : tree_node_tree_pullback_submodule dep => (1 : ℝ)) ∅ t = ∑ β, (t β : ℝ) := by
  simp [complement_weight_sum_idempotent_and_weight_bounds]

private theorem main_inequality_goal :
    weight_bound_idempotent_and_weight_bounds Z.G (fun _ : tree_node_tree_pullback_submodule dep => (1 : ℝ)) (complement_weight_sum_idempotent_and_weight_bounds (fun _ => (1 : ℝ)) ∅)
      (complement_weight_sum_idempotent_and_weight_bounds (fun _ => (1 : ℝ)) Finset.univ)
      (dual_pairing_element Z h - list_product Z (standard_expansion Z h) (fin_curry_equiv dep)) 1 := by
  have h₁ : ∀ β, ∀ s ∈ (Z.r β).support,
      (1 : ℝ) ≤ Finsupp.weight (fun _ : tree_node_tree_pullback_submodule dep => (1 : ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (support_weight_lower_bound_power_of_two_bounds Z hs)
  have := filtration_difference_over_list Z (fun _ => (1 : ℝ)) (weighted_expansion Z h) (standard_expansion Z h)
    (fun β _ hβ hS => filtration_step_h_element Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => filtration_step_h_prime_element Z h _ β hβ)
    (fun β _ hβ hS => filtration_step_difference Z h _ zero_le_one
      (fun s hs => support_weight_lower_bound_power_of_two_bounds Z hs) hβ hS)
    (fin_curry_equiv dep) ∅ sorted_list_nodup (by simp) sorted_list_pairwise_le (by simp)
  rwa [Finset.empty_union, dependent_type_to_finset_is_univ] at this

omit [DecidableEq ι] in
private theorem equiv_fun_on_finite_symm_id (u : tree_node_tree_pullback_submodule dep → ℕ) :
    finsupp_single_sum (fin_curry_equiv dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [finsupp_single_sum, ← List.sum_toFinset _ sorted_list_nodup, dependent_type_to_finset_is_univ,
    Finsupp.equivFunOnFinite_symm_eq_sum]

private theorem coeff_times_pi_orthogonality {a u : tree_node_tree_pullback_submodule dep → ℕ} (hu : ∀ β, u β ≤ weighted_power_bound_idempotent_and_weight_bounds p h β)
    (hau : ∑ β, a β ≤ ∑ β, u β) :
    (dual_pairing_element Z h).coeff (Finsupp.equivFunOnFinite.symm a) * Z.G.π u =
      if a = u then prod_nu_pow Z (fin_curry_equiv dep) (fun β => weighted_power_bound_idempotent_and_weight_bounds p h β - u β) * Z.G.π u
      else 0 := by
  classical
  have hD : (dual_pairing_element Z h - list_product Z (standard_expansion Z h) (fin_curry_equiv dep)).coeff
      (Finsupp.equivFunOnFinite.symm a) * Z.G.π u = 0 := by
    refine right_annihilation_by_idempotents_implies_zero Z.G fun t' => not_not.1 fun kernel_nonzero => ?_
    have key := main_inequality_goal Z h _ u t' kernel_nonzero
    rw [complement_weight_sum_univ_zero, add_zero, Finsupp.weight_eq_sum, weight_empty_eq_sum] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have : (∑ β, (a β : ℝ)) ≤ ∑ β, (u β : ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (list_product Z (standard_expansion Z h) (fin_curry_equiv dep)) (dual_pairing_element Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← single_zero_eq_single,
    prod_divided_power_pi_commute Z h u _ sorted_list_nodup, ite_eq_left (fun β _ => hu β),
    single_zero_eq_single, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, equiv_fun_on_finite_symm_id]
  by_cases hua : a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]

private theorem triangular_wave_sq_scaling_identity :
    Z.kernel h = Sub.comap_algEndo (prod_nu_pow Z (fin_curry_equiv dep) (weighted_power_bound_idempotent_and_weight_bounds p h)) ⊥ := by
  rw [prod_nu_pow_perm_invariant Z sorted_list_is_perm_of_univ]; rfl

private theorem kernel_is_G_invariant : Z.G.filtration_data_structure_module_map_teichmuller (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := prod_nu_pow_divisibility Z (fin_curry_equiv dep) (weighted_power_bound_idempotent_and_weight_bounds p h)
  rw [triangular_wave_sq_scaling_identity]
  exact Z.G.mulLeft_eq_supr_implies_isMulIndependent (φ := fun i => i + δ) hδ

omit [DecidableEq ι] [Fintype ι] in
private theorem bounded_by_power_of_two_bounds {t : tree_node_tree_pullback_submodule dep → ℕ} (ht : ∀ β, normalized_monomial_degree p t β ≤ h) (β : tree_node_tree_pullback_submodule dep) :
    t β ≤ weighted_power_bound_idempotent_and_weight_bounds p h β := by
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := ht β
  rw [normalized_monomial_degree, div_le_iff₀ hk] at this
  rw [weighted_power_bound_idempotent_and_weight_bounds]
  exact_mod_cast (by linarith : (t β : ℝ) ≤ (p : ℝ) ^ β.1.2 * h)

private theorem finite_sum_kernel_bound (F : Finset (tree_node_tree_pullback_submodule dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ weighted_power_bound_idempotent_and_weight_bounds p h β) → ∀ S : Z.N.Sub Unit, S ≤ Z.G.sub_2 ↑F →
    (∀ t ∈ F, S.map_algEndo ((dual_pairing_element Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    log_cubed_bound S ≤ ∑ t ∈ F, log_cubed_bound (Z.kernel h ⊓ Z.G.sub_2 {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.fixed_points_empty, le_bot_iff] at hS
    rw [hS, val_bot_eq_zero_matroid_filtration_valuation, Finset.sum_empty]
  intro a s ha exists_orthogonal_nilpotent_element ih height_product_bound_height_invariance_and_dependence S hS h_forall_b_y
  set x := (dual_pairing_element Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have h_algebraic_indep : Z.G.probability_x ↑(insert a s) = Z.G.π a + Z.G.probability_x ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.indicator_disjoint_union (by simpa using ha), Z.G.indicator_singleton_x]
  have hxs : x * Z.G.probability_x ↑s = 0 := by
    rw [indicator_as_sum_of_idempotents, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [coeff_times_pi_orthogonality Z h (height_product_bound_height_invariance_and_dependence u (Finset.mem_insert_of_mem hu)) (exists_orthogonal_nilpotent_element u hu),
      ite_eq_right fun (e : a = u) => ha (e ▸ hu)]
  have hxa : x * Z.G.π a =
      prod_nu_pow Z (fin_curry_equiv dep) (fun β => weighted_power_bound_idempotent_and_weight_bounds p h β - a β) * Z.G.π a := by
    rw [coeff_times_pi_orthogonality Z h (height_product_bound_height_invariance_and_dependence a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit : prod_nu_pow Z (fin_curry_equiv dep) (weighted_power_bound_idempotent_and_weight_bounds p h) = prod_nu_pow Z (fin_curry_equiv dep) a *
      prod_nu_pow Z (fin_curry_equiv dep) (fun β => weighted_power_bound_idempotent_and_weight_bounds p h β - a β) := by
    rw [← prod_nu_pow_add_exponents]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (height_product_bound_height_invariance_and_dependence a (Finset.mem_insert_self a s) β)]
  have base_result_concludes_main_package : prod_nu_pow Z (fin_curry_equiv dep) (weighted_power_bound_idempotent_and_weight_bounds p h) * Z.G.π a =
      prod_nu_pow Z (fin_curry_equiv dep) a * (x * Z.G.probability_x ↑(insert a s)) := by
    rw [h_algebraic_indep, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix : ∀ y ∈ S.1, ∀ i, (Z.G.probability_x ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (mem_fixed_points_iff_idempotent_and_weight_bounds Z.G).1 (hS hy)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem : (fun i => x.1 (y i)) ∈ (S.map_algEndo x).1 := ⟨y, hy, rfl⟩
    rw [h_forall_b_y a (Finset.mem_insert_self a s), mem_bot_iff_eq_zero_idempotent_and_weight_bounds] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, entropy_comap_add (Z.G.π a) S]
  refine add_le_add (val_strictMono_x.monotone (le_inf ?_ ?_))
    (ih (fun t ht => height_product_bound_height_invariance_and_dependence t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [triangular_wave_sq_scaling_identity, Sub.mem_comap_algEndo, mem_bot_iff_eq_zero_idempotent_and_weight_bounds]
    funext i
    change (prod_nu_pow Z (fin_curry_equiv dep) (weighted_power_bound_idempotent_and_weight_bounds p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← mul_apply_idempotent_and_weight_bounds, base_result_concludes_main_package, mul_apply_idempotent_and_weight_bounds, mul_apply_idempotent_and_weight_bounds, hfix y hy i, house_zero_eq_zero_house_function_and_theta_polynomials y hy i, map_zero]
  · rw [orthogonal_idempotent_decomposition_unitary_approximation_setup.sub_2, Z.G.indicator_singleton_x]
    exact (Sub.gc_map_comap_algEndo _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [mem_fixed_points_iff_idempotent_and_weight_bounds]
    intro i
    have h₁ := hfix y hyS i
    have h₂ : (Z.G.π a).1 (y i) = 0 := congrFun (mem_bot_iff_eq_zero_idempotent_and_weight_bounds.1 (Sub.mem_comap_algEndo.1 hyk)) i
    rw [h_algebraic_indep] at h₁
    change (Z.G.π a).1 (y i) + (Z.G.probability_x ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.gc_map_comap_algEndo _).monotone_l inf_le_left).trans
      (h_forall_b_y t (Finset.mem_insert_of_mem ht)).le)

private theorem infinite_set_kernel_bound (H : Set (tree_node_tree_pullback_submodule dep → ℕ)) (S : Z.N.Sub Unit)
    (hH : ∀ t ∈ H, ∀ β, normalized_monomial_degree p t β ≤ h) (hS : S ≤ Z.G.sub_2 H)
    (h_forall_b_y : ∀ t ∈ H, S.map_algEndo ((dual_pairing_element Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    log_cubed_bound S ≤ log_cubed_bound (Z.G.sub_2 H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (weighted_power_bound_idempotent_and_weight_bounds p h β + 1)).filter (· ∈ H)
  have hF : (↑F : Set (tree_node_tree_pullback_submodule dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (bounded_by_power_of_two_bounds h (hH t ht) β), ht⟩⟩
  have height_product_bound_height_invariance_and_dependence : ∀ t ∈ F, ∀ β, t β ≤ weighted_power_bound_idempotent_and_weight_bounds p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS h_forall_b_y ⊢
  have hU : (⋃ t ∈ F, ({t} : Set (tree_node_tree_pullback_submodule dep → ℕ))) = ↑F := by ext; simp
  calc log_cubed_bound S ≤ ∑ t ∈ F, log_cubed_bound (Z.kernel h ⊓ Z.G.sub_2 {t}) := finite_sum_kernel_bound Z h F height_product_bound_height_invariance_and_dependence S hS h_forall_b_y
    _ = log_cubed_bound (Z.kernel h ⊓ Z.G.sub_2 ↑F) := by
      rw [← hU, (kernel_is_G_invariant Z h).rank_finset_sum F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = log_cubed_bound (Z.G.sub_2 ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end short_element_data

theorem level_rising_conjecture_power_of_two_bounds_3 : level_rising_conjecture_power_of_two_bounds_2 := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (dual_pairing_element Z h).coeff
     degree := singleton_weight_equals_sum Z h
     linear := coeff_mul_X_eq_shift Z h
     short := infinite_set_kernel_bound Z h }⟩

end bounded_height_framework.power_of_two_bounds_2
