import Proofs.weight_function_levels

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section lift
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}

theorem existence_of_preimage_under_f (hW : weighted_homogeneous_coeff_divisibility) {A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)} {t : ℝ}
    (hA : A ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (aeval_witt_vector_polynomial p n F) t) :
    ∃ E₀ ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 0 1) 1) t,
        aeval_to_fin_three_hom p n F E₀ = rename_witt_vector_algebra_map p n A := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : (aeval_to_fin_three_hom p n F).comp (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) fun _ => witt_vector_diff_some_none p n) =
      (rename_witt_vector_algebra_map p n).comp
          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) fun _ => aeval_witt_vector_polynomial p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact (coeff_wise_equality p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ : ∀ u : tree_node_tree_pullback_submodule fun _ : Unit => n, (witt_vector_diff_some_none p n).coeff u.1.2 ∈
      weight_eq_submodule p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 0 1) 1)
                          ((1 : Unit → ℝ) u.1.1 * monomial_weight p u) := by
    intro u
    have h := coeff_membership_with_weight (p := p) (n := n) hW 1 (w := option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 0 1) 1)
        (by simp [option_elim_weight_liouville_witt_cardinality, fin3_two_value_weight])
      (by simp [option_elim_weight_liouville_witt_cardinality]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ weight_eq_submodule _ _ _ _ (1 * ((p : ℝ) ^ (u.1.2 + 1) / (p : ℝ) ^ n))
    rw [one_mul]
    exact h
  have hA' : A ∈ Submodule.span (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))
      ((weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Unit => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 t).map
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) fun _ => aeval_witt_vector_polynomial p n F).toLinearMap : Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (fun _ => witt_vector_diff_some_none p n) q,
      aeval_preserves_nonstrict_weight (fun u => (witt_vector_diff_some_none p n).coeff u.1.2) 1 hφ hq, AlgHom.congr_fun homogeneous_form_eval_diophantine_approximation_main_2 q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀ : rename_fin_succ_alg_hom p n a ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (option_elim_weight_liouville_witt_cardinality
        (fin3_two_value_weight 0 1) 1) 0 :=
      mem_closed_superlevel_iff.2 fun b _ => finsupp_nonneg_degree_nonneg (option_elim_weight_nonneg (fin3_weight_nonnegativity le_rfl zero_le_one)
          zero_le_one) b
    have h₂ := mul_mem_valuation_set_graded_ideal_witt_constructions_3 h₀ h₁
    rw [zero_add] at h₂
    exact ⟨rename_fin_succ_alg_hom p n a * E₁, h₂, by rw [map_mul, e₁, aeval_rename_eq_map,
        smul_eq_mul, map_mul]⟩

theorem existence_of_preimage_homogeneous (hW : weighted_homogeneous_coeff_divisibility) {d : ℕ} (hF : F.IsHomogeneous d)
    {A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)} {E t : ℝ} (h_le_sup_left : A ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E)
    (hA : A ∈ ideal_from_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (aeval_witt_vector_polynomial p n F) t) :
    ∃ E₁, E₁ ∈ weight_eq_submodule p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 1 d) d) E ∧
      E₁ ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 0 1) 1) t ∧
          aeval_to_fin_three_hom p n F E₁ = rename_witt_vector_algebra_map p n A := by
  classical
  obtain ⟨E₀, h_disjoint_surj_2, hψ⟩ := existence_of_preimage_under_f hW hA
  have h_homogeneous_2 : ∀ v, combined_polynomial_element p n F v ∈ weight_eq_submodule p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fin3_two_value_weight
      1 d)
      (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 1 d) d v.1.1 * monomial_weight p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [coeff_none_equals_coefficient]
      have h := coeff_membership_bound (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [coeff_some_equals_X]
      have h := witt_filtration_valuation_bound.witt_vector_power_in_valuation_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ω := fin3_two_value_weight 1 d)
        (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have log_height_bound : ∀ (a : grid_index_type (constant_option_fin3_weight n)) (x : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), aeval_to_fin_three_hom p n F (monomial a x) ∈
      weight_eq_submodule p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fin3_two_value_weight 1 d)
                          (field_extension_degree p (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 1 d) d) a) :=
    fun a x => aeval_monomial_strict_weight _ _ h_homogeneous_2 a x
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => field_extension_degree p (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ field_extension_degree p (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum : aeval_to_fin_three_hom p n F S₁ + aeval_to_fin_three_hom p n F S₂ = rename_witt_vector_algebra_map p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1 : aeval_to_fin_three_hom p n F S₁ ∈ weight_eq_submodule p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fin3_two_value_weight 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : field_extension_degree p (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact log_height_bound a _
  have h2 : ∀ b ∈ (aeval_to_fin_three_hom p n F S₂).support, field_extension_degree p (fin3_two_value_weight 1 d) b ≠ E := by
    have hmem : aeval_to_fin_three_hom p n F S₂ ∈ restrictSupport
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {b | field_extension_degree p (fin3_two_value_weight 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd : ¬ field_extension_degree p (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 1 d) d) a = E := (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show field_extension_degree p (fin3_two_value_weight 1 d) b ≠ E
      rw [mem_valuation_set_iff_val_eq.1 (log_height_bound a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have h_next_component : rename_witt_vector_algebra_map p n A ∈ weight_eq_submodule p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (fin3_two_value_weight 1 d) E :=
    rename_preserves_weighted_homogeneous_membership (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : Fin 3 => n) (h_const_dep := const_dep_two n)
      (φ := Fin.castSucc) (ω := fin3_two_value_weight 1 d) (c := 1) (fun _ => rfl)
      (fun k => by fin_cases k <;> simp [fin3_two_value_weight, Fin.ext_iff]) h_le_sup_left
  have h3 : aeval_to_fin_three_hom p n F S₂ = rename_witt_vector_algebra_map p n A - aeval_to_fin_three_hom p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4 : aeval_to_fin_three_hom p n F S₂ = 0 :=
    weighted_homogeneous_vanishing_liouville_witt_cardinality (h3 ▸ Submodule.sub_mem _ h_next_component h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : field_extension_degree p (option_elim_weight_liouville_witt_cardinality (fin3_two_value_weight 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact monomial_in_weight_space _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      weight_level_strict_decrease (monomial_in_weight_space _ a _) (mem_closed_superlevel_iff.1 h_disjoint_surj_2 a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]

theorem monomial_image_bounded {k : ℕ} {E : ℝ} (a : grid_index_type (constant_option_fin3_weight n)) (x : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (h1 : 1 ≤ field_extension_degree p (option_elim_weight_liouville_witt_cardinality 0 1) a) (hk : field_extension_degree p (option_elim_weight_liouville_witt_cardinality 0 1) a ≤ k) (hE : field_extension_degree p
        (option_elim_weight_liouville_witt_cardinality 1 0) a ≤ E) :
    aeval_to_fin_three_hom p n F (monomial a x) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E := by
  have hrel : combined_polynomial_element p n F =
      fun v => ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (witt_vector_polynomial_from_integer_poly p n F) (eval_unit_to_witt_vector p n v)
          * eval_fin3_to_witt_vector p n v := rfl
  rw [aeval_to_fin_three_hom, hrel, aeval_monomial_product_factorization]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg : aeval
      (fun v => ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (witt_vector_polynomial_from_integer_poly p n F) (eval_unit_to_witt_vector p n v))
        (monomial a (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (witt_vector_polynomial_from_integer_poly p n F)
              (aeval (eval_unit_to_witt_vector p n) (monomial a (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) :=
      by simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ : ∀ v, eval_unit_to_witt_vector p n v ∈ weight_eq_submodule p (fun _ : Unit => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (option_elim_weight_liouville_witt_cardinality 0 1 v.1.1 * monomial_weight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := witt_filtration_valuation_bound.witt_vector_power_in_valuation_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : Unit => n)
          (ω := (1 : Unit → ℝ))
          ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1 : computable_with_exp_bound _ _) ∈ weight_eq_submodule _ _ _ _ (0 * monomial_weight p _)
        rw [zero_mul, ← C_1]
        exact constant_in_zero_piece _ 1
    have hq := aeval_monomial_strict_weight (eval_unit_to_witt_vector p n) (option_elim_weight_liouville_witt_cardinality 0 1) hφ a (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    have hmem : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (witt_vector_polynomial_from_integer_poly p n F)
        (aeval (eval_unit_to_witt_vector p n) (monomial a (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) ∈
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (witt_vector_polynomial_from_integer_poly p n F) :=
      Submodule.mem_map_of_mem
          (f := (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (witt_vector_polynomial_from_integer_poly p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨weight_level_strict_decrease hq h1, filter_bound_with_weight hq hk⟩)
    convert hmem using 1
  · have hx : ∀ v, eval_fin3_to_witt_vector p n v ∈ weight_eq_submodule p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
      (option_elim_weight_liouville_witt_cardinality 1 0 v.1.1 * monomial_weight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1 : computable_with_exp_bound _ _) ∈ weight_eq_submodule _ _ _ _ (0 * monomial_weight p _)
        rw [zero_mul, ← C_1]
        exact constant_in_zero_piece _ 1
      · have h := witt_filtration_valuation_bound.witt_vector_power_in_valuation_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : Fin 3 => n)
          (ω := (1 : Fin 3 → ℝ))
          ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact filter_bound_with_weight (aeval_monomial_strict_weight _ _ hx a x) hE

end lift

theorem approximation_property_from_weighted_homogeneous (hW : weighted_homogeneous_coeff_divisibility) : approximation_property_liouville_witt_cardinality := by
  intro p _ n d k t F A E κ lam s τ hn hF hA desc_factor h_extra_7 hκ is_homogeneous_2 hs h0 k_nonneg h1 h_coeff_eq_3 h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have component_bound : κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ is_homogeneous_2]
    refine ⟨rename_witt_vector_algebra_map p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    · exact filter_bound_with_weight
        (rename_preserves_weighted_homogeneous_membership (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : Fin 3 => n)
        (h_const_dep := const_dep_two n) (φ := Fin.castSucc) (ω := 1) (c := 1) (fun _ => rfl) (fun _ => rfl) hA) desc_factor
    · have equiv_witness : ∀ l : Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1 : Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using k_nonneg
        · simpa using h_coeff_eq_3
      have hτ : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun l => τ (Fin.castSucc l))
          ((1 + s) * lam * E) :=
        mem_closed_sublevel_iff.2 fun b hb => (weighted_sum_monotone_in_weights equiv_witness b).trans_eq
            (by rw [weight_function_scalar_mul, mem_valuation_set_iff_val_eq.1 hA b hb])
      have hr := witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : Fin 3 => n)
        (h_dep := const_dep_two n) (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine ball_monotonicity hr (le_of_eq ?_)
      have e : lam * ((1 + s) * E - κ * ((t : ℝ) - 1)) = (1 + s) * lam * E - κ * lam *
          ((t : ℝ) - 1) := by ring
      rw [e, component_bound]
      ring
  · have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have component_bound : 0 ≤ κ * lam := mul_nonneg hκ is_homogeneous_2
    obtain ⟨E₁, h_approx_condition, h_preimage, hψ⟩ := existence_of_preimage_homogeneous hW hF hA h_extra_7
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => field_extension_degree p (option_elim_weight_liouville_witt_cardinality 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ field_extension_degree p (option_elim_weight_liouville_witt_cardinality 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit : E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT : ∀ a ∈ E₁.support, base_p_expansion p n a (some 0) + base_p_expansion p n a (some
        1) + d * base_p_expansion p n a (some 2) +
        d * base_p_expansion p n a none = E ∧ (t : ℝ) ≤ base_p_expansion p n a (some 2) + base_p_expansion p n a none := by
      intro a ha
      have e1 := option_elim_weight_decomposition (p := p) (n := n) (fin3_two_value_weight 1 d) d a
      have e2 := option_elim_weight_decomposition (p := p) (n := n) (fin3_two_value_weight 0 1) 1 a
      rw [fin3_two_value_at_zero, fin3_two_value_at_one, fin3_two_value_at_two, mem_valuation_set_iff_val_eq.1 h_approx_condition a ha] at e1
      rw [fin3_two_value_at_zero, fin3_two_value_at_one, fin3_two_value_at_two] at e2
      have ht := mem_closed_superlevel_iff.1 h_preimage a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg : ∀ a, field_extension_degree p (option_elim_weight_liouville_witt_cardinality 0
        1) a = base_p_expansion p n a none := fun a => by rw [option_elim_weight_decomposition]; simp
    have hxyz : ∀ a, field_extension_degree p (option_elim_weight_liouville_witt_cardinality 1 0) a = base_p_expansion p n a (some 0) + base_p_expansion p n a (some
        1) + base_p_expansion p n a
        (some 2) :=
      fun a => by rw [option_elim_weight_decomposition]; simp
    have house_one_le_one_house_function_and_theta_polynomials : ∀ a, field_extension_degree p (option_elim_weight_liouville_witt_cardinality 1 d) a =
        base_p_expansion p n a (some 0) + base_p_expansion p n a (some 1) + base_p_expansion p n a (some
            2) + d * base_p_expansion p n a none :=
      fun a => by rw [option_elim_weight_decomposition]; simp
    have h_val_bound_3 : ∀ v, combined_polynomial_element p n F v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (option_elim_weight_liouville_witt_cardinality 1 d v.1.1 * monomial_weight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [coeff_none_equals_coefficient]
        have h := coeff_membership_bound (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine weight_level_antitone_in_weight_function (fun l => ?_) (filter_bound_with_weight h le_rfl)
        unfold fin3_two_value_weight
        split_ifs
        · simpa using moller_column_decomposition
        · simp
      · rw [coeff_some_equals_X]
        have h := witt_filtration_valuation_bound.witt_vector_power_in_valuation_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ω := (1 : Fin 3 → ℝ))
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact filter_bound_with_weight h le_rfl
    have h_weight_membership : ∀ v, combined_polynomial_element p n F v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ
        (option_elim_weight_liouville_witt_cardinality τ (d * (1 + s) * lam) v.1.1 * monomial_weight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [coeff_none_equals_coefficient]
        have h := coeff_membership_bound (p := p) hW hF hj
        have hs' : (witt_vector_polynomial_from_integer_poly p n F ()).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (fun l => (1 + s) * lam * fin3_two_value_weight 1 d l)
                ((1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
          mem_closed_sublevel_iff.2 fun b hb => by rw [weight_function_scalar_mul, mem_valuation_set_iff_val_eq.1 h b hb]
        have h_mul_vec_eq_zero : ∀ l, τ l ≤ (1 + s) * lam * fin3_two_value_weight 1 d l := by
          intro l
          unfold fin3_two_value_weight
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using k_nonneg
            · simpa using h_coeff_eq_3
            · exact absurd rfl hl
        refine ball_monotonicity (weight_level_antitone_in_weight_function h_mul_vec_eq_zero hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        ring
      · rw [coeff_some_equals_X]
        have h := witt_filtration_valuation_bound.witt_vector_power_in_valuation_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ω := τ)
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact filter_bound_with_weight h le_rfl
    refine ⟨aeval_to_fin_three_hom p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have h_k_exists := (hT a (Finset.mem_filter.1 ha).1).1
      refine ball_monotonicity (aeval_monomial_nonstrict_weight _ _ h_val_bound_3 a _) ?_
      rw [house_one_le_one_house_function_and_theta_polynomials]
      nlinarith [normalized_digit_weight_nonneg p n a (some 0), normalized_digit_weight_nonneg p n a (some 1), normalized_digit_weight_nonneg p
          n a (some 2),
        normalized_digit_weight_nonneg p n a none, mul_nonneg (sub_nonneg.2 moller_column_decomposition) (normalized_digit_weight_nonneg p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
      obtain ⟨h_k_exists, ht'⟩ := hT a imaginary_part_inequality
      have implies_chain_step : base_p_expansion p n a none < 1 := by rw [← hg]; exact main_implication_one_holds_number_theoretic_transfer
      have valuation_subring_integral_2 := normalized_digit_weight_nonneg p n a (some 0)
      have analytic_approx := normalized_digit_weight_nonneg p n a (some 1)
      have iterated_tower_bounds_2 := normalized_digit_weight_nonneg p n a (some 2)
      have h_not_in_triple := normalized_digit_weight_nonneg p n a none
      refine ball_monotonicity (aeval_monomial_nonstrict_weight _ _ h_weight_membership a _) ?_
      rw [option_elim_weight_decomposition, ← h_k_exists]
      nlinarith [mul_le_mul_of_nonneg_right k_nonneg valuation_subring_integral_2, mul_le_mul_of_nonneg_right h_coeff_eq_3 analytic_approx,
        mul_le_mul_of_nonneg_right h2' iterated_tower_bounds_2,
        mul_le_mul_of_nonneg_left (show (t : ℝ) - 1 ≤ base_p_expansion p n a (some 2) by linarith) component_bound]
    · have e : rename_witt_vector_algebra_map p n A - aeval_to_fin_three_hom p n F L = aeval_to_fin_three_hom p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
      obtain ⟨h_k_exists, _⟩ := hT a imaginary_part_inequality
      have implies_chain_step : 1 ≤ base_p_expansion p n a none := by rw [← hg]; exact not_lt.1 main_implication_one_holds_number_theoretic_transfer
      have valuation_subring_integral_2 := normalized_digit_weight_nonneg p n a (some 0)
      have analytic_approx := normalized_digit_weight_nonneg p n a (some 1)
      have iterated_tower_bounds_2 := normalized_digit_weight_nonneg p n a (some 2)
      have h_base_exp_nonneg : 0 ≤ (d : ℝ) * base_p_expansion p n a (some 2) := mul_nonneg (by positivity) iterated_tower_bounds_2
      have expansion_bound : base_p_expansion p n a none ≤ d * base_p_expansion p n a none := le_mul_of_one_le_left (by
          linarith) moller_column_decomposition
      have base_p_expansion_le : base_p_expansion p n a (some 2) ≤ d * base_p_expansion p n a (some
          2) := le_mul_of_one_le_left iterated_tower_bounds_2 moller_column_decomposition
      exact monomial_image_bounded a _ (by rw [hg]; exact implies_chain_step) (by rw [hg]; linarith)
        (by rw [hxyz]; linarith)


end multivariate_polynomial_homogeneous.liouville_witt_cardinality
