import Proofs.polynomial_bound_statements
import Proofs.witt_vector_weighted_ideal

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds hilbert_nullstellensatz_core.theory_with_continuous_lub hilbert_nullstellensatz_core.submodule_weight_bounds
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section feasible_set_def
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → witt_vector_over_Zp p}

variable (p dep N y) in
private def mapped_submodule_def (w : entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V)) : Submodule (probabilistic_independence_bounds.positive_valuation_set p) (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep) :=
  (term_to_submodule p dep N y w).map (forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N).subtype

private theorem witt_submodule_membership_iff {w : entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V)} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep} :
    Q ∈ mapped_submodule_def p dep N y w ↔ element_in_term_submodule p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem witt_submodule_meets_to_join (w w' : entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V)) :
    mapped_submodule_def p dep N y (w ⊓ w') = mapped_submodule_def p dep N y w ⊔ mapped_submodule_def p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem mapped_submodule_of_join {w : entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V)} {l : List (entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V))}
    {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep} (h : Q ∈ mapped_submodule_def p dep N y w) (hl : ∀ x ∈ l, Q ∈ mapped_submodule_def p dep N y x) :
    Q ∈ mapped_submodule_def p dep N y (.supList w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := witt_submodule_membership_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := witt_submodule_membership_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact witt_submodule_membership_iff.2 ⟨h1, h2, h3⟩

private theorem witt_submodule_atom_membership {v : V} {T : Finset L} {θ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep}
    (h : Q ∈ forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N) (hQ : Q ∈ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.positive_valuation_set p) (y v) (coefficients_small_mod_p T) (θ * N)) :
    Q ∈ mapped_submodule_def p dep N y (.atom (.t v T θ)) :=
  witt_submodule_membership_iff.2 ⟨h, hQ⟩
end feasible_set_def

private theorem frobenius_polynomial_decomposition {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime] (y : triplet_structure p L (probabilistic_independence_bounds.positive_valuation_set p)) (l : L)
    (h : 0 < dep l) : transpose_2 dep (probabilistic_independence_bounds.positive_valuation_set p) y (X (witt_poly_var l h)) = C ((y l).coeff 0) + X (witt_poly_var l h) := by
  rw [transpose_2, ev, aeval_X]
  show ((triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep) y + teichm_ller_lift p dep (probabilistic_independence_bounds.positive_valuation_set p) : triplet_structure p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, witt_coeff_zero_evaluation l h]
  rfl

private theorem frobenius_fixed_coeff_zero_power {p : ℕ} [Fact p.Prime] {w : witt_vector_over_Zp p} (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem main_result_under_val_condition [size_bound_class] : over_atom_case := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A derivative_extension_analytic _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have S_maps_basis_into_U : pair_shift (κ := κ) (φ := Unit) (s := s) p (m + 1) (conjugate_tau p _ _ (X (pl i))) = X (witt_poly_var _ hm0) ^ p ^ m := by
    rw [conjugate_tau, aeval_X, map_pow, witt_coeff_zero_evaluation (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [S_maps_basis_into_U]
  have entrywise_differentiability_quadratic_form_factorization := fun ω j => power_of_variable_in_ideal (p := p) (K := probabilistic_independence_bounds.positive_valuation_set p) (ω := ω) hm0 rfl j
  have pow_var_in_ideal := fun ω j => power_of_variable_in_ideal (p := p) (K := probabilistic_independence_bounds.positive_valuation_set p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at pow_var_in_ideal
  have in_weight_submodule : (X (witt_poly_var _ h0) : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k := by
    have := witt_filtration_valuation_bound.subset_inclusion (pow_var_in_ideal 1 1)
    rw [pow_one] at this
    exact monotone_submodule_weight_bounds (by simpa using hk) this
  have witt_vector_in_weight_le_submodule : (X (witt_poly_var _ hm0) ^ p ^ m : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k := by
    have := witt_filtration_valuation_bound.subset_inclusion (entrywise_differentiability_quadratic_form_factorization 1 1)
    rw [pow_one] at this
    exact monotone_submodule_weight_bounds (by simpa using hk) this
  have iU : ∀ g : ι → Fin (majorant_bound_xkt ι (m + 1) s k + 1), transpose_2 (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.positive_valuation_set p)
      (dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (witt_poly_var _ hm0) ^ p ^ m - X (witt_poly_var _ h0)) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ (coefficients_small_mod_p (prefix_filter_set κ i)) 1 := fun g => by
    have default_sup_element : dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : witt_vector_over_Zp p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have fin_suffix : dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : witt_vector_over_Zp p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : witt_vector_over_Zp p) = ((g (pl i) : ℕ) : witt_vector_over_Zp p) := map_natCast _ _
    rw [map_sub, map_pow, frobenius_polynomial_decomposition, frobenius_polynomial_decomposition, default_sup_element, fin_suffix, add_pow_char_pow, ← map_pow, frobenius_fixed_coeff_zero_power hw,
      add_sub_add_left_eq_sub]
    have h1 := witt_filtration_valuation_bound.mem_filter_of_mem_larger (entrywise_differentiability_quadratic_form_factorization (coefficients_small_mod_p (prefix_filter_set κ i)) 1)
    have h2 := witt_filtration_valuation_bound.mem_filter_of_mem_larger (pow_var_in_ideal (coefficients_small_mod_p (prefix_filter_set κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, coefficients_small_mod_p, ite_eq_left (by simp [prefix_filter_set])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have y0_in_domain_X : dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (witt_poly_var _ hm0) ^ p ^ m : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) = U at witt_vector_in_weight_le_submodule iU ⊢
  generalize (X (witt_poly_var _ h0) : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) = π at pow_var_in_ideal in_weight_submodule iU ⊢
  refine witt_submodule_membership_iff.1 ?_
  have S_maps_basis_into_U : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [witt_submodule_meets_to_join, S_maps_basis_into_U, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_j_le_e : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have product_in_graded_ideal : π ^ j * (U - π) ^ (E - j) * A ∈ forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.positive_valuation_set p) N :=
    witt_filtration_valuation_bound.le_degree_increases (mem_set_mul_add_grade (mem_set_mul_add_grade (mem_set_mul_pow_grade in_weight_submodule j) (mem_set_mul_pow_grade (Submodule.sub_mem _ witt_vector_in_weight_le_submodule in_weight_submodule) _)) hA) (by
      rw [Nat.cast_sub h_j_le_e]
      linarith)
  by_cases hj' : (gg + base_scale_factor k s) * N < j
  · refine Submodule.mem_sup_right (witt_submodule_atom_membership product_in_graded_ideal ?_)
    rw [y0_in_domain_X, weighted_ideal_at_zero, mul_assoc]
    refine witt_filtration_valuation_bound.le_degree_mul_closed (witt_filtration_valuation_bound.weight_nonneg_graded_ideal_witt_constructions _)
      (witt_filtration_valuation_bound.mem_of_lt_implies_mem (witt_filtration_valuation_bound.mem_filter_of_mem_larger (pow_var_in_ideal _ j)) ?_) _
    rwa [coefficients_small_mod_p, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have scaled_product_sum : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ mapped_submodule_def p _ N (dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (prefix_filter_set κ i) (2 * base_scale_factor k s))) := fun g =>
      witt_submodule_atom_membership product_in_graded_ideal (product_with_power_in_weighted_set (witt_filtration_valuation_bound.weight_nonneg_graded_ideal_witt_constructions _) (iU g) (by
        rw [Nat.cast_sub h_j_le_e]
        linarith) _ _)
    refine Submodule.mem_sup_left (mapped_submodule_of_join (scaled_product_sum _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact scaled_product_sum _

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
