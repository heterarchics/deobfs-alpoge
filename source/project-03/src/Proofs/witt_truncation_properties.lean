module
public import Proofs.witt_product_decomposition_2
public import Proofs.witt_vector_valuation_rename

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem truncation_well_defined {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    {f g : WittVector p (computable_with_exp_bound K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    ideal_from_witt_eval p K dep n f t = ideal_from_witt_eval p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    simp only [ev, aeval_X]
    exact h _ v.2
  unfold ideal_from_witt_eval
  rw [he]

private theorem unit_ball_antitone {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    (f : WittVector p (computable_with_exp_bound K dep)) {t t' : ℝ} (h : t ≤ t') : ideal_from_witt_eval p K dep n f t' ≤ ideal_from_witt_eval p K dep n f t := by
  unfold ideal_from_witt_eval
  exact Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ =>
    mem_closed_superlevel_iff.2 fun a ha => h.trans (mem_closed_superlevel_iff.1 hQ a ha)))

theorem truncation_rename_compatibility {p : ℕ} [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_rename_fin2_to_fin3 p n (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f) =
      map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Fin.castSucc f) := by
  have he : (witt_rename_fin2_to_fin3 p n).comp (map_stab p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      (map_stab p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp (rename Fin.castSucc) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    by_cases hn : 0 < n
    · simp only [AlgHom.comp_apply, map_stab, aeval_X, rename_X, teichm_ller_lift, WittVector.coeff_mk, const_dep_two, dif_pos hn, map_pow, witt_rename_fin2_to_fin3]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    · simp [map_stab, teichm_ller_lift, WittVector.coeff_mk, const_dep_two, hn]
  exact DFunLike.congr_fun he f

theorem truncation_preserves_membership {p : ℕ} [Fact p.Prime] {n : ℕ} {ω : Fin 3 → ℝ} {γ : ℝ} {P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)}
    (h : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun i => ω (Fin.castSucc i)) γ) :
    witt_rename_fin2_to_fin3 p n P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := by
  exact witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound (φ := Fin.castSucc) (fun _ => rfl) h

theorem variable_in_weighted_degree_module {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (ω : ι → ℝ) {l : ι}
    (hl : 1 ≤ dep l) : map_stab p dep K (X l) ∈ weight_eq_submodule p dep K ω (ω l) := by
  have boolean_component_weight : 0 < dep l := hl
  have hb : map_stab p dep K (X l) = X (⟨(l, 0), boolean_component_weight⟩ : tree_node_tree_pullback_submodule dep) ^ p ^ (dep l - 1) := by
    rw [map_stab, aeval_X]
    simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos boolean_component_weight]
    rfl
  have hX := witt_filtration_valuation_bound.witt_vector_power_in_valuation_set (p := p) (K := K) (ω := ω) (⟨(l, 0), boolean_component_weight⟩ : tree_node_tree_pullback_submodule dep) (p ^ (dep l - 1))
  have e : ((p ^ (dep l - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨m, hm⟩ : ∃ m, dep l = m + 1 := ⟨dep l - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [hb, ← e]
  exact hX

theorem bounded_degree_poly_in_module {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {m : ℕ} (hf : f.totalDegree ≤ m) : map_stab p dep K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 m := by
  rw [← f.sum_homogeneousComponent, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : (i : ℝ) ≤ m := by
    have := Finset.mem_range.1 hi
    exact_mod_cast (by omega : i ≤ m)
  exact mem_closed_sublevel_iff.2 fun a ha =>
    (mem_valuation_set_iff_val_eq.1 (algebra_map_homogeneous_degree_bound h0 (homogeneousComponent_isHomogeneous i f)) a ha).le.trans hi'

theorem witt_function_monotone_in_k {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) (h : k ≤ k') : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := by
  unfold evaluation_submodule_bounded_height_framework
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans ?_)
  exact_mod_cast h

theorem mem_ball_mul_of_mem_ball {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {M : Submodule K (computable_with_exp_bound K dep)} {a b : ℝ} {N c : computable_with_exp_bound K dep} (hN : N ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 a) (hc : c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b) :
    N * c ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (a + b) := by
  refine Submodule.mul_induction_on (C := fun N => N * c ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (a + b)) hN
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hx (norm_set_mul hy hc)
  · rw [add_mul]
    exact add_mem hx hy

end bounded_height_framework.diophantine_approximation_bounds_2
