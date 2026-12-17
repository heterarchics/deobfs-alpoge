module
public import Proofs.teichmuller_representative

@[expose] public section
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.low_degree_basis_decomposition
open probabilistic_independence_bounds
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : transfer_structure_congruence p m} {d : ℕ} {a : localization_at_prime_derivation_existence_localization p m}

theorem low_iff_vanishing_above_degree : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem low_element_is_finite_sum (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • single_finsupp_probabilistic_independence_bounds l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [low_iff_vanishing_above_degree.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm

theorem evaluation_of_low_element_via_transform (h : g.1.symm a ∈ low p m d) :
    G_composition ι a = fun ω => ∑ l : Fin d, g.1.symm a l * G_composition ι (probabilistic_independence_bounds.adjugate_matrix_from_b g l) ω := by
  have sum : ∀ (s : Finset (Fin d)) (b : Fin d → localization_at_prime_derivation_existence_localization p m), G_composition ι (∑ l ∈ s, b l) = fun ω => ∑ l ∈ s, G_composition ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [eval_2]
    | insert l s hl ih => simp only [Finset.sum_insert hl, form_translation_formula, ih]
  have coords : a = ∑ l : Fin d, g.1.symm a l • probabilistic_independence_bounds.adjugate_matrix_from_b g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, low_element_is_finite_sum h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [vandermonde_smul_C]

theorem group_action_preserves_low (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [low_element_is_finite_sum h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)

variable [Fact p.Prime]

theorem low_equals (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) (hg' : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g⁻¹ d) : low p m d = const_map_witt_vector_valuation_filtration_2 g fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_iff_divisibility fun _ => le_rfl, ← low_iff_vanishing_above_degree]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨group_action_preserves_low hg', fun h => g.1.apply_symm_apply a ▸ group_action_preserves_low hg h⟩

theorem dual_pair_of_transformed_bases (hg : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g d) (hg' : eventually_stabilizing_equiv.closure_under_ops_analytic_closure_operations g⁻¹ d) :
    measurable_wrt (prime_homogeneity_conjecture (variable_set_upto_n (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => G_composition ι (probabilistic_independence_bounds.adjugate_matrix_from_b g l) ω) ∧
    measurable_wrt (fun ω (l : Fin d) => G_composition ι (probabilistic_independence_bounds.adjugate_matrix_from_b g l) ω) (prime_homogeneity_conjecture (variable_set_upto_n (p ^ (m + 1)) ι d)) := by
  have two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one : ∀ l : Fin d, (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) ∈ low p m d := fun l =>
    low_iff_vanishing_above_degree.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (variables_are_independent ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← eval_single_basis, show eval_2 _ ι (Finsupp.single (l : ℕ) 1) = _ from evaluation_of_low_element_via_transform (group_action_preserves_low hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact eval_depends_on_finite_vars ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem fg_module_has_basis_decomposition {N : cost_structure p m} (h : N.FG) :
    ∃ (g : transfer_structure_congruence p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = const_map_witt_vector_valuation_filtration_2 g j :=
  let ⟨d, hd⟩ := fg_iff_bounded_support.1 h
  let ⟨g, j, _, _, hj, e⟩ := height_equality_existence hd
  ⟨g, d, j, hj, e⟩

end entropy_decomposition_determinant.module_map_teichmuller.low_degree_basis_decomposition
