import Proofs.family_reindex_expansion
import Proofs.witt_vector_evaluation
import Proofs.graded_ideal_witt_constructions
import Proofs.weight_submodule_monotone

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace witt_vector_filter_evaluation
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
  (norm_monotonicity mem_weighted_set_from_filtration eval_filtration_element_in_valuation_set strict_gamma_subset weight_univ_eq_one weight_nonneg_witt_filtration_valuation_bound)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem filter_add_closed_sub {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {g : ℤ} {a b : WittVector p S}
    (ha : valuation_weight_filtration.coeff_in_filter_scaled Φ g m a) (hb : valuation_weight_filtration.coeff_in_filter_scaled Φ g m b) : valuation_weight_filtration.coeff_in_filter_scaled Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.tag_negate

theorem filter_monomial_evaluation_bound {S : Type} [CommRing S] [Algebra K S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : tree_lift_data p σ S} {g : ℤ} (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled Φ g m (z l))
    (I : grid_index_type (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (level_weight p I l : ℤ)) :=
  filtration_bound_from_coefficients Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem real_valuation_monomial_identity (g : ℤ) (I : grid_index_type (fun _ : σ => m + 1)) :
    ((g * ∑ l, (level_weight p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * degree_2 p 1 I := by
  rw [weight_one_eval_formula]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem monomial_evaluation_membership (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : tree_lift_data p σ (computable_with_exp_bound K dep)} {g : ℤ}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l)) (I : grid_index_type (fun _ : σ => m + 1))
    (c : K) :
    ev K _ z (monomial I c) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (g * degree_2 p 1 I) := by
  rw [← real_valuation_monomial_identity]
  exact mem_weighted_set_from_filtration hn (filter_monomial_evaluation_bound (Φ := graded_ideal_generator p dep K (m + 1) T) (valuation_weight_filtration.weight_filtration_monotone _)
    (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) hz I c)

theorem filter_element_evaluation_dep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : tree_lift_data p σ (computable_with_exp_bound K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l)) {A : computable_with_exp_bound K (fun _ : σ => m + 1)}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) : ev K _ z A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => norm_monotonicity (fun _ => le_rfl) ?_ (monomial_evaluation_membership hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (by exact_mod_cast hg)

theorem unit_monomial_evaluation_membership (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : tree_lift_data p ι K}
    {z : tree_lift_data p σ (computable_with_exp_bound K dep)}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector dep K (m + 1) T y) (-1) m (z l)) {I : grid_index_type (fun _ : σ => m + 1)}
    (hI : γ < degree_2 p 1 I) : ev K _ z (monomial I 1) ∈ comap_submodule_graded_ideal_witt_constructions dep K y (indicator_function_graded_ideal_witt_constructions T) γ := by
  have h := filter_monomial_evaluation_bound (K := K) (Φ := twisted_ideal_by_witt_vector dep K (m + 1) T y)
    (fun _ _ hxy _ hP => valuation_weight_filtration.weight_filtration_monotone _ hxy hP)
    (fun c => by
      show sqrt_eight_lambda_eta dep K y (algebraMap K _ c) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K _).F 0
      rw [AlgHom.commutes]
      exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c) hz I 1
  rw [neg_mul] at h
  have h' := eval_filtration_element_in_valuation_set hn h
  rw [real_valuation_monomial_identity, Int.cast_one, one_mul] at h'
  exact strict_gamma_subset hI h'
end gen

section weighted_finsupp_set
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def witt_index_inr_inr_inr_inl (i : Fin s) : tree_lift_data p ι (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) :=
  fun l => reindex_family_via_expansion_def (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def witt_index_inl : tree_lift_data p ι (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) :=
  fun l => reindex_family_via_expansion_def (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem weight_function_decomposition (i : Fin s) : witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i + difference_reindexing_map_def (κ := κ) (φ := φ)
    (n := m + 1) p i =
    witt_index_inl (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, witt_index_inr_inr_inr_inl, witt_index_inl, difference_reindexing_map_def]
  abel

theorem evaluation_of_combined_weight (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (witt_index_inl (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1)
      (witt_index_inl (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [ev_coeff_at_X, pair_shift, rename_X]
    show (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem evaluation_of_component_weight (i : Fin s) (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      algebra_equiv_of_embedded_index (κ := κ) (φ := φ) p i C := by
  have : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      algebra_equiv_of_embedded_index (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [ev_coeff_at_X, algebra_equiv_of_embedded_index, rename_X]
    show (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

theorem ghost_coeff_scaled_monomial (T : Finset (diagram_energy_bounds ι κ φ s)) (t : diagram_energy_bounds ι κ φ s) (ht : node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s t = m + 1) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (reindex_family_via_expansion_def (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (graded_ideal_coefficient_property T t m).approx_eq_gamma (by rw [ht, Nat.sub_self, pow_zero])

theorem rank_bound_for_level_m_plus_one (T : Finset (diagram_energy_bounds ι κ φ s)) (t : diagram_energy_bounds ι κ φ s)
    (ht : node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s t = m + 1) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) T) 1 m
      (reindex_family_via_expansion_def (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (ghost_coeff_scaled_monomial T t ht).mono (valuation_weight_filtration.weight_filtration_monotone _) (by split_ifs <;> norm_num)

theorem congruence_mod_p_pow_m_plus_one_subset (T : Finset (diagram_energy_bounds ι κ φ s)) (i : Fin s) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) T) 1 m
      (difference_reindexing_map_def (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  filter_add_closed_sub (rank_bound_for_level_m_plus_one T _ rfl) (rank_bound_for_level_m_plus_one T _ rfl)

theorem congruence_mod_p_pow_m_plus_one_univ (i : Fin s) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) 1 m
      (witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (ghost_coeff_scaled_monomial Finset.univ _ rfl).approx_eq_gamma (by simp)

theorem congruence_mod_p_pow_m_for_predecessor {i i' : Fin s} (hi : i' < i) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (prefix_filter_set κ i')) 0 m
      (witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : diagram_energy_bounds ι κ φ s) ∉ prefix_filter_set κ i' := by
    simp [prefix_filter_set, not_le.2 hi]
  exact (ghost_coeff_scaled_monomial (prefix_filter_set κ i') _ rfl).approx_eq_gamma (by simp [h])

theorem inl_mem_predecessor_set (i : Fin s) (l : ι) : (.inl l : diagram_energy_bounds ι κ φ s) ∈ prefix_filter_set κ i := by
  simp [prefix_filter_set]

theorem inr_inr_inr_inl_mem_index_set (i : Fin s) (l : ι) :
    (.inr (.inr (.inr (.inl (i, l)))) : diagram_energy_bounds ι κ φ s) ∈ prefix_filter_set κ i := by
  simp [prefix_filter_set]

end weighted_finsupp_set

end witt_vector_filter_evaluation

end bounded_height_framework.hilbert_nullstellensatz_core
