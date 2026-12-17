import Proofs.hilbert_nullstellensatz_core
import Proofs.witt_vector_evaluation
import Proofs.graded_ideal_witt_constructions
import Proofs.weight_submodule_monotone

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

namespace witt_vector_filter_evaluation
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (weight_le_submodule_monotone_params mem_weighted_set_from_filtration eval_filtration_element_in_valuation_set strict_gamma_subset weight_univ_eq_one weight_nonneg_witt_filtration_valuation_bound)

section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}

theorem filter_add_closed_sub {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {g : ℤ} {a b : WittVector p S}
    (ha : valuation_weight_filtration.coeff_in_filter_scaled Φ g m a) (hb : valuation_weight_filtration.coeff_in_filter_scaled Φ g m b) : valuation_weight_filtration.coeff_in_filter_scaled Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.val_le_neg

theorem filter_monomial_evaluation_bound {S : Type} [CommRing S] [Algebra K S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : main_hypothesis_structure_valuation_geometric_conditions_2 p σ S} {g : ℤ} (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled Φ g m (z l))
    (I : grid_index_type (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (level_weight p I l : ℤ)) :=
  filtration_bound_from_coefficients Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

theorem real_valuation_monomial_identity (g : ℤ) (I : grid_index_type (fun _ : σ => m + 1)) :
    ((g * ∑ l, (level_weight p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * dual_vector_sum_formula p 1 I := by
  rw [weighted_sum_fintype_formula]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem filter_monomial_evaluation_dep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : main_hypothesis_structure_valuation_geometric_conditions_2 p σ (computable_with_exp_bound K dep)} {g : ℤ}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l)) (I : grid_index_type (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (g * dual_vector_sum_formula p 1 I) := by
  rw [← real_valuation_monomial_identity]
  exact mem_weighted_set_from_filtration hn (filter_monomial_evaluation_bound (Φ := graded_ideal_generator p dep K (m + 1) T) (valuation_weight_filtration.weight_filtration_monotone _)
    (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) hz I c)

theorem filter_element_evaluation_dep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : main_hypothesis_structure_valuation_geometric_conditions_2 p σ (computable_with_exp_bound K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l)) {A : computable_with_exp_bound K (fun _ : σ => m + 1)}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) : ev K _ z A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => weight_le_submodule_monotone_params (fun _ => le_rfl) ?_ (filter_monomial_evaluation_dep hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (by exact_mod_cast hg)

theorem filter_monomial_unit_evaluation (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {z : main_hypothesis_structure_valuation_geometric_conditions_2 p σ (computable_with_exp_bound K dep)}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector dep K (m + 1) T y) (-1) m (z l)) {I : grid_index_type (fun _ : σ => m + 1)}
    (hI : γ < dual_vector_sum_formula p 1 I) : ev K _ z (monomial I 1) ∈ comap_submodule_graded_ideal_witt_constructions dep K y (indicator_function_graded_ideal_witt_constructions T) γ := by
  have h := filter_monomial_evaluation_bound (K := K) (Φ := twisted_ideal_by_witt_vector dep K (m + 1) T y)
    (fun _ _ hxy _ hP => valuation_weight_filtration.weight_filtration_monotone _ hxy hP)
    (fun c => by
      show alg_ev_map dep K y (algebraMap K _ c) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K _).F 0
      rw [AlgHom.commutes]
      exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c) hz I 1
  rw [neg_mul] at h
  have h' := eval_filtration_element_in_valuation_set hn h
  rw [real_valuation_monomial_identity, Int.cast_one, one_mul] at h'
  exact strict_gamma_subset hI h'
end gen

private theorem list_fold_membership {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N} (x₀ : boolean_formula (move_type ι V)) (l : List (boolean_formula (move_type ι V)))
    (h0 : q ∈ submodule_from_lattice p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submodule_from_lattice p dep N y w) : q ∈ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submodule_from_lattice p dep N y a ⊓ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩


section weighted_finsupp_set
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def witt_index_inr_inr_inr_inl (i : Fin s) : main_hypothesis_structure_valuation_geometric_conditions_2 p ι (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) :=
  fun l => poly_eval_map (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def witt_index_inl : main_hypothesis_structure_valuation_geometric_conditions_2 p ι (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) :=
  fun l => poly_eval_map (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem witt_decomposition_identity (i : Fin s) : witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i + poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i =
    witt_index_inl (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, witt_index_inr_inr_inr_inl, witt_index_inl, poly_difference_map]
  abel

theorem witt_inl_evaluation (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (witt_index_inl (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (witt_index_inl (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq_coeff, pair_shift, rename_X]
    show (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]

theorem witt_inr_inl_evaluation (i : Fin s) (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i C := by
  have : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [ev_X_eq_coeff, rename_alg_hom_hilbert_nullstellensatz_core_3, rename_X]
    show (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [teichm_ller_lift, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]

private theorem index_bound_by_n : ∀ t, node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold node_weight_hilbert_nullstellensatz_core
  split <;> omega

theorem witt_poly_component_bound (T : Finset (diagram_energy_bounds ι κ φ s)) (t : diagram_energy_bounds ι κ φ s) (ht : node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s t = m + 1) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (poly_eval_map (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (graded_ideal_coefficient_property T t m).approx_eq_gamma (by rw [ht, Nat.sub_self, pow_zero])

theorem filter_unit_membership (T : Finset (diagram_energy_bounds ι κ φ s)) (t : diagram_energy_bounds ι κ φ s) (ht : node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s t = m + 1) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) T) 1 m
      (poly_eval_map (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (witt_poly_component_bound T t ht).mono (valuation_weight_filtration.weight_filtration_monotone _) (by split_ifs <;> norm_num)

theorem congruence_mod_p_pow_m_plus_one_subset (T : Finset (diagram_energy_bounds ι κ φ s)) (i : Fin s) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) T) 1 m
      (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  filter_add_closed_sub (filter_unit_membership T _ rfl) (filter_unit_membership T _ rfl)

theorem congruence_mod_p_pow_m_plus_one_univ (i : Fin s) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) 1 m
      (witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (witt_poly_component_bound Finset.univ _ rfl).approx_eq_gamma (by simp)

theorem congruence_mod_p_pow_m_for_predecessor {i i' : Fin s} (hi : i' < i) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (prefix_filter_set κ i')) 0 m
      (witt_index_inr_inr_inr_inl (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : diagram_energy_bounds ι κ φ s) ∉ prefix_filter_set κ i' := by
    simp [prefix_filter_set, not_le.2 hi]
  exact (witt_poly_component_bound (prefix_filter_set κ i') _ rfl).approx_eq_gamma (by simp [h])

theorem inl_mem_predecessor_set (i : Fin s) (l : ι) : (.inl l : diagram_energy_bounds ι κ φ s) ∈ prefix_filter_set κ i := by
  simp [prefix_filter_set]

theorem inr_inr_inr_inl_mem_predecessor_set (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : diagram_energy_bounds ι κ φ s) ∈ prefix_filter_set κ i := by
  simp [prefix_filter_set]

theorem congruence_mod_p_pow_m_plus_one_with_hypothesis (i : Fin s) (y : diagram_energy_bounds ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (prefix_filter_set κ i) (int_to_witt_vector p _ y)) (-1) m
      (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := coeff_neg_pow_eval (dep := node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := m + 1) (prefix_filter_set κ i)
    (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y) (.inl l : diagram_energy_bounds ι κ φ s) (show m < node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := coeff_neg_pow_eval (dep := node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := m + 1) (prefix_filter_set κ i)
    (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y) (.inr (.inr (.inr (.inl (i, l)))) : diagram_energy_bounds ι κ φ s)
    (show m < node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (inl_mem_predecessor_set i l)] at hm
  rw [if_pos (inr_inr_inr_inl_mem_predecessor_set i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [main_hypothesis_structure_valuation_geometric_conditions_2.witt_map_teichmuller_graded_ideal_witt_constructions] at hm hc
  have hE : valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (prefix_filter_set κ i) (int_to_witt_vector p _ y)) (-1) m
      (int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) y (.inl l) -
        int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) (fun _ : diagram_energy_bounds ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      truncate_teichmuller_congr (hy l)
    have ht : WittVector.truncate (m + 1)
        (int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) y (.inl l) -
          int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl l) -
          int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) y (.inl l)) -
        (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inr (.inr (.inl (i, l))))) -
          int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) y (.inl l) -
        int_to_witt_vector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [poly_difference_map, poly_eval_map]
    abel
  rw [key]
  exact (filter_add_closed_sub hm hc).add hE
end weighted_finsupp_set

end witt_vector_filter_evaluation

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (weight_le_submodule_monotone_params weight_nonneg_witt_filtration_valuation_bound) in
theorem linear_combination_remainder_bound_holds : linear_combination_correction_step := by
  intro h_valuation_cond_2 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A complex_invariance derivative_extension_analytic _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have pair_shift_succ : pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support,
        rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← witt_vector_filter_evaluation.witt_inl_evaluation (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← witt_vector_filter_evaluation.witt_decomposition_identity (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      truncated_binomial_matrix _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [witt_vector_filter_evaluation.witt_inr_inl_evaluation]
  have total_coeff_degree : ∀ J : grid_index_type (fun _ : ι => m + 1),
      rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance := by
    intro J
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (witt_vector_filter_evaluation.index_bound_by_n (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_univ (p := p) i) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J hC)
    have hH := witt_vector_filter_evaluation.filter_monomial_evaluation_dep (witt_vector_filter_evaluation.index_bound_by_n (ι := ι) (κ := κ) (φ := φ) (s := s))
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_subset (p := p) Finset.univ i) J 1
    rw [witt_vector_filter_evaluation.witt_inr_inl_evaluation, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition.weight_univ_eq_one] at hB
    rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition.weight_univ_eq_one] at hH
    exact weight_le_submodule_monotone_params (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hH)
  have hoff : ∀ J : grid_index_type (fun _ : ι => m + 1), dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N → ∀ i' : Fin s, i' < i →
      rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i')) (2 * base_scale_factor k s * N) := by
    intro J left_kernel_of_one_minus_eps i' hi'
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (witt_vector_filter_evaluation.index_bound_by_n (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_for_predecessor (p := p) hi') (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J hC)
    have hH := witt_vector_filter_evaluation.filter_monomial_evaluation_dep (witt_vector_filter_evaluation.index_bound_by_n (ι := ι) (κ := κ) (φ := φ) (s := s))
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_subset (p := p) (prefix_filter_set κ i') i) J 1
    rw [witt_vector_filter_evaluation.witt_inr_inl_evaluation] at hB
    exact weight_le_submodule_monotone_params (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact left_kernel_of_one_minus_eps)
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hH)
  refine ⟨(frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter (fun J => dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
    fun J left_kernel_of_one_minus_eps => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2
    exact ⟨hJ', total_coeff_degree J, hoff J hJ'⟩
  ·
    have hsplit : pair_shift (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => ¬ dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [pair_shift_succ, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support (fun J => dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have product_in_graded_ideal : ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => ¬ dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
      Submodule.sum_mem _ fun J _ => mem_open_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (total_coeff_degree J) hA) a ha).trans_lt hN
    have existence_special_eigenvector : ∀ g : ι → Fin (block_count_from_fintype ι (m + 1) s k + 1),
        ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => ¬ dual_vector_sum_formula p 1 J ≤ 2 * base_scale_factor k s * N),
          rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (poly_difference_map (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p _ (y' (.inr (.inr (i, g))))) (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i))
          (2 * base_scale_factor k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : four_tuple_map (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            four_tuple_map (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [four_tuple_map]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J left_kernel_of_one_minus_eps => ?_
      have hJ' : 2 * base_scale_factor k s * N < dual_vector_sum_formula p 1 J := not_le.1 (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2
      have hI := witt_vector_filter_evaluation.filter_monomial_unit_evaluation (witt_vector_filter_evaluation.index_bound_by_n (ι := ι) (κ := κ) (φ := φ) (s := s))
        (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_with_hypothesis (p := p) i _ hy) hJ'
      have := ideal_closed_under_multiplication_graded_ideal_witt_constructions (weight_nonneg_witt_filtration_valuation_bound _) hI (rename_alg_hom_hilbert_nullstellensatz_core_3 (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) * A)
      convert this using 1
      ring
    refine ⟨product_in_graded_ideal, ?_⟩
    unfold atom_for_index_i
    refine witt_vector_filter_evaluation.list_fold_membership _ _ (existence_special_eigenvector _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact existence_special_eigenvector g

end bounded_height_framework.hilbert_nullstellensatz_core
