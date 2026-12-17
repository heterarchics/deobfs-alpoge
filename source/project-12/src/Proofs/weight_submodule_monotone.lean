module
public import Proofs.bivariate_eval_submodule_inf

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : computable_with_exp_bound K dep}

theorem weight_le_submodule_monotone_params (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω' γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => ((weighted_sum_monotone_in_weights hω a).trans (mem_closed_sublevel_iff.1 h a ha)).trans hγ

theorem weight_lt_submodule_monotone_params (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω' γ) : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_open_sublevel_iff.2 fun a ha => ((weighted_sum_monotone_in_weights hω a).trans_lt (mem_open_sublevel_iff.1 h a ha)).trans_le hγ

theorem weight_lt_subset_weight_le (h : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_open_sublevel_iff.1 h a ha).le

theorem weight_eq_subset_weight_le (h : Q ∈ weight_eq_submodule p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h a ha).le

theorem weight_eq_submodule_subset_weight_ge_submodule_witt_filtration_valuation_bound (h : Q ∈ weight_eq_submodule p dep K ω γ) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_superlevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h a ha).ge

theorem strict_gamma_subset (hγ : γ' < γ) (h : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_gt_submodule p dep K ω γ' :=
  mem_open_superlevel_iff.2 fun a ha => hγ.trans_le (mem_closed_superlevel_iff.1 h a ha)

theorem nonneg_weight_zero_membership (hω : ∀ l, 0 ≤ ω l) (Q : computable_with_exp_bound K dep) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 :=
  mem_closed_superlevel_iff.2 fun a _ => weighted_sum_nonneg_graded_ideal_witt_constructions hω a

theorem variable_in_valuation_module (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω (ω v.1.1 * monomial_weight p v) :=
  mem_valuation_set_iff_val_eq.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, dual_vector_sum_formula, Finsupp.weight_apply]

omit [Fact p.Prime] in
theorem weight_constant_function (τ : ℝ) (a : grid_index_type dep) : dual_vector_sum_formula p (fun _ => τ) a = τ * dual_vector_sum_formula p 1 a := by
  simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

variable [DecidableEq ι]

theorem weight_nonneg_witt_filtration_valuation_bound (T : Finset ι) (l : ι) : 0 ≤ indicator_function_graded_ideal_witt_constructions T l := by
  unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num

theorem indicator_le_one_weight_submodule_polynomial_decomposition (T : Finset ι) (l : ι) : indicator_function_graded_ideal_witt_constructions T l ≤ (1 : ι → ℝ) l := by
  unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num

theorem weight_univ_eq_one [Fintype ι] : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := by
  funext l; simp [indicator_function_graded_ideal_witt_constructions]

omit [Fact p.Prime] in
private theorem weight_nat_to_int_cast (n : ℕ) (T : Finset ι) (a : grid_index_type dep) :
    Finsupp.weight (fun v => (indicator_nonneg_real p n T v : ℤ)) a = (Finsupp.weight (indicator_nonneg_real p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

omit [Fact p.Prime] in
private theorem finsupp_weight_negation (n : ℕ) (T : Finset ι) (a : grid_index_type dep) :
    Finsupp.weight (fun v => -(indicator_nonneg_real p n T v : ℤ)) a = -(Finsupp.weight (indicator_nonneg_real p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

theorem mem_weighted_set_from_filtration {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ} (h : Q ∈ (graded_ideal_generator p dep K n T).F k) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (k * p / (p : ℝ) ^ n) := mem_closed_sublevel_iff.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
  rw [weight_nat_to_int_cast] at h1
  have h2 : ((Finsupp.weight (indicator_nonneg_real p n T) a : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), ← weight_finsupp_identity hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem eval_filtration_element_in_valuation_set {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {k : ℤ}
    (h : Q ∈ (twisted_ideal_by_witt_vector dep K n T y).F (-k)) :
    alg_ev_map dep K y Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (k * p / (p : ℝ) ^ n) := mem_closed_superlevel_iff.2 fun a ha => by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
  rw [finsupp_weight_negation, neg_le_neg_iff] at h1
  have h2 : (k : ℝ) ≤ ((Finsupp.weight (indicator_nonneg_real p n T) a : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ (pow_pos hp n), ← weight_finsupp_identity hn]
  exact mul_le_mul_of_nonneg_right h2 hp.le

section point
variable {d m : ℕ}

theorem eval_monomial_in_filter {S : Type} [CommRing S] [Algebra K S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin d) S} {g : ℤ} (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled Φ g m (z l))
    (I : grid_index_type (const_fin_fun d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (level_weight p I l : ℤ)) :=
  filtration_bound_from_coefficients Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

private theorem weight_scaling_identity_weight_submodule_polynomial_decomposition (g : ℤ) (I : grid_index_type (const_fin_fun d (m + 1))) :
    ((g * ∑ l, (level_weight p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * dual_vector_sum_formula p 1 I := by
  rw [weighted_sum_fintype_formula]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eval_monomial_in_weighted_set (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin d) (computable_with_exp_bound K dep)} {g : ℤ}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l)) (I : grid_index_type (const_fin_fun d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (g * dual_vector_sum_formula p 1 I) := by
  rw [← weight_scaling_identity_weight_submodule_polynomial_decomposition]
  exact mem_weighted_set_from_filtration hn (eval_monomial_in_filter (Φ := graded_ideal_generator p dep K (m + 1) T) (valuation_weight_filtration.weight_filtration_monotone _)
    (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) hz I c)

theorem eval_maps_valuation_set (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin d) (computable_with_exp_bound K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l)) {A : computable_with_exp_bound K (const_fin_fun d (m + 1))}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) : ev K _ z A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => weight_le_submodule_monotone_params (fun _ => le_rfl) ?_ (eval_monomial_in_weighted_set hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (by exact_mod_cast hg)

theorem eval_monomial_in_valuation_ball (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {z : main_hypothesis_structure_valuation_geometric_conditions_2 p (Fin d) (computable_with_exp_bound K dep)}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector dep K (m + 1) T y) (-1) m (z l)) {I : grid_index_type (const_fin_fun d (m + 1))} (hI : γ < dual_vector_sum_formula p 1 I) :
    ev K _ z (monomial I 1) ∈ comap_submodule_graded_ideal_witt_constructions dep K y (indicator_function_graded_ideal_witt_constructions T) γ := by
  have h := eval_monomial_in_filter (K := K) (Φ := twisted_ideal_by_witt_vector dep K (m + 1) T y)
    (fun _ _ hxy _ hP => valuation_weight_filtration.weight_filtration_monotone _ hxy hP)
    (fun c => by
      show alg_ev_map dep K y (algebraMap K _ c) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K _).F 0
      rw [AlgHom.commutes]
      exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c) hz I 1
  rw [neg_mul] at h
  have h' := eval_filtration_element_in_valuation_set hn h
  rw [weight_scaling_identity_weight_submodule_polynomial_decomposition, Int.cast_one, one_mul] at h'
  exact strict_gamma_subset hI h'
end point

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
