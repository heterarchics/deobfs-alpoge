module
public import Proofs.graded_ideal_witt_constructions

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ} {K : Type} [CommRing K]

def reindex_dependency_map (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) (v : tree_node_tree_pullback_submodule h_dep) : tree_node_tree_pullback_submodule dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, h_dep k = dep (φ k))

omit [Fact p.Prime] in
theorem evaluation_rename_compatibility_witt_filtration_valuation_bound : ev K h_dep (fun k => teichm_ller_lift p dep K (φ k)) = rename (reindex_dependency_map φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have boolean_component_weight : v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [ev_X_eq_coeff, rename_X, teichm_ller_lift, WittVector.coeff_mk, dite_eq_left boolean_component_weight]
  rfl

theorem witt_vector_map_rename_coeff (k : κ) :
    WittVector.map (rename (reindex_dependency_map φ h) : computable_with_exp_bound K h_dep →ₐ[K] computable_with_exp_bound K dep).toRingHom (teichm_ller_lift p h_dep K k) = teichm_ller_lift p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, teichm_ller_lift, teichm_ller_lift, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj : j < h_dep k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]

omit [Fact p.Prime] in
theorem witt_vector_finsupp_map_domain_valuation (ω : ι → ℝ) (a : grid_index_type h_dep) :
    dual_vector_sum_formula p ω (Finsupp.mapDomain (reindex_dependency_map φ h) a) = dual_vector_sum_formula p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [dual_vector_sum_formula]
  | add a b ha hb => rw [Finsupp.mapDomain_add, dual_vector_sum_formula, dual_vector_sum_formula, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, dual_vector_sum_formula, dual_vector_sum_formula, Finsupp.weight_single, Finsupp.weight_single]
    simp only [reindex_dependency_map, monomial_weight, h]

omit [Fact p.Prime] in
theorem witt_vector_rename_preserves_valuation_bound {ω : ι → ℝ} {γ : ℝ} {Q : computable_with_exp_bound K h_dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K (fun k => ω (φ k)) γ) :
    rename (reindex_dependency_map φ h) Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show dual_vector_sum_formula p ω _ ≤ γ
  rw [witt_vector_finsupp_map_domain_valuation]
  exact hQ (mem_support_iff.2 hb)

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : computable_with_exp_bound K dep}

omit [Fact p.Prime] in
theorem witt_vector_single_valuation (v : tree_node_tree_pullback_submodule dep) (k : ℕ) : dual_vector_sum_formula p ω (Finsupp.single v k) = k * (ω v.1.1 * monomial_weight p v) := by
  rw [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]

theorem witt_vector_power_in_valuation_set (v : tree_node_tree_pullback_submodule dep) (k : ℕ) : (X v ^ k : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω (k * (ω v.1.1 * monomial_weight p v)) := by
  classical
  rw [mem_valuation_set_iff_val_eq, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), witt_vector_single_valuation]

theorem weight_eq_subset_weight_le (hQ : Q ∈ weight_eq_submodule p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).le

theorem weight_eq_submodule_subset_weight_ge_submodule_witt_filtration_valuation_bound (hQ : Q ∈ weight_eq_submodule p dep K ω γ) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_superlevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hQ a ha).ge

theorem strict_gamma_subset (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ' < γ) : Q ∈ weight_gt_submodule p dep K ω γ' :=
  mem_open_superlevel_iff.2 fun a ha => hγ.trans_le (mem_closed_superlevel_iff.1 hQ a ha)

theorem mem_set_c_with_larger_gamma (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ < γ') : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_open_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans_lt hγ

theorem mem_set_closed_under_multiplication (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ weight_gt_submodule p dep K ω γ) (R : computable_with_exp_bound K dep) : Q * R ∈ weight_gt_submodule p dep K ω γ := by
  simpa using mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 hQ (mem_closed_superlevel_iff.2 fun a _ => weighted_sum_nonneg_graded_ideal_witt_constructions hω a : R ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)

theorem weight_lt_submodule_gamma_shift_by_degree {v : tree_node_tree_pullback_submodule dep} {k : ℕ} (hQ : X v ^ k * Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ - k * (ω v.1.1 * monomial_weight p v)) := by
  refine mem_open_sublevel_iff.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := mem_open_sublevel_iff.1 hQ _ hm
  rw [support_sum_bound_add, witt_vector_single_valuation] at this
  linarith

theorem monomial_divides_if_min_degree_at_least_k {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ} (hA : ∀ a ∈ A.support, k ≤ a v) :
    X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)

theorem weight_nonneg_witt_filtration_valuation_bound [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ indicator_function_graded_ideal_witt_constructions T l := by
  unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num

theorem weight_univ_eq_one [Fintype ι] [DecidableEq ι] : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := by
  funext l; simp [indicator_function_graded_ideal_witt_constructions]

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

omit [Fact p.Prime] in
theorem filtration_F_is_monotone : Monotone (graded_ideal_generator p dep K n T).F := valuation_weight_filtration.weight_filtration_monotone _

omit [Fact p.Prime] in
theorem constants_in_filtration_zero_witt_filtration_valuation_bound (c : K) : algebraMap K (computable_with_exp_bound K dep) c ∈ (graded_ideal_generator p dep K n T).F 0 := valuation_weight_filtration.constant_in_weight_filtration_zero _ c

theorem monotone_filter_function (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) : Monotone (twisted_ideal_by_witt_vector dep K n T y).F :=
  fun _ _ hx _ hQ => valuation_weight_filtration.weight_filtration_monotone (R := K) (fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)) hx hQ

theorem constants_in_filtration_y_zero (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (c : K) : algebraMap K (computable_with_exp_bound K dep) c ∈ (twisted_ideal_by_witt_vector dep K n T y).F 0 := by
  show alg_ev_map dep K y (algebraMap K (computable_with_exp_bound K dep) c) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c

theorem mem_weighted_set_from_filtration (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (graded_ideal_generator p dep K n T).F x) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 hQ a ha
  rw [valuation_weight_filtration.weight_nat_to_int_cast] at h1
  have h2 : ((Finsupp.weight (indicator_nonneg_real p n T) a : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← weight_finsupp_identity hn]
  gcongr

theorem eval_filtration_element_in_valuation_set (hn : ∀ l, dep l ≤ n) {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {s : ℕ} (hQ : Q ∈ (twisted_ideal_by_witt_vector dep K n T y).F (-s)) :
    alg_ev_map dep K y Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (s * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine mem_closed_superlevel_iff.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (indicator_nonneg_real p n T) a := valuation_weight_filtration.weight_filtration_neg_iff.1 hQ a ha
  have h2 : (s : ℝ) ≤ (Finsupp.weight (indicator_nonneg_real p n T) a : ℕ) := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity), ← weight_finsupp_identity hn]
  gcongr

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem valuation_weight_formula (a : grid_index_type fun _ : κ => m + 1) :
    dual_vector_sum_formula p 1 a = (∑ l, level_weight p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  rw [weighted_sum_fintype_formula, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp

theorem eval_maps_valuation_set (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound K dep)}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) Finset.univ) c m (z l)) {A : computable_with_exp_bound K fun _ : κ => m + 1}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) : ev K _ z A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := filtration_bound_from_coefficients (Q := A) (graded_ideal_generator p dep K (m + 1) Finset.univ) filtration_F_is_monotone constants_in_filtration_zero_witt_filtration_valuation_bound (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_closed_sublevel_iff.1 hA a ha
      rw [valuation_weight_formula, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := mem_weighted_set_from_filtration hn h1
  rw [weight_univ_eq_one] at h3
  refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

omit [Fintype ι] in
theorem evaluation_monomial_membership_witt_filtration_valuation_bound (hn : ∀ l, dep l ≤ m + 1) {y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K} {η : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound K dep)}
    (hη : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector dep K (m + 1) T y) (-1) m (η l)) (I : grid_index_type fun _ : κ => m + 1) :
    alg_ev_map dep K y (ev K _ η (monomial I 1)) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (dual_vector_sum_formula p 1 I) := by
  classical
  rw [valuation_weight_formula]
  refine eval_filtration_element_in_valuation_set hn (filtration_bound_from_coefficients _ (monotone_filter_function y) (constants_in_filtration_y_zero y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
