module
public import Proofs.weighted_degree_components

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ} {K : Type} [CommRing K]

def reindex_dependency_map (φ : κ → ι) (h : ∀ k, h_dep k = dep (φ k)) (v : tree_node_tree_pullback_submodule h_dep) : tree_node_tree_pullback_submodule dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩

variable {φ : κ → ι} (h : ∀ k, h_dep k = dep (φ k))

omit [Fact p.Prime] in
theorem ev_rename_commute : ev K h_dep (fun k => teichm_ller_lift p dep K (φ k)) = rename (reindex_dependency_map φ h) :=
  MvPolynomial.algHom_ext fun v => by rw [ev_coeff, rename_X]; exact dite_eq_left (h v.1.1 ▸ v.2)

theorem witt_vector_map_rename_compat (k : κ) :
    WittVector.map (rename (reindex_dependency_map φ h) : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K dep).toRingHom (teichm_ller_lift p h_dep K k) =
      teichm_ller_lift p dep K (φ k) := by
  ext1 j
  simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h1 h2 h2
  exacts [rename_X _ _, absurd (by rwa [h k] at h1) h2, absurd (by rwa [h k]) h1, map_zero _]

omit [Fact p.Prime] in
theorem ghost_map_domain_rename (ω : ι → ℝ) (a : spanning_communicator_condition h_dep) :
    degree_2 p ω (Finsupp.mapDomain (reindex_dependency_map φ h) a) = degree_2 p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, degree_2, degree_2, map_zero, map_zero]
  | add a b ha hb => simp only [Finsupp.mapDomain_add, degree_2, map_add] at ha hb ⊢; rw [ha, hb]
  | single v c =>
    rw [Finsupp.mapDomain_single, degree_2, degree_2, Finsupp.weight_single, Finsupp.weight_single]
    simp only [reindex_dependency_map, dvd_map, h]

omit [Fact p.Prime] in
theorem rename_preserves_weighted_degree {ω : ι → ℝ} {γ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K (fun k => ω (φ k)) γ) :
    rename (reindex_dependency_map φ h) Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  exact (ghost_map_domain_rename h ω b).trans_le (hQ (mem_support_iff.2 hb))

variable {ω : ι → ℝ} {γ γ' : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}

omit [Fact p.Prime] in
theorem weight_of_single_finsupp (v : tree_node_tree_pullback_submodule dep) (k : ℕ) :
    degree_2 p ω (Finsupp.single v k) = k * (ω v.1.1 * dvd_map p v) := by
  simp only [degree_2, Finsupp.weight_single, nsmul_eq_mul]

theorem power_of_variable_weighted_degree_witt_filtration_valuation_bound (v : tree_node_tree_pullback_submodule dep) (k : ℕ) :
    (X v ^ k : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_eq_submodule p dep K ω (k * (ω v.1.1 * dvd_map p v)) := by
  classical
  rw [mem_gr_bner_basis_criterion, X_pow_eq_monomial]
  exact fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha), weight_of_single_finsupp]

theorem subset_inclusion (hQ : Q ∈ weight_eq_submodule p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => le_of_eq (mem_gr_bner_basis_criterion.1 hQ a ha)

theorem mem_filter_of_mem_larger (hQ : Q ∈ weight_eq_submodule p dep K ω γ) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_superlevel_iff.2 fun a ha => ge_of_eq (mem_gr_bner_basis_criterion.1 hQ a ha)

theorem mem_of_lt_implies_mem (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ' < γ) : Q ∈ weight_gt_submodule p dep K ω γ' :=
  mem_open_superlevel_iff.2 fun a ha => lt_of_lt_of_le hγ (mem_closed_superlevel_iff.1 hQ a ha)

theorem le_degree_increases (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ < γ') : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_open_sublevel_iff.2 fun a ha => lt_of_le_of_lt (mem_closed_sublevel_iff.1 hQ a ha) hγ

theorem le_degree_mul_closed (hω : ∀ l, 0 ≤ ω l) (hQ : Q ∈ weight_gt_submodule p dep K ω γ) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    Q * R ∈ weight_gt_submodule p dep K ω γ := by
  simpa only [add_zero] using mem_set4_mul_add_grade hQ (R := R) (mem_closed_superlevel_iff.2 fun a _ => weighted_sum_nonneg_graded_ideal_witt_constructions hω a)

theorem weight_lt_submodule_gamma_shift_by_degree {v : tree_node_tree_pullback_submodule dep} {k : ℕ} (hQ : X v ^ k * Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ - k * (ω v.1.1 * dvd_map p v)) := by
  refine mem_open_sublevel_iff.2 fun a ha => ?_
  have hm : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 ha
  have := mem_open_sublevel_iff.1 hQ _ hm
  rw [total_degree_add, weight_of_single_finsupp] at this
  linarith

theorem variable_power_divides {σ : Type} {A : MvPolynomial σ K} {v : σ} {k : ℕ}
    (hA : ∀ a ∈ A.support, k ≤ a v) : X v ^ k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  exact Finset.dvd_sum fun a ha =>
    monomial_dvd_monomial.2 ⟨Or.inr (Finsupp.single_le_iff.2 (hA a ha)), one_dvd _⟩

theorem weight_nonneg_graded_ideal_witt_constructions [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ coefficients_small_mod_p T l :=
  ite_nonneg zero_le_one le_rfl

theorem univ_eq_one [Fintype ι] [DecidableEq ι] : coefficients_small_mod_p (Finset.univ : Finset ι) = 1 :=
  funext fun l => ite_eq_left (Finset.mem_univ l)

variable [DecidableEq ι] {n : ℕ} {T : Finset ι}

private theorem p_is_positive_witt_filtration_valuation_bound : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

private theorem weight_formula_with_T (hn : ∀ l, dep l ≤ n) (a : spanning_communicator_condition dep) :
    degree_2 p (coefficients_small_mod_p T) a = (Finsupp.weight (indicator_nonneg_real p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  rw [eq_div_iff (pow_pos p_is_positive_witt_filtration_valuation_bound n).ne', weight_function_finsupp_weight hn]

omit [Fact p.Prime] in
theorem filtration_F_is_monotone : Monotone (graded_ideal_generator p dep K n T).F := valuation_weight_filtration.weighted_flag_monotone _

omit [Fact p.Prime] in
theorem constant_in_filter_zero_witt_filtration_valuation_bound (c : K) : algebraMap K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) c ∈ (graded_ideal_generator p dep K n T).F 0 :=
  valuation_weight_filtration.constant_in_flag_zero _ c

theorem monotone_filter_function (y : triplet_structure p ι K) : Monotone (weighted_ideal_valuation dep K n T y).F :=
  fun _ _ hx _ hQ => valuation_weight_filtration.weighted_flag_monotone (R := K) (fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)) hx hQ

theorem constant_in_filtered_component (y : triplet_structure p ι K) (c : K) : algebraMap K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) c ∈ (weighted_ideal_valuation dep K n T y).F 0 := by
  change transpose_2 dep K y (algebraMap K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) c) ∈
    (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n T v : ℤ)).F 0
  rw [AlgHom.commutes]
  exact valuation_weight_filtration.constant_in_flag_zero _ c

theorem mem_F_k_implies_mem (hn : ∀ l, dep l ≤ n) {x : ℤ} (hQ : Q ∈ (graded_ideal_generator p dep K n T).F x) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (coefficients_small_mod_p T) (x * p / (p : ℝ) ^ n) := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 hQ a ha
  rw [valuation_weight_filtration.finsupp_weight_coe_int_valuation_weight_filtration] at h1
  rw [weight_formula_with_T hn, div_le_div_iff_of_pos_right (pow_pos p_is_positive_witt_filtration_valuation_bound n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

theorem evaluation_in_filtration_bound (hn : ∀ l, dep l ≤ n) {y : triplet_structure p ι K} {s : ℕ}
    (hQ : Q ∈ (weighted_ideal_valuation dep K n T y).F (-s)) :
    transpose_2 dep K y Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K (coefficients_small_mod_p T) (s * p / (p : ℝ) ^ n) := by
  refine mem_closed_superlevel_iff.2 fun a ha => ?_
  have h1 : s ≤ Finsupp.weight (indicator_nonneg_real p n T) a := valuation_weight_filtration.mem_filter_iff_neg_val.1 hQ a ha
  rw [weight_formula_with_T hn, div_le_div_iff_of_pos_right (pow_pos p_is_positive_witt_filtration_valuation_bound n)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg p)

variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem valuation_of_monomial (a : spanning_communicator_condition fun _ : κ => m + 1) :
    degree_2 p 1 a = (∑ l, iterated_power_tower_bounded_height_finiteness p a l : ℕ) * p / (p : ℝ) ^ (m + 1) := by
  simp only [weight_one_eval_formula, Pi.one_apply, one_mul, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]

theorem ev_poly_mem (hn : ∀ l, dep l ≤ m + 1) {c : ℕ} {z : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) Finset.univ) c m (z l)) {A : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : κ => m + 1}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) : ev K _ z A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (c * γ) := by
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos p_is_positive_witt_filtration_valuation_bound m
  have key : ∀ a ∈ A.support, ((∑ l, iterated_power_tower_bounded_height_finiteness p a l : ℕ) : ℝ) ≤ γ * (p : ℝ) ^ m := fun a ha => by
    have h := mem_closed_sublevel_iff.1 hA a ha
    rwa [valuation_of_monomial, pow_succ, mul_div_mul_right _ _ p_is_positive_witt_filtration_valuation_bound.ne', div_le_iff₀ pm_intertwining] at h
  have h1 := evaluation_in_valuation_filtration (Q := A) (graded_ideal_generator p dep K (m + 1) Finset.univ) filtration_F_is_monotone constant_in_filter_zero_witt_filtration_valuation_bound (z := z)
    (g := fun _ => (c : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c * γ * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor]
      push_cast
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast key a ha) (Nat.cast_nonneg c)
  have h2 := mem_F_k_implies_mem hn h1
  rw [univ_eq_one] at h2
  refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h2 a ha).trans ?_
  rw [pow_succ, mul_div_mul_right _ _ p_is_positive_witt_filtration_valuation_bound.ne', div_le_iff₀ pm_intertwining]
  exact Int.floor_le _

omit [Fintype ι] in
theorem monomial_evaluation_filtration_bound (hn : ∀ l, dep l ≤ m + 1) {y : triplet_structure p ι K} {η : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)}
    (hη : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (weighted_ideal_valuation dep K (m + 1) T y) (-1) m (η l)) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    transpose_2 dep K y (ev K _ η (monomial I 1)) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K (coefficients_small_mod_p T) (degree_2 p 1 I) := by
  classical
  rw [valuation_of_monomial]
  refine evaluation_in_filtration_bound hn (evaluation_in_valuation_filtration _ (monotone_filter_function y) (constant_in_filtered_component y) (g := fun _ => -1)
    (fun l j hj => hη l j (Nat.lt_succ_iff.1 hj)) fun a ha => ?_)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  simp

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_filtration_valuation_bound
