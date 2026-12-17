module
public import Proofs.witt_weighted_homogeneous_ideal
public import Proofs.witt_vector_coefficients

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_coefficient_valuation_bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem valuation_set_monotone_valuation_set_filtration_properties {γ γ' : ℝ} (h : γ ≤ γ') {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem constant_norm_zero (c : K) : (C c : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : tree_node_tree_pullback_submodule dep => ω v.1.1 * dvd_map p v)).le
  · exact absurd rfl ha

theorem product_in_weight_sum {σ : Type} (s : Finset σ) (f : σ → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c v)) : ∏ v ∈ s, f v ^ e v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_norm_zero (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact mem_set_mul_add_grade (mem_set_mul_pow_grade (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem mv_poly_eval_mem_filtered {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (valuation_set_monotone_valuation_set_filtration_properties (hP a ha) (product_in_weight_sum _ _ _ _ fun v boolean_component_weight => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, boolean_component_weight⟩

theorem finsupp_weight_coe_int_valuation_weight_filtration {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem witt_poly_eval_filtered (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  refine mv_poly_eval_mem_filtered φ _ _ γ (fun v boolean_component_weight => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (hφ boolean_component_weight)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem local_weight_sum_identity (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.two_weight_function p δ ε) a : ℝ) := by
  rw [finsupp_weight_coe_int_valuation_weight_filtration]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.two_weight_function]
  push_cast
  ring

theorem witt_sub_weighted_homogeneous (n : ℕ) :
    IsWeightedHomogeneous (bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.two_weight_function p 1 1) (WittVector.wittSub p n) (1 * p ^ n) := by
  refine bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.witt_polynomial_weighted_homogeneous_preimage p (bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.two_weight_function p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.wittPolynomial_rename_weighted_homog p 1 1 0 n
    have h1 := bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.wittPolynomial_rename_weighted_homog p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0) ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
theorem weighted_sum_bound_by_max (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.two_weight_function p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := local_weight_sum_identity (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring

theorem witt_vector_mul_coeff_bound (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine witt_poly_eval_filtered m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha => le_of_eq ?_
  have e0 := local_weight_sum_identity (p := p) 1 0 a
  have e1 := local_weight_sum_identity (p := p) 0 1 a
  rw [bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.wittMul_isWeightedHomogeneous p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.wittMul_isWeightedHomogeneous p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem witt_vector_add_coeff_bound (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact witt_poly_eval_filtered m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    weighted_sum_bound_by_max m j a (bounded_height_framework.height_bound_implications.uniform_filtration_lift_structure.Loc.wittAdd_isWeightedHomogeneous p 1 j (mem_support_iff.1 ha)) lam mu

theorem witt_vector_sub_coeff_bound (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact witt_poly_eval_filtered m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    weighted_sum_bound_by_max m j a (witt_sub_weighted_homogeneous j (mem_support_iff.1 ha)) lam mu

theorem teichmuller_coeff_bound_witt_vector_coefficient_valuation_bounds_2 (m : ℕ) (c : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (lam : ℝ) (hc : c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam / p ^ m)) (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem witt_vector_map_coeff_zero_bound (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) c).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact constant_norm_zero _

theorem variable_in_valuation_set (v : tree_node_tree_pullback_submodule dep) : (X v : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (ω v.1.1 * dvd_map p v) := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [degree_2, Finsupp.weight_apply]

theorem coeff_j_in_p_pow_ball (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (teichm_ller_lift p dep K l).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (teichm_ller_lift p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := by
    simp only [teichm_ller_lift, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine valuation_set_monotone_valuation_set_filtration_properties (le_of_eq ?_) (variable_in_valuation_set _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end witt_vector_coefficient_valuation_bounds

open witt_vector_coefficient_valuation_bounds in
theorem valuation_ring_properties_theorem : witt_vector_coefficient_valuation_bounds := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨witt_vector_mul_coeff_bound m j hj x y lam mu hx hy, witt_vector_add_coeff_bound m j hj x y lam mu hx hy,
        witt_vector_sub_coeff_bound m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => teichmuller_coeff_bound_witt_vector_coefficient_valuation_bounds_2 m c lam hc j,
    fun c j => witt_vector_map_coeff_zero_bound c j,
    fun l hl j hj => coeff_j_in_p_pow_ball m l hl j hj⟩

end bounded_height_framework.height_bound_framework.polynomial_data_structure
