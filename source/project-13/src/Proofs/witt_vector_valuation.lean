import Proofs.witt_vector_frobenius_2
import Proofs.witt_weighted_homogeneity

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace norm_closure_properties

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem weighted_set_monotone {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem constant_witt_in_ball (c : K) : (C c : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : tree_node_tree_pullback_submodule dep => ω v.1.1 * monomial_weight p v)).le
  · exact absurd rfl ha

theorem valuation_ball_prod {σ : Type} (s : Finset σ) (f : σ → computable_with_exp_bound K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c v)) : ∏ v ∈ s,
        f v ^ e v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_witt_in_ball (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem mv_poly_eval_mem_filtered {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → computable_with_exp_bound K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (weighted_set_monotone (hP a ha) (valuation_ball_prod _ _ _ _ fun v boolean_component_weight => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, boolean_component_weight⟩

theorem weight_nat_to_int_cast {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem witt_vector_peval_bound (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (computable_with_exp_bound K dep))
    (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  refine mv_poly_eval_mem_filtered φ _ _ γ (fun v boolean_component_weight => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1
      (Finset.mem_product.1 (hφ boolean_component_weight)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem local_weight_sum_identity (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.two_weight_function p δ ε) a : ℝ) := by
  rw [weight_nat_to_int_cast]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.two_weight_function]
  push_cast
  ring

theorem witt_sub_is_weighted_homogeneous (n : ℕ) :
    IsWeightedHomogeneous (bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.two_weight_function p 1 1) (WittVector.wittSub p n)
        (1 * p ^ n) := by
  refine bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.witt_bind_preserves_weighted_homogeneity p
      (bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.two_weight_function p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.wittPol_rename_weighted_homog p 1 1 0 n
    have h1 := bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.wittPol_rename_weighted_homog p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0)
          ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
theorem weighted_sum_bound_by_max (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.two_weight_function p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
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

theorem witt_mul_coeff_bound (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (computable_with_exp_bound K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine witt_vector_peval_bound m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha =>
      le_of_eq ?_
  have e0 := local_weight_sum_identity (p := p) 1 0 a
  have e1 := local_weight_sum_identity (p := p) 0 1 a
  rw [bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.wittMul_weighted_homog_witt_vector_weight_filtration_3 p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.wittMul_weighted_homog_witt_vector_weight_filtration_3 p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem witt_add_coeff_bound (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (computable_with_exp_bound K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact witt_vector_peval_bound m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    weighted_sum_bound_by_max m j a (bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.wittAdd_isWeightedHomogeneous p 1 j
        (mem_support_iff.1 ha)) lam mu

theorem witt_vector_sub_coeff_bound (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (computable_with_exp_bound K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact witt_vector_peval_bound m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    weighted_sum_bound_by_max m j a (witt_sub_is_weighted_homogeneous j (mem_support_iff.1 ha)) lam mu

theorem teichmuller_coeff_bound_witt_vector_coefficient_valuation_bounds_3 (m : ℕ) (c : computable_with_exp_bound K dep) (lam : ℝ) (hc : c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam / p ^ m))
    (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem witt_vector_map_coeff_zero_bound (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* computable_with_exp_bound K dep) c).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact constant_witt_in_ball _

theorem membership_upper_ball (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (ω v.1.1 * monomial_weight p v) := by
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
  have hcoeff : (teichm_ller_lift p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : computable_with_exp_bound K dep) := by
    simp only [teichm_ller_lift, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine weighted_set_monotone (le_of_eq ?_) (membership_upper_ball _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end norm_closure_properties

open norm_closure_properties in
theorem valuation_ring_properties_theorem : norm_closure_properties := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨witt_mul_coeff_bound m j hj x y lam mu hx hy, witt_add_coeff_bound m j hj x y lam mu hx hy,
        witt_vector_sub_coeff_bound m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => teichmuller_coeff_bound_witt_vector_coefficient_valuation_bounds_3 m c lam hc j,
    fun c j => witt_vector_map_coeff_zero_bound c j,
    fun l hl j hj => coeff_j_in_p_pow_ball m l hl j hj⟩

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace witt_vector_algebra_map

section filtered_subalgebra_def
variable {σ K : Type} [CommRing K]

def weight_grading_submodule (w : σ → ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end filtered_subalgebra_def

theorem filtered_ring_pow_mem {S : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha

theorem filtered_ring_prod_mem {S τ : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ} {K : Type} [CommRing K]

theorem one_in_zero_ball (ω : ι → ℝ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ (0 : ℝ)
  simp

theorem weighted_set_monotone {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : computable_with_exp_bound K dep} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem valuation_ball_prod_real {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → computable_with_exp_bound K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_zero_ball ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem norm_formula_witt_polynomial_weight_grading_3 {m : ℕ} (not_indep_x : ∀ l, dep l = m + 1) (a : grid_index_type dep) :
    degree_2 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [monomial_weight, not_indep_x, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem eval_monomial_in_weighted_set {m : ℕ} (not_indep_x : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ}
    (x : tree_lift_data p ι (computable_with_exp_bound K h_dep))
    (hx : ∀ v : tree_node_tree_pullback_submodule dep, (x v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : grid_index_type dep) : ev K dep x (monomial a 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (Λ * degree_2 p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, norm_formula_witt_polynomial_weight_grading_3 not_indep_x, Finset.mul_sum]
  refine valuation_ball_prod_real _ _ _ fun v _ => ?_
  convert pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hx v) (a v) using 2
  ring

theorem ev_general_bound {m : ℕ} (not_indep_x : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ)
    (x : tree_lift_data p ι (computable_with_exp_bound K h_dep))
    (hx : ∀ v : tree_node_tree_pullback_submodule dep, (x v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) : ev K dep x Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (weighted_set_monotone (mul_le_mul_of_nonneg_left (hQ ha) hΛ)
      (eval_monomial_in_weighted_set not_indep_x x hx a))

end degrees

section lift_poly_to_extended_vars
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev witt_poly_index_type : Type := tree_node_tree_pullback_submodule (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def left_weight_function : witt_poly_index_type m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def right_weight_function : witt_poly_index_type m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def witt_var_j0 (j₀ : Fin 5) : WittVector p (MvPolynomial (witt_poly_index_type m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def witt_var_right : WittVector p (MvPolynomial (witt_poly_index_type m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def witt_poly_pair (c' : WittVector p K) (j₀ : Fin 5) : tree_lift_data p (Fin 2) (MvPolynomial (witt_poly_index_type m) K) :=
  ![0, WittVector.map C c' * witt_var_j0 p K m j₀ * witt_var_right p K m]

def witt_poly_alg_hom (r : ℕ) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K))
    (w : WittVector p (computable_with_exp_bound K (ring_dim r m))) :
    MvPolynomial (witt_poly_index_type m) K →ₐ[K] computable_with_exp_bound K (ring_dim r m) :=
  aeval (Sum.elim (fun v => (evaluate_witt_polynomials p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem constant_in_valuation_zero_witt_polynomial_weight_grading {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (weight_grading_submodule (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem X_mem_filtered {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (weight_grading_submodule (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul,
      one_mul]

theorem witt_vector_weight_bound {w : witt_poly_index_type m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) =
        a * (p : ℤ) ^ j)
    (h_product_bound : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) :
        valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule w) 1 m (witt_poly_pair p K m c' j₀ l) := by
  have hc : valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact constant_in_valuation_zero_witt_polynomial_weight_grading w _
  have hr : valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w) a m (witt_var_j0 p K m j₀) := fun j hj => by
    simp only [witt_var_j0, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact X_mem_filtered w _
  have hw : valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w) b m (witt_var_right p K m) := fun j hj => by
    simp only [witt_var_right, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← h_product_bound j]
    exact X_mem_filtered w _
  fin_cases l
  · exact valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  · exact ((hc.mul hr).mul hw).approx_eq_gamma (by rw [zero_add, hab])

end lift_poly_to_extended_vars

section witt_poly_alg_hom
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)}
  {w : WittVector p (computable_with_exp_bound K (ring_dim r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem evaluation_monomial_membership_witt_polynomial_weight_grading {w' : witt_poly_index_type m → ℕ}
    (h_tau_eq : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w') 1 m (witt_poly_pair p K m c' j₀ l))
    (I : grid_index_type (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1) ∈
      (weight_grading_submodule w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact filtered_ring_prod_mem _ _ _ _ fun v _ => filtered_ring_pow_mem _ (h_tau_eq v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem weight_p_pow_formula {w' : witt_poly_index_type m → ℕ} (h_tau_eq : ∀ l,
    valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w') 1 m (witt_poly_pair p K m c' j₀ l))
    (I : grid_index_type (const_fin_fun 2 (m + 1))) {d : witt_poly_index_type m →₀ ℕ}
    (hd : d ∈ (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = degree_2 p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (evaluation_monomial_membership_witt_polynomial_weight_grading h_tau_eq I d hd)
  push_cast at h
  rw [h, norm_formula_witt_polynomial_weight_grading_3 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end witt_poly_alg_hom

section pseudo_rank_sum
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)}
  {w : WittVector p (computable_with_exp_bound K (ring_dim r m))} {c' : WittVector p K} {j₀ : Fin 5}

def finsupp_to_fun_on_fin (d : witt_poly_index_type m →₀ ℕ) : grid_index_type (fun _ : Fin 5 => m + 1) :=
  Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem weight_eq_normalized_weight (d : witt_poly_index_type m →₀ ℕ) :
    degree_2 p 1 (finsupp_to_fun_on_fin d) = (Finsupp.weight (left_weight_function p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [norm_formula_witt_polynomial_weight_grading_3 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ boolean_component_weight => by rw [Finsupp.notMem_support_iff.1 boolean_component_weight, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [finsupp_to_fun_on_fin, left_weight_function, Finset.sum_div, mul_div_assoc]

end pseudo_rank_sum

end witt_vector_algebra_map

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end
