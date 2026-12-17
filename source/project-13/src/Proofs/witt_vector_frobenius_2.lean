import Proofs.witt_vector_factorization
import Proofs.homogenize_univariate_poly

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

abbrev ring_dim (r m : ℕ) : move_type r → ℕ := fun _ => m + 1

def twisted_gl_map (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def evaluate_witt_polynomials (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) :
    tree_lift_data p (Fin 5) (computable_with_exp_bound K (ring_dim r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* computable_with_exp_bound K (ring_dim r m))) (teichm_ller_lift p (ring_dim r m) K) (ρ j)

end

section subalgebra_extension_existence
variable (K : Type) [Field K] (d r : ℕ)

def eval_two_variable_substitution (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    MvPolynomial (move_type r × Fin d) K :=
  aeval ![X (move_type.index_zero_index_type_constructors_3, i), X (move_type.index_one_index_type_constructors_3, i)] (h i)

def quadratic_relation_polynomial_weighted_homogeneous_ideal_bound (c : K) (i : Fin d) : MvPolynomial (move_type r × Fin d) K :=
  X (move_type.eta_index, i) * X (move_type.index_zero_index_type_constructors_3, i) + X (move_type.theta_index, i) * X (move_type.index_one_index_type_constructors_3, i) - C c

end subalgebra_extension_existence

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

def witt_p_weight (p : ℕ) {ι : Type} (dep : ι → ℕ) : tree_node_tree_pullback_submodule dep → ℕ := fun v => p ^ v.1.2

def restricted_evaluation_sum (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (x e : tree_lift_data p (Fin 2) S) : S :=
  ∑ I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter (fun I => degree_2 p 1 I < 1),
    ev K (const_fin_fun 2 (m + 1)) x (D p K I P) * ev K (const_fin_fun 2 (m + 1)) e (monomial I 1)

def ghost_component_weight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ)
      (l T s : ℝ)
    (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (N : ℕ), P ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ R l T s →
    weightedHomogeneousComponent (witt_p_weight p (const_fin_fun 2 (m + 1))) N P ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ R l T s

def teichmuller_coefficient_scaling : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S]
      [Algebra K S]
    (x : tree_lift_data p ι S) (c : S) (N : ℕ) (P : computable_with_exp_bound K dep), P.IsWeightedHomogeneous (witt_p_weight p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def graded_subgroup_construction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (computable_with_exp_bound K dep)), ∃ w : WittVector p (computable_with_exp_bound K dep),
    WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : tree_node_tree_pullback_submodule dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def norm_closure_properties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ),
      (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (computable_with_exp_bound K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : computable_with_exp_bound K dep) (lam : ℝ), 0 ≤ lam → c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* computable_with_exp_bound K dep) c).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep
        K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (teichm_ller_lift p dep K l).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (ω l * p ^ j / p ^ m)

def polynomial_weight_bounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : tree_lift_data p (Fin n) (computable_with_exp_bound K dep)) (Λ D' : ℝ) (Q : computable_with_exp_bound K (const_fin_fun n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 D' →
    ev K (const_fin_fun n (m + 1)) x Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * D')

def weighted_homogeneous_ideal_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (x e : tree_lift_data p (Fin 2) (computable_with_exp_bound K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 D' → restricted_evaluation_sum p K m P x e ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * D')

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

def bivariate_poly_degree_swap : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ)
      (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (move_type r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (move_type.index_zero_index_type_constructors_3, i) ^ δ i =
        eval_two_variable_substitution K d r h i * Q₁ + X (move_type.index_zero_index_type_constructors_3, i) ^ G * Q₂ + quadratic_relation_polynomial_weighted_homogeneous_ideal_bound K d r c i * Q₃

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

def bound_div_16 (q r s l m κ : ℕ) : ℕ := global_bound_constant 1 q r s l m κ / 16

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace polynomial_weight_bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem poly_weight_monotone {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem valuation_ball_prod {σ : Type} (s : Finset σ) (f : σ → computable_with_exp_bound K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (ω := ω) (γ := 0) (Q := (0 : computable_with_exp_bound K dep)) (zero_mem _) 0
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem poly_weight_single_term {n m : ℕ} (v : tree_node_tree_pullback_submodule (const_fin_fun n (m + 1))) : monomial_weight p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [monomial_weight]
  simp only [const_fin_fun]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem poly_weight_finsupp_sum {n m : ℕ} (a : grid_index_type (const_fin_fun n (m + 1))) :
    degree_2 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, poly_weight_single_term]

end polynomial_weight_bounds

open polynomial_weight_bounds in
theorem evaluation_bound_product_theorem : polynomial_weight_bounds := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (poly_weight_monotone ?_ (valuation_ball_prod a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * degree_2 p 1 a := by
        rw [poly_weight_finsupp_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hQ a ha) hΛ

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace weighted_homogeneous_ideal_bound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem norm_monotonicity {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans hγ

theorem single_coefficient_evaluation (m : ℕ) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) (k : ℕ) :
    degree_2 p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [degree_2, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, monomial_weight]
  congr 1
  simp only [const_fin_fun, pow_succ]
  field_simp

theorem eval_monomial_in_filter (m : ℕ) (x : tree_lift_data p (Fin 2) (computable_with_exp_bound K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * p ^ j / p ^ m))
    (a : grid_index_type (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 2 (m + 1)) x (monomial a 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * degree_2 p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, degree_2, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have boolean_component_weight : ev K (const_fin_fun 2 (m + 1)) x (X v) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 boolean_component_weight k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [weighted_sum_additive_in_finsupp, single_coefficient_evaluation]
    refine norm_monotonicity (le_of_eq ?_) h
    ring

theorem ev_polynomial_bound (m : ℕ) (x : tree_lift_data p (Fin 2) (computable_with_exp_bound K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * p ^ j / p ^ m))
    (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1)))
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ) : ev K (const_fin_fun 2 (m + 1)) x Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (norm_monotonicity (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hQ a ha) hΛ) (eval_monomial_in_filter m x Λ hx a))

end weighted_homogeneous_ideal_bound

open weighted_homogeneous_ideal_bound in
theorem main_result_weighted_homogeneous_ideal_bound_2 : weighted_homogeneous_ideal_bound := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2
    (ev_polynomial_bound m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hP))
    (ev_polynomial_bound m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (mem_closed_sublevel_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace teichmuller_coefficient_scaling

variable (p : ℕ) [Fact p.Prime]

theorem teichmuller_mul_X_rational :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have opaque_X_property_from_group_data : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' opaque_X_property_from_group_data]
  ring

theorem teichmuller_mul_X_integer :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ,
      WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i =>
          MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using teichmuller_mul_X_rational p

theorem teichmuller_coeff_formula_teichmuller_coefficient_scaling {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (teichmuller_mul_X_integer p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

theorem aeval_weighted_homogeneous_scaling_teichmuller_coefficient_scaling_3 {σ K S : Type} [CommRing K] [CommRing S]
    [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end teichmuller_coefficient_scaling

open teichmuller_coefficient_scaling in
theorem teichmuller_ev_prop_holds : teichmuller_coefficient_scaling := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := aeval_weighted_homogeneous_scaling_teichmuller_coefficient_scaling_3 (witt_p_weight p dep)
      (fun v : tree_node_tree_pullback_submodule dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, witt_p_weight] at h ⊢
  have hf : (fun v : tree_node_tree_pullback_submodule dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => teichmuller_coeff_formula_teichmuller_coefficient_scaling p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace conditional_polynomial_degree_bounds

theorem total_degree_norm_bound {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ}
    (hf : f.totalDegree ≤ n) :
    map_stab p dep K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  rw [mem_valuation_set_iff_val_eq.1 (algebra_map_homogeneous_degree_bound (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

end conditional_polynomial_degree_bounds

end bounded_height_framework.height_bound_framework.polynomial_data_structure

end

end
