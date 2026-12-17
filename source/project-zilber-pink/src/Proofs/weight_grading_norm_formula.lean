module
public import Proofs.witt_weighted_homogeneous_ideal

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace evaluation_difference_bound_weighted_homogeneous_ideal_bound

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

theorem weight_grade_power_mul {S : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha


theorem valuation_finite_product_mem {S τ : Type} [CommRing S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ} {K : Type} [CommRing K]

theorem one_in_filtered_module_at_zero (ω : ι → ℝ) : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ 0
  simp

theorem valuation_set_monotone_valuation_set_filtration_properties {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem weighted_set_finite_product {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mem_set_mul_add_grade (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem weight_function_formula {m : ℕ} (not_indep_x : ∀ l, dep l = m + 1) (a : spanning_communicator_condition dep) :
    degree_2 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dvd_map, not_indep_x, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]


theorem ev_monomial_mem {m : ℕ} (not_indep_x : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ} (x : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep))
    (hx : ∀ v : tree_node_tree_pullback_submodule dep, (x v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : spanning_communicator_condition dep) : ev K dep x (monomial a 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (Λ * degree_2 p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, weight_function_formula not_indep_x, Finset.mul_sum]
  refine weighted_set_finite_product _ _ _ fun v _ => ?_
  convert mem_set_mul_pow_grade (hx v) (a v) using 2
  ring

theorem ev_poly_mem {m : ℕ} (not_indep_x : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (x : triplet_structure p ι (main_hypotheses_bundle_automorphic_transfer_framework_2 K h_dep))
    (hx : ∀ v : tree_node_tree_pullback_submodule dep, (x v.1.1).coeff v.1.2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) : ev K dep x Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (valuation_set_monotone_valuation_set_filtration_properties (mul_le_mul_of_nonneg_left (hQ ha) hΛ) (ev_monomial_mem not_indep_x x hx a))

end degrees

section auxiliary_multivariate_polynomial_construction
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev witt_poly_index_type : Type := tree_node_tree_pullback_submodule (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def left_weight_function : witt_poly_index_type m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def right_weight_function : witt_poly_index_type m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def witt_var_j0 (j₀ : Fin 5) : WittVector p (MvPolynomial (witt_poly_index_type m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def witt_var_right : WittVector p (MvPolynomial (witt_poly_index_type m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def witt_poly_pair (c' : WittVector p K) (j₀ : Fin 5) : triplet_structure p (Fin 2) (MvPolynomial (witt_poly_index_type m) K) :=
  ![0, WittVector.map C c' * witt_var_j0 p K m j₀ * witt_var_right p K m]

def witt_vector_algebra_map (r : ℕ) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) (w : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) :
    MvPolynomial (witt_poly_index_type m) K →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) :=
  aeval (Sum.elim (fun v => (evaluate_polynomials p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem constant_in_valuation_zero_witt_polynomial_weight_grading {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (weight_grading_submodule (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem variable_in_valuation_weight {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (weight_grading_submodule (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul, one_mul]

theorem main_witt_vector_property {w : witt_poly_index_type m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) = a * (p : ℤ) ^ j)
    (h_product_bound_2 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) : valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule w) 1 m (witt_poly_pair p K m c' j₀ l) := by
  have hc : valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact constant_in_valuation_zero_witt_polynomial_weight_grading w _
  have hr : valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w) a m (witt_var_j0 p K m j₀) := fun j hj => by
    simp only [witt_var_j0, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact variable_in_valuation_weight w _
  have hw : valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w) b m (witt_var_right p K m) := fun j hj => by
    simp only [witt_var_right, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← h_product_bound_2 j]
    exact variable_in_valuation_weight w _
  fin_cases l
  · exact valuation_weight_filtration.coeff_in_filter_scaled.integrable_zero_2
  · exact ((hc.mul hr).mul hw).of_equality (by rw [zero_add, hab])

end auxiliary_multivariate_polynomial_construction

section witt_vector_algebra_map
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)}
  {w : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem witt_truncate_map_identity (l : Fin 2) :
    WittVector.truncate (m + 1)
        (triplet_structure.map (witt_vector_algebra_map p K m r ρ w : MvPolynomial (witt_poly_index_type m) K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) (witt_poly_pair p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w] : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) l) := by
  fin_cases l
  · simp [triplet_structure.map, witt_poly_pair]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * witt_var_j0 p K m j₀ * witt_var_right p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => ?_
    · simp [witt_vector_algebra_map]
    · simp only [witt_var_j0, witt_vector_algebra_map, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [witt_var_right, witt_vector_algebra_map, hj]

theorem witt_ev_monomial_identity (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 2 (m + 1)) (![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w] : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)))
        (monomial I 1) =
      witt_vector_algebra_map p K m r ρ w (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)) := by
  rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, eval_congr_on_vars (fun l => (witt_truncate_map_identity l).symm)]

theorem ev_monomial_in_weight_filter {w' : witt_poly_index_type m → ℕ} (h_tau_eq : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w') 1 m (witt_poly_pair p K m c' j₀ l))
    (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1) ∈
      (weight_grading_submodule w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact valuation_finite_product_mem _ _ _ _ fun v _ => weight_grade_power_mul _ (h_tau_eq v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem weight_p_pow_formula {w' : witt_poly_index_type m → ℕ} (h_tau_eq : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (weight_grading_submodule (K := K) w') 1 m (witt_poly_pair p K m c' j₀ l))
    (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) {d : witt_poly_index_type m →₀ ℕ}
    (hd : d ∈ (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = degree_2 p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (ev_monomial_in_weight_filter h_tau_eq I d hd)
  push_cast at h
  rw [h, weight_function_formula (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end witt_vector_algebra_map

section sum_finite_index
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)}
  {w : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} {c' : WittVector p K} {j₀ : Fin 5}

def equiv_finite_inl (d : witt_poly_index_type m →₀ ℕ) : spanning_communicator_condition (fun _ : Fin 5 => m + 1) := Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem ev_monomial_decomposition (d : witt_poly_index_type m →₀ ℕ) :
    witt_vector_algebra_map p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (evaluate_polynomials p K r m ρ) (monomial (equiv_finite_inl d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [witt_vector_algebra_map, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [equiv_finite_inl]

theorem weight_eq_normalized_weight (d : witt_poly_index_type m →₀ ℕ) :
    degree_2 p 1 (equiv_finite_inl d) = (Finsupp.weight (left_weight_function p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [weight_function_formula (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ boolean_component_weight => by rw [Finsupp.notMem_support_iff.1 boolean_component_weight, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [equiv_finite_inl, left_weight_function, Finset.sum_div, mul_div_assoc]

theorem coeff_product_in_ideal {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m))
    (d : witt_poly_index_type m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * ((Finsupp.weight (right_weight_function p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine valuation_set_monotone_valuation_set_filtration_properties (le_of_eq ?_)
    (weighted_set_finite_product Finset.univ _ _ fun j _ => mem_set_mul_pow_grade (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [right_weight_function, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end sum_finite_index

section submodule_derivative_comparison
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)} {w : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem ev_monomial_in_set {d : witt_poly_index_type m →₀ ℕ} (h1 : 1 ≤ degree_2 p 1 (equiv_finite_inl d)) (hk : degree_2 p 1 (equiv_finite_inl d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (evaluate_polynomials p K r m ρ) (monomial (equiv_finite_inl d) 1) ∈ submodule_from_polys p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem scaled_generator_in {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m)) (I : spanning_communicator_condition (const_fin_fun 2 (m + 1)))
    (h1 : 1 ≤ degree_2 p 1 I) (hID : degree_2 p 1 I ≤ D') (hD' : D' ≤ k) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Λ * (D' - degree_2 p 1 I))) :
    Q * ev K (const_fin_fun 2 (m + 1))
        (![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w] : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) (monomial I 1) ∈
      submodule_from_polys p K r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((Λ + Γ) * D') := by
  have hrel := main_witt_vector_property (K := K) (w := left_weight_function p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_product_bound_2 := main_witt_vector_property (K := K) (w := right_weight_function p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [witt_ev_monomial_identity, (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have total_coeff_degree : degree_2 p 1 (equiv_finite_inl d) = degree_2 p 1 I := by rw [weight_eq_normalized_weight, weight_p_pow_formula hrel I hd]
  have h_coeff_in_ideal := coeff_product_in_ideal hw d
  rw [weight_p_pow_formula h_product_bound_2 I hd] at h_coeff_in_ideal
  rw [hm, map_smul, ev_monomial_decomposition, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (evaluate_polynomials p K r m ρ) (monomial (equiv_finite_inl d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (evaluate_polynomials p K r m ρ) (monomial (equiv_finite_inl d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (ev_monomial_in_set (total_coeff_degree ▸ h1) (total_coeff_degree ▸ hID.trans hD'))
    (valuation_set_monotone_valuation_set_filtration_properties ?_ (mem_set_mul_add_grade h_coeff_in_ideal hQ)))
  nlinarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end submodule_derivative_comparison

end evaluation_difference_bound_weighted_homogeneous_ideal_bound

open evaluation_difference_bound_weighted_homogeneous_ideal_bound in
theorem evaluation_difference_bound_witt_vector_decomposition : evaluation_difference_bound_weighted_homogeneous_ideal_bound := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [ev_add_eq_sum_D x _ P (subset_refl _), restricted_evaluation_sum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => degree_2 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ degree_2 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : degree_2 p 1 I ≤ D'
  · exact scaled_generator_in hΛ hΓ hw I h1 hID hD'
      (ev_poly_mem (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (mem_set_div_grade I hP))
  · have house_zero_eq_zero_house_function_and_theta_polynomials : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : degree_2 p 1 a ≤ D' - degree_2 p 1 I := mem_set_div_grade I hP ha
      rw [not_le] at hID
      linarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero, zero_mul]
    exact zero_mem _

end bounded_height_framework.height_bound_framework.polynomial_data_structure
