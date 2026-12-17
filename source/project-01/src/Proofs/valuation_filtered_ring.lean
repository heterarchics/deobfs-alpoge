module
public import Proofs.witt_vector_filtration_14

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule

section w_section_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem one_in_valuation_ring (ω : ι → ℝ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 :=
  mem_closed_sublevel_iff.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [valuation_weight_filtration.weighted_grading_homomorphism.constant_poly_support_is_zero ha]
    simp [degree_2]

theorem constant_in_valuation_module (ω : ι → ℝ) (x : K) : (C x : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω 0 :=
  mem_valuation_set_iff_val_eq.2 fun a ha => by
    rw [valuation_weight_filtration.weighted_grading_homomorphism.constant_poly_support_is_zero ha]
    simp [degree_2]

theorem variable_in_valuation_module [Nontrivial K] (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K 1 (adjugate_times_eval p v) :=
  mem_valuation_set_iff_val_eq.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [degree_2, Finsupp.weight_single]

theorem monomial_coeff_in_valuation_ring {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (computable_with_exp_bound K dep)).coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_in_valuation_ring ω
  · exact zero_mem _

variable (p K dep) in
def coeffwise_valuation_add_subgroup (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (computable_with_exp_bound K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (computable_with_exp_bound K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem coeffwise_valuation_membership_iff {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (computable_with_exp_bound K dep)} :
    P ∈ coeffwise_valuation_add_subgroup p K dep σ ω t ↔ ∀ a, P.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω t := Iff.rfl

variable (p K dep) in
def filtered_ring_mvar_coeff (σ : Type) (ω : ι → ℝ) (c : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ (computable_with_exp_bound K dep)) where
  F k := coeffwise_valuation_add_subgroup p K dep σ ω (c * k)
  one := coeffwise_valuation_membership_iff.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_in_valuation_ring (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine coeffwise_valuation_membership_iff.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := norm_set_mul (coeffwise_valuation_membership_iff.1 hP b.1) (coeffwise_valuation_membership_iff.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def filtered_ring_witt_coeff (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound R dep) where
  F k := (weight_eq_submodule p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact constant_in_valuation_module 1 1
  mul := by
    intro x y P Q hP hQ
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_4 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : computable_with_exp_bound R dep} :
    P ∈ (filtered_ring_witt_coeff p R dep c).F k ↔ P ∈ weight_eq_submodule p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end w_section_2

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem filtration_bound_uniform_weight (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_mvar_coeff p K dep (tree_node_tree_pullback_submodule fun _ : κ => N) ω c) 0 m (teichm_ller_lift p (fun _ : κ => N) (computable_with_exp_bound K dep) i) := by
  intro k _
  refine coeffwise_valuation_membership_iff.2 fun a => ?_
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs
  · simpa using monomial_coeff_in_valuation_ring (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (tree_node_tree_pullback_submodule fun _ : κ => N) (computable_with_exp_bound K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem filtration_bound_level_one [Nontrivial K] (N m : ℕ) (i : κ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_witt_coeff p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (teichm_ller_lift p (fun _ : κ => N) K i) := by
  intro k _
  rw [filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded]
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · have e : adjugate_times_eval (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [adjugate_times_eval]; push_cast; ring
    rw [← e]
    exact variable_in_valuation_module _
  · exact zero_mem _

theorem filtration_bound_witt_map {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_witt_coeff p R dep c) 0 m (WittVector.map (C : R →+* computable_with_exp_bound R dep) Z) := by
  intro k _
  rw [filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded, WittVector.map_coeff]
  simpa using constant_in_valuation_module (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem filtration_bound_witt_coeff_hypothesis (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (local_chart_data_theta_series_lie_algebra K (m + 1) ι))
    (morphism_evaluation_at_points : ∀ k < m + 1, Z.coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_mvar_coeff p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : local_chart_data_theta_series_lie_algebra K (m + 1) ι →+* MvPolynomial σ (local_chart_data_theta_series_lie_algebra K (m + 1) ι)) Z) := by
  intro k hk
  refine coeffwise_valuation_membership_iff.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact morphism_evaluation_at_points k (by omega)
  · exact zero_mem _

theorem eval_filtration_multiplicative_bound {n : ℕ} (r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : computable_with_exp_bound (local_chart_data_theta_series_lie_algebra K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ weight_eq_submodule p (fun _ : κ => n) (local_chart_data_theta_series_lie_algebra K n ι) 1 w) :
    MvPolynomial.eval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      eigenform_submodule_witt_vector_valuation_filtration_3 p K n w r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_valuation_set_iff_val_eq.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_valuation_set_iff_val_eq.1 h2 a ha
  · show MvPolynomial.aeval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem coeff_product_eval_identity {m : ℕ} (r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra K (m + 1) ι)) (i : κ) (Z : WittVector p (local_chart_data_theta_series_lie_algebra K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((teichm_ller_lift p (fun _ : κ => m + 1) (local_chart_data_theta_series_lie_algebra K (m + 1) ι) i *
        WittVector.map (C : local_chart_data_theta_series_lie_algebra K (m + 1) ι →+* computable_with_exp_bound (local_chart_data_theta_series_lie_algebra K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have morphism_evaluation_at_points : WittVector.map (MvPolynomial.eval fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : local_chart_data_theta_series_lie_algebra K (m + 1) ι →+* computable_with_exp_bound (local_chart_data_theta_series_lie_algebra K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (teichm_ller_lift p (fun _ : κ => m + 1) (local_chart_data_theta_series_lie_algebra K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : computable_with_exp_bound (local_chart_data_theta_series_lie_algebra K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1)).symm
  rw [morphism_evaluation_at_points]
  refine valuation_weight_filtration.witt_truncate_eq_iff.1 ?_ j hj
  rw [map_mul, map_mul, valuation_weight_filtration.witt_truncate_eq_iff.2 hY]

end Evaluation

theorem scalar_mult_coefficient_bound_main : scalar_mult_coefficient_bound := by
  intro p _ K _ _ n ι κ r i Z ω γ morphism_evaluation_at_points j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (filtration_bound_uniform_weight (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (filtration_bound_witt_coeff_hypothesis m (tree_node_tree_pullback_submodule fun _ : κ => m + 1) ω γ Z morphism_evaluation_at_points) j hj'
  have h2 := (filtration_bound_level_one (p := p) (K := local_chart_data_theta_series_lie_algebra K (m + 1) ι) (m + 1) m i).mul
    (filtration_bound_witt_map (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [coeff_product_eval_identity r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [filtered_ring_witt_mem_iff_witt_vector_filtration_and_weighted_graded, e2] at h2
  have h_coeff_eq_13 := coeffwise_valuation_membership_iff.1 h1
  rw [e1] at h_coeff_eq_13
  exact eval_filtration_multiplicative_bound r ω _ _ _ h_coeff_eq_13 h2

end bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring
