import Proofs.witt_vector_filtration_bounds_2

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section w_section

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

private theorem constant_in_weight_zero_witt_vector_filtered_ring (ω : ι → ℝ) (x : K) : (C x : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω 0 :=
  mem_valuation_set_iff_val_eq.2 fun a ha => by
    rw [constant_polynomial_support ha]
    simp [field_extension_degree]

private theorem variable_in_weight_one_witt_vector_filtered_ring [Nontrivial K] (v : tree_node_tree_pullback_submodule dep) :
    (X v : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K 1 (monomial_weight p v) :=
  mem_valuation_set_iff_val_eq.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [field_extension_degree, Finsupp.weight_single]

private theorem mv_poly_coeff_in_weight_zero {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (computable_with_exp_bound K dep)).coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_in_filtered_module_at_zero le_rfl
  · exact zero_mem _

variable (p K dep) in
private def coefficientwise_weight_subgroup (σ : Type) (ω : ι → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ (computable_with_exp_bound K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω t}
  add_mem' hP hQ a := by simpa using add_mem (hP a) (hQ a)
  zero_mem' a := by simp
  neg_mem' hP a := by simpa using neg_mem (hP a)

omit [Fact p.Prime] in
private theorem coefficientwise_weight_iff {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (computable_with_exp_bound K dep)} :
    P ∈ coefficientwise_weight_subgroup p K dep σ ω t ↔ ∀ a, P.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω t := Iff.rfl

variable (p K dep) in
private def filtered_ring_mvpoly (σ : Type) (ω : ι → ℝ) (c : ℝ) :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ (computable_with_exp_bound K dep)) where
  F k := coefficientwise_weight_subgroup p K dep σ ω (c * k)
  one := coefficientwise_weight_iff.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_in_filtered_module_at_zero (p := p) (K := K) (dep := dep) (ω := ω) le_rfl
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine coefficientwise_weight_iff.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (coefficientwise_weight_iff.1 hP b.1) (coefficientwise_weight_iff.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
private def filtered_ring_witt (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound R dep) where
  F k := (weight_eq_submodule p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact constant_in_weight_zero_witt_vector_filtered_ring 1 1
  mul hP hQ := by
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_4 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rwa [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]

private theorem filtered_ring_witt_mem_iff_witt_vector_filtered_ring {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : computable_with_exp_bound R dep} :
    P ∈ (filtered_ring_witt p R dep c).F k ↔ P ∈ weight_eq_submodule p dep R 1 (c * k) :=
  Submodule.mem_toAddSubgroup _

end w_section

section Universal

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

private theorem filtered_ring_degree_bound (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_mvpoly p K dep (tree_node_tree_pullback_submodule fun _ : κ => N) ω c) 0 m
      (teichm_ller_lift p (fun _ : κ => N) (computable_with_exp_bound K dep) i) := by
  classical
  intro k _
  refine coefficientwise_weight_iff.2 fun a => ?_
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs
  · simpa using mv_poly_coeff_in_weight_zero (p := p) (K := K) (dep := dep) ω _ a
  · simp

private theorem witt_vector_coeff_bound_const [Nontrivial K] (N m : ℕ) (i : κ) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_witt p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
      (teichm_ller_lift p (fun _ : κ => N) K i) := by
  intro k _
  rw [filtered_ring_witt_mem_iff_witt_vector_filtered_ring]
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · have e : monomial_weight (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [monomial_weight]
      push_cast
      ring
    rw [← e]
    exact variable_in_weight_one_witt_vector_filtered_ring _
  · exact zero_mem _

private theorem witt_vector_coeff_bound_dep {R : Type} [CommRing R] (m : ℕ) (c : ℝ)
    (Z : WittVector p R) :
    valuation_weight_filtration.coeff_in_filter_scaled (filtered_ring_witt p R dep c) 0 m (WittVector.map (C : R →+* computable_with_exp_bound R dep) Z) := by
  intro k _
  rw [filtered_ring_witt_mem_iff_witt_vector_filtered_ring, WittVector.map_coeff]
  simpa using constant_in_weight_zero_witt_vector_filtered_ring (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

private theorem witt_vector_coeff_bound_multivariate (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (number_field_height_closure.witt_polynomial_ring K (m + 1) ι))
    (morphism_evaluation_at_points : ∀ k < m + 1, Z.coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    valuation_weight_filtration.coeff_in_filter_scaled
      (filtered_ring_mvpoly p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : number_field_height_closure.witt_polynomial_ring K (m + 1) ι →+* MvPolynomial σ
          (number_field_height_closure.witt_polynomial_ring K (m + 1) ι)) Z) := by
  classical
  intro k hk
  refine coefficientwise_weight_iff.2 fun a => ?_
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · convert morphism_evaluation_at_points k (by omega) using 2
    push_cast
    ring
  · exact zero_mem _

private theorem eval_poly_in_ideal {n : ℕ} (r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n ι))
    (ω : ι → ℝ) (w γ : ℝ) (P : computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K n ι) fun _ : κ => n)
    (h1 : ∀ a, P.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ)
    (h2 : P ∈ weight_eq_submodule p (fun _ : κ => n) (number_field_height_closure.witt_polynomial_ring K n ι) 1 w) :
    MvPolynomial.eval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      evaluation_image_submodule p K n w r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_valuation_set_iff_val_eq.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_valuation_set_iff_val_eq.1 h2 a ha
  · change MvPolynomial.aeval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
      (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem coeff_mul_witt_vector_eval {m : ℕ} (r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K (m + 1) ι)) (i : κ)
    (Z : WittVector p (number_field_height_closure.witt_polynomial_ring K (m + 1) ι)) {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j =
      MvPolynomial.eval (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
        ((teichm_ller_lift p (fun _ : κ => m + 1) (number_field_height_closure.witt_polynomial_ring K (m + 1) ι) i *
          WittVector.map (C : number_field_height_closure.witt_polynomial_ring K (m + 1) ι →+*
            computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  set e := MvPolynomial.eval fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2
  rw [← WittVector.map_coeff, map_mul]
  have morphism_evaluation_at_points : WittVector.map e (WittVector.map C Z) = Z := by
    ext k
    simp [e, WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k =
      (WittVector.map e
        (teichm_ller_lift p (fun _ : κ => m + 1) (number_field_height_closure.witt_polynomial_ring K (m + 1) ι) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    change (r i).coeff k = e (if h : k < m + 1 then
      (X (⟨(i, k), h⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) :
        computable_with_exp_bound (number_field_height_closure.witt_polynomial_ring K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1)).symm
  rw [morphism_evaluation_at_points]
  refine valuation_weight_filtration.witt_truncate_eq_iff.1 ?_ j hj
  rw [map_mul, map_mul, valuation_weight_filtration.witt_truncate_eq_iff.2 hY]

end Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

omit [CharP K p] in
theorem coeff_mul_witt_vector_ideal_bound {ι κ : Type}
    (r : witt_vector_family p κ (number_field_height_closure.witt_polynomial_ring K n ι)) (i : κ)
    {Z : WittVector p (number_field_height_closure.witt_polynomial_ring K n ι)} {ω : ι → ℝ} {γ : ℝ}
    (morphism_evaluation_at_points : ∀ j < n, Z.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (r i * Z).coeff j ∈ evaluation_image_submodule p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (filtered_ring_degree_bound (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1)
    m ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (witt_vector_coeff_bound_multivariate m (tree_node_tree_pullback_submodule fun _ : κ => m + 1) ω γ Z morphism_evaluation_at_points) j hj'
  have h2 := (witt_vector_coeff_bound_const (p := p) (K := number_field_height_closure.witt_polynomial_ring K (m + 1) ι)
      (m + 1) m i).mul
    (witt_vector_coeff_bound_dep (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z)
    j hj'
  rw [coeff_mul_witt_vector_eval r i Z hj']
  refine eval_poly_in_ideal r ω _ _ _ (fun a => ?_) ?_
  · convert coefficientwise_weight_iff.1 h1 a using 2
    push_cast
    ring
  · convert filtered_ring_witt_mem_iff_witt_vector_filtered_ring.1 h2 using 2
    push_cast
    ring

theorem coeff_rational_function_ideal_bound {α β : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) {j : ℕ}
    (hj : j < n) :
    (num_den_witt_vector p K n den num (.inr l)).coeff j ∈
      evaluation_image_submodule p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (number_field_height_closure.witt_poly_element p K n den num)
          *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hD : ∀ j < n, (witt_vector_of_denominator p K n (β := β) den).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := fun j hj => by
    simpa using denominator_coeff_bound (n := n) (β := β) den (τ := 1) hden zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) hj
  exact coeff_mul_witt_vector_ideal_bound _ _
    (fun j hj => neg_trunc_coeff_bound hD hj) hj

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
