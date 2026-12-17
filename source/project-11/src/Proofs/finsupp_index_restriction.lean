import Proofs.witt_vector_eval
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Split
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

private def filter_out_j1_j2 (α : grid_index_type fun _ : Fin N => m + 1) : grid_index_type fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def restrict_to_two_indices (α : grid_index_type fun _ : Fin N => m + 1) : grid_index_type fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (reindex_to_two_vars m j₁ j₂ w)

variable {m j₁ j₂}

private theorem restrict_to_two_indices_eval (α : grid_index_type fun _ : Fin N => m + 1) (w : tree_node_tree_pullback_submodule fun _ : Fin 2 => m + 1) :
    restrict_to_two_indices m j₁ j₂ α w = α (reindex_to_two_vars m j₁ j₂ w) := rfl

private theorem restrict_to_two_indices_additive (α β : grid_index_type fun _ : Fin N => m + 1) :
    restrict_to_two_indices m j₁ j₂ (α + β) = restrict_to_two_indices m j₁ j₂ α + restrict_to_two_indices m j₁ j₂ β := by
  ext w
  simp only [restrict_to_two_indices_eval, Finsupp.coe_add, Pi.add_apply]

private theorem restrict_to_two_indices_zero : restrict_to_two_indices m j₁ j₂ (0 : grid_index_type fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [restrict_to_two_indices_eval, Finsupp.coe_zero, Pi.zero_apply]

private theorem filter_out_j1_j2_additive (α β : grid_index_type fun _ : Fin N => m + 1) :
    filter_out_j1_j2 m j₁ j₂ (α + β) = filter_out_j1_j2 m j₁ j₂ α + filter_out_j1_j2 m j₁ j₂ β := by
  unfold filter_out_j1_j2
  exact Finsupp.filter_add

private theorem filter_out_j1_j2_zero : filter_out_j1_j2 m j₁ j₂ (0 : grid_index_type fun _ : Fin N => m + 1) = 0 := by
  unfold filter_out_j1_j2
  exact Finsupp.filter_zero _

private theorem embedding_at_j1_inverse (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    reindex_to_two_vars m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [reindex_to_two_vars, h]) rfl)

private theorem embedding_at_j2_inverse (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    reindex_to_two_vars m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [reindex_to_two_vars, h]) rfl)

private theorem embedding_image_is_j1_or_j2 (w : tree_node_tree_pullback_submodule fun _ : Fin 2 => m + 1) :
    (reindex_to_two_vars m j₁ j₂ w).1.1 = j₁ ∨ (reindex_to_two_vars m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [reindex_to_two_vars]
  · right; simp [reindex_to_two_vars]

private theorem injective_of_distinct_indices (h12 : j₁ ≠ j₂) : Function.Injective (reindex_to_two_vars m j₁
    j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem single_finsupp_reindex (h12 : j₁ ≠ j₂) (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (h : v.1.1
    = j₁) (k : ℕ) :
    restrict_to_two_indices m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [restrict_to_two_indices_eval]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [embedding_at_j1_inverse v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have kernel_nonzero : reindex_to_two_vars m j₁ j₂ w ≠ v := fun e =>
      hw (injective_of_distinct_indices h12 (e.trans (embedding_at_j1_inverse v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm kernel_nonzero)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem split_map_single_at_j2 (h12 : j₁ ≠ j₂) (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (h : v.1.1
    = j₂) (k : ℕ) :
    restrict_to_two_indices m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [restrict_to_two_indices_eval]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [embedding_at_j2_inverse v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have kernel_nonzero : reindex_to_two_vars m j₁ j₂ w ≠ v := fun e =>
      hw (injective_of_distinct_indices h12 (e.trans (embedding_at_j2_inverse v h).symm))
    rw [Finsupp.single_apply, if_neg (Ne.symm kernel_nonzero)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem split_map_single_neither (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    restrict_to_two_indices m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have kernel_nonzero : reindex_to_two_vars m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact embedding_image_is_j1_or_j2 w)
  simp [restrict_to_two_indices_eval, Finsupp.single_apply, kernel_nonzero, Ne.symm kernel_nonzero]

private theorem merge_map_single_at_j1_or_j2 (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (h : v.1.1 = j₁ ∨ v.1.1 =
    j₂) (k : ℕ) :
    filter_out_j1_j2 m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold filter_out_j1_j2
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem merge_map_single_neither (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (h : ¬(v.1.1 = j₁ ∨ v.1.1
    = j₂)) (k : ℕ) :
    filter_out_j1_j2 m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold filter_out_j1_j2
  exact Finsupp.filter_single_of_pos _ h

private theorem split_merge_injective (h12 : j₁ ≠ j₂) {α β : grid_index_type fun _ : Fin N => m +
    1}
    (hi : restrict_to_two_indices m j₁ j₂ α = restrict_to_two_indices m j₁ j₂ β) (ho : filter_out_j1_j2 m j₁ j₂ α = filter_out_j1_j2 m j₁ j₂
        β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (reindex_to_two_vars m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (reindex_to_two_vars m j₁ j₂ ⟨(0, v.1.2),
      v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [embedding_at_j1_inverse v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (reindex_to_two_vars m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (reindex_to_two_vars m j₁ j₂ ⟨(1, v.1.2),
        v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [embedding_at_j2_inverse v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [filter_out_j1_j2, Finsupp.filter_apply, h1, h2] using e
end Split

private theorem monomial_zero_one_eq_one_polynomial_system_degree_bounds {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ)
    (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem monomial_add_mul {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul, mul_one]

section bounded_degree_algebraic_independence_prop
variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

private theorem variable_map_on_X (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) :
    aeval_variable_splitting_homomorphism m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [aeval_variable_splitting_homomorphism, aeval_X]

private theorem eval_split_merge_monomial (h12 : j₁ ≠ j₂) (v : tree_node_tree_pullback_submodule fun _ : Fin N => m + 1) (k : ℕ) :
    aeval_variable_splitting_homomorphism m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (restrict_to_two_indices m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (filter_out_j1_j2 m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, variable_map_on_X]
  by_cases h1 : v.1.1 = j₁
  · rw [if_pos h1, single_finsupp_reindex h12 v h1, merge_map_single_at_j1_or_j2 v (Or.inl h1),
      monomial_zero_one_eq_one_polynomial_system_degree_bounds, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [if_neg h1]
    by_cases h2 : v.1.1 = j₂
    · rw [if_pos h2, split_map_single_at_j2 h12 v h2, merge_map_single_at_j1_or_j2 v (Or.inr h2),
        monomial_zero_one_eq_one_polynomial_system_degree_bounds, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [if_neg h2, split_map_single_neither v (not_or.mpr ⟨h1, h2⟩), merge_map_single_neither v
        (not_or.mpr ⟨h1, h2⟩),
        monomial_zero_one_eq_one_polynomial_system_degree_bounds, map_one, one_mul, X_pow_eq_monomial]

private theorem variable_map_on_general_monomial (h12 : j₁ ≠ j₂) (α : grid_index_type fun _ : Fin N => m + 1) :
    aeval_variable_splitting_homomorphism m j₁ j₂ K (monomial α 1) =
      C (monomial (restrict_to_two_indices m j₁ j₂ α) 1) * monomial (filter_out_j1_j2 m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [restrict_to_two_indices_zero, filter_out_j1_j2_zero, monomial_zero_one_eq_one_polynomial_system_degree_bounds, map_one, mul_one]
  | add α β hα hβ =>
    simp only [restrict_to_two_indices_additive, filter_out_j1_j2_additive, monomial_add_mul, map_mul, hα, hβ]
    ring
  | single v k => exact eval_split_merge_monomial h12 v k

private theorem variable_map_on_monomial_with_coeff (h12 : j₁ ≠ j₂) (α : grid_index_type fun _ : Fin N => m + 1) (c : K) :
    aeval_variable_splitting_homomorphism m j₁ j₂ K (monomial α c) =
      C (monomial (restrict_to_two_indices m j₁ j₂ α) c) * monomial (filter_out_j1_j2 m j₁ j₂ α) 1 := by
  have e : (monomial α c : computable_with_exp_bound K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : aeval_variable_splitting_homomorphism m j₁ j₂ K (C c) = C (C c) := by
    simp only [aeval_variable_splitting_homomorphism, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, variable_map_on_general_monomial h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem eval_sum_split_merge (h12 : j₁ ≠ j₂) (b : grid_index_type fun _ : Fin N => m + 1) (P : computable_with_exp_bound K fun _ :
    Fin N => m + 1) :
    coefficient_extraction_via_aeval m j₁ j₂ K b P = ∑ α ∈ P.support,
      if filter_out_j1_j2 m j₁ j₂ α = b then monomial (restrict_to_two_indices m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold coefficient_extraction_via_aeval
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [variable_map_on_monomial_with_coeff h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all
end bounded_degree_algebraic_independence_prop

section Weights
variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

private theorem valuation_single_fin2 (w : tree_node_tree_pullback_submodule fun _ : Fin 2 => m + 1) (k : ℕ) :
    field_extension_degree p (1 : Fin 2 → ℝ) (Finsupp.single w k) = k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m +
                           1)) := by
  simp [field_extension_degree, monomial_weight, Finsupp.weight_single]

private theorem valuation_decomposition_height_and_lattice_definitions (h12 : j₁ ≠ j₂) (α : grid_index_type fun _ : Fin N => m + 1) :
    field_extension_degree p (1 : Fin N → ℝ) α = field_extension_degree p (1 : Fin 2 → ℝ) (restrict_to_two_indices m j₁ j₂ α) +
      (restricted_finsupp_weight m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [field_extension_degree, restricted_finsupp_weight, restrict_to_two_indices_zero]
  | add α β hα hβ =>
    simp only [field_extension_degree, restricted_finsupp_weight, restrict_to_two_indices_additive, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : field_extension_degree p (1 : Fin 2 → ℝ) (restrict_to_two_indices m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [single_finsupp_reindex h12 v h1]
        exact valuation_single_fin2 _ k
      rw [hi]
      simp [field_extension_degree, restricted_finsupp_weight, restricted_weight, monomial_weight, Finsupp.weight_single, h1] <;> ring
    · by_cases h2 : v.1.1 = j₂
      · have hi : field_extension_degree p (1 : Fin 2 → ℝ) (restrict_to_two_indices m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [split_map_single_at_j2 h12 v h2]
          exact valuation_single_fin2 _ k
        rw [hi]
        simp [field_extension_degree, restricted_finsupp_weight, restricted_weight, monomial_weight, Finsupp.weight_single, h2] <;> ring
      · rw [split_map_single_neither v (not_or.mpr ⟨h1, h2⟩)]
        simp [field_extension_degree, restricted_finsupp_weight, restricted_weight, monomial_weight, Finsupp.weight_single, h1, h2] <;> ring

private theorem invariant_under_index_map (α : grid_index_type fun _ : Fin N => m + 1) :
    restricted_finsupp_weight m j₁ j₂ p (filter_out_j1_j2 m j₁ j₂ α) = restricted_finsupp_weight m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [filter_out_j1_j2_zero]
  | add α β hα hβ =>
    simp only [restricted_finsupp_weight, filter_out_j1_j2_additive, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [merge_map_single_at_j1_or_j2 v h]
      simp [restricted_finsupp_weight, restricted_weight, Finsupp.weight_single, h]
    · rw [merge_map_single_neither v h]
end Weights

theorem variable_splitting_height_bound_polynomial_system_degree_bounds_3 : variable_splitting_height_bound_polynomial_system_degree_bounds_2 := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [eval_sum_split_merge h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold weight_eq_submodule
      rw [monomial_mem_restrictSupport]
      left
      have total_coeff_degree : field_extension_degree p (1 : Fin N → ℝ) α = γ := by
        unfold weight_eq_submodule at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [valuation_decomposition_height_and_lattice_definitions h12 α, ← invariant_under_index_map, hb] at total_coeff_degree
      show field_extension_degree p (1 : Fin 2 → ℝ) (restrict_to_two_indices m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, exists_orthogonal_nilpotent_element⟩ := P.support.exists_min_image (restricted_finsupp_weight m j₁ j₂ p) ⟨d,
        mem_support_iff.mpr hd⟩
    refine ⟨filter_out_j1_j2 m j₁ j₂ α₀, fun v boolean_component_weight => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold filter_out_j1_j2 at boolean_component_weight
      rw [Finsupp.support_filter, Finset.mem_filter] at boolean_component_weight
      exact not_or.mp boolean_component_weight.2
    · rw [invariant_under_index_map]
      exact exists_orthogonal_nilpotent_element a ha
    · have e := congrArg (fun q : computable_with_exp_bound K fun _ : Fin 2 => m + 1 => q.coeff (restrict_to_two_indices m j₁ j₂ α₀)) h0
      rw [eval_sum_split_merge h12, coeff_sum, Finset.sum_eq_single α₀, if_pos rfl, coeff_monomial,
          if_pos rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ kernel_nonzero
        split_ifs with hb
        · rw [coeff_monomial, if_neg]
          intro hi
          exact kernel_nonzero (split_merge_injective h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
