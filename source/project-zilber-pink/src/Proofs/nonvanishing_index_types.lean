import Proofs.directional_derivative_aeval

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main.directional_derivations
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : system_data (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev non_exceptional_indices : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev nonvanishing_indices : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (nonvanishing_indices a ξ) := Fintype.ofFinite _

abbrev diophantine_approximation_bounds : Type := non_exceptional_indices 𝓛 ⊕ (Unit ⊕ nonvanishing_indices a ξ)

abbrev matrix_full_rank : ℕ := Fintype.card (diophantine_approximation_bounds 𝓛 a ξ)

def combined_index_equiv_fin : Fin (matrix_full_rank 𝓛 a ξ) ≃ diophantine_approximation_bounds 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev separating_tuple : Type := Fin 𝓛.s ⊕ Fin (matrix_full_rank 𝓛 a ξ)

variable {𝓛} in
def exceptional_index_preimage {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

variable {𝓛} in
theorem exceptional_index_left_inverse {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (exceptional_index_preimage h) = l :=
  (Finset.mem_map.1 h).choose_spec.2

theorem e_image_in_sigma_algebra (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e := Finset.mem_map_of_mem _ (Finset.mem_univ j)

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

theorem a_plus_shift_nonzero (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]

theorem shift_natAbs_le_one_lifted_polynomial_coefficient_bounds (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

def new_var_X (δ : diophantine_approximation_bounds 𝓛 a ξ) : MvPolynomial (separating_tuple 𝓛 a ξ) ℤ := X (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm δ))

def submodule_finite_support_basis (l : Fin d) : MvPolynomial (separating_tuple 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (exceptional_index_preimage h)) else new_var_X 𝓛 a ξ (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem inverse_of_embedding_lifted_polynomial_coefficient_bounds (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : exceptional_index_preimage h = j :=
  𝓛.e.injective (exceptional_index_left_inverse h)

theorem substitution_poly_at_embedding (j : Fin 𝓛.s) : submodule_finite_support_basis 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [submodule_finite_support_basis, e_image_in_sigma_algebra, ↓reduceDIte, inverse_of_embedding_lifted_polynomial_coefficient_bounds]

theorem substitution_poly_non_image (u : non_exceptional_indices 𝓛) : submodule_finite_support_basis 𝓛 a ξ u.1 = new_var_X 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [submodule_finite_support_basis, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ separating_tuple 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (submodule_finite_support_basis 𝓛 a ξ l)) P

def rho_def : diophantine_approximation_bounds 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ separating_tuple 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (new_var_X 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (new_var_X 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ (rename .inr (ξ z.1))

def new_structure_instance : system_data (Fin 𝓛.s) (matrix_full_rank 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => rho_def 𝓛 a ξ (combined_index_equiv_fin 𝓛 a ξ j)

def evaluation_map_lifted_polynomial_coefficient_bounds : diophantine_approximation_bounds 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)

def pointwise_algebraic_independence_and_height_bound : separating_tuple 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => evaluation_map_lifted_polynomial_coefficient_bounds 𝓛 a ξ (combined_index_equiv_fin 𝓛 a ξ j)

def matrix_row_map (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : diophantine_approximation_bounds 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l

def transformed_matrix (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (separating_tuple 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => matrix_row_map 𝓛 a ξ v i (combined_index_equiv_fin 𝓛 a ξ j)

theorem aeval_of_delta_equals_target (δ : diophantine_approximation_bounds 𝓛 a ξ) : aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (new_var_X 𝓛 a ξ δ) = evaluation_map_lifted_polynomial_coefficient_bounds 𝓛 a ξ δ := by
  simp [new_var_X, pointwise_algebraic_independence_and_height_bound]

theorem aeval_of_basis_element_gives_coefficient (l : Fin d) : aeval (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (submodule_finite_support_basis 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [submodule_finite_support_basis, h, ↓reduceDIte]
    simp [pointwise_algebraic_independence_and_height_bound, exceptional_index_left_inverse h]
  · rw [substitution_poly_non_image 𝓛 a ξ ⟨l, h⟩, map_sub, aeval_of_delta_equals_target]
    simp [evaluation_map_lifted_polynomial_coefficient_bounds]

theorem aeval_sum_elim_compatibility (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (submodule_finite_support_basis 𝓛 a ξ l)) m : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact aeval_of_basis_element_gives_coefficient 𝓛 a ξ l

theorem eval_rename_inl_hensel_lift_main_2 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    eval_at_derivation c (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (lift 𝓛 a ξ P) = eval_at_derivation c a P := by
  rw [aeval_split_sum_elim, aeval_split_sum_elim, lift, aeval_composition_law_directional_derivative_aeval, aeval_sum_elim_compatibility]

variable {𝓛 a}

theorem lifted_delta_maps_to_zero (c : 𝓛.γ → k) (hS : full_solution_conditions 𝓛 c a) (δ : diophantine_approximation_bounds 𝓛 a ξ) :
    eval_at_derivation c (pointwise_algebraic_independence_and_height_bound 𝓛 a ξ) (rho_def 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [rho_def, eval_rename_inl_hensel_lift_main_2, ← subst_aeval_commute_kappa_nonzero_coefficient_bounds]
    exact hS.1 u.1 u.2
  · simp [rho_def, aeval_split_sum_elim, aeval_rename, aeval_of_delta_equals_target, evaluation_map_lifted_polynomial_coefficient_bounds]
  · rw [rho_def, map_sub, eval_rename_inl_hensel_lift_main_2, aeval_split_sum_elim, aeval_split_sum_elim, aeval_rename, aeval_rename]
    simp [Function.comp_def, aeval_of_delta_equals_target, evaluation_map_lifted_polynomial_coefficient_bounds]

theorem nonvanishing_of_nonzero_coefficients (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : separating_tuple 𝓛 a ξ) : pointwise_algebraic_independence_and_height_bound 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [pointwise_algebraic_independence_and_height_bound, Sum.elim_inr]
    rcases combined_index_equiv_fin 𝓛 a ξ j with u | _ | z
    · exact a_plus_shift_nonzero a u.1
    · exact one_ne_zero
    · exact z.2

end bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
