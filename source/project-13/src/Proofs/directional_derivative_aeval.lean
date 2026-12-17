import Proofs.etale_point_height_bound

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.directional_derivations
open MvPolynomial bounded_height_framework.V
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

variable {k : Type} [CommRing k]

theorem aeval_split_sum_elim {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_split_vars_hom c x P = aeval (Sum.elim c x) P := by
  rw [eval_split_vars_hom, aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_composition_law_directional_derivative_aeval {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem pderiv_commutes_with_aeval_linear {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m,
        aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section interval_difference_bound
variable {γ ι : Type} [Fintype ι]

def directional_derivative_eval_directional_derivative_aeval (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, eval_split_vars_hom c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem directional_derivative_sub_directional_derivative_aeval (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    directional_derivative_eval_directional_derivative_aeval c x w (P - Q) = directional_derivative_eval_directional_derivative_aeval c x w P - directional_derivative_eval_directional_derivative_aeval c x w Q := by
  simp [directional_derivative_eval_directional_derivative_aeval, sub_mul, Finset.sum_sub_distrib]

theorem directional_derivative_one : directional_derivative_eval_directional_derivative_aeval c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [directional_derivative_eval_directional_derivative_aeval]

theorem directional_derivative_gamma_variable (g : γ) : directional_derivative_eval_directional_derivative_aeval c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [directional_derivative_eval_directional_derivative_aeval, pderiv_X]

theorem rename_inr [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    directional_derivative_eval_directional_derivative_aeval c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l,
        aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, aeval_split_sum_elim, aeval_rename]
  rfl

theorem aeval_expansion_directional_derivative_aeval {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    directional_derivative_eval_directional_derivative_aeval c x w (aeval Φ P) = ∑ m, aeval (fun n => eval_split_vars_hom c x (Φ n))
        (pderiv m P) * directional_derivative_eval_directional_derivative_aeval c x w (Φ m) := by
  simp only [directional_derivative_eval_directional_derivative_aeval, pderiv_commutes_with_aeval_linear, map_sum, map_mul, aeval_split_sum_elim, aeval_composition_law_directional_derivative_aeval,
      Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end interval_difference_bound

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem aeval_subst_composition (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) =
    eval_split_vars_hom c x P := by
  rw [subst, aeval_split_sum_elim]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem pderiv_subst_commute_jacobian_degree_bounds [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr,
          smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end bounded_height_framework.field_jacobian_criterion_main.directional_derivations

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main.directional_derivations
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : system_data (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev non_exceptional_indices : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}

abbrev nonvanishing_indices : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (nonvanishing_indices a ξ) := Fintype.ofFinite _

abbrev diophantine_approximation_bounds : Type := non_exceptional_indices 𝓛 ⊕ (Unit ⊕ nonvanishing_indices a ξ)

abbrev objective_function : ℕ := Fintype.card (diophantine_approximation_bounds 𝓛 a ξ)

def combined_index_equiv_fin : Fin (objective_function 𝓛 a ξ) ≃ diophantine_approximation_bounds 𝓛 a ξ := (Fintype.equivFin _).symm

abbrev represents : Type := Fin 𝓛.s ⊕ Fin (objective_function 𝓛 a ξ)

variable {𝓛} in
def exceptional_index_preimage {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose

variable {𝓛} in
theorem exceptional_index_left_inverse {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (exceptional_index_preimage h) = l :=
  (Finset.mem_map.1 h).choose_spec.2

theorem embedding_in_univ_map (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e :=
  Finset.mem_map_of_mem _ (Finset.mem_univ j)

def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0

theorem a_plus_shift_nonzero (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]

theorem shift_natAbs_le_one_lifted_polynomial_coefficient_bounds (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

def new_var_X (δ : diophantine_approximation_bounds 𝓛 a ξ) : MvPolynomial (represents 𝓛 a ξ) ℤ := X (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm δ))

def single_entry_row (l : Fin d) : MvPolynomial (represents 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (exceptional_index_preimage h)) else new_var_X 𝓛 a ξ
      (.inl ⟨l, h⟩) - C (shift a l)

omit [Field k] in
theorem inverse_of_embedding_lifted_polynomial_coefficient_bounds (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : exceptional_index_preimage h = j :=
  𝓛.e.injective (exceptional_index_left_inverse h)

theorem substitution_poly_at_embedding (j : Fin 𝓛.s) : single_entry_row 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [single_entry_row, embedding_in_univ_map, ↓reduceDIte, inverse_of_embedding_lifted_polynomial_coefficient_bounds]

theorem ghost_component_shift_decomp (u : non_exceptional_indices 𝓛) : single_entry_row 𝓛 a ξ u.1 =
    new_var_X 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [single_entry_row, u.2, ↓reduceDIte]

def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ represents 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (single_entry_row 𝓛 a ξ l)) P

def jacobian_like_matrix : diophantine_approximation_bounds 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ represents 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (new_var_X 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (new_var_X 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ
                       (rename .inr (ξ z.1))

def new_structure_instance : system_data (Fin 𝓛.s) (objective_function 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => jacobian_like_matrix 𝓛 a ξ (combined_index_equiv_fin 𝓛 a ξ j)

def evaluation_map_lifted_polynomial_coefficient_bounds : diophantine_approximation_bounds 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)

def lift_to_away_den : represents 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => evaluation_map_lifted_polynomial_coefficient_bounds 𝓛 a ξ (combined_index_equiv_fin 𝓛 a ξ j)

def matrix_row_map (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : diophantine_approximation_bounds 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l

def transformed_matrix (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (represents 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => matrix_row_map 𝓛 a ξ v i (combined_index_equiv_fin 𝓛 a ξ j)

theorem ghost_polynomial_eval_identity (δ : diophantine_approximation_bounds 𝓛 a ξ) : aeval (lift_to_away_den 𝓛 a ξ) (new_var_X 𝓛 a ξ δ) =
    evaluation_map_lifted_polynomial_coefficient_bounds 𝓛 a ξ δ := by
  simp [new_var_X, lift_to_away_den]

theorem aeval_of_basis_element_gives_coefficient (l : Fin d) : aeval (lift_to_away_den 𝓛 a ξ) (single_entry_row 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [single_entry_row, h, ↓reduceDIte]
    simp [lift_to_away_den, exceptional_index_left_inverse h]
  · rw [ghost_component_shift_decomp 𝓛 a ξ ⟨l, h⟩, map_sub, ghost_polynomial_eval_identity]
    simp [evaluation_map_lifted_polynomial_coefficient_bounds]

theorem ghost_eval_sum_elim_compat (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (lift_to_away_den 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (single_entry_row 𝓛 a ξ l)) m :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact aeval_of_basis_element_gives_coefficient 𝓛 a ξ l

theorem eval_rename_inl_hensel_lift_main_2 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    eval_split_vars_hom c (lift_to_away_den 𝓛 a ξ) (lift 𝓛 a ξ P) = eval_split_vars_hom c a P := by
  rw [aeval_split_sum_elim, aeval_split_sum_elim, lift, aeval_composition_law_directional_derivative_aeval, ghost_eval_sum_elim_compat]

variable {𝓛 a}

theorem lifted_delta_maps_to_zero (c : 𝓛.γ → k) (hS : nonvanishing_jacobian_on_embedding 𝓛 c a) (δ : diophantine_approximation_bounds 𝓛 a ξ) :
    eval_split_vars_hom c (lift_to_away_den 𝓛 a ξ) (jacobian_like_matrix 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [jacobian_like_matrix, eval_rename_inl_hensel_lift_main_2, ← aeval_subst_composition]
    exact hS.1 u.1 u.2
  · simp [jacobian_like_matrix, aeval_split_sum_elim, aeval_rename, ghost_polynomial_eval_identity, evaluation_map_lifted_polynomial_coefficient_bounds]
  · rw [jacobian_like_matrix, map_sub, eval_rename_inl_hensel_lift_main_2, aeval_split_sum_elim, aeval_split_sum_elim, aeval_rename, aeval_rename]
    simp [Function.comp_def, ghost_polynomial_eval_identity, evaluation_map_lifted_polynomial_coefficient_bounds]

theorem nonvanishing_of_nonzero_coefficients (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : represents 𝓛 a ξ) : lift_to_away_den 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [lift_to_away_den, Sum.elim_inr]
    rcases combined_index_equiv_fin 𝓛 a ξ j with u | _ | z
    · exact a_plus_shift_nonzero a u.1
    · exact one_ne_zero
    · exact z.2

end bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds

end
