module

public import Proofs.frobenius_det_vanishing

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open Matrix

variable {g n n' r : ℕ} {ι B S R K J L A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K}
  (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)

private theorem mu_update_as_matrix_det (u : Fin g → L → A) (a : Fin g) (v : L → A) :
    μ.submatrix_deletion y β γ (Function.update u a v) =
      (updateCol (Matrix.of fun i j : Fin g ⊕ Fin r =>
        Sum.elim u (fun b => μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func (β b)))) j (γ i))
        (Sum.inl a) fun i => v (γ i)).det := by
  rw [geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.submatrix_deletion]
  congr 1
  ext i (b | b)
  · by_cases h : b = a
    · subst h
      rw [updateCol_self, of_apply, Sum.elim_inl, Function.update_self]
    · rw [updateCol_ne (Sum.inl_injective.ne h), of_apply, of_apply, Sum.elim_inl, Sum.elim_inl,
        Function.update_of_ne h]
  · rw [updateCol_ne Sum.inr_ne_inl, of_apply, of_apply, Sum.elim_inr, Sum.elim_inr]

private theorem mu_update_in_span_vanishes (h_homogeneous_in_set : submatrix_det_zero_implies_det_zero_descent_data_frobenius_lifting_2) (hr : μ.matrix_column_space r)
    (u : Fin g → L → A) (a : Fin g) (z : 𝒟.degree_submodule n) :
    μ.submatrix_deletion y β γ (Function.update u a (μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules z))) = 0 := by
  let e : Fin (r + 1) ↪ Fin g ⊕ Fin r :=
    ⟨Fin.cons (Sum.inl a) Sum.inr, Fin.cons_injective_iff.2 ⟨by simp, Sum.inr_injective⟩⟩
  rw [geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.submatrix_deletion]
  refine h_homogeneous_in_set A _ _ e _ fun ρ => ?_
  have h : ((Matrix.of fun i j : Fin g ⊕ Fin r =>
      Sum.elim (Function.update u a (μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules z)))
        (fun b => μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func (β b)))) j (γ i)).submatrix ρ e) =
      y.mapMatrix (Matrix.of fun i k => μ.form (γ (ρ i))
        (𝒟.derivation_map_descent_data_morphisms_pole_submodules ((Fin.cons z fun b => μ.func (β b) : Fin (r + 1) → 𝒟.degree_submodule n) k))) := by
    ext i k
    cases k using Fin.cases <;>
      simp only [e, submatrix_apply, of_apply, RingHom.mapMatrix_apply, map_apply,
        Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ, Sum.elim_inl, Sum.elim_inr,
        Function.update_self, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.eval_variable_type]
  rw [h, ← RingHom.map_det, hr, map_zero]

private theorem mu_update_span_vanishes (h_homogeneous_in_set : submatrix_det_zero_implies_det_zero_descent_data_frobenius_lifting_2) (hr : μ.matrix_column_space r)
    (u : Fin g → L → A) (a : Fin g) {v : L → A}
    (boolean_component_weight : v ∈ Submodule.span A (Set.range fun z => μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules z))) :
    μ.submatrix_deletion y β γ (Function.update u a v) = 0 := by
  induction boolean_component_weight using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact mu_update_in_span_vanishes μ y β γ h_homogeneous_in_set hr u a z
  | zero =>
    rw [mu_update_as_matrix_det]
    exact det_eq_zero_of_column_eq_zero (Sum.inl a) fun i => by simp
  | add x x' _ _ hx hx' =>
    rw [mu_update_as_matrix_det] at hx hx' ⊢
    rw [show (fun i => (x + x') (γ i)) = (fun i => x (γ i)) + fun i => x' (γ i) from rfl,
      det_updateCol_add, hx, hx', add_zero]
  | smul c x _ hx =>
    rw [mu_update_as_matrix_det] at hx ⊢
    rw [show (fun i => (c • x) (γ i)) = c • fun i => x (γ i) from rfl, det_updateCol_smul, hx,
      mul_zero]

private theorem mu_update_span_invariant (h_homogeneous_in_set : submatrix_det_zero_implies_det_zero_descent_data_frobenius_lifting_2) (hr : μ.matrix_column_space r)
    (u : Fin g → L → A) (a : Fin g) {v : L → A}
    (boolean_component_weight : v - u a ∈ Submodule.span A (Set.range fun z => μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules z))) :
    μ.submatrix_deletion y β γ (Function.update u a v) = μ.submatrix_deletion y β γ u := by
  have h := mu_update_span_vanishes μ y β γ h_homogeneous_in_set hr u a boolean_component_weight
  conv_rhs => rw [← Function.update_eq_self a u]
  simp only [mu_update_as_matrix_det] at h ⊢
  rw [show (fun i => v (γ i)) = (fun i => u a (γ i)) + fun i => (v - u a) (γ i) by ext; simp,
    det_updateCol_add, h, add_zero]

theorem mu_main_submatrix_well_definedness : submatrix_implies_well_defined := by
  intro h_homogeneous_in_set g n n' r ι B S R K J L A _ _ _ _ _ _ _ 𝒟 μ y β γ u u' hr hu
  have key : ∀ s : Finset (Fin g),
      μ.submatrix_deletion y β γ (fun a => if a ∈ s then u' a else u a) = μ.submatrix_deletion y β γ u := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h : (fun a => if a ∈ insert i s then u' a else u a) =
          Function.update (fun a => if a ∈ s then u' a else u a) i (u' i) := by
        ext b : 1
        by_cases hb : b = i
        · subst hb; simp
        · simp [hb]
      rw [h, mu_update_span_invariant μ y β γ h_homogeneous_in_set hr _ i, ih]
      simpa [hi] using Submodule.neg_mem _ (hu i)
  simpa using (key Finset.univ).symm

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
