module

public import Proofs.gaussian_theta_transform_9

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

section Descent

variable {σ : Type} (K : Subfield ℂ)

private theorem linear_map_preserves_K {f : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} (hf : ∀ m, f (monomial m 1) ∈ K)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) : f P ∈ K := by
  rw [P.as_sum, map_sum]
  refine K.sum_mem fun m _ => ?_
  have : monomial m (P.coeff m) = P.coeff m • monomial m (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]
  exact K.mul_mem (hP m) (hf m)

open Classical in
private def basis_coeff {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) (x : ℂ) (β : Fin n) :
    K :=
  if hx : x ∈ W then w.repr ⟨x, hx⟩ β else 0

private theorem basis_coeff_zero {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (β : Fin n) : basis_coeff K w 0 β = 0 := by
  simp only [basis_coeff, W.zero_mem, dite_true]
  have : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
  rw [this, map_zero, Finsupp.zero_apply]

private theorem basis_reconstruction_gaussian_theta_transformations {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) {x : ℂ}
    (hx : x ∈ W) : ∑ β, (w β : ℂ) * (basis_coeff K w x β : ℂ) = x := by
  have h := congrArg (fun y : W => (y : ℂ)) (w.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [basis_coeff, hx, dite_true]
  rw [mul_comm]
  rfl

private def poly_basis_component {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, monomial m (basis_coeff K w (P.coeff m) β : ℂ)

private theorem poly_basis_component_coeff {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) (m : σ →₀ ℕ) :
    (poly_basis_component K w P β).coeff m = basis_coeff K w (P.coeff m) β := by
  classical
  rw [poly_basis_component, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, basis_coeff_zero]; rfl

private theorem poly_basis_reconstruction {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ W) :
    ∑ β, (w β : ℂ) • poly_basis_component K w P β = P := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sum]
  simp only [coeff_smul, smul_eq_mul, poly_basis_component_coeff]
  exact basis_reconstruction_gaussian_theta_transformations K w (hP m)

private theorem coefficient_restriction_preserving_nonvanishing {ι : Type}
    (ℓ : ι → (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ i m, ℓ i (monomial m 1, 0) ∈ K ∧ ℓ i (0, monomial m 1) ∈ K)
    (lam : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ) {A B : MvPolynomial σ ℂ}
    (hAB : ∀ i, ℓ i (A, B) = 0) (is_homogeneous_5 : lam (A, B) ≠ 0) :
    ∃ A' B' : MvPolynomial σ ℂ, (∀ m, A'.coeff m ∈ K) ∧ (∀ m, B'.coeff m ∈ K) ∧
      (∀ m, A'.coeff m ≠ 0 → A.coeff m ≠ 0) ∧ (∀ m, B'.coeff m ≠ 0 → B.coeff m ≠ 0) ∧
      (∀ i, ℓ i (A', B') = 0) ∧ lam (A', B') ≠ 0 := by
  classical
  let S : Finset ℂ := A.support.image A.coeff ∪ B.support.image B.coeff
  let W : Submodule K ℂ := Submodule.span K (S : Set ℂ)
  have hW : ∀ (P : MvPolynomial σ ℂ), (P = A ∨ P = B) → ∀ m, P.coeff m ∈ W := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · refine Submodule.subset_span ?_
      rcases hP with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.mp hm]; exact W.zero_mem
  let w := Module.finBasis K W
  have hind : LinearIndependent K (fun β => (w β : ℂ)) :=
    w.linearIndependent.map' W.subtype W.ker_subtype
  have hsum : ∀ f : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ,
      f (A, B) = ∑ β, (w β : ℂ) * f (poly_basis_component K w A β, poly_basis_component K w B β) := by
    intro f
    have hA := poly_basis_reconstruction K w (hW A (Or.inl rfl))
    have hB := poly_basis_reconstruction K w (hW B (Or.inr rfl))
    have : (A, B) = ∑ β, (w β : ℂ) • (poly_basis_component K w A β, poly_basis_component K w B β) := by
      ext1
      · rw [Prod.fst_sum]; simp only [Prod.smul_fst]; exact hA.symm
      · rw [Prod.snd_sum]; simp only [Prod.smul_snd]; exact hB.symm
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have coeff_single_ne_zero : ∀ (P : MvPolynomial σ ℂ) β m, (poly_basis_component K w P β).coeff m ∈ K := by
    intro P β m
    rw [poly_basis_component_coeff]
    exact (basis_coeff K w (P.coeff m) β).2
  have complex_sign_to_zmod2 : ∀ i β, ℓ i (poly_basis_component K w A β, poly_basis_component K w B β) ∈ K := by
    intro i β
    have hsplit : ℓ i (poly_basis_component K w A β, poly_basis_component K w B β) =
        (ℓ i ∘ₗ LinearMap.inl ℂ _ _) (poly_basis_component K w A β) +
          (ℓ i ∘ₗ LinearMap.inr ℂ _ _) (poly_basis_component K w B β) := by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact K.add_mem (linear_map_preserves_K K (fun m => (hℓ i m).1) (coeff_single_ne_zero A β))
      (linear_map_preserves_K K (fun m => (hℓ i m).2) (coeff_single_ne_zero B β))
  have h_solution_exists : ∀ i β, ℓ i (poly_basis_component K w A β, poly_basis_component K w B β) = 0 := by
    intro i
    have hz : ∑ β, (⟨ℓ i (poly_basis_component K w A β, poly_basis_component K w B β), complex_sign_to_zmod2 i β⟩ : K) •
        (w β : ℂ) = 0 := by
      rw [← hAB i, hsum (ℓ i)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hz
    intro β
    exact congrArg Subtype.val (h0 β)
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum lam ▸ is_homogeneous_5)
  refine ⟨poly_basis_component K w A β, poly_basis_component K w B β, coeff_single_ne_zero A β, coeff_single_ne_zero B β, ?_, ?_,
    fun i => h_solution_exists i β, right_ne_zero_of_mul hβ⟩
  · intro m hm h
    rw [poly_basis_component_coeff, h, basis_coeff_zero] at hm
    exact hm rfl
  · intro m hm h
    rw [poly_basis_component_coeff, h, basis_coeff_zero] at hm
    exact hm rfl

end Descent

theorem hypothesis_implies_main_result (h : def_gaussian_theta_transformations_2 g M) :
    coefficient_restriction_property g M := by
  intro hM τ _ I b A B d e hA hB fiber_product_construction z hz _
  obtain ⟨ι, ℓ, hℓ, hiff⟩ := h hM I b
  let lam : (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ ×
      MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (theta_function_gaussian_theta_transformations_2 M τ z)).toLinearMap ∘ₗ LinearMap.snd ℂ _ _
  have is_homogeneous_5 : ∀ P Q, lam (P, Q) = eval (theta_function_gaussian_theta_transformations_2 M τ z) Q := by
    intro P Q
    simp [lam]
  obtain ⟨A', B', a_prime, ab_second_property, h_kernel_cond_2, h_coeff_val_bound, h_solution_exists, kernel_nonzero⟩ :=
    coefficient_restriction_preserving_nonvanishing (cyclotomic_subfield M) ℓ hℓ lam ((hiff A B).mp fiber_product_construction)
      (by rw [is_homogeneous_5]; exact hz)
  refine ⟨A', B', a_prime, ab_second_property, ⟨fun m hm => hA.1 (h_kernel_cond_2 m hm), fun m hm => hA.2 (h_kernel_cond_2 m hm)⟩,
    ⟨fun m hm => hB.1 (h_coeff_val_bound m hm), fun m hm => hB.2 (h_coeff_val_bound m hm)⟩, (hiff A' B').mpr h_solution_exists, ?_⟩
  rwa [is_homogeneous_5] at kernel_nonzero


section Linear

variable {σ : Type}

private theorem sum_extension_over_support_subset (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : ∑ m ∈ P.support, P.coeff m * f m = ∑ m ∈ s, P.coeff m * f m :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private def linear_map_from_function_gaussian_theta_transformations (f : (σ →₀ ℕ) → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ m ∈ P.support, P.coeff m * f m
  map_add' P Q := by
    classical
    rw [sum_extension_over_support_subset f (P + Q) (support_add (p := P) (q := Q)),
      sum_extension_over_support_subset f P Finset.subset_union_left, sum_extension_over_support_subset f Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from by simp, add_mul]
  map_smul' r P := by
    rw [sum_extension_over_support_subset f (r • P) (support_smul (a := r) (f := P)), RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

private theorem linear_map_from_function_apply (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) :
    linear_map_from_function_gaussian_theta_transformations f P = ∑ m ∈ P.support, P.coeff m * f m := rfl

private theorem linear_map_from_function_monomial (f : (σ →₀ ℕ) → ℂ) (m : σ →₀ ℕ) :
    linear_map_from_function_gaussian_theta_transformations f (monomial m 1) = f m := by
  classical
  rw [linear_map_from_function_apply, sum_extension_over_support_subset f _ (support_monomial_subset (s := m) (a := (1 : ℂ))),
    Finset.sum_singleton]
  simp

private theorem nonvanishing_linear_map_implies_nonzero_f {f : (σ →₀ ℕ) → ℂ} {P : MvPolynomial σ ℂ}
    (h : linear_map_from_function_gaussian_theta_transformations f P ≠ 0) : ∃ m, f m ≠ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, right_ne_zero_of_mul hm⟩

private theorem eval_as_sum_over_support_gaussian_theta_transformations_3 (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_eval, smul_monomial, smul_eq_mul, mul_one]

end Linear


section combinatorial_structure_probabilistic_independence_bounds_2

private def generic_matrix_def {R : Type} [CommRing R] (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (derivation_index_type g M) R) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def generic_polynomial_def {R : Type} [CommRing R] (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (b : derivation_rank_kernel_structure g M) : MvPolynomial (derivation_index_type g M) R :=
  X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private theorem coeff_in_subfield_after_map {τ : Type} (K : Subfield ℂ) (P : MvPolynomial τ K)
    (m : τ →₀ ℕ) : (MvPolynomial.map K.subtype P).coeff m ∈ K := by
  rw [coeff_map]
  exact (P.coeff m).2

private theorem det_map_subtype_eq_det (K : Subfield ℂ) (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    MvPolynomial.map K.subtype (generic_matrix_def (R := K) I).det = (generic_matrix_def (R := ℂ) I).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [generic_matrix_def]

private theorem poly_map_subtype_eq_poly (K : Subfield ℂ) (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (b : derivation_rank_kernel_structure g M) :
    MvPolynomial.map K.subtype (generic_polynomial_def (R := K) I b) = generic_polynomial_def (R := ℂ) I b := by
  simp [generic_polynomial_def]

private theorem det_times_factorial_identity (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    eval (evaluation_map_gaussian_theta_transformations_3 M τ z) (generic_matrix_def (R := ℂ) I).det * (2 * Real.pi * Complex.I) ^ g =
      extended_jacobian_determinant M τ z I := by
  have h_two_pi_i_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have ratio_le_sum_cross : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by
    rw [Fintype.prod_option]
    simp [v]
  rw [RingHom.map_det, ← ratio_le_sum_cross, mul_comm, ← Matrix.det_mul_row]
  unfold extended_jacobian_determinant
  congr 1
  ext s t
  cases t with
  | none => simp [v, generic_matrix_def, evaluation_map_gaussian_theta_transformations_3, theta_function_gaussian_theta_transformations_2]
  | some j =>
    simp only [v, generic_matrix_def, evaluation_map_gaussian_theta_transformations_3, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Option.elim, eval_X, Sum.elim_inr, derivative_component]
    rw [mul_div_cancel₀ _ h_two_pi_i_ne_zero]

end combinatorial_structure_probabilistic_independence_bounds_2

theorem main_theorem_summability_integrality : def_gaussian_theta_transformations_3 := by
  intro g M exp_nilpotent_intertiner h_det_bound huniq hM I b
  let K := cyclotomic_subfield M
  let D : MvPolynomial (derivation_index_type g M) ℂ := (generic_matrix_def (R := ℂ) I).det
  let Y : MvPolynomial (derivation_index_type g M) ℂ := generic_polynomial_def (R := ℂ) I b
  let multi_poly_index_map : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ →ₗ[ℂ]
      MvPolynomial (derivation_index_type g M) ℂ := (rename Sum.inl).toLinearMap
  let poly_pair : (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ ×
      MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) →ₗ[ℂ]
        MvPolynomial (derivation_index_type g M) ℂ :=
    LinearMap.mulRight ℂ D ∘ₗ multi_poly_index_map ∘ₗ LinearMap.snd ℂ _ _ -
      LinearMap.mulRight ℂ Y ∘ₗ multi_poly_index_map ∘ₗ LinearMap.fst ℂ _ _
  have hQ : ∀ A B, poly_pair (A, B) = rename Sum.inl B * D - rename Sum.inl A * Y := fun _ _ => rfl
  let ℓ : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) →
      (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ ×
        MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) →ₗ[ℂ] ℂ := fun galois_representation_structure_sigma_decomposition_and_lattice =>
    linear_map_from_function_gaussian_theta_transformations (fun m => constrained_tsum_complex m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2) ∘ₗ poly_pair
  have hℓ : ∀ galois_representation_structure_sigma_decomposition_and_lattice A B, ℓ galois_representation_structure_sigma_decomposition_and_lattice (A, B) = polynomial_evaluation_via_tsum (poly_pair (A, B)) galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 := fun _ _ _ => rfl
  have h_nat_degree_bound_3 : ∀ (galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) m, linear_map_from_function_gaussian_theta_transformations (fun m => constrained_tsum_complex m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2)
      (monomial m 1) ∈ K := fun galois_representation_structure_sigma_decomposition_and_lattice m => by
    rw [linear_map_from_function_monomial]; exact (h_det_bound hM m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2).1
  refine ⟨_, ℓ, fun galois_representation_structure_sigma_decomposition_and_lattice m => ⟨?_, ?_⟩, fun A B => ?_⟩
  · show linear_map_from_function_gaussian_theta_transformations _ (poly_pair (monomial m 1, 0)) ∈ K
    have : poly_pair (monomial m 1, 0) = MvPolynomial.map K.subtype
        (-(rename Sum.inl (monomial m 1) * generic_polynomial_def (R := K) I b)) := by
      simp [hQ, Y, map_rename, poly_map_subtype_eq_poly]
    rw [this]
    exact linear_map_preserves_K K (h_nat_degree_bound_3 galois_representation_structure_sigma_decomposition_and_lattice) (coeff_in_subfield_after_map K _)
  · show linear_map_from_function_gaussian_theta_transformations _ (poly_pair (0, monomial m 1)) ∈ K
    have : poly_pair (0, monomial m 1) = MvPolynomial.map K.subtype
        (rename Sum.inl (monomial m 1) * (generic_matrix_def (R := K) I).det) := by
      simp [hQ, D, map_rename, det_map_subtype_eq_det]
    rw [this]
    exact linear_map_preserves_K K (h_nat_degree_bound_3 galois_representation_structure_sigma_decomposition_and_lattice) (coeff_in_subfield_after_map K _)
  have h_two_pi_i_ne_zero : (2 * Real.pi * Complex.I) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  have heval : ∀ τ z, eval (evaluation_map_gaussian_theta_transformations_3 M τ z) (poly_pair (A, B)) * (2 * Real.pi * Complex.I) ^ g =
      eval (theta_function_gaussian_theta_transformations_2 M τ z) B * extended_jacobian_determinant M τ z I -
        (2 * Real.pi * Complex.I) ^ g * eval (theta_function_gaussian_theta_transformations_2 M τ z) A * theta_series_zero_linear_term M τ b ^ 2 *
          theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I none) ^ (g + 1) := by
    intro τ z
    rw [← det_times_factorial_identity τ z I, hQ]
    have h_aeval_eq_15 : ∀ P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ,
        eval (evaluation_map_gaussian_theta_transformations_3 M τ z) (rename Sum.inl P) = eval (theta_function_gaussian_theta_transformations_2 M τ z) P := by
      intro P
      rw [eval_rename]
      rfl
    rw [map_sub, map_mul, map_mul, h_aeval_eq_15, h_aeval_eq_15]
    simp only [D, Y, generic_polynomial_def, map_mul, map_pow, eval_X, evaluation_map_gaussian_theta_transformations_3, Sum.elim_inl, theta_function_gaussian_theta_transformations_2,
      Sum.elim_inr]
    ring
  have h_func_eq_iff : functional_equation_condition M I b A B ↔ ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
      ∀ z : Fin g → ℂ, eval (evaluation_map_gaussian_theta_transformations_3 M τ z) (poly_pair (A, B)) = 0 := by
    refine forall_congr' fun τ => forall_congr' fun _ => forall_congr' fun z => ?_
    have hz := heval τ z
    constructor
    · intro h
      rw [h, sub_self] at hz
      exact (mul_eq_zero.mp hz).resolve_right h_two_pi_i_ne_zero
    · intro h
      rw [h, zero_mul] at hz
      exact (sub_eq_zero.mp hz.symm)
  rw [h_func_eq_iff]
  constructor
  · intro fiber_product_construction
    have h0 := huniq (M ^ 2) (fun galois_representation_structure_sigma_decomposition_and_lattice => ℓ galois_representation_structure_sigma_decomposition_and_lattice (A, B)) (pow_pos hM 2) (fun galois_representation_structure_sigma_decomposition_and_lattice hAv => ?_)
      (fun τ z hτ => by
        have := exp_nilpotent_intertiner hM (poly_pair (A, B)) τ z hτ
        rw [fiber_product_construction τ hτ z] at this
        exact this)
    · exact fun galois_representation_structure_sigma_decomposition_and_lattice => congrFun h0 galois_representation_structure_sigma_decomposition_and_lattice
    · obtain ⟨m, hm⟩ := nonvanishing_linear_map_implies_nonzero_f hAv
      exact (h_det_bound hM m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2).2 hm
  · intro h0 τ hτ z
    have h := (exp_nilpotent_intertiner hM (poly_pair (A, B)) τ z hτ).2
    have hz : ∀ galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
        polynomial_evaluation_via_tsum (poly_pair (A, B)) galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z = 0 := by
      intro galois_representation_structure_sigma_decomposition_and_lattice
      rw [← hℓ, h0 galois_representation_structure_sigma_decomposition_and_lattice, zero_mul]
    simp only [hz] at h
    exact h.unique hasSum_zero

theorem main_result_from_hypotheses_gaussian_theta_transformations (exp_nilpotent_intertiner : summability_and_hassum_property g M)
    (h_det_bound : integrality_and_symmetry_property g M) (huniq : rational_matrix_uniqueness g) :
    coefficient_restriction_property g M :=
  hypothesis_implies_main_result (main_theorem_summability_integrality g M exp_nilpotent_intertiner h_det_bound huniq)

end bounded_height_framework_2.gaussian_theta_transformations
