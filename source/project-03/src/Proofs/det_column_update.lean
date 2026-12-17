module
public import Proofs.evaluation_linear_map
public import Proofs.frobenius_lifting_instances

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open descent_data_frobenius_lifting Matrix

namespace coordinate_property_P0_and_P

variable {k : Type} [Field k] {𝒮 : graded_ring_data k} {T A : Type} [CommRing T] [Algebra k T] [Field A]
  (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T) (y : T →+* A)

def det_update_col_def (l : rational_approximation_data 𝒮) (w : 𝒮.monic_homogeneous_degree_condition → A) : A :=
  (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
    (j.elim 0 fun b => M.dual_number_component_extraction.eval_variable_type y (M.polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules (M.dual_number_component_extraction.func (l.1 b)))) (l.2 i))
    none fun i => w (l.2 i)).det

def det_update_col_linear_map (l : rational_approximation_data 𝒮) : (𝒮.monic_homogeneous_degree_condition → A) →ₗ[A] A where
  toFun := det_update_col_def M y l
  map_add' w w' := by
    simp only [det_update_col_def]
    rw [show (fun i => (w + w') (l.2 i)) = (fun i => w (l.2 i)) + fun i => w' (l.2 i) from rfl,
      det_updateCol_add]
  map_smul' c w := by
    simp only [det_update_col_def, RingHom.id_apply, smul_eq_mul]
    rw [show (fun i => (c • w) (l.2 i)) = c • fun i => w (l.2 i) from rfl, det_updateCol_smul]

@[simp] theorem det_update_col_linear_map_apply (l : rational_approximation_data 𝒮) (w : 𝒮.monic_homogeneous_degree_condition → A) : det_update_col_linear_map M y l w = det_update_col_def M y l w := rfl

theorem y_of_coeval_eq_det_update (l : rational_approximation_data 𝒮) (ω : M.polynomial_dual_number_geometry.triple_from_pair) : y (build_triple M l ω) = det_update_col_def M y l (M.dual_number_component_extraction.eval_variable_type y ω) := by
  rw [determinant_formula_for_evaluation, RingHom.map_det, det_update_col_def]
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.eval_variable_type]

theorem y_of_coeval_eq_linear_map (l : rational_approximation_data 𝒮) (ω : M.polynomial_dual_number_geometry.triple_from_pair) :
    y (build_triple M l ω) = det_update_col_linear_map M y l (M.dual_number_component_extraction.eval_variable_type y ω) := by
  rw [det_update_col_linear_map_apply, y_of_coeval_eq_det_update]

end coordinate_property_P0_and_P

open coordinate_property_P0_and_P in
public theorem coordinate_property_linear_independence_holds : coordinate_property_P0_and_P := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hP A _ x f I ξ ⟨a, y, hy, ⟨e, he⟩, β, hβ⟩ kernel_nonzero
  obtain ⟨δ, chosen_elem, ϖ, -, hϖ, hPl⟩ := hP.2 a
  have : Nontrivial (𝒜.Loc a) := y.domain_nontrivial
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom
    (f := (algebraMap (𝒜.Loc a) (𝒜.loc a).Total).comp (algebraMap k (𝒜.Loc a)))
    ((𝒜.loc a).polynomial_dual_number_geometry.injective.comp (algebraMap k (𝒜.Loc a)).injective) p
  have : CharP A p := charP_of_injective_ringHom (f := y.comp (algebraMap k (𝒜.Loc a)))
    (y.comp (algebraMap k (𝒜.Loc a))).injective p
  simp only [map_mul] at kernel_nonzero
  obtain ⟨hW, hD⟩ := mul_ne_zero_iff.mp kernel_nonzero
  obtain ⟨Ψ, h_flatness, h_bound_90⟩ := bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting.linear_dual_map_exists_instance p _ _ _ _ _ _ _ _ (𝒜.loc a).polynomial_dual_number_geometry
  obtain ⟨ω, hω⟩ := 𝒜.split a
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 𝒮.dim → (𝒮.monic_homogeneous_degree_condition → A) →ₗ[A] A, ∀ b v, Φ b v = ∑ L, v L * e (Ψ b (ω L)) :=
    ⟨fun b =>
      { toFun := fun v => ∑ L, v L * e (Ψ b (ω L))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have complex_sign_to_zmod2 : ∀ b ϑ, Φ b ((𝒜.loc a).dual_number_component_extraction.eval_variable_type y ϑ) = e (Ψ b ϑ) := by
    intro b ϑ
    conv_rhs => rw [hω ϑ, map_sum, map_sum]
    simp [hΦ, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.eval_variable_type, Algebra.smul_def, he]
  obtain ⟨w, h_w_def_2⟩ : ∃ w : Fin 𝒮.dim → 𝒮.monic_homogeneous_degree_condition → A, ∀ a', w a' = (𝒜.loc a).dual_number_component_extraction.eval_variable_type y (chosen_elem f a') +
      ∑ i, ξ i • (𝒜.loc a).dual_number_component_extraction.eval_variable_type y (ϖ f i a') := ⟨_, fun _ => rfl⟩
  have hε : y ((𝒜.loc a).polynomial_dual_number_geometry.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) ≠ 0 := by
    rw [(𝒜.loc a).base_eq_coord, map_pow, hy]
    exact pow_ne_zero p hW
  have hw : ∀ a' b, Φ b (w a') =
      if a' = b then y ((𝒜.loc a).polynomial_dual_number_geometry.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) else 0 := by
    intro a' b
    simp [h_w_def_2, map_sum, complex_sign_to_zmod2, h_bound_90 _ _ _ (hϖ f).1, h_bound_90 _ _ _ ((hϖ f).2 _), he, apply_ite y]
  obtain ⟨c, hc⟩ : ∃ c : Fin 𝒮.dim → Fin 𝒮.dim → A, ∀ j b,
      c j b = y ((𝒜.loc a).polynomial_dual_number_geometry.base ((η.loc a).η (I j) b)) ^ p := ⟨_, fun _ _ => rfl⟩
  have discrete_gaussian_lattice : ∀ j l, x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i =
      det_update_col_linear_map (𝒜.loc a) y l (∑ a', c j a' • w a') := by
    intro j l
    obtain ⟨h0, h1⟩ := hPl l f (I j)
    simp only [← hy, h0, h1, weighted_determinant_sum, map_sum, map_mul, map_pow, y_of_coeval_eq_linear_map, hc, h_w_def_2, map_add,
      map_smul, smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Fintype.linearIndependent_iff]
  intro lam is_homogeneous_3
  obtain ⟨artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation, aeval_sum_elim_eq_2⟩ : ∃ artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation : 𝒮.monic_homogeneous_degree_condition → A, artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation = ∑ j, lam j • ∑ a', c j a' • w a' := ⟨_, rfl⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ l, det_update_col_def (𝒜.loc a) y l artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation = 0 := by
    intro l
    have h := congrFun is_homogeneous_3 l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, discrete_gaussian_lattice, Pi.zero_apply] at h
    rw [← det_update_col_linear_map_apply, aeval_sum_elim_eq_2, map_sum]
    simpa only [map_smul, smul_eq_mul] using h
  have h_deformation : artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation ∈ Submodule.span A
      (Set.range fun b => (𝒜.loc a).dual_number_component_extraction.eval_variable_type y ((𝒜.loc a).polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules ((𝒜.loc a).dual_number_component_extraction.func (β b)))) := by
    by_contra hn
    have hli : LinearIndependent A fun o : Option (Fin 𝒮.rank) => o.elim artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation fun b =>
        (𝒜.loc a).dual_number_component_extraction.eval_variable_type y ((𝒜.loc a).polynomial_dual_number_geometry.derivation_map_descent_data_morphisms_pole_submodules ((𝒜.loc a).dual_number_component_extraction.func (β b))) :=
      linearIndependent_option.mpr ⟨hβ, hn⟩
    obtain ⟨γ, hγ⟩ := bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting.independent_vectors_nonsingular_selection_applied A _ _ _ hli
    apply hγ
    have h := house_zero_eq_zero_house_function_and_theta_polynomials (β, γ)
    rw [det_update_col_def] at h
    convert h using 2
    ext i j
    cases j <;> simp [updateCol_apply]
  have existence_of_differentiable_determinant_function : ∀ b, Φ b artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation = 0 := fun b => LinearMap.mem_ker.mp <| (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [complex_sign_to_zmod2, h_flatness, map_zero]))) h_deformation
  have h_mu_bound_2 : ∀ b, ∑ j, lam j * c j b = 0 := by
    intro b
    have h := existence_of_differentiable_determinant_function b
    simp only [aeval_sum_elim_eq_2, map_sum, map_smul, hw, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h' : (∑ j, lam j * c j b) * y ((𝒜.loc a).polynomial_dual_number_geometry.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) = 0 := by
      rw [Finset.sum_mul]
      simpa only [mul_assoc] using h
    exact (mul_eq_zero.mp h').resolve_right hε
  have det_bound_divisibility : (Matrix.of fun j b => c j b).det ≠ 0 := by
    have hC : (Matrix.of fun j b => c j b) = (frobenius A p).mapMatrix
        ((y.comp (𝒜.loc a).polynomial_dual_number_geometry.base).mapMatrix (Matrix.of fun i => (η.loc a).η (I i))) := by
      ext j b
      simp [hc, frobenius_def]
    rw [hC, ← RingHom.map_det, ← RingHom.map_det, (η.loc a).det_eq I, RingHom.comp_apply,
      (𝒜.loc a).base_eq_coord, hy, frobenius_def]
    exact pow_ne_zero p hD
  have boolean_component_weight : lam ᵥ* (Matrix.of fun j b => c j b) = 0 := by
    ext b
    simpa [vecMul, dotProduct] using h_mu_bound_2 b
  intro j
  simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero det_bound_divisibility boolean_component_weight) j
