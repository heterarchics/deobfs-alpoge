module
public import Proofs.automorphism_uniform_density

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def automorphism_data_structure.Le_refl (g M : ℕ) : automorphism_data_structure g M where
  map := fun x => x
  contDiffOn := contDiffOn_id
  mapsTo := fun _ h => h
  surjOn := fun y hy => ⟨y, hy, rfl⟩
  act := fun τ => τ
  factor := fun _ => 1
  matrix_commutes := fun _ => rfl
  map_none := fun _ => (mul_one _).symm
  scalar_nonzero_from_nonzero_component := fun _ _ => one_ne_zero
  perm := Equiv.refl _
  rank_kernel_perm := Equiv.refl _
  exponent := fun _ => 0
  n_degree := 0
  degree_3 := 0
  perm_preserves_quadrant := fun _ _ h => h
  perm_preserves_parity := fun _ _ h => h
  gaussian_sum_scaling := fun _ _ _ => by simp
  determinant_factorization_via_embedding := fun _ _ _ => by simp
  det_fderiv_eq := fun _ => by simp

theorem automorphism_data_structure.act_preserves_property {M : ℕ} (Γ : automorphism_data_structure g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) : symmetric_positive_definite_complex_matrix (Γ.act τ) := by
  obtain ⟨x, hx, -⟩ := extend_invertible_matrix hτ 1
  have h : symmetric_positive_definite_complex_matrix (matrix_from_extended_function (Γ.map x.1)) := Γ.mapsTo x.2
  rwa [Γ.matrix_commutes x, hx] at h

def automorphism_data_structure.comp {M : ℕ} (Γ₂ Γ₁ : automorphism_data_structure g M) : automorphism_data_structure g M where
  map := Γ₂.map ∘ Γ₁.map
  contDiffOn := Γ₂.contDiffOn.comp Γ₁.contDiffOn Γ₁.mapsTo
  mapsTo := Γ₂.mapsTo.comp Γ₁.mapsTo
  surjOn := Γ₂.surjOn.comp Γ₁.surjOn
  act := Γ₂.act ∘ Γ₁.act
  factor := fun τ => Γ₁.factor τ * Γ₂.factor (Γ₁.act τ)
  matrix_commutes := fun x => by
    have h : matrix_from_extended_function (Γ₂.map (Γ₁.map x.1)) = Γ₂.act (matrix_from_extended_function (Γ₁.map x.1)) :=
      Γ₂.matrix_commutes ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.matrix_commutes x, Function.comp_apply]
  map_none := fun x => by
    have h : Γ₂.map (Γ₁.map x.1) none = Γ₁.map x.1 none * Γ₂.factor (matrix_from_extended_function (Γ₁.map x.1)) :=
      Γ₂.map_none ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.map_none x, Γ₁.matrix_commutes x, mul_assoc]
  scalar_nonzero_from_nonzero_component := fun τ hτ => mul_ne_zero (Γ₁.scalar_nonzero_from_nonzero_component τ hτ) (Γ₂.scalar_nonzero_from_nonzero_component _ (Γ₁.act_preserves_property hτ))
  perm := Γ₁.perm.trans Γ₂.perm
  rank_kernel_perm := Γ₁.rank_kernel_perm.trans Γ₂.rank_kernel_perm
  exponent := fun a => Γ₁.exponent a + Γ₂.exponent (Γ₁.perm a)
  n_degree := Γ₁.n_degree + Γ₂.n_degree
  degree_3 := Γ₁.degree_3 + Γ₂.degree_3
  perm_preserves_quadrant := fun a s h => Γ₂.perm_preserves_quadrant _ _ (Γ₁.perm_preserves_quadrant a s h)
  perm_preserves_parity := fun a b h => Γ₂.perm_preserves_parity _ _ (Γ₁.perm_preserves_parity a b h)
  gaussian_sum_scaling := fun τ hτ a => by
    rw [Γ₁.gaussian_sum_scaling τ hτ a, Γ₂.gaussian_sum_scaling _ (Γ₁.act_preserves_property hτ) (Γ₁.perm a)]
    simp only [Function.comp_apply, Equiv.trans_apply, pow_add]
    ring
  determinant_factorization_via_embedding := fun τ hτ E => by
    have hE : (Γ₁.perm.trans Γ₂.perm) ∘ E = Γ₂.perm ∘ (Γ₁.perm ∘ E) := rfl
    rw [Γ₁.determinant_factorization_via_embedding τ hτ E, Γ₂.determinant_factorization_via_embedding _ (Γ₁.act_preserves_property hτ) (Γ₁.perm ∘ E), hE]
    simp only [Function.comp_apply, Finset.sum_add_distrib, pow_add, mul_pow]
    ring
  det_fderiv_eq := fun x => by
    have hd₁ : DifferentiableAt ℂ Γ₁.map x.1 :=
      (Γ₁.contDiffOn.differentiableOn (by simp)).differentiableAt ((invertible_matrix_opens g).isOpen.mem_nhds x.2)
    have hd₂ : DifferentiableAt ℂ Γ₂.map (Γ₁.map x.1) :=
      (Γ₂.contDiffOn.differentiableOn (by simp)).differentiableAt
        ((invertible_matrix_opens g).isOpen.mem_nhds (Γ₁.mapsTo x.2))
    have h₂ : LinearMap.det (fderiv ℂ Γ₂.map (Γ₁.map x.1) : (extended_domain_as_option g → ℂ) →ₗ[ℂ] extended_domain_as_option g → ℂ) =
        root_of_unity_exponential M ^ Γ₂.n_degree * Γ₂.factor (matrix_from_extended_function (Γ₁.map x.1)) ^ (2 * g + 3) :=
      Γ₂.det_fderiv_eq ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [fderiv_comp x.1 hd₂ hd₁, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h₂, Γ₁.det_fderiv_eq x,
      Γ₁.matrix_commutes x]
    simp only [pow_add, mul_pow]
    ring

theorem automorphism_data_structure.identity_act_is_id (g M : ℕ) : (automorphism_data_structure.Le_refl g M).act = fun τ => τ := rfl

theorem automorphism_data_structure.comp_act_is_comp {M : ℕ} (Γ₂ Γ₁ : automorphism_data_structure g M) : (Γ₂.comp Γ₁).act = Γ₂.act ∘ Γ₁.act := rfl

end bounded_height_framework_2.gaussian_theta_transformations
