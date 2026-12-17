module
public import Proofs.mahler_measure_lattice_reduction
public import Proofs.symplectic_reduction_properties

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private def affine_transfer_operator (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ)
    (k : ℕ) : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] ((Fin g → ℂ) → ℂ) where
  toFun f z := exp (k * q z) * f (A *ᵥ z + ε)
  map_add' f h := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma transfer_operator_multiplicative (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ)
    (q : (Fin g → ℂ) → ℂ) (a b : ℕ) (f h : (Fin g → ℂ) → ℂ) :
    affine_transfer_operator A ε q (a + b) (f * h) = affine_transfer_operator A ε q a f * affine_transfer_operator A ε q b h := by
  funext z
  simp only [affine_transfer_operator, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Nat.cast_add, add_mul,
    Complex.exp_add]
  ring

private lemma transfer_operator_inverse (A : Matrix (Fin g) (Fin g) ℂ) (hA : IsUnit A.det)
    (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ) (k : ℕ) (F : (Fin g → ℂ) → ℂ) :
    affine_transfer_operator A ε q k
      (fun w => exp (-(k * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))) = F := by
  funext z
  have hz : A⁻¹ *ᵥ (A *ᵥ z + ε - ε) = z := by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [affine_transfer_operator, LinearMap.coe_mk, AddHom.coe_mk, hz, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem max_function_satisfies_integer_fourier_bound : height_discriminant_degree_bounds.max_of_N0_satisfies_integer_fourier_bound := by
  intro c₀ L h_intro_assumption_2 h_nonvanishing_frame h_param_13 h_theta_transform_4 g
  obtain ⟨hc, h_main_bound_2⟩ := h_nonvanishing_frame g
  have hN := h_param_13 g _ hc
  beta_reduce
  generalize L g (c₀ g) = N₀ at hN ⊢
  generalize c₀ g = c at hc h_main_bound_2 hN
  intro a b ha hb τ hτ F hF
  have ha0 : 0 < a := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right ha)
  have corollary_Q : 0 < b := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hb)
  obtain ⟨γ, hγ, h_gamma_prop_2⟩ := h_main_bound_2 τ hτ
  have hden_2 : symmetric_positive_definite_imag (fractional_linear_transformation γ τ) := (h_intro_assumption_2 g γ hγ τ hτ).2.1
  obtain ⟨A, ε, q, hA, hT⟩ := h_theta_transform_4 g γ hγ τ hτ
  set T := affine_transfer_operator A ε q
  set F' : (Fin g → ℂ) → ℂ :=
    fun w => exp (-(((a + b : ℕ) : ℂ) * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))
  have h_transfer_eq_4 : T (a + b) F' = F := transfer_operator_inverse A hA ε q (a + b) F
  have hF' : modular_form_transformation_property (a + b) (fractional_linear_transformation γ τ) F' := by
    refine (hT (a + b) (Nat.add_pos_left ha0 b) F').2 ?_
    have : (fun z => exp (((a + b : ℕ) : ℂ) * q z) * F' (A *ᵥ z + ε)) = T (a + b) F' := rfl
    rw [this, h_transfer_eq_4]
    exact hF
  have hmem : F' ∈ product_submodule_of_transforming_functions a b (fractional_linear_transformation γ τ) :=
    hN a b (le_of_max_le_left ha) (le_of_max_le_left hb) _ hden_2 h_gamma_prop_2 F' hF'
  have hle : product_submodule_of_transforming_functions a b (fractional_linear_transformation γ τ) ≤
      (product_submodule_of_transforming_functions a b τ).comap (T (a + b)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, h, hf, hh, rfl⟩
    refine Submodule.subset_span ⟨T a f, T b h, (hT a ha0 f).1 hf, (hT b corollary_Q h).1 hh, ?_⟩
    exact transfer_operator_multiplicative A ε q a b f h
  have := hle hmem
  rwa [Submodule.mem_comap, h_transfer_eq_4] at this

end bounded_height_framework.gaussian_theta_transformations
