module
public import Proofs.prime_index_and_dual_height

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open scoped NNReal ENNReal
open Filter

variable [Algebra dual_algebraic_closure_Q ℂ] {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

public theorem product_admissibility_scheme.add (h : product_admissibility_scheme) (hM : 0 < M) (he : Even M) (hτ : is_admissible_theta τ) {σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ}
    {z w z' w' : Fin g → ℂ} (a : row_op_closed_property τ M σ z w) (b : row_op_closed_property τ M σ z' w') : row_op_closed_property τ M σ (z + z') (w + w') := by
  let T : (Fin 2 → Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ :=
    ⟨⟨fun y => y 0 + y 1, fun _ _ => add_add_add_comm _ _ _ _⟩, fun c y => (smul_add c (y 0) (y 1)).symm⟩
  have e : ∀ y, T y = y 0 + y 1 := fun _ => rfl
  have := h g M hM τ he hτ g M τ (Fin 2) T hM he hτ (fun y hy => by
    obtain ⟨n, hn⟩ := hy 0
    obtain ⟨n', hn'⟩ := hy 1
    refine ⟨n + n', ?_⟩
    rw [e, hn, hn', affine_transform, affine_transform, affine_transform, ← Matrix.mulVec_add]
    exact congrArg _ (funext fun j => by simp [mul_add])) σ ![z, z'] ![w, w'] (by simpa using ⟨a, b⟩)
  simpa [e] using this

public theorem theta_analytic_properties.dual_even_m_specialized_value (h : theta_analytic_properties) (hM : 0 < M) (he : Even M) (hτ : is_admissible_theta τ)
    (σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ) (q : Fin g ⊕ Fin g → ℚ) : row_op_closed_property τ M σ (affine_transform τ q) (affine_transform τ q) := by
  obtain ⟨y, κ, e⟩ := hτ.2 M q hM
  have infinite_place_coefficient_data : κ ≠ 0 := fun z => (h g M hM τ he hτ).1 _ (by rw [e, z, zero_smul])
  refine ⟨σ κ * κ⁻¹, funext fun c => ?_⟩
  rw [e, smul_smul, inv_mul_cancel_right₀ infinite_place_coefficient_data]
  exact (map_mul σ _ _).trans (congrArg _ (σ.commutes _))

omit [Algebra dual_algebraic_closure_Q ℂ] in
public theorem dual_main_result_dual_space_heights_2 : dual_chain_to_algebraic_shift_closure := by
  intro hG hP hL hN hV _ g M hM τ he hτ E _ _ x hx q
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have sh := tendsto_residual_of_isOpenMap (continuous_add_const fun _ : Unit => affine_transform τ q) (isOpenMap_add_right _)
  obtain ⟨z, ⟨a, ha, -⟩, b, hb, -⟩ := (dense_of_mem_residual ((gen Unit).and (sh.eventually (gen Unit)))).nonempty
  replace ha := ha ()
  replace hb : theta_evaluation_condition τ x (z () + affine_transform τ q) (b ()) := hb ()
  have neg : affine_transform τ q + affine_transform τ (-q) = 0 := by
    rw [affine_transform, affine_transform, ← Matrix.mulVec_add]
    exact (congrArg _ (funext fun j => by simp)).trans (Matrix.mulVec_zero _)
  obtain ⟨t, ht⟩ := alg_hom_factorization_through_range (a ()) (b ()) fun y => ((V _ _ ha).2.2.2 _).2 fun σ m =>
    ((V _ _ hb).2.2.2 _).1 ⟨y, rfl⟩ σ (hL.add hM he hτ m (hP.dual_even_m_specialized_value hM he hτ σ q))
  refine ⟨AlgEquiv.ofBijective t ⟨t.injective, fun y => ?_⟩, fun w ev hw => ?_⟩
  · obtain ⟨y', e⟩ := ((V _ _ hb).2.2.2 (a () y)).2 fun σ m => ((V _ _ ha).2.2.2 _).1 ⟨y, rfl⟩ σ (by
      simpa only [add_assoc, neg, add_zero] using hL.add hM he hτ m (hP.dual_even_m_specialized_value hM he hτ σ (-q)))
    exact ⟨y', (a ()).injective ((ht y').trans e)⟩
  · obtain ⟨σ, hσ⟩ := (hG E (a ())).2 ev
    obtain rfl : (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp (a ()) = ev := AlgHom.ext hσ
    convert ((V _ _ hb).2.1 σ _).1 (hL.add hM he hτ (((V _ _ ha).2.1 σ w).2 hw) (hP.dual_even_m_specialized_value hM he hτ σ q)) using 1
    exact AlgHom.ext fun y => congrArg σ (ht y)

end bounded_height_framework_2.gaussian_theta_transformations.Dual
