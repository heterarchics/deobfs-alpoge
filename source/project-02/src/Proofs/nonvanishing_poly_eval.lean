module
public import Proofs.transcendence_setup
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.number_field_setup
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup)

theorem exists_nonvanishing_integer_eval {σ : Type} [Finite σ] {A : MvPolynomial σ ℤ} (hA : A ≠ 0) {N : ℕ}
    (hN : A.totalDegree ≤ N) : ∃ c : σ → ℕ, (∀ i, c i ≤ N) ∧ eval (fun i => (c i : ℤ)) A ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  refine hA (eq_zero_of_eval_zero_at_prod_finset A (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree A i).trans hN)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (c i : ℤ) := funext fun i => (hcx i).symm
    subst hx'
    exact h c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem transcendence_data_transcendence_setup.auxiliary_transfer_existence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_intro_var_33 : affine_linear_polynomial G) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) :
    ∃ (Q : S.G.pointed_stalk_hom C) (η : Fin (S.r + 1) → C), S.ω.base_point_condition o η ∧ Q.compatibility_condition_extension_data_boundedness η ∧
      (∀ l, bounded_dependence_with_constant (G (G (2 * g))) Γ.u (η l)) ∧ def_specialization C ξ η := by
  classical
  have hcard : Fintype.card (Fin Γ.a) + Fintype.card Γ.T + Fintype.card (Fin (S.r + 1)) ≤ 2 * g := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨A, h_poly_coeff_nonneg, auxiliary_result, hA⟩ := h_intro_var_33 (2 * g) Ω C (Fin Γ.a) Γ.T (Fin (S.r + 1)) Γ.u (fun t : Γ.T => ξ t) ξ hcard
    Γ.basis.1 Γ.closure fun l => (Γ.size l).mono (by omega)
  obtain ⟨c, hc, hermitian_matrix_eq⟩ := exists_nonvanishing_integer_eval h_poly_coeff_nonneg auxiliary_result
  obtain ⟨η, h_theta_bound_10, homogeneous_submodule_as_span⟩ := hA _ c (hG.lower_tail_sup _).le hc hermitian_matrix_eq
  have hspec : def_specialization C ξ η := fun q hq => by
    simpa [aeval_rename] using homogeneous_submodule_as_span (rename Sum.inr q) (by simpa [aeval_rename] using hq)
  obtain ⟨hΛ, h_inr_eq_one, hρ⟩ := Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds
  have h_cone_eval_product : η o = 1 := by
    have h := hspec (X o - 1) (by simp [h_inr_eq_one])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have h_aeval_zero_2 : ∀ i, aeval η (S.ρ i) = 0 := fun i => by
    have := hspec (map (algebraMap S.k C) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact hρ i)
    rwa [aeval_map_algebraMap] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.pointed_stalk_hom C, Q.compatibility_condition_extension_data_boundedness η :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous h_aeval_zero_2 ⟨o, hΛ, by rw [h_cone_eval_product]; exact one_ne_zero⟩
  exact ⟨Q, η, ⟨hΛ, h_cone_eval_product, h_aeval_zero_2⟩, hQ, h_theta_bound_10, hspec⟩

end valuation_height_bounds_3.derivation_height_main.number_field_setup
