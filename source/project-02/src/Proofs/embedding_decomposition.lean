module
public import Proofs.projective_aeval_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.derivation_decomposition
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem algebra_map_preserves_order {ω : gluing_data_structure_derivation_height_main ρ} {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (f : L →ₐ[k] L') {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.base_point_condition o x) :
    ω.base_point_condition o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [← comp_aeval_apply, h.2.2 i, map_zero]⟩

theorem fixed_by_all_automorphisms_implies_base {C : Type} [Field C] [CharZero C] {z : AlgebraicClosure C}
    (h : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C, τ z = z) :
    z ∈ (algebraMap C (AlgebraicClosure C)).range := by
  haveI : IsGalois C (AlgebraicClosure C) := {}
  have := (InfiniteGalois.mem_bot_iff_fixed z).mpr h
  rwa [IntermediateField.mem_bot] at this

theorem norm_decomposition_over_embeddings [CharZero k] (hρ : abelian_function_data ρ) {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) {C C₁ : Type}
    [Field C] [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    (P : G.pointed_stalk_hom C₁) : ∃ Q : G.pointed_stalk_hom C, G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) Q =
      ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P := by
  classical
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap k C).injective
  set S := ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P with hS
  have hfix : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C,
      G.map hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) S = S := fun τ => by
    let e : (C₁ →ₐ[C] AlgebraicClosure C) ≃ (C₁ →ₐ[C] AlgebraicClosure C) :=
      { toFun := fun σ => (τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        invFun := fun σ => (τ.symm : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        left_inv := fun σ => AlgHom.ext fun c => by simp
        right_inv := fun σ => AlgHom.ext fun c => by simp }
    rw [hS, map_sum]
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    rw [G.map_map_composition_hahn_series_coefficients_and_embeddings hρ]
    rfl
  obtain ⟨o', z, hz, h_intro_107⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ (S : ω.pointed_stalk_hom (AlgebraicClosure C))
  have h_fixes_z : ∀ l (τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C), τ (z l) = z l := fun l τ => by
    have h1 := G.base_change_map_ideal_hom_spec hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) h_intro_107
    rw [hfix τ] at h1
    obtain ⟨u, -, hu⟩ := h_intro_107.kernel_eq_image_pi_smul h1
    have hu1 : u = 1 := by
      have := congrFun hu o'
      simp only [AlgHom.coe_restrictScalars', AlgEquiv.coe_algHom, Pi.smul_apply, smul_eq_mul, hz.2.1,
        map_one, mul_one] at this
      exact this.symm
    have := congrFun hu l
    simpa [hu1] using this
  have hmem : S ∈ (G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C))).range := by
    rw [G.base_change_map_ideal_hom_range hρ _ h_intro_107 hz.2.1]
    intro l
    obtain ⟨c, hc⟩ := fixed_by_all_automorphisms_implies_base (h_fixes_z l)
    exact ⟨c, hc⟩
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨Q, hQ⟩

theorem sum_is_polynomial_eval [CharZero k] (hρ : abelian_function_data ρ) {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) {C C₁ : Type} [Field C]
    [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    {o : Fin (r + 1)} {x : Fin (r + 1) → C₁} (hx : ω.base_point_condition o x) :
    ∃ (s : Finset (C₁ →ₐ[C] AlgebraicClosure C)) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < s.card ∧
      ω.base_point_condition o' y ∧ ∀ (D : Derivation k (AlgebraicClosure C) (AlgebraicClosure C)) a,
        ω.gen_element_of_index_schanuel_main_existence a o' (fun l => algebraMap C (AlgebraicClosure C) (y l)) D =
          ∑ σ ∈ s, ω.gen_element_of_index_schanuel_main_existence a o (fun l => σ (x l)) D := by
  classical
  obtain ⟨P, hP⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hx.2.2 ⟨o, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := norm_decomposition_over_embeddings hρ G (C := C) (P : G.pointed_stalk_hom C₁)
  obtain ⟨o', y, hy, q_in_witt_ideal⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ (Q : ω.pointed_stalk_hom C)
  haveI : Nonempty (C₁ →ₐ[C] AlgebraicClosure C) := ⟨IsAlgClosed.lift⟩
  refine ⟨Finset.univ, o', y, Finset.univ_nonempty.card_pos, hy, fun D a => ?_⟩
  have hQ' := G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) q_in_witt_ideal
  refine (G.p_map_decomposition hρ a D hQ' (algebra_map_preserves_order _ hy)).symm.trans ?_
  rw [hQ, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact G.p_map_decomposition hρ a D (G.base_change_map_ideal_hom_spec hρ (σ.restrictScalars k) hP) (algebra_map_preserves_order (σ.restrictScalars k) hx)

end valuation_height_bounds_3.derivation_height_main.derivation_decomposition
