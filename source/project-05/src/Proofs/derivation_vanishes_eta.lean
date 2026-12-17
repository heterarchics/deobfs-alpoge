module
public import Proofs.valuation_poly_annihilation
public import Proofs.derivation_transcendence_2
public import Proofs.derivation_algebraic_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer

theorem derivation_vanishes_on_eta (S : number_field_setup) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {matrix_transform_vanishing : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.valuation_data_structure_transcendence_setup g₁ matrix_transform_vanishing o ξ T) {R : ℕ} (hR : R ≠ 0)
    {o' : Fin (S.r + 1)} {index_map_2 : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.transcendence_data_transcendence_setup g₂ θ (R • matrix_transform_vanishing) o' index_map_2 C)
    {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (h_forall_b_y : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0) (D : Derivation S.E Ω Ω)
    (hD : ∀ j l, D (algebraMap C Ω (y j l)) = 0) (l : Fin (S.r + 1)) : D (Ψ.η l) = 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap S.E C).injective
  have hC : ∀ c : C, D (algebraMap C Ω c) = 0 := fun c => by
    have halg := integral_degree_bound.derivation_killing_implies_algebraic (E := S.E) (fun j_invariant_like : Fin N × Fin (S.r + 1) => y j_invariant_like.1 j_invariant_like.2) c
      fun D' hD' => by rw [h_forall_b_y D' fun j l => hD' (j, l), Derivation.zero_apply]
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure
      (((D.compAlgebraMap C) : Derivation S.E C Ω).restrictScalars ℚ) (x := c) (by
        rintro _ ⟨j_invariant_like, rfl⟩
        exact hD j_invariant_like.1 j_invariant_like.2) halg
  have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := fun i => hC _
  have hΓ : ∀ i, ∑ b, Γ.lam i b • S.derivation_component D matrix_transform_vanishing b = 0 := fun i => by
    have h := (Γ.kernel D).1 hu i
    rw [discriminant_norm_lemmas.derivation_smul_nat_effective_nullstellensatz_2] at h
    simp only [Pi.smul_apply, smul_comm (Γ.lam i _) R, ← Finset.smul_sum] at h
    exact (smul_eq_zero.1 h).resolve_left hR
  have himp : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, Γ.lam i b * v b = 0) → ∀ i, ∑ a, Ψ.lam i a * v a = 0 := by
    intro v boolean_component_weight
    obtain ⟨D', hD'⟩ := (Γ.constant v).1 boolean_component_weight
    have hR' : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hw : ∃ D'', S.derivation_component D'' matrix_transform_vanishing = fun a => algebraMap S.E Ω ((R : S.E)⁻¹ * v a) := by
      refine ⟨D', funext fun a => ?_⟩
      have h := congrFun hD' a
      rw [discriminant_norm_lemmas.derivation_smul_nat_effective_nullstellensatz_2, Pi.smul_apply, nsmul_eq_mul] at h
      have ball_mem : (R : Ω) ≠ 0 := Nat.cast_ne_zero.2 hR
      rw [map_mul, map_inv₀, map_natCast, ← h]
      field_simp
    intro i
    have h := (Ψ.frame _).2 hw i
    simp only [mul_left_comm (Ψ.lam i _), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hR')
  exact Ψ.h_col_matrix_zero D (integral_degree_bound.linear_dependence_transfer_derivation_algebraic_dependence_transfer Γ.lam Ψ.lam himp _ hΓ) l

end valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
