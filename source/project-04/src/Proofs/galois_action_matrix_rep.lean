module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
  {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}

lemma zmod_p_smul_fin2_zero (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

lemma weil_group_one_action_identity (P : weierstrass_points_algebraic_closure W) : galois_action_morphism_group W 1 P = P := by
  cases P <;> rfl

lemma galois_action_mul_compat (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    galois_action_morphism_group W (σ * τ) P = galois_action_morphism_group W σ (galois_action_morphism_group W τ P) := by
  cases P <;> rfl

lemma action_preserves_range (he : full_p_torsion_embedding W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    galois_action_morphism_group W σ (e v) ∈ e.range :=
  he.2 _ (by rw [← map_nsmul, ← map_nsmul, zmod_p_smul_fin2_zero, map_zero, map_zero])

noncomputable def preimage_under_e (he : full_p_torsion_embedding W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  (AddMonoidHom.mem_range.mp (action_preserves_range he σ v)).choose

lemma e_preimage_spec (he : full_p_torsion_embedding W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    e (preimage_under_e he σ v) = galois_action_morphism_group W σ (e v) :=
  (AddMonoidHom.mem_range.mp (action_preserves_range he σ v)).choose_spec

noncomputable def induced_add_monoid_hom (he : full_p_torsion_embedding W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := preimage_under_e he σ
  map_zero' := he.1 (by simp [e_preimage_spec])
  map_add' v w := he.1 (by simp [e_preimage_spec])

noncomputable def galois_matrix_rep (he : full_p_torsion_embedding W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((induced_add_monoid_hom he σ).toZModLinearMap p)

lemma galois_action_via_matrix (he : full_p_torsion_embedding W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    galois_action_morphism_group W σ (e v) = e (galois_matrix_rep he σ *ᵥ v) := by
  rw [galois_matrix_rep, LinearMap.toMatrix'_mulVec]
  exact (e_preimage_spec he σ v).symm

lemma matrix_rep_unique (he : full_p_torsion_embedding W p e)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, galois_action_morphism_group W σ (e v) = e (A *ᵥ v)) : galois_matrix_rep he σ = A :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact he.1 (by rw [← galois_action_via_matrix, h])

noncomputable def galois_to_matrix_hom (he : full_p_torsion_embedding W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := galois_matrix_rep he
  map_one' := matrix_rep_unique he fun v => by rw [weil_group_one_action_identity, Matrix.one_mulVec]
  map_mul' σ τ := matrix_rep_unique he fun v => by
    rw [galois_action_mul_compat, galois_action_via_matrix he τ, galois_action_via_matrix he σ, Matrix.mulVec_mulVec]

noncomputable def galois_to_gl_hom_j_invariant_torsion (he : full_p_torsion_embedding W p e) : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (galois_to_matrix_hom he).toHomUnits

theorem galois_action_gl_matrix_eq (he : full_p_torsion_embedding W p e) (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (v : Fin 2 → ZMod p) :
    galois_action_morphism_group W σ (e v) = e ((galois_to_gl_hom_j_invariant_torsion he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  galois_action_via_matrix he σ v

theorem galois_gl_hom_unique (he : full_p_torsion_embedding W p e) {σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    {g : GL (Fin 2) (ZMod p)} (h : ∀ v, galois_action_morphism_group W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v)) :
    galois_to_gl_hom_j_invariant_torsion he σ = g :=
  Units.ext (matrix_rep_unique he h)

theorem sl2_covered_implies_mod_p (he : full_p_torsion_embedding W p e)
    (h : ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ (galois_to_gl_hom_j_invariant_torsion he).range) : galois_equivariant_torsion_embedding W p := by
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (h g)
  exact ⟨σ, fun v => by rw [galois_action_gl_matrix_eq he, hσ]; rfl⟩

end valuation_height_bounds_4.entropy_structure
