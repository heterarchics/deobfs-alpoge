module

public import Proofs.submodule_lattice_operations_2

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.tree_pullback_submodule
open matroid_structure_entropy_decomposition_determinant_4 Function
universe u

variable {R : Type} [CommRing R]

structure matroid_rank_function_structure (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  preserves_meet_2 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  reindex_comap_psi : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    ψ (B.preimage_2 t) = (ψ B).comap (multiplicative_action_instance F t)
  tree_pullback_matroid : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (multiplicative_action_instance F t) ⊔ ψ (⊥ : M.Sub κ)

namespace matroid_rank_function_structure
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : matroid_rank_function_structure M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem psi_monotone_lattice_hom_quotient_3 {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B :=
  inf_eq_left.mp (by rw [← preserves_meet_2, inf_eq_left.mpr h])

theorem psi_top_is_top_lattice_hom_quotient_3 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.sub_comap_zero_eq_top (⊥ : M.Sub Unit), reindex_comap_psi, matrix_to_linear_map_zero, Submodule.comap_zero]

private theorem psi_inf_finset {J : Type} (s : Finset J) (A : J → M.Sub ι) :
    P.ψ (s.inf A) = s.inf fun j => P.ψ (A j) :=
  map_finset_inf (⟨⟨P.ψ, P.preserves_meet_2⟩, P.psi_top_is_top_lattice_hom_quotient_3⟩ : InfTopHom (M.Sub ι) _) s A

def equiv_extension_pointwise_iff : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem psi_bot_membership {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.equiv_extension_pointwise_iff := by
  rw [← Sub.bot_pow_eq_bot (ι := ι), Sub.sub_unit_pow_eq_inf_comap, psi_inf_finset]
  simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, Finset.mem_univ, forall_const, reindex_comap_psi,
    Submodule.mem_comap, reindex_map_apply_eq_comp]
  rfl

abbrev W : Type u := F ⧸ P.equiv_extension_pointwise_iff

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.equiv_extension_pointwise_iff.mkQ.compLeft α

theorem q_surjective_lattice_hom_quotient_3 (α : Type) : Surjective (P.q α) :=
  (Submodule.mkQ_surjective P.equiv_extension_pointwise_iff).comp_left

theorem ker_q_eq_psi_bot_lattice_hom_quotient_3 : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  simp [q, Submodule.Quotient.mk_eq_zero, psi_bot_membership, funext_iff]

theorem diag_inv_congruence (t : Matrix κ ι R) (v : ι → F) : P.q κ (multiplicative_action_instance F t v) = multiplicative_action_instance P.W t (P.q ι v) := by
  funext k
  simp [q, mulVec_apply_x, map_sum, map_smul]

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_phi_q_eq_psi (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, ker_q_eq_psi_bot_lattice_hom_quotient_3, sup_eq_left.mpr (P.psi_monotone_lattice_hom_quotient_3 bot_le)]

theorem mem_phi_iff_mem_psi_lattice_hom_quotient_3 {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← Submodule.mem_comap, comap_phi_q_eq_psi]

theorem phi_le_iff_psi_le_lattice_hom_quotient_3 {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B :=
  ⟨fun h => by simpa only [comap_phi_q_eq_psi] using Submodule.comap_mono (f := P.q ι) h, Submodule.map_mono⟩

theorem phi_bot_eq_bot : P.φ (⊥ : M.Sub ι) = ⊥ :=
  eq_bot_iff.mpr (Submodule.map_le_iff_le_comap.mpr P.ker_q_eq_psi_bot_lattice_hom_quotient_3.ge)

theorem phi_top_eq_top : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, psi_top_is_top_lattice_hom_quotient_3, Submodule.map_top, LinearMap.range_eq_top.mpr (P.q_surjective_lattice_hom_quotient_3 ι)]

theorem phi_inf_eq_inf (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B :=
  Submodule.comap_injective_of_surjective (P.q_surjective_lattice_hom_quotient_3 ι) (by simp [comap_phi_q_eq_psi, preserves_meet_2])

theorem phi_comap_matrix_eq_phi_vmap (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.preimage_2 t) = (P.φ B).comap (multiplicative_action_instance P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.q_surjective_lattice_hom_quotient_3 ι w
  simp only [Submodule.mem_comap, ← diag_inv_congruence, mem_phi_iff_mem_psi_lattice_hom_quotient_3, reindex_comap_psi]

theorem phi_map_matrix_eq_phi_map (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (multiplicative_action_instance P.W t) := by
  refine le_antisymm ((Submodule.map_mono (P.tree_pullback_matroid t A)).trans ?_) ?_
  · have h : P.q κ ∘ₗ multiplicative_action_instance F t = multiplicative_action_instance P.W t ∘ₗ P.q ι := LinearMap.ext (P.diag_inv_congruence t)
    rw [Submodule.map_sup, ← Submodule.map_comp, h, Submodule.map_comp]
    exact sup_le le_rfl (P.phi_bot_eq_bot.trans_le bot_le)
  · rw [Submodule.map_le_iff_le_comap, ← phi_comap_matrix_eq_phi_vmap]
    exact Submodule.map_mono (P.psi_monotone_lattice_hom_quotient_3 (Sub.map_le_iff_le_comap_2.mp le_rfl))

theorem _root_.entropy_decomposition_determinant.tree_pullback_submodule.sup_eq_map_from_cols {W : Type u} [AddCommGroup W] [Module R W]
    [DecidableEq ι] (A B : Submodule R (ι → W)) :
    A ⊔ B = (sum_submodule A B).map (multiplicative_action_instance W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_map, Submodule.mem_sup, sum_mem_iff_inl_inr, matrix_vec_mul_fromCols, gl_rep_one]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, h⟩,
    fun ⟨_, ⟨ha, hb⟩, h⟩ => ⟨_, ha, _, hb, h⟩⟩

theorem phi_sup_eq_sup (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have h : A ⊔ B = (A.sum_submodule B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) :=
    Subtype.ext (by rw [Sub.submodule_sup_carrier, Sub.sub_map_coe]; exact sup_eq_map_from_cols A.1 B.1)
  rw [h, phi_map_matrix_eq_phi_map, Sub.sub_sup_eq_inf_comap_inl_inr, phi_inf_eq_inf, phi_comap_matrix_eq_phi_vmap, phi_comap_matrix_eq_phi_vmap, diagonal_matrix_eq_funLeft, diagonal_matrix_eq_funLeft, sup_eq_map_from_cols]
  rfl

theorem closure_bot_mem : DistinguishedSubmoduleSet R P.W fun α => Set.range fun A : M.Sub α => P.φ A := {
  bot_mem := fun _ _ => ⟨⊥, P.phi_bot_eq_bot⟩
  inf_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊓ B, hA ▸ hB ▸ P.phi_inf_eq_inf A B⟩
  sup_mem := fun ⟨A, hA⟩ ⟨B, hB⟩ => ⟨A ⊔ B, hA ▸ hB ▸ P.phi_sup_eq_sup A B⟩
  map_mem := fun t _ ⟨A, hA⟩ => ⟨A.map t, hA ▸ P.phi_map_matrix_eq_phi_map t A⟩
  mem_comap_of_mem_valuation_subring := fun t _ ⟨B, hB⟩ => ⟨B.preimage_2 t, hB ▸ P.phi_comap_matrix_eq_phi_vmap t B⟩ }

def main_application_U : matroid_structure_entropy_decomposition_determinant_4.{u} R := matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound P.W _ P.closure_bot_mem

def hom : M.Hom P.main_application_U where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.phi_sup_eq_sup A B)
      map_inf' A B := Subtype.ext (P.phi_inf_eq_inf A B)
      map_top' := Subtype.ext P.phi_top_eq_top
      map_bot' := Subtype.ext P.phi_bot_eq_bot }
  eval_map_commutes_group_action_estimates t A := Subtype.ext (P.phi_map_matrix_eq_phi_map t A)
  reindex_t_app t B := Subtype.ext (P.phi_comap_matrix_eq_phi_vmap t B)

theorem hom_app_surjective_lattice_hom_quotient_3 : Surjective (P.hom.app ι) :=
  fun ⟨_, A, h⟩ => ⟨A, Subtype.ext h⟩

theorem hom_app_le_iff_psi_le {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B :=
  P.phi_le_iff_psi_le_lattice_hom_quotient_3

end matroid_rank_function_structure
end entropy_decomposition_determinant.tree_pullback_submodule
