module

public import Proofs.submodule_lattice_ops

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.tree_pullback_submodule
open matroid_structure_entropy_decomposition_determinant_2 Function
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

structure matroid_submodule_structure (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  preserves_meet : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  reindex_comap_psi : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.reindex_T t) = (ψ B).comap (base_tag_true F t)
  tree_pullback_matroid : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (base_tag_true F t) ⊔ ψ (⊥ : M.Sub κ)

namespace matroid_submodule_structure
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : matroid_submodule_structure M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem psi_monotone_lattice_hom_quotient_2 {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.preserves_meet, inf_eq_left.2 h]

theorem psi_top_is_top_lattice_hom_quotient_2 : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.sub_comap_zero (κ := ι) ⊥, P.reindex_comap_psi, matrix_linear_map_zero, Submodule.comap_zero]

def psi_bot_comap : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem mem_psi_bot_iff {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.psi_bot_comap := by
  rw [← Sub.submodule_unit_pow_bot, Sub.submodule_unit_pow_eq_inf_map,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.preserves_meet P.psi_top_is_top_lattice_hom_quotient_2, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.reindex_comap_psi, Submodule.mem_comap, reindex_map_apply_eq_comp]
  rfl

abbrev W : Type u := F ⧸ P.psi_bot_comap

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.psi_bot_comap.mkQ.compLeft α

theorem q_surjective_lattice_hom_quotient_2 (α : Type) : Surjective (P.q α) := fun w => by
  choose v boolean_component_weight using fun i => P.psi_bot_comap.mkQ_surjective (w i)
  exact ⟨v, funext boolean_component_weight⟩

theorem ker_q_eq_psi_bot_lattice_hom_quotient_2 : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [mem_psi_bot_iff, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem q_commutes_with_matrix (t : Matrix κ ι R) (v : ι → F) : P.q κ (base_tag_true F t v) = base_tag_true P.W t (P.q ι v) := by
  funext k
  change P.psi_bot_comap.mkQ (base_tag_true F t v k) = _
  simp only [mulVec_apply_x, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_phi_eq_psi (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, ker_q_eq_psi_bot_lattice_hom_quotient_2, sup_eq_left.2 (P.psi_monotone_lattice_hom_quotient_2 bot_le)]

theorem mem_phi_iff_mem_psi_lattice_hom_quotient_2 {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comap_phi_eq_psi, Submodule.mem_comap]

theorem phi_le_iff_psi_le_lattice_hom_quotient_2 {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comap_phi_eq_psi]

theorem phi_preserves_bot : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← ker_q_eq_psi_bot_lattice_hom_quotient_2, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem phi_preserves_top : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, psi_top_is_top_lattice_hom_quotient_2, Submodule.map_top, LinearMap.range_eq_top.2 (P.q_surjective_lattice_hom_quotient_2 ι)]

theorem phi_preserves_inf (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.q_surjective_lattice_hom_quotient_2 ι w
  simp only [Submodule.mem_inf, mem_phi_iff_mem_psi_lattice_hom_quotient_2, P.preserves_meet]

theorem phi_commutes_with_comap (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.reindex_T t) = (P.φ B).comap (base_tag_true P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.q_surjective_lattice_hom_quotient_2 ι w
  simp only [Submodule.mem_comap, ← q_commutes_with_matrix, mem_phi_iff_mem_psi_lattice_hom_quotient_2, P.reindex_comap_psi]

theorem phi_commutes_with_map (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (base_tag_true P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, boolean_component_weight, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.tree_pullback_matroid t A boolean_component_weight)
    rw [← ker_q_eq_psi_bot_lattice_hom_quotient_2, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.mem_phi_iff_mem_psi_lattice_hom_quotient_2.2 ha, by rw [map_add, hz, add_zero, q_commutes_with_matrix]⟩
  · rw [Submodule.map_le_iff_le_comap, ← phi_commutes_with_comap, phi_le_iff_psi_le_lattice_hom_quotient_2]
    exact P.psi_monotone_lattice_hom_quotient_2 (Sub.sub_map_le_iff_le_comap.1 le_rfl)

theorem _root_.entropy_decomposition_determinant.tree_pullback_submodule.sup_as_map_of_pairing {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (Sub_sum A B).map (base_tag_true W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, matrix_toLin_fromCols, mulVec_one_x, sum_mem_iff_inl_inr]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem phi_preserves_sup_lattice_hom_quotient (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.Sub_sum B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (sup_as_map_of_pairing A.1 B.1)
  rw [e, phi_commutes_with_map, Sub.submodule_prod_eq_inf_map, phi_preserves_inf, phi_commutes_with_comap, phi_commutes_with_comap, sup_as_map_of_pairing, reindex_map_eq_funLeft, reindex_map_eq_funLeft, Sub_sum]

theorem phi_bot_mem : submodule_family_closed R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.phi_preserves_bot⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.phi_preserves_inf A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.phi_preserves_sup_lattice_hom_quotient A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.phi_commutes_with_map t A⟩
  mem_comap_of_mem_valuation_subring := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.reindex_T t, P.phi_commutes_with_comap t B⟩

def phi_lattice_hom_def : matroid_structure_entropy_decomposition_determinant_2.{u} R := matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum P.W _ P.phi_bot_mem

def hom : M.Hom P.phi_lattice_hom_def where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.phi_preserves_sup_lattice_hom_quotient A B)
      map_inf' A B := Subtype.ext (P.phi_preserves_inf A B)
      map_top' := Subtype.ext P.phi_preserves_top
      map_bot' := Subtype.ext P.phi_preserves_bot }
  graded_component_homomorphism_compat t A := Subtype.ext (P.phi_commutes_with_map t A)
  reindex_t_app t B := Subtype.ext (P.phi_commutes_with_comap t B)

theorem hom_app_surjective_lattice_hom_quotient_2 : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem hom_le_iff_psi_le {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.phi_le_iff_psi_le_lattice_hom_quotient_2

end matroid_submodule_structure
end entropy_decomposition_determinant.tree_pullback_submodule
