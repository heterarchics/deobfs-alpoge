module

public import Proofs.approximable_valuation_place
public import Proofs.ultralimit_module_bound
import Proofs.basis_rank_decomposition
import Proofs.lattice_iso_valuation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure finite_strict_complete_distance.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : finite_strict_complete_distance.{u} K) (N : finite_strict_complete_distance.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  log_cubed_bound_app : ∀ ι [Fintype ι] A, finite_strict_complete_distance.log_cubed_bound (app ι A) = finite_strict_complete_distance.log_cubed_bound A
  graded_component_homomorphism_compat : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  reindex_t_app : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.reindex_T t) = (app κ B).reindex_T (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * finite_strict_complete_distance.log_cubed_bound (M := N) ((app ι A).map (t.map F.val)) = finite_strict_complete_distance.log_cubed_bound (M := M)
      ((matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
    valued_lattice.join_meet_val_diff B ((app κ A).map t) < ε
theorem finite_strict_complete_distance.base_change_exists_entropy_decomposition_determinant_2 {K K' : Type} [Field K] [Field K'] [Algebra K K'] [Algebra.IsAlgebraic K K']
    (M : finite_strict_complete_distance.{u} K) : ∃ N : finite_strict_complete_distance.{u} K', Nonempty (finite_strict_complete_distance.BaseChange M N) := by
  obtain ⟨N, φ, dense, rel⟩ := (galois_correspondence_rank.base_changed_matroid_def K' M).exists_isometric_embedding_submodule_relation_properties
  have fin : N.rel (⊤ : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.hom_map_top_hom_submodule_lattice_action_2, ← φ.hom_map_bot_hom_submodule_lattice_action_2, rel]
    exact galois_correspondence_rank.rank_relation_finite _ _
  obtain ⟨N, rfl⟩ : ∃ N' : finite_strict_complete_distance.{u} K', N'.tostrict_complete_distance = N := ⟨⟨N, fin⟩, rfl⟩
  have log_cubed_invariant : ∀ ι [Fintype ι] S, log_cubed_bound (M := N) (φ.app ι S) = ((galois_correspondence_rank.base_changed_matroid_def K' M).rel S ⊥).toReal :=
    fun ι _ S => by rw [← rel, φ.hom_map_bot_hom_submodule_lattice_action_2]; rfl
  refine ⟨N, ⟨
    { app ι _ := (φ.app ι).comp (galois_correspondence_rank.base_change_lattice_hom K' M ι)
      log_cubed_bound_app ι _ A := (log_cubed_invariant ι _).trans (galois_correspondence_rank.rank_relation_equals_rank A)
      graded_component_homomorphism_compat t A := (congrArg _ (galois_correspondence_rank.base_change_commutes_with_map t A)).trans (φ.graded_component_homomorphism_compat _ _)
      reindex_t_app t A := (congrArg _ (galois_correspondence_rank.base_change_commutes_with_preimage t A)).trans (φ.reindex_t_app _ _)
      reg F _ _ _ b _ _ _ _ t A := ?_
      dense ι _ B ε hε := ?_ }⟩⟩
  · rw [BoundedLatticeHom.comp_apply, ← φ.graded_component_homomorphism_compat, log_cubed_invariant]
    exact galois_correspondence_rank.rank_relation_with_matrix b t A
  · obtain ⟨S, hS⟩ := dense ι B (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := galois_correspondence_rank.every_base_changed_submodule_is_image S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.graded_component_homomorphism_compat, valued_lattice.symmetric_rel_decomposition, ← rel_toReal, ← rel_toReal,
      ← ENNReal.toReal_add (rank_relation_finite _ _) (rank_relation_finite _ _), add_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hS

namespace finite_strict_complete_distance.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : finite_strict_complete_distance.{u} K} {N N' : finite_strict_complete_distance.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem BaseChange_app (A : M.Sub ι) (C : M.Sub κ) : B.app _ (A.Sub_sum C) = (B.app ι A).Sub_sum (B.app κ C) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_eq_inf_map, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_eq_inf_map, InfHomClass.map_inf, B.reindex_t_app, B.reindex_t_app, reindex_map_ring_hom, reindex_map_ring_hom]
theorem hom_commutes_with_sInf {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j => B.app ι (A j) := by
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_eq_inf_map, map_finset_inf, Function.comp_def, B.reindex_t_app, reindex_map_ring_hom]
variable [Algebra.IsAlgebraic K K']
private theorem base_change_private_helper (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι) (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      log_cubed_bound (M := M) ((matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : Fin n => A).map (galois_correspondence_rank.blockExpand b s)) =
        log_cubed_bound (M := M') ((matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : Fin n => A').map (galois_correspondence_rank.blockExpand b s))) :
    log_cubed_bound (M := N) ((B.app ι A).map t) = log_cubed_bound (M := N') ((B'.app ι A').map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := galois_correspondence_rank.exists_finite_dim_extension_for_matrix t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (galois_correspondence_rank.flat_index_cardinality b).ne' ?_
  rw [B.reg F b, B'.reg F b]
  exact h F _ b s
theorem base_change_sup_congruence (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      log_cubed_bound (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => t r i) (U (a i))) =
      log_cubed_bound (M := M') (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    log_cubed_bound (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => t r i) (B.app Unit (U (a i)))) =
      log_cubed_bound (M := N') (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  rw [sup_span_matrix_eq_map, sup_span_matrix_eq_map, ← B.hom_commutes_with_sInf, ← B'.hom_commutes_with_sInf]
  refine B.base_change_private_helper B' _ _ _ fun F n b s => ?_
  have e : s = Matrix.of fun k (p : Unit × κ) => Matrix.of (fun k i => s k ((), i)) k p.2 := rfl
  rw [e, galois_correspondence_rank.blockExpand_sup_decomposition, galois_correspondence_rank.blockExpand_sup_decomposition]
  exact h _ fun p : κ × Fin n => a p.1
theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      log_cubed_bound (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => t r i) (U (a i))) =
      log_cubed_bound (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    log_cubed_bound (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => t r i) (B.app Unit (U (a i)))) =
      log_cubed_bound (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => t r i) (B.app Unit (U' (a i)))) := B.base_change_sup_congruence B U U' h t a
theorem base_change_unique_lift_base_change_2_2 (B' : BaseChange M' N') (ψ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2) (hψ : preserves_length ψ) :
    ∃! χ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom N'.tomatroid_structure_entropy_decomposition_determinant_2, preserves_length χ ∧ ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ T T' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      T = (B.app κ A).map t ∧ T' = (B'.app κ (ψ.app κ A)).map t
  have dense : ∀ ι [Fintype ι] (S : N.Sub ι), S ∈ valued_lattice.epsilon_closure {T | ∃ T', P ι T T'} := fun ι _ S ε hε =>
    let ⟨κ, _, A, t, h⟩ := B.dense ι S ε hε
    ⟨_, ⟨_, κ, _, A, t, rfl, rfl⟩, h⟩
  have sub_equiv_card : ∀ {ι} [Fintype ι] {T T'}, P ι T T' → log_cubed_bound T' = log_cubed_bound T := by
    rintro ι _ _ _ ⟨κ, _, A, t, rfl, rfl⟩
    refine B'.base_change_private_helper B _ _ t fun F n b s => ?_
    rw [← ψ.hom_commutes_with_sInf, ← ψ.graded_component_homomorphism_compat, hψ]
  have top : ∀ ι [Fintype ι], P ι ⊤ ⊤ := fun ι _ => ⟨ι, inferInstance, ⊤, 1, by simp, by simp⟩
  have sup : ∀ {ι} [Fintype ι] {S S' T T'}, P ι S S' → P ι T T' → P ι (S ⊔ T) (S' ⊔ T') := by
    rintro ι _ _ _ _ _ ⟨κ, _, A, t, rfl, rfl⟩ ⟨κ', _, A', t', rfl, rfl⟩
    refine ⟨κ ⊕ κ', inferInstance, A.Sub_sum A', Matrix.fromCols t t', ?_, ?_⟩
    · rw [B.BaseChange_app, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols]
    · rw [ψ.BaseChange_app, B'.BaseChange_app, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols]
  have map : ∀ {ι ι'} [Fintype ι] [Fintype ι'] (s : Matrix ι' ι K') {T T'}, P ι T T' → P ι' (T.map s) (T'.map s) := by
    rintro ι ι' _ _ s _ _ ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map .., matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map ..⟩
  obtain ⟨χ, hχ, ext⟩ := galois_correspondence_rank.lattice_iso_extension sub_equiv_card top sup map dense
  refine ⟨χ, ⟨hχ, fun ι _ A => ext ι _ _ ⟨ι, _, A, 1, (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one _).symm, (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one _).symm⟩⟩, ?_⟩
  rintro χ' ⟨hχ', e⟩
  refine matroid_structure_entropy_decomposition_determinant_2.Hom.ext fun ι _ => valued_lattice.nonexpansive_agreement_on_dense_set (L := N.Sub ι) (L' := N'.Sub ι) (dense ι)
    (fun S T => (hχ'.join_meet_val_diff S T).le) (fun S T => (hχ.join_meet_val_diff S T).le) ?_
  rintro _ ⟨_, κ, _, A, t, rfl, rfl⟩
  rw [ext ι _ _ ⟨κ, _, A, t, rfl, rfl⟩, χ'.graded_component_homomorphism_compat, e]
theorem exists_action_lift {G : Type} [Group G] (a : group_action_on_matroid G M) :
    ∃ b : group_action_on_matroid G N, ∀ g ι [Fintype ι] A, (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  choose χ hχ uniq using fun g => B.base_change_unique_lift_base_change_2_2 B (a.hom g) (a.hom_is_group_hom g)
  refine ⟨⟨⟨χ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => (hχ g).1⟩, fun g => (hχ g).2⟩
  · rw [← uniq 1 (matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance _) ⟨preserves_length.to_nnreal_instance N, fun ι _ A => by rw [a.one]; rfl⟩]; rfl
  · rw [← uniq (g * h) ((χ g).comp (χ h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_comp_app_hom_submodule_lattice_action_2, (hχ h).2, (hχ g).2, a.mul]⟩]; rfl
end finite_strict_complete_distance.BaseChange

end entropy_decomposition_determinant
