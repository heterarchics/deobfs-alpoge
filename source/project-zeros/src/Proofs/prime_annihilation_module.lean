module
public import Proofs.unit_submodule_isomorphism

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

theorem prime_annihilates_module (N : finite_strict_complete_distance.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) {a : O} (ha : a ∈ 𝔓)
    (x : N.W) : a • x = 0 := by
  have hx : (fun _ : Unit => a • x) ∈ ((⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a)).1 := by
    refine Submodule.mem_map.2 ⟨fun _ => x, Submodule.mem_top, ?_⟩
    funext k
    simp [mulVec_apply_x]
  rw [h a ha] at hx
  change _ ∈ (⊥ : Submodule O (Unit → N.W)) at hx
  exact congrFun ((Submodule.mem_bot O).1 hx) ()

theorem exists_quotient_module (N : finite_strict_complete_distance.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) :
    ∃ N' : finite_strict_complete_distance.{0} (O ⧸ 𝔓), Nonempty (finite_strict_complete_distance.matroid_extension N N') := by
  have hT : Module.IsTorsionBySet O N.W (𝔓 : Set O) := fun x a => prime_annihilates_module N h a.2 x
  letI : Module (O ⧸ 𝔓) N.W := hT.module
  haveI : IsScalarTower O (O ⧸ 𝔓) N.W := ⟨fun a s x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change (a * b) • x = a • (b • x)
    exact mul_smul a b x⟩
  haveI : SMulCommClass (O ⧸ 𝔓) O N.W := ⟨fun s a x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change b • (a • x) = a • (b • x)
    exact smul_comm b a x⟩
  have h_ih_result_2 : ∀ s : O ⧸ 𝔓, N.tomatroid_structure_entropy_decomposition_determinant_4.graph_of_linear_map_algebraic_endomorphism_submodule (DistribSMul.toLinearMap O N.W s) := by
    intro s
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    have e : DistribSMul.toLinearMap O N.W (Ideal.Quotient.mk 𝔓 b) =
        algebraMap O (Module.End O N.W) b := by
      ext x
      rw [Module.algebraMap_end_apply, ← Ideal.Quotient.algebraMap_eq]
      exact algebraMap_smul (O ⧸ 𝔓) b x
    rw [e]
    exact matroid_structure_entropy_decomposition_determinant_4.scalar_endomorphism_has_property (M := N.tomatroid_structure_entropy_decomposition_determinant_4) b
  have hact : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι O) (y : ι → N.W),
      base_tag_true N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = base_tag_true N.W t y := by
    intro ι κ _ t y
    funext k
    simp only [mulVec_apply_x, Matrix.map_apply, algebraMap_smul]
  let up : ∀ {ι : Type}, Submodule O (ι → N.W) → Submodule (O ⧸ 𝔓) (ι → N.W) := fun A =>
    { carrier := A
      add_mem' := A.add_mem
      zero_mem' := A.zero_mem
      smul_mem' := fun s x hx => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
        exact A.smul_mem b hx }
  have hres : ∀ {ι : Type} (A : Submodule O (ι → N.W)), (up A).restrictScalars O = A :=
    fun A => Submodule.ext fun _ => Iff.rfl
  let e : ∀ (ι : Type) [Fintype ι], N.Sub ι ≃o (finite_strict_complete_distance.matroid_from_rel N h_ih_result_2).Sub ι := fun ι _ =>
    { toFun := fun A => ⟨up A.1, by change (up A.1).restrictScalars O ∈ N.D ι; rw [hres]; exact A.2⟩
      invFun := fun B => finite_strict_complete_distance.restrict_scalars_sub N h_ih_result_2 B
      left_inv := fun A => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      right_inv := fun B => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      map_rel_iff' := ⟨fun hle _ hx => hle hx, fun hle _ hx => hle hx⟩ }
  refine ⟨finite_strict_complete_distance.matroid_from_rel N h_ih_result_2, ⟨{ app := e, log_cubed_bound_app := ?_, graded_component_homomorphism_compat := ?_, reindex_t_app := ?_ }⟩⟩
  · intro ι _ A
    have h1 : finite_strict_complete_distance.restrict_scalars_sub N h_ih_result_2 (e ι A) = A := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
    change (N.rel (finite_strict_complete_distance.restrict_scalars_sub N h_ih_result_2 (e ι A)) (finite_strict_complete_distance.restrict_scalars_sub N h_ih_result_2 ⊥)).toReal = (N.rel A ⊥).toReal
    rw [h1]
    exact congrArg (fun X => (N.rel A X).toReal) (Subtype.ext (Submodule.ext fun _ => Iff.rfl))
  · intro ι κ _ _ t A
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ A.1.map (base_tag_true N.W t) ↔ x ∈ (up A.1).map (base_tag_true N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change (∃ y, y ∈ A.1 ∧ base_tag_true N.W t y = x) ↔
      ∃ y, y ∈ A.1 ∧ base_tag_true N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = x
    simp only [hact]
  · intro ι κ _ _ t B
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ B.1.comap (base_tag_true N.W t) ↔ x ∈ (up B.1).comap (base_tag_true N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change base_tag_true N.W t x ∈ B.1 ↔ base_tag_true N.W (t.map (algebraMap O (O ⧸ 𝔓))) x ∈ up B.1
    exact Iff.of_eq (congrArg (fun y => y ∈ B.1) (hact t x).symm)

theorem sub_object_structure.map_complement {B : field_bridge_data 𝔽 O M P 𝔓} (l : sub_object_structure B) :
    ∀ a ∈ 𝔓, (⊤ : l.N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥ := by
  intro a ha
  have hrange : ∀ X : l.N.Sub Unit, l.above X ∈ B.T.C Unit ∧ submodule_lattice_lift.low B.T Unit ≤ l.above X ∧
      l.above X ≤ B.T.o.pow Unit := fun X => (l.range (l.above X)).1 ⟨X, rfl⟩
  have hbot : l.above (⊥ : l.N.Sub Unit) = submodule_lattice_lift.low B.T Unit := by
    obtain ⟨X₀, h_x_nonneg⟩ := (l.range (submodule_lattice_lift.low B.T Unit)).2
      ⟨submodule_lattice_lift.low_mem_C, le_rfl, submodule_lattice_lift.low_bound_le_K_component⟩
    refine le_antisymm ?_ (hrange ⊥).2.1
    rw [← h_x_nonneg]
    exact l.above.monotone bot_le
  apply l.above.injective
  rw [hbot, l.map]
  refine sup_eq_right.2 ?_
  by_cases h0 : a = 0
  · subst h0
    have hz : ((B.iso Unit).symm (l.above ⊤)).map (Matrix.of fun _ _ : Unit => (0 : O)) = ⊥ := by
      refine Subtype.ext ?_
      change Submodule.map (base_tag_true _ (0 : Matrix Unit Unit O)) _ = ⊥
      rw [matrix_to_linear_map_zero, Submodule.map_zero]
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [hz, (B.iso Unit).map_bot]
    exact bot_le
  · have ht : (Matrix.of fun _ _ : Unit => a) = a • (1 : Matrix Unit Unit O) := by
      ext ⟨⟩ ⟨⟩
      simp
    have complex_sign_to_zmod2 : 1 ≤ B.val a := (B.val_residue_exists a h0 1).1 (by simpa using ha)
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [ht, B.scalar a h0 _ (hrange ⊤).1]
    calc B.T.power_2 (B.val a : ℝ) (l.above ⊤) ≤ B.T.power_2 1 (l.above ⊤) :=
          ring_like_structure_on_relation.antitone_in_time (by exact_mod_cast complex_sign_to_zmod2) (hrange ⊤).1
      _ ≤ B.T.power_2 1 (B.T.o.pow Unit) :=
          (ring_like_structure_on_relation.strict_mono_iff 1 (hrange ⊤).1 ring_like_structure_on_relation.pow_in_class).2 (hrange ⊤).2.2

end spectral_character_approximation.matroid_extension
