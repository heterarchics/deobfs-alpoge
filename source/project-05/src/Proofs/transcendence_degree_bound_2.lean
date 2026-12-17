module
public import Proofs.algebraic_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace def_main_prop_8
open MvPolynomial gluing_data_structure_derivation_height_main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

theorem adjoin_trdeg_bound (E : Type) {L : Type} [Field E] [Field L] [Algebra E L] (y : Fin (r + 1) → L) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤ ((r + 1 : ℕ) : Cardinal) := by
  let F := IntermediateField.adjoin E (Set.range y)
  let y' : Fin (r + 1) → F := fun l => ⟨y l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have htop : IntermediateField.adjoin E (Set.range y') = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range y')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, htop ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range y'))
  calc Algebra.trdeg E F ≤ Cardinal.mk (Set.range y') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range y')
    _ ≤ Cardinal.mk (Fin (r + 1)) := Cardinal.mk_range_le
    _ = ((r + 1 : ℕ) : Cardinal) := Cardinal.mk_fin _

theorem surj_units_and_elements (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ) (E : Type) [Field E] [Algebra k E] :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L)
      (W : G.pointed_stalk_hom L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.base_point_condition b y ∧ W.compatibility_condition_extension_data_boundedness y ∧
      (d : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ∧
      ∀ (L' : Type) [Field L'] [Algebra k L'] [Algebra E L'] [IsScalarTower k E L'] (W' : G.pointed_stalk_hom L')
        (b' : Fin (r + 1)) (y' : Fin (r + 1) → L'), W'.compatibility_condition_extension_data_boundedness y' → ω.base_point_condition b' y' →
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range y')) ≤ d := by
  classical
  let S : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L)
    (_ : IsScalarTower k E L) (W : G.pointed_stalk_hom L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.base_point_condition b y ∧ W.compatibility_condition_extension_data_boundedness y ∧
      (n : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y))
  have hS0 : S 0 := by
    obtain ⟨b, y, hy, hW⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ (0 : G.pointed_stalk_hom E)
    exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW, by simp⟩
  have h_s_le_bound : ∀ n, S n → n ≤ r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, hn⟩
    exact_mod_cast hn.trans (adjoin_trdeg_bound E y)
  have hSd : S (Nat.findGreatest S (r + 1)) := Nat.findGreatest_spec (P := S) (Nat.zero_le _) hS0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, hd⟩ := hSd
  refine ⟨Nat.findGreatest S (r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy, hW,
    hd, ?_⟩
  intro L' _ _ _ _ W' b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 ((adjoin_trdeg_bound E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest S (r + 1) < m := by exact_mod_cast hlt
  have hS1 : S (Nat.findGreatest S (r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h_s_le_bound _ hS1) hS1

theorem adjoin_membership_from_difference (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.pointed_stalk_hom L} {x : Fin (r + 1) → L} (hW : W.compatibility_condition_extension_data_boundedness x)
    (c : G.pointed_stalk_hom E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).compatibility_condition_extension_data_boundedness y) (hb : y b = 1) (l : Fin (r + 1)) :
    y l ∈ IntermediateField.adjoin E (Set.range x) := by
  let F := IntermediateField.adjoin E (Set.range x)
  let j_invariant_formula_sigma_embedding_derivations : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  let cF : Fin (r + 1) → F := fun l => algebraMap E F (c.1.rep l)
  have supported_by_k : (G.map hρ (IsScalarTower.toAlgHom k E L) c).compatibility_condition_extension_data_boundedness fun l => (F.val.restrictScalars k) (cF l) :=
    G.base_change_map_ideal_hom_spec hρ (IsScalarTower.toAlgHom k E L) (pointed_stalk_hom.representative_satisfies_representative_relation c)
  have hWx : W.compatibility_condition_extension_data_boundedness fun l => (F.val.restrictScalars k) (j_invariant_formula_sigma_embedding_derivations l) := hW
  obtain ⟨z, hz, -⟩ := G.difference_evaluation_exists (F.val.restrictScalars k) Subtype.val_injective
    (F.val.restrictScalars k) cF j_invariant_formula_sigma_embedding_derivations supported_by_k hWx supported_by_k hWx
  obtain ⟨u, -, hyz⟩ := hz.kernel_eq_image_pi_smul hy
  have hb' : u * ((z b : F) : L) = 1 := by
    have := congrFun hyz b
    rw [hb] at this
    simpa using this.symm
  have huF : u ∈ F := by
    rw [eq_inv_of_mul_eq_one_left hb']
    exact inv_mem (z b).2
  rw [congrFun hyz l]
  exact mul_mem huF (z l).2

theorem trdeg_bound_from_difference_kernel (G : ω.group_structure_data) (hρ : aeval_scaling_coefficients ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.pointed_stalk_hom L} {x : Fin (r + 1) → L} (hW : W.compatibility_condition_extension_data_boundedness x)
    (c : G.pointed_stalk_hom E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).compatibility_condition_extension_data_boundedness y) (hb : y b = 1) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) :=
  trdeg_le_of_injective (IntermediateField.inclusion (IntermediateField.adjoin_le_iff.2
    (Set.range_subset_iff.2 fun l => adjoin_membership_from_difference G hρ hW c hy hb l)))
    (IntermediateField.inclusion_injective _)

end def_main_prop_8
end valuation_height_bounds_4.derivation_height_main
