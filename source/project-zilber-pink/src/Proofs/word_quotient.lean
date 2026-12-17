module

public import Proofs.matrix_vector_submodule_actions

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open matroid_structure_entropy_decomposition_determinant_3

structure equivariant_module (A : matroid_structure_entropy_decomposition_determinant_3) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.sub_module_closure_inductive S
attribute [instance] equivariant_module.fin

variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : matroid_structure_entropy_decomposition_determinant_3) : Setoid (equivariant_module A) where
  r x y := ∃ e : x.ι ≃ y.ι, perm_2 e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, map_equiv_refl _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, comap_comp_2, e.self_trans_symm, map_equiv_refl]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← comap_comp_2, h, h']⟩ }

def matroid_isomorphism (A : matroid_structure_entropy_decomposition_determinant_3) : Type 1 := Quotient (inferInstance : Setoid (equivariant_module A))

def zmod_char_group_homomorphism (S : A.M.Sub ι) (h : A.sub_module_closure_inductive S) : matroid_isomorphism A := Quotient.mk _ ⟨ι, S, h⟩

theorem quotient_eq_iff_equiv {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} :
    zmod_char_group_homomorphism S h = zmod_char_group_homomorphism S' h' ↔ ∃ e : ι ≃ κ, perm_2 e S = S' :=
  Quotient.eq

theorem mk_word_map_eq (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (h') : zmod_char_group_homomorphism (perm_2 e S) h' = zmod_char_group_homomorphism S h :=
  (quotient_eq_iff_equiv.2 ⟨e, rfl⟩).symm

theorem quotient_congruence {S S' : A.M.Sub ι} (e : S = S') (h h') : zmod_char_group_homomorphism S h = zmod_char_group_homomorphism S' h' :=
  e ▸ rfl

@[elab_as_elim]
theorem matroid_isomorphism.lift_equiv {P : matroid_isomorphism A → Prop}
    (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.sub_module_closure_inductive S), P (zmod_char_group_homomorphism S h))
    (a : matroid_isomorphism A) : P a :=
  Quotient.ind (fun x => h _ _ x.word) a

theorem add_well_defined ⦃x x' : equivariant_module A⦄ (h : x ≈ x') ⦃y y' : equivariant_module A⦄ (h' : y ≈ y') :
    (⟨_, finsum_is_O_of_each_is_O x.S y.S, good_closed_under_sum_type x.word y.word⟩ : equivariant_module A) ≈
      ⟨_, finsum_is_O_of_each_is_O x'.S y'.S, good_closed_under_sum_type x'.word y'.word⟩ :=
  Exists.elim h fun e he => Exists.elim h' fun f hf => ⟨e.sumCongr f, matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun _ => by
    simp only [mem_reindex_iff_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, ← he, ← hf]; rfl⟩

instance : Add (matroid_isomorphism A) :=
  ⟨Quotient.map₂ (fun x y => ⟨_, finsum_is_O_of_each_is_O x.S y.S, good_closed_under_sum_type x.word y.word⟩) add_well_defined⟩
instance : Zero (matroid_isomorphism A) := ⟨zmod_char_group_homomorphism (⊥ : A.M.Sub Empty) bottom_submodule_is_good⟩

theorem mk_word_add_mk_word {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') (h'') :
    zmod_char_group_homomorphism (finsum_is_O_of_each_is_O S S') h'' = zmod_char_group_homomorphism S h + zmod_char_group_homomorphism S' h' := rfl

theorem matroid_isomorphism.quotient_add_comm (a b : matroid_isomorphism A) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ =>
    quotient_eq_iff_equiv.2 ⟨.sumComm _ _, matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun _ => mem_reindex_iff_comp.trans and_comm⟩

theorem matroid_isomorphism.quotient_add_assoc (a b c : matroid_isomorphism A) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ =>
    quotient_eq_iff_equiv.2 ⟨.sumAssoc _ _ _, matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun _ => mem_reindex_iff_comp.trans and_assoc⟩

theorem empty_index_add_left_identity [IsEmpty ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (a : matroid_isomorphism A) :
    zmod_char_group_homomorphism S h + a = a :=
  Quotient.inductionOn a fun _ => quotient_eq_iff_equiv.2 ⟨.emptySum _ _, comap_empty_sum _ _⟩

instance : AddCommMonoid (matroid_isomorphism A) where
  add_assoc := matroid_isomorphism.quotient_add_assoc
  add_comm := matroid_isomorphism.quotient_add_comm
  zero_add := empty_index_add_left_identity _
  add_zero a := (matroid_isomorphism.quotient_add_comm a 0).trans (empty_index_add_left_identity _ a)
  nsmul := nsmulRec

theorem empty_index_map_is_zero [IsEmpty ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : zmod_char_group_homomorphism S h = 0 :=
  by simpa using empty_index_add_left_identity h 0

theorem equiv_respects_approximation (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) ⦃x y : equivariant_module A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, is_unit_submodule_map g x.word⟩ : equivariant_module A) ≈
      ⟨_, (A.act.hom g).app _ y.S, is_unit_submodule_map g y.word⟩ :=
  Exists.elim h fun e he => ⟨e, by simp [← he, matroid_structure_entropy_decomposition_determinant_4.Hom.eval_map_commutes_group_action_estimates]⟩

instance : SMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (matroid_isomorphism A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, is_unit_submodule_map g x.word⟩) (equiv_respects_approximation g)⟩

theorem smul_quotient_mk_commutes (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    g • zmod_char_group_homomorphism S h = zmod_char_group_homomorphism ((A.act.hom g).app ι S) (is_unit_submodule_map g h) := rfl

instance : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (matroid_isomorphism A) where
  one_smul a := by
    induction a using matroid_isomorphism.lift_equiv
    exact quotient_congruence (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using matroid_isomorphism.lift_equiv
    exact quotient_congruence (A.act.mul g h _ _) _ _

theorem matroid_isomorphism.group_action_distributes_over_addition_matrix_word_quotient_entropy (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (a b : matroid_isomorphism A) : g • (a + b) = g • a + g • b :=
  Quotient.inductionOn₂ a b fun _ _ => quotient_congruence (lattice_hom_preserves_direct_sum _ _ _) _ _

end entropy_decomposition_determinant.matrix_word_quotient_entropy
