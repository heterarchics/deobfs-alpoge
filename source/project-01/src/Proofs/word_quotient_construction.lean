module

public import Proofs.matrix_vec_mul_properties

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open adelic_structure

structure equivariant_module (A : adelic_structure) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.sub_module_closure_inductive S
attribute [instance] equivariant_module.fin

variable {A : adelic_structure} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : adelic_structure) : Setoid (equivariant_module A) where
  r x y := ∃ e : x.ι ≃ y.ι, bounded_equiv e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, equiv_refl_map _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, equiv_trans_map, e.self_trans_symm, equiv_refl_map]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← equiv_trans_map, h, h']⟩ }

def structure_sigma_decomposition_and_lattice (A : adelic_structure) : Type 1 := Quotient (inferInstance : Setoid (equivariant_module A))

def mk_word (S : A.M.Sub ι) (h : A.sub_module_closure_inductive S) : structure_sigma_decomposition_and_lattice A := Quotient.mk _ ⟨ι, S, h⟩

theorem mk_word_eq_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} : mk_word S h = mk_word S' h' ↔ ∃ e : ι ≃ κ, bounded_equiv e S = S' :=
  Quotient.eq

theorem mk_word_map_eq (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (h') : mk_word (bounded_equiv e S) h' = mk_word S h :=
  (mk_word_eq_iff.2 ⟨e, rfl⟩).symm

theorem mk_word_eq_of_eq {S S' : A.M.Sub ι} (e : S = S') (h h') : mk_word S h = mk_word S' h' := by subst e; rfl

@[elab_as_elim]
theorem structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule {P : structure_sigma_decomposition_and_lattice A → Prop} (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.sub_module_closure_inductive S), P (mk_word S h))
    (a : structure_sigma_decomposition_and_lattice A) : P a := Quotient.ind (fun x => h x.ι x.S x.word) a

theorem add_word_quotient_well_defined ⦃x x' : equivariant_module A⦄ (h : x ≈ x') ⦃y y' : equivariant_module A⦄ (h' : y ≈ y') :
    (⟨_, sub_equiv_congr x.S y.S, vanishing_product x.word y.word⟩ : equivariant_module A) ≈ ⟨_, sub_equiv_congr x'.S y'.S, vanishing_product x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [sum_congr_map, h, h']⟩

instance : Add (structure_sigma_decomposition_and_lattice A) := ⟨Quotient.map₂ (fun x y => ⟨_, sub_equiv_congr x.S y.S, vanishing_product x.word y.word⟩) add_word_quotient_well_defined⟩
instance : Zero (structure_sigma_decomposition_and_lattice A) := ⟨mk_word (⊥ : A.M.Sub Empty) bot_vanishing⟩

theorem mk_word_add_mk_word {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') (h'') :
    mk_word (sub_equiv_congr S S') h'' = mk_word S h + mk_word S' h' := rfl

theorem structure_sigma_decomposition_and_lattice.add_comm_quotient (a b : structure_sigma_decomposition_and_lattice A) : a + b = b + a := by
  induction a using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
  induction b using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
  exact mk_word_eq_iff.2 ⟨_, sum_comm_map _ _⟩

theorem structure_sigma_decomposition_and_lattice.add_assoc_quotient (a b c : structure_sigma_decomposition_and_lattice A) : a + b + c = a + (b + c) := by
  induction a using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
  induction b using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
  induction c using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
  exact mk_word_eq_iff.2 ⟨_, sum_assoc_map _ _ _⟩

theorem word_quotient_empty_add [IsEmpty ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (a : structure_sigma_decomposition_and_lattice A) : mk_word S h + a = a := by
  induction a using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
  exact mk_word_eq_iff.2 ⟨_, empty_sum_map _ _⟩

instance : AddCommMonoid (structure_sigma_decomposition_and_lattice A) where
  add_assoc := structure_sigma_decomposition_and_lattice.add_assoc_quotient
  add_comm := structure_sigma_decomposition_and_lattice.add_comm_quotient
  zero_add := word_quotient_empty_add _
  add_zero a := (structure_sigma_decomposition_and_lattice.add_comm_quotient a 0).trans (word_quotient_empty_add _ a)
  nsmul := nsmulRec

theorem quotient_of_empty_index_is_zero [IsEmpty ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : mk_word S h = 0 :=
  (add_zero _).symm.trans (word_quotient_empty_add h 0)

theorem quotient_smul_respects_equivalence (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) ⦃x y : equivariant_module A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, act_preserves g x.word⟩ : equivariant_module A) ≈ ⟨_, (A.act.hom g).app _ y.S, act_preserves g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).graded_component_homomorphism_compat _ _).symm.trans (congrArg _ h)⟩

instance : SMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (structure_sigma_decomposition_and_lattice A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, act_preserves g x.word⟩) (quotient_smul_respects_equivalence g)⟩

theorem smul_quotient_mk_commutes (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    g • mk_word S h = mk_word ((A.act.hom g).app ι S) (act_preserves g h) := rfl

instance : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (structure_sigma_decomposition_and_lattice A) where
  one_smul a := by
    induction a using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
    exact mk_word_eq_of_eq (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
    exact mk_word_eq_of_eq (A.act.mul g h _ _) _ _

theorem structure_sigma_decomposition_and_lattice.smul_add_distrib (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (a b : structure_sigma_decomposition_and_lattice A) : g • (a + b) = g • a + g • b := by
  induction a using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
  induction b using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule
  exact mk_word_eq_of_eq (lattice_hom_preserves_direct_sum _ _ _) _ _

end entropy_decomposition_determinant.matrix_word_quotient_entropy
