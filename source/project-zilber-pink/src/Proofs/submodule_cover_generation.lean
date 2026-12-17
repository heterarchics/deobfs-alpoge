module

public import Proofs.submodule_lattice_operations_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.submodule_constructions
open matroid_structure_entropy_decomposition_determinant_4
universe u
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {𝒰 : Set (M.Sub Unit)}

def sub_equiv_mapped_inductive (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R)
    (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ multiplicative_action_instance M.W k x = 0 ∧ multiplicative_action_instance M.W p x = y

private theorem sum_elim_zero_iff_submodule_constructions {α β : Type} {f : α → M.W} {g : β → M.W} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

theorem sub_equiv_mapped_inductive.gen {U} (hU : U ∈ 𝒰) : sub_equiv_mapped_inductive 𝒰 U :=
  ⟨Unit, Empty, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => by
    simp; exact ⟨fun h _ => h, (· ())⟩⟩

theorem sub_equiv_mapped_inductive.bot_2 : sub_equiv_mapped_inductive 𝒰 (⊥ : M.Sub ι) :=
  ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, 0, 0, (·.elim), fun y => by
    simp [eq_comm]⟩

theorem sub_equiv_mapped_inductive.map (t : Matrix κ ι R) {A : M.Sub ι} (h : sub_equiv_mapped_inductive 𝒰 A) : sub_equiv_mapped_inductive 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  exact ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => by
    simp [hA, action_composition_group_action_height_bounds_2, and_assoc]⟩

theorem sub_equiv_mapped_inductive.preimage_2 (t : Matrix κ ι R) {B : M.Sub κ} (h : sub_equiv_mapped_inductive 𝒰 B) : sub_equiv_mapped_inductive 𝒰 (B.preimage_2 t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨n ⊕ ι, m ⊕ κ, inferInstance, inferInstance, Sum.elim U fun _ => ⊤,
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols p (-t)), ite_choice R Sum.inr,
    Sum.forall.2 ⟨hU, fun _ => .inr rfl⟩, fun y => ?_⟩
  simp only [Sub.mem_preimage_iff_x, hB, matrix_toLin_fromRows, matrix_vec_mul_fromCols, graded_map_preserves_zero, action_neg_invariant, add_zero,
    add_neg_eq_zero, reindex_map_apply_eq_comp, sum_elim_zero_iff_submodule_constructions, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Sub.submodule_top_carrier, Submodule.mem_top, implies_true, and_true]
  constructor
  · rintro ⟨x, hx, hk, hp⟩
    exact ⟨Sum.elim x y, hx, ⟨hk, hp⟩, Sum.elim_comp_inr _ _⟩
  · rintro ⟨w, hw, ⟨hk, hp⟩, rfl⟩
    exact ⟨_, hw, hk, hp⟩

theorem sub_equiv_mapped_inductive.height_sup_le_bounded_arithmetic_instances_3 {A B : M.Sub ι} (h : sub_equiv_mapped_inductive 𝒰 A) (h' : sub_equiv_mapped_inductive 𝒰 B) : sub_equiv_mapped_inductive 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'), Matrix.fromCols p p',
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.submodule_sup_carrier, Submodule.mem_sup, hA, hB, matrix_toLin_fromRows, matrix_vec_mul_fromCols, graded_map_preserves_zero, add_zero,
    zero_add, sum_elim_zero_iff_submodule_constructions, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, hw, hk, rfl⟩, _, ⟨_, hw', hk', rfl⟩, rfl⟩

theorem sub_equiv_mapped_inductive.good_map_inter {A B : M.Sub ι} (h : sub_equiv_mapped_inductive 𝒰 A) (h' : sub_equiv_mapped_inductive 𝒰 B) : sub_equiv_mapped_inductive 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'))
      (Matrix.fromCols p (-p')), Matrix.fromCols p 0, Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, hA, hB, matrix_toLin_fromRows, matrix_vec_mul_fromCols, graded_map_preserves_zero, action_neg_invariant,
    add_zero, zero_add, add_neg_eq_zero, sum_elim_zero_iff_submodule_constructions, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', hp⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, hp.symm⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, hw, hk, rfl⟩, _, hw', hk', hp.symm⟩

theorem of_2 {A : M.Sub ι} (h : sub_module_closure_inductive 𝒰 ι A) : sub_equiv_mapped_inductive 𝒰 A := by
  induction h with
  | gen hU => exact sub_equiv_mapped_inductive.gen hU
  | bot => exact sub_equiv_mapped_inductive.bot_2
  | inf _ _ ha hb => exact ha.good_map_inter hb
  | sup _ _ ha hb => exact ha.height_sup_le_bounded_arithmetic_instances_3 hb
  | map t _ ha => exact ha.map t
  | comap t _ hb => exact hb.preimage_2 t

theorem sub_equiv_mapped_inductive.fin {A : M.Sub ι} (h : sub_equiv_mapped_inductive 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.iInf_mem_x U ⊓ Sub.preimage_2 k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let e := Fintype.equivFin n
  let e' := Fintype.equivFin m
  let g : n → Unit × Fin (Fintype.card n) := fun j => ((), e j)
  refine ⟨_, _, U ∘ e.symm, ite_choice R e'.symm * k * ite_choice R g, p * ite_choice R g, fun j => hU _, ?_⟩
  ext y
  rw [hA, Sub.mem_map_iff_exists]
  simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Sub.mem_sub_iSup, Sub.mem_preimage_iff_x, Sub.sub_bot_coe,
    Submodule.mem_bot, action_composition_group_action_height_bounds_2, reindex_map_apply_eq_comp]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨fun q => x (e.symm q.2), ⟨fun j => hx _, by simp [g, Function.comp_def, hk]; rfl⟩,
      by simp [g, Function.comp_def]⟩
  · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
    refine ⟨z ∘ g, fun j => by simpa [g] using hz (e j), funext fun j => ?_, rfl⟩
    simpa using congrFun hk (e' j)

end entropy_decomposition_determinant.submodule_constructions
