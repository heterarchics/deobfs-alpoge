module

public import Proofs.empty_module_placeholder_3
import Proofs.submodule_lattice_basic

@[expose] public section

open Matrix
noncomputable section
namespace entropy_decomposition_determinant.rank_nullity_intersection
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
universe u

structure valuation_matrix_data (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [fintype_nu : Fintype ν]
  [h_fintype_2 : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] valuation_matrix_data.fintype_nu valuation_matrix_data.h_fintype_2

namespace valuation_matrix_data
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R}

def eval (d : valuation_matrix_data R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.Sub_prod fun j => U (d.a j)).reindex_T (if_then_pick R Prod.snd) ⊓ reindex_T d.k ⊥).map d.p

def surjective_pair_condition (d : valuation_matrix_data R A ι) : Prop := ∀ y z, ∃ x, base_tag_true R d.k x = y ∧ base_tag_true R d.p x = z

def gen (a : A) : valuation_matrix_data R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def app_bot (ι : Type) : valuation_matrix_data R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : valuation_matrix_data R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : valuation_matrix_data R A ι) : valuation_matrix_data R A κ := ⟨d.a, d.k, t * d.p⟩
def sup_2 (d d' : valuation_matrix_data R A ι) : valuation_matrix_data R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def Sub_sum (d : valuation_matrix_data R A ι) (d' : valuation_matrix_data R A κ) : valuation_matrix_data R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def mixed_transform (t : Matrix κ ι R) (d : valuation_matrix_data R A ι) (d' : valuation_matrix_data R A κ) : valuation_matrix_data R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
variable (U : A → M.Sub Unit)

theorem mem_eval_iff_exists_solution_holonomic_data_evaluation_2 {d : valuation_matrix_data R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ base_tag_true M.W d.k x = 0 ∧ base_tag_true M.W d.p x = y := by
  simp only [eval, mem_sub_map, mem_submodule_inf_iff, mem_sub_iSup, mem_sub_comap, reindex_map_apply_eq_comp, mem_submodule_bot_iff, and_assoc]
  rfl

private theorem sum_elim_eq_zero_iff_submodule_constructions {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem eval_gen_eq_U (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  simp only [mem_eval_iff_exists_solution_holonomic_data_evaluation_2, gen, mulVec_zero_2, mulVec_one_x]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩

theorem eval_zero_determinant_is_bot : (app_bot ι).eval U = ⊥ := sub_map_zero _

theorem eval_pow_determinant (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [mem_eval_iff_exists_solution_holonomic_data_evaluation_2, pow, mulVec_zero_2, mulVec_one_x, mem_sub_pow]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩

theorem eval_map_determinant (t : Matrix κ ι R) (d : valuation_matrix_data R A ι) : (d.map t).eval U = (d.eval U).map t :=
  (Sub.map_map_composition_hahn_series_coefficients_and_embeddings ..).symm

theorem eval_sup (d d' : valuation_matrix_data R A ι) : (d.sup_2 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [submodule_sup_mem_iff, mem_eval_iff_exists_solution_holonomic_data_evaluation_2, sup_2, matrix_toLin_fromBlocks, matrix_toLin_fromCols, mulVec_zero_2, zero_add, add_zero, sum_elim_eq_zero_iff_submodule_constructions]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩

theorem eval_determinant_holonomic_data_evaluation_2 (d : valuation_matrix_data R A ι) (d' : valuation_matrix_data R A κ) : (d.Sub_sum d').eval U = (d.eval U).Sub_sum (d'.eval U) :=
  Sub.ext fun y => by
    simp only [mem_sub_sup, mem_eval_iff_exists_solution_holonomic_data_evaluation_2, Sub_sum, matrix_toLin_fromBlocks, mulVec_zero_2, zero_add, add_zero, sum_elim_eq_zero_iff_submodule_constructions]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩

theorem eval_determinant_holonomic_data_evaluation_3 (t : Matrix κ ι R) (d : valuation_matrix_data R A ι) (d' : valuation_matrix_data R A κ) :
    (d.mixed_transform t d').eval U = d.eval U ⊓ (d'.eval U).reindex_T t := Sub.ext fun y => by
  simp only [mem_submodule_inf_iff, mem_sub_comap, mem_eval_iff_exists_solution_holonomic_data_evaluation_2, mixed_transform, matrix_toLin_fromRows, matrix_toLin_fromBlocks, matrix_toLin_fromCols, mulVec_zero_2, matrix_toLin_neg_apply,
    mulVec_mul_assoc, zero_add, add_zero, sum_elim_eq_zero_iff_submodule_constructions, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section surjective_pair_condition
theorem gen_is (a : A) : (gen a : valuation_matrix_data R A Unit).surjective_pair_condition := fun _ z => ⟨z, funext Empty.rec, mulVec_one_x z⟩

omit [Fintype κ] in
theorem surjective_pair_condition.map {t : Matrix κ ι R} (ht : Function.Surjective (base_tag_true R t)) {d : valuation_matrix_data R A ι} (h : d.surjective_pair_condition) :
    (d.map t).surjective_pair_condition := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, mulVec_mul_assoc ..⟩

omit [Fintype ι] [Fintype κ] in
theorem surjective_pair_condition.Sub_sum {d : valuation_matrix_data R A ι} {d' : valuation_matrix_data R A κ} (h : d.surjective_pair_condition) (h' : d'.surjective_pair_condition) : (d.Sub_sum d').surjective_pair_condition := by
  change ∀ y z, ∃ x, base_tag_true R (fromBlocks d.k 0 0 d'.k) x = y ∧ base_tag_true R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [matrix_toLin_fromBlocks, mulVec_zero_2, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]

theorem surjective_pair_condition.mixed_transform (t : Matrix κ ι R) {d : valuation_matrix_data R A ι} {d' : valuation_matrix_data R A κ} (h : d.surjective_pair_condition) (h' : d'.surjective_pair_condition) :
    (d.mixed_transform t d').surjective_pair_condition := by
  change ∀ y z, ∃ x, base_tag_true R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p))) x = y ∧
    base_tag_true R (fromCols d.p (0 : Matrix ι d'.ν R)) x = z
  simp only [matrix_toLin_fromRows, matrix_toLin_fromBlocks, matrix_toLin_fromCols, mulVec_zero_2, matrix_toLin_neg_apply, mulVec_mul_assoc, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (base_tag_true R t z - y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end surjective_pair_condition

theorem determinant_normal_form (d : valuation_matrix_data R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.surjective_pair_condition → Function.Surjective (base_tag_true R (fromRows k p))) ∧ ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.Sub_prod (fun j => U (a j)) ⊓ reindex_T k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e : Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back : ∀ {W : Type _} (x : d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [matrix_toLin_fromRows, matrix_toLin_submatrix, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel : ∀ z : d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [mem_eval_iff_exists_solution_holonomic_data_evaluation_2, mem_sub_map, mem_submodule_inf_iff, mem_sub_iSup, mem_sub_comap, matrix_toLin_submatrix, mem_submodule_bot_iff, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end valuation_matrix_data

theorem rank_nullity_intersection_map {R : Type} [CommRing R] (N : norm_structure_entropy_decomposition_determinant.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.atom_2 ((S ⊓ reindex_T k ⊥).map p) = N.atom_2 (S.map (fromRows k p)) - N.atom_2 (S.map k) := by
  classical
  have split := norm_structure_entropy_decomposition_determinant.degree_of_right_inverse (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub : (S.map (fromRows k p)).reindex_T (fromRows 0 1) = (S ⊓ reindex_T k ⊥).map p := Sub.ext fun y => by
    simp only [mem_sub_comap, mem_sub_map, mem_submodule_inf_iff, mem_submodule_bot_iff, matrix_toLin_fromRows, mulVec_zero_2, mulVec_one_x, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.map_map_composition_hahn_series_coefficients_and_embeddings, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]

theorem dimension_intersection_map {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    finite_strict_complete_distance.neg_log ((S ⊓ reindex_T k ⊥).map p : M.Sub ι) =
      finite_strict_complete_distance.neg_log (S.map (fromRows k p) : M.Sub _) - finite_strict_complete_distance.neg_log (S.map k : M.Sub κ) := by
  have kernel : reindex_T (fromRows k p) (⊥ : M.Sub _) = reindex_T k ⊥ ⊓ reindex_T p ⊥ := Sub.ext fun x => by
    simp [matrix_toLin_fromRows, funext_iff]
  have h₁ := finite_strict_complete_distance.entropy_map_add_comap k S
  have h₂ := finite_strict_complete_distance.entropy_map_add_comap (fromRows k p) S
  have h₃ := finite_strict_complete_distance.entropy_map_add_comap p (S ⊓ reindex_T k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith

end entropy_decomposition_determinant.rank_nullity_intersection
