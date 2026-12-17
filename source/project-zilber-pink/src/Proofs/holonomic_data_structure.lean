module
public import Proofs.empty_module_placeholder_3
import Proofs.submodule_lattice_operations

@[expose] public section

open Matrix
noncomputable section
namespace entropy_decomposition_determinant.rank_nullity_intersection
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
universe u

structure valuation_matrix_data (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [fintype_nu : Fintype ν]
  [h_fintype_3 : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] valuation_matrix_data.fintype_nu valuation_matrix_data.h_fintype_3

namespace valuation_matrix_data
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R}

def eval (d : valuation_matrix_data R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.iInf_mem_x fun j => U (d.a j)).preimage_2 (ite_choice R Prod.snd) ⊓ preimage_2 d.k ⊥).map d.p

def surjective_pair_condition (d : valuation_matrix_data R A ι) : Prop := ∀ y z, ∃ x, multiplicative_action_instance R d.k x = y ∧ multiplicative_action_instance R d.p x = z

def gen (a : A) : valuation_matrix_data R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def bot_2 (ι : Type) : valuation_matrix_data R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : valuation_matrix_data R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : valuation_matrix_data R A ι) : valuation_matrix_data R A κ := ⟨d.a, d.k, t * d.p⟩
def height_sup_le_bounded_arithmetic_instances_3 (d d' : valuation_matrix_data R A ι) : valuation_matrix_data R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def sum_submodule (d : valuation_matrix_data R A ι) (d' : valuation_matrix_data R A κ) : valuation_matrix_data R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def mixed_transform (t : Matrix κ ι R) (d : valuation_matrix_data R A ι) (d' : valuation_matrix_data R A κ) : valuation_matrix_data R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
private theorem sum_elim_zero_iff_submodule_constructions {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => funext fun i => by cases i <;> simp [hf, hg]⟩

variable (U : A → M.Sub Unit)

theorem mv_polynomial_eval_in_subalgebra {d : valuation_matrix_data R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ multiplicative_action_instance M.W d.k x = 0 ∧ multiplicative_action_instance M.W d.p x = y := by
  constructor
  · rintro ⟨x, ⟨hU, hk⟩, rfl⟩
    exact ⟨x, Sub.mem_sub_iSup.1 (Sub.sub_comap_of_linearMap_mem.1 hU), Sub.mem_bot_iff_x.1 hk, rfl⟩
  · rintro ⟨x, hU, hk, rfl⟩
    exact ⟨x, ⟨Sub.sub_comap_of_linearMap_mem.2 (Sub.mem_sub_iSup.2 hU), Sub.mem_bot_iff_x.2 hk⟩, rfl⟩

theorem gen_eval_eq_U (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  rw [mv_polynomial_eval_in_subalgebra]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, fun _ => hy, graded_map_preserves_zero y, gl_rep_one y⟩⟩
  have one : multiplicative_action_instance M.W (gen a).p x = x := gl_rep_one (ι := Unit) x
  rw [← e, one]
  exact hx ()

theorem zero_system_eval_is_bot : (bot_2 ι).eval U = ⊥ := Sub.ext fun y => by
  rw [mv_polynomial_eval_in_subalgebra, Sub.mem_bot_iff_x]
  exact ⟨fun ⟨x, _, _, e⟩ => e ▸ graded_map_preserves_zero x, fun e => ⟨0, nofun, graded_map_preserves_zero _, e ▸ graded_map_preserves_zero _⟩⟩

theorem pow_eval_eq_pow_U (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical
  rw [mv_polynomial_eval_in_subalgebra, Sub.mem_sub_pow]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, hy, graded_map_preserves_zero y, gl_rep_one y⟩⟩
  rw [← e, show multiplicative_action_instance M.W (pow a ι).p x = x from gl_rep_one x]; exact hx

theorem divisibility_map_eval_commutes (t : Matrix κ ι R) (d : valuation_matrix_data R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.sub_map_map_comp t d.p _).symm

theorem eval_sup (d d' : valuation_matrix_data R A ι) : (d.height_sup_le_bounded_arithmetic_instances_3 d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [mv_polynomial_eval_in_subalgebra, Sub.sub_sup_mem_iff, valuation_matrix_data.height_sup_le_bounded_arithmetic_instances_3, block_diag_matrix_vec, matrix_vec_mul_fromCols, graded_map_preserves_zero, add_zero, zero_add,
    sum_elim_zero_iff_submodule_constructions]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk.1, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, rfl⟩

theorem product_eval_eq_product_eval (d : valuation_matrix_data R A ι) (d' : valuation_matrix_data R A κ) : (d.sum_submodule d').eval U = (d.eval U).sum_submodule (d'.eval U) := Sub.ext fun y => by
  simp only [mv_polynomial_eval_in_subalgebra, Sub.mem_sub_sup, valuation_matrix_data.sum_submodule, block_diag_matrix_vec, graded_map_preserves_zero, add_zero, zero_add, sum_elim_zero_iff_submodule_constructions]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk.1, rfl⟩, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, hk, e⟩, ⟨x', hx', hk', e'⟩⟩
    refine ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, funext fun i => ?_⟩
    cases i
    exacts [congrFun e _, congrFun e' _]

theorem contraction_eval_eq_inf_transpose (t : Matrix κ ι R) (d : valuation_matrix_data R A ι) (d' : valuation_matrix_data R A κ) :
    (d.mixed_transform t d').eval U = d.eval U ⊓ (d'.eval U).preimage_2 t := Sub.ext fun y => by
  simp only [Sub.submodule_inf_membership, Sub.mem_preimage_iff_x, mv_polynomial_eval_in_subalgebra, valuation_matrix_data.mixed_transform, matrix_toLin_fromRows, block_diag_matrix_vec, matrix_vec_mul_fromCols,
    graded_map_preserves_zero, add_zero, zero_add, sum_elim_zero_iff_submodule_constructions, action_neg_invariant, action_composition_group_action_height_bounds_2, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, ⟨_, fun j => hx (.inr j), hk', e.symm⟩⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, ⟨x', hx', hk', e⟩⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section surjective_pair_condition
theorem gen_is_holonomic (a : A) : (gen a : valuation_matrix_data R A Unit).surjective_pair_condition := fun _ z => ⟨z, funext nofun, gl_rep_one z⟩

omit [Fintype κ] in
theorem surjective_pair_condition.map {t : Matrix κ ι R} (ht : Function.Surjective (multiplicative_action_instance R t)) {d : valuation_matrix_data R A ι} (h : d.surjective_pair_condition) :
    (d.map t).surjective_pair_condition := fun y z => by
  obtain ⟨w, rfl⟩ := ht z
  obtain ⟨x, hx, e⟩ := h y w
  exact ⟨x, hx, (action_composition_group_action_height_bounds_2 t d.p x).trans (congrArg _ e)⟩

omit [Fintype ι] [Fintype κ] in
theorem surjective_pair_condition.sum_submodule {d : valuation_matrix_data R A ι} {d' : valuation_matrix_data R A κ} (h : d.surjective_pair_condition) (h' : d'.surjective_pair_condition) : (d.sum_submodule d').surjective_pair_condition := by
  unfold valuation_matrix_data.surjective_pair_condition valuation_matrix_data.sum_submodule
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl i)) (fun i => z (.inl i))
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inr i)) (fun i => z (.inr i))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> funext i <;> cases i <;> simp [block_diag_matrix_vec, hx, hx', e, e']

theorem surjective_pair_condition.mixed_transform (t : Matrix κ ι R) {d : valuation_matrix_data R A ι} {d' : valuation_matrix_data R A κ} (h : d.surjective_pair_condition) (h' : d'.surjective_pair_condition) :
    (d.mixed_transform t d').surjective_pair_condition := by
  unfold valuation_matrix_data.surjective_pair_condition valuation_matrix_data.mixed_transform
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl (.inl i))) z
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inl (.inr i))) (multiplicative_action_instance R t z - fun i => y (.inr i))
  refine ⟨Sum.elim x x', funext fun i => ?_, ?_⟩
  · rcases i with (i | i) | i <;> simp [matrix_toLin_fromRows, block_diag_matrix_vec, matrix_vec_mul_fromCols, action_neg_invariant, action_composition_group_action_height_bounds_2, hx, hx', e, e']
  · simp [matrix_vec_mul_fromCols, e]
end surjective_pair_condition

theorem holonomic_decomposition (d : valuation_matrix_data R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.surjective_pair_condition → Function.Surjective (multiplicative_action_instance R (fromRows k p))) ∧ ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.iInf_mem_x (fun j => U (a j)) ⊓ preimage_2 k ⊥).map p := by
  let e := Fintype.equivFin d.ν
  let f := Fintype.equivFin d.μ
  let E : Unit × Fin _ ≃ d.ν := (Equiv.punitProd _).trans e.symm
  refine ⟨_, _, d.a ∘ e.symm, d.k.submatrix f.symm E, d.p.submatrix id E, fun h w => ?_, fun M U => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h (fun i => w (.inl (f i))) (fun i => w (.inr i))
    refine ⟨x ∘ E, funext fun i => ?_⟩
    rcases i with i | i <;> simp [matrix_toLin_fromRows, matrix_vec_mul_submatrix, Function.comp_def, hx, hx']
  · refine Sub.ext fun y => ?_
    rw [mv_polynomial_eval_in_subalgebra, Sub.mem_map_iff_exists]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      refine ⟨x ∘ E, ⟨Sub.mem_sub_iSup.2 fun j => hx _, Sub.mem_bot_iff_x.2 ?_⟩, ?_⟩
      · ext i
        simp [matrix_vec_mul_submatrix, Function.comp_def, hk]
      · simp [matrix_vec_mul_submatrix, Function.comp_def]
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ E.symm, fun j => ?_, funext fun i => ?_, (matrix_vec_mul_submatrix d.p id E x).symm⟩
      · have := Sub.mem_sub_iSup.1 hx (e j)
        rw [Function.comp_apply, e.symm_apply_apply] at this
        exact this
      · simpa [matrix_vec_mul_submatrix] using congrFun (Sub.mem_bot_iff_x.1 (Sub.mem_preimage_iff_x.1 hk)) (f i)
end valuation_matrix_data

theorem rank_subtraction_for_submodule_map {R : Type} [CommRing R] (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.atom_2 ((S ⊓ preimage_2 k ⊥).map p) = N.atom_2 (S.map (fromRows k p)) - N.atom_2 (S.map k) := by
  classical
  have e : (S.map (fromRows k p)).preimage_2 (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ preimage_2 k ⊥).map p := by
    refine Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, ⟨hx, hk⟩, e⟩ => ⟨x, hx, ?_⟩⟩
    · rw [matrix_toLin_fromRows, matrix_toLin_fromRows, graded_map_preserves_zero, gl_rep_one] at e
      exact ⟨x, ⟨hx, Sub.mem_bot_iff_x.2 (funext fun i => congrFun e (.inl i))⟩, funext fun i => congrFun e (.inr i)⟩
    · rw [matrix_toLin_fromRows, matrix_toLin_fromRows, graded_map_preserves_zero, gl_rep_one, ← e, Sub.mem_bot_iff_x.1 (Sub.mem_preimage_iff_x.1 hk)]
  have key := N.degree_right_inverse_formula (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1)
    (fromRows (1 : Matrix κ κ R) 0) (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]; simp [fromBlocks_one])
    (by simp [fromCols_mul_fromRows]) h
  rw [e, Sub.sub_map_map_comp, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
  linarith

theorem dim_subtraction_for_submodule_map {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    finite_strict_complete_distance.theta_log_map ((S ⊓ preimage_2 k ⊥).map p : M.Sub ι) =
      finite_strict_complete_distance.theta_log_map (S.map (fromRows k p) : M.Sub _) - finite_strict_complete_distance.theta_log_map (S.map k : M.Sub κ) := by
  have e₁ := finite_strict_complete_distance.rank_map_decomposition k S
  have e₂ := finite_strict_complete_distance.rank_map_decomposition (fromRows k p) S
  have e₃ := finite_strict_complete_distance.rank_map_decomposition p (S ⊓ preimage_2 k ⊥)
  have : S ⊓ preimage_2 k ⊥ ⊓ preimage_2 p ⊥ = S ⊓ preimage_2 (fromRows k p) ⊥ := Sub.ext fun x => by
    simp only [Sub.submodule_inf_membership, Sub.mem_preimage_iff_x, Sub.mem_bot_iff_x, matrix_toLin_fromRows, valuation_matrix_data.sum_elim_zero_iff_submodule_constructions, and_assoc]
  rw [this] at e₃
  linarith

end entropy_decomposition_determinant.rank_nullity_intersection
