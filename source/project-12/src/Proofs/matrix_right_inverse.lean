module

public import Proofs.empty_module_placeholder_7
import Proofs.submodule_rank_relation
import Proofs.submodule_lattice_basic
import Proofs.holonomic_data_structure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

abbrev matrix_map_int_to_ring (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def surjective_pair_condition {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem matrix_right_inverse_iff_exists_mul_eq_one {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ R} :
    surjective_pair_condition v ↔ ∃ s : Matrix κ ρ R, v * s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!

private theorem full_rank_iff_surjective {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : surjective_pair_condition v ↔ Function.Surjective (base_tag_true R v) := by
  classical
  exact matrix_right_inverse_iff_exists_mul_eq_one.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem surjective_pair_condition.sup_map_matrix {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : surjective_pair_condition t) : surjective_pair_condition (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩

private theorem surjective_pair_condition.zmod_truncate {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : surjective_pair_condition (Matrix.fromRows k p)) : surjective_pair_condition k :=
  full_rank_iff_surjective.2 fun y =>
    let ⟨x, hx⟩ := full_rank_iff_surjective.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((matrix_toLin_fromRows k p x).symm.trans hx)).1⟩

namespace matroid_structure_entropy_decomposition_determinant_2
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R}

def Sub.matrix_image {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.Sub_scaled (fun j => v j i) (U i)

theorem Sub.matrix_image_eq_map {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.matrix_image v U = (Sub.Sub_prod U).map fun j (p : Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.finset_sup_sub_coe ..).trans (Finset.sup_univ_eq_iSup _)).trans (ultrafilter_limit_completeness.sup_span_matrix_eq_map v U))
theorem Sub.matrix_image_map_mul {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.matrix_image v U).map p = Sub.matrix_image (p * v) U := by
  rw [Sub.matrix_image_eq_map, Sub.matrix_image_eq_map]
  exact Sub.sub_map_map ..
private theorem Sub.matrix_image_unit_col_eq_map {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.Sub_prod U).map t = Sub.matrix_image (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.matrix_image_eq_map (Matrix.of fun r j => t r ((), j)) U).symm
end matroid_structure_entropy_decomposition_determinant_2

theorem finite_strict_complete_distance.matrix_image_eq_iSup {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v U : M.Sub ρ) = ⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _

inductive SubmoduleExpression (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : SubmoduleExpression R A Unit
  | bot (ι : Type) [Fintype ι] : SubmoduleExpression R A ι
  | inf {ι : Type} [Fintype ι] (w w' : SubmoduleExpression R A ι) : SubmoduleExpression R A ι
  | sup {ι : Type} [Fintype ι] (w w' : SubmoduleExpression R A ι) : SubmoduleExpression R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubmoduleExpression R A ι) : SubmoduleExpression R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubmoduleExpression R A κ) : SubmoduleExpression R A ι

inductive FullRankSubmoduleExpression (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : FullRankSubmoduleExpression R A Unit
  | Sub_sum {ι κ : Type} [Fintype ι] [Fintype κ] (e : FullRankSubmoduleExpression R A ι) (e' : FullRankSubmoduleExpression R A κ) : FullRankSubmoduleExpression R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : surjective_pair_condition t) (e : FullRankSubmoduleExpression R A ι) : FullRankSubmoduleExpression R A κ
  | mixed_transform {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : FullRankSubmoduleExpression R A ι) (e' : FullRankSubmoduleExpression R A κ) :
      FullRankSubmoduleExpression R A ι

variable {R : Type} [CommRing R] {A : Type}

def SubmoduleExpression.eval {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], SubmoduleExpression R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @SubmoduleExpression.bot _ _ _ _ _ => ⊥
  | _, _, @SubmoduleExpression.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @SubmoduleExpression.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @SubmoduleExpression.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @SubmoduleExpression.comap _ _ _ _ _ _ _ t w => (w.eval U).reindex_T t

def FullRankSubmoduleExpression.eval {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], FullRankSubmoduleExpression R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @FullRankSubmoduleExpression.Sub_sum _ _ _ _ _ _ _ e e' => (e.eval U).Sub_sum (e'.eval U)
  | _, _, @FullRankSubmoduleExpression.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @FullRankSubmoduleExpression.mixed_transform _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).reindex_T t

theorem matroid_structure_entropy_decomposition_determinant_2.complete_2 {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (Set.range U) ι S ↔ ∃ w : SubmoduleExpression R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t

private theorem SubmoduleExpression.to_diagonal {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) : ∃ d : rank_nullity_intersection.valuation_matrix_data R (Option A) ι,
    ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [rank_nullity_intersection.valuation_matrix_data.eval_gen_eq_U]; rfl⟩
  | bot ι => exact ⟨.app_bot ι, fun M U => by rw [rank_nullity_intersection.valuation_matrix_data.eval_zero_determinant_is_bot]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.mixed_transform 1 d', fun M U => by rw [rank_nullity_intersection.valuation_matrix_data.eval_determinant_holonomic_data_evaluation_3, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one, SubmoduleExpression.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.sup_2 d', fun M U => by rw [rank_nullity_intersection.valuation_matrix_data.eval_sup, SubmoduleExpression.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [rank_nullity_intersection.valuation_matrix_data.eval_map_determinant, SubmoduleExpression.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(rank_nullity_intersection.valuation_matrix_data.pow none _).mixed_transform t d, fun M U => by
      rw [rank_nullity_intersection.valuation_matrix_data.eval_determinant_holonomic_data_evaluation_3, rank_nullity_intersection.valuation_matrix_data.eval_pow_determinant, Option.elim_none, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_top, top_inf_eq, SubmoduleExpression.eval, hd]⟩

private theorem FullRankSubmoduleExpression.to_diagonal {ι : Type} [Fintype ι] (e : FullRankSubmoduleExpression R A ι) : ∃ d : rank_nullity_intersection.valuation_matrix_data R A ι, d.surjective_pair_condition ∧
    ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, rank_nullity_intersection.valuation_matrix_data.gen_is a, fun M U => by rw [rank_nullity_intersection.valuation_matrix_data.eval_gen_eq_U]; rfl⟩
  | Sub_sum _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.Sub_sum d', h.Sub_sum h', fun M U => by rw [rank_nullity_intersection.valuation_matrix_data.eval_determinant_holonomic_data_evaluation_2, FullRankSubmoduleExpression.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (full_rank_iff_surjective.1 ht), fun M U => by rw [rank_nullity_intersection.valuation_matrix_data.eval_map_determinant, FullRankSubmoduleExpression.eval, hd]⟩
  | mixed_transform t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.mixed_transform t d', h.mixed_transform t h', fun M U => by rw [rank_nullity_intersection.valuation_matrix_data.eval_determinant_holonomic_data_evaluation_3, FullRankSubmoduleExpression.eval, hd, hd']⟩

theorem SubmoduleExpression.normal_form {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit),
        w.eval U = (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod (fun j => (a j).elim ⊤ U) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T k ⊥).map p :=
  let ⟨d, hd⟩ := w.to_diagonal
  let ⟨n, m, a, k, p, _, h⟩ := d.determinant_normal_form
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem FullRankSubmoduleExpression.normal_form {ι : Type} [Fintype ι] (e : FullRankSubmoduleExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      surjective_pair_condition (Matrix.fromRows k p) ∧ ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit),
        e.eval U = (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod (fun j => U (a j)) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T k ⊥).map p :=
  let ⟨d, surjective_cover, hd⟩ := e.to_diagonal
  let ⟨n, m, a, k, p, surj, h⟩ := d.determinant_normal_form
  ⟨n, m, a, k, p, full_rank_iff_surjective.2 (surj surjective_cover), fun M U => (hd M U).trans (h M U)⟩

theorem SubmoduleExpression.rank_eval_formula {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : finite_strict_complete_distance.{u} R) (U : A → M.Sub Unit), finite_strict_complete_distance.log_cubed_bound (M := M) (w.eval U) =
        finite_strict_complete_distance.log_cubed_bound (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun j => (a j).elim ⊤ U) -
          finite_strict_complete_distance.log_cubed_bound (M := M) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.normal_form
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, rank_nullity_intersection.dimension_intersection_map, matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_unit_col_eq_map, matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_unit_col_eq_map]
theorem SubmoduleExpression.weight_eval_tendsto {I : Type*} (l : Filter I) (M : I → finite_strict_complete_distance.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : finite_strict_complete_distance.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => finite_strict_complete_distance.log_cubed_bound (M := M i) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (finite_strict_complete_distance.log_cubed_bound (M := N) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) :
    Tendsto (fun i => finite_strict_complete_distance.log_cubed_bound (M := M i) (w.eval (U i))) l (𝓝 (finite_strict_complete_distance.log_cubed_bound (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := SubmoduleExpression.rank_eval_formula.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
theorem SubmoduleExpression.weight_eval_bounded_by_generator_list {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) : ∃ (l : List A), ∀ (M : finite_strict_complete_distance.{u} R)
    (U V : A → M.Sub Unit), valued_lattice.join_meet_val_diff (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => valued_lattice.join_meet_val_diff (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [SubmoduleExpression.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (valued_lattice.dist_self_eq_zero_modular_lattice_metric _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (valued_lattice.triangle_inequality_relation _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((valued_lattice.dist_inf_le_dist ..).trans (h ..)) ?_)
    rw [SubmoduleExpression.eval, inf_comm, inf_comm (w.eval V)]
    exact (valued_lattice.dist_inf_le_dist ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (valued_lattice.triangle_inequality_relation _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((valued_lattice.dist_sup_le_dist ..).trans (h ..)) ?_)
    rw [SubmoduleExpression.eval, sup_comm, sup_comm (w.eval V)]
    exact (valued_lattice.dist_sup_le_dist ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (finite_strict_complete_distance.rel_map_le_matroid_filtration_valuation ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (finite_strict_complete_distance.rel_comap_le_matroid_filtration_valuation ..).trans (h ..)⟩
theorem rational_matrix_integer_clearing_entropy_decomposition_determinant {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} ℚ) (U : κ → M.Sub Unit), matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v U = matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image (matrix_map_int_to_ring ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit : IsUnit (v.den : ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_eq_map, matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_eq_map, ← matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq unit (fun j p => matrix_map_int_to_ring ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm

namespace norm_structure_entropy_decomposition_determinant
variable (N : norm_structure_entropy_decomposition_determinant.{u} R)
private theorem map_preserves_lattice_membership {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : surjective_pair_condition t)
    {S : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := matrix_right_inverse_iff_exists_mul_eq_one.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem holds_for_eval_mem {U : A → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : FullRankSubmoduleExpression R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | Sub_sum _ _ a b => exact N.sum_submodule_mem _ a _ b
  | map t ht _ a => exact N.map_preserves_lattice_membership ht a
  | mixed_transform t _ _ a b => exact N.inf_image_preserves_Q t _ a _ b
theorem span_target_in_B {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (boolean_component_weight : surjective_pair_condition v)
    {U : κ → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := boolean_component_weight
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_eq_map]
  refine N.map_preserves_lattice_membership (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (pi_feasible_set hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
def span_relation_weighted_sum_generators (U : A → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : FullRankSubmoduleExpression R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end norm_structure_entropy_decomposition_determinant

theorem FullRankSubmoduleExpression.eval_weight_as_matrix_difference {ι : Type} [Fintype ι] (e : FullRankSubmoduleExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      surjective_pair_condition v ∧ surjective_pair_condition v' ∧ ∀ (N : norm_structure_entropy_decomposition_determinant.{u} R) (U : A → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.atom_2 (e.eval U) = N.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun j => U (a j)) - N.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, surjective_cover, h⟩ := e.normal_form
  refine ⟨n, m, a, _, _, surjective_cover.sup_map_matrix, surjective_cover.zmod_truncate.sup_map_matrix, fun N U hU => ?_⟩
  rw [h, rank_nullity_intersection.rank_nullity_intersection_map N _ k p (N.map_preserves_lattice_membership surjective_cover (norm_structure_entropy_decomposition_determinant.pi_feasible_set fun j => hU (a j))),
    matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_unit_col_eq_map, matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_unit_col_eq_map]
theorem FullRankSubmoduleExpression.eval_weight_scaling (N N' : norm_structure_entropy_decomposition_determinant.{u} R) (U : A → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (U' : A → N'.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), surjective_pair_condition v →
      N'.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun j => U' (a j)) = c * N.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : FullRankSubmoduleExpression R A ι) : N'.atom_2 (e.eval U') = c * N.atom_2 (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have atom_2 : ∀ e : FullRankSubmoduleExpression R A ι, N'.atom_2 (e.eval U') = c * N.atom_2 (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', boolean_component_weight, hv', value⟩ := e.eval_weight_as_matrix_difference
    rw [value N U hU, value N' U' hU', h v a boolean_component_weight, h v' a hv', mul_sub]
  have rel : ∀ (P : norm_structure_entropy_decomposition_determinant.{u} R) (V : A → P.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.atom_2 (e.eval V) - P.atom_2 ((e.mixed_transform 1 e').eval V)) := fun P V hV => by
    rw [FullRankSubmoduleExpression.eval, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one]
    exact norm_structure_entropy_decomposition_determinant.rel_eq_ofReal ⟨_, P.holds_for_eval_mem hV e⟩ ⟨_, P.holds_for_eval_mem hV e'⟩
  refine ⟨atom_2 e, ?_⟩
  rw [rel N U hU, rel N' U' hU', atom_2, atom_2, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end entropy_decomposition_determinant
