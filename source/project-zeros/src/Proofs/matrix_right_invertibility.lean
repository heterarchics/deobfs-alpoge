module
public import Proofs.empty_module_placeholder_2
import Proofs.submodule_rank_modularity
import Proofs.submodule_lattice_operations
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

private theorem right_invertible_iff_exists_right_inverse_entropy_decomposition_determinant {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ]
    {v : Matrix ρ κ R} : surjective_pair_condition v ↔ ∃ s : Matrix κ ρ R, v * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    simp only [h, Matrix.one_apply] <;> split_ifs <;> rfl

private theorem right_invertible_iff_surjective {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : surjective_pair_condition v ↔ Function.Surjective (base_tag_true R v) := by
  classical
  rw [right_invertible_iff_exists_right_inverse_entropy_decomposition_determinant]
  refine ⟨fun ⟨s, hs⟩ y => ⟨base_tag_true R s y, by rw [matrix_to_linear_map_mul_apply, hs, matrix_vec_mul_one]⟩, fun h => ?_⟩
  choose x hx using fun j : ρ => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => x j i, Matrix.ext fun j j' => ?_⟩
  simpa [Matrix.mul_apply, mulVec_apply_x, Pi.single_apply, Matrix.one_apply] using congrFun (hx j') j

private theorem surjective_pair_condition.pi_indexed_submodule {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : surjective_pair_condition t) : surjective_pair_condition (Matrix.of fun r j => t r ((), j)) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun j r => s ((), j) r, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ i, t j ((), i) * s ((), i) j' = ∑ q, t j q * s q j'
  rw [Fintype.sum_prod_type]; simp

private theorem surjective_pair_condition.zmod_shift_division {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : surjective_pair_condition (Matrix.fromRows k p)) : surjective_pair_condition k := by
  obtain ⟨s, hs⟩ := h
  refine ⟨Matrix.of fun i j => s i (.inl j), fun j j' => (hs (.inl j) (.inl j')).trans ?_⟩
  by_cases h : j = j' <;> simp [h]

namespace matroid_structure_entropy_decomposition_determinant_4
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R}

def Sub.matrix_image {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.Sub_scaled (fun j => v j i) (U i)

theorem Sub.sub_as_map_composition {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.matrix_image v U = (Sub.iInf_mem_x U).map fun j (p : Unit × κ) => v j p.2 := Subtype.ext <| by
  rw [Sub.matrix_image, Sub.finset_sup_carrier, Finset.sup_univ_eq_iSup]
  exact ultrafilter_limit_completeness.sup_diagonal_map_eq_map_pi v U
theorem Sub.sub_map_composition {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.matrix_image v U).map p = Sub.matrix_image (p * v) U := by
  rw [sub_as_map_composition, sub_as_map_composition]
  exact sub_map_map_comp p _ _

private theorem Sub.sub_unit_column_restriction {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.iInf_mem_x U).map t = Sub.matrix_image (Matrix.of fun r j => t r ((), j)) U := by
  rw [sub_as_map_composition]; rfl
end matroid_structure_entropy_decomposition_determinant_4

theorem finite_strict_complete_distance.sub_as_sup_of_columns {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v U : M.Sub ρ) = ⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun j => v j i) (U i) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_as_map_composition]
  exact (finite_strict_complete_distance.sup_diagonal_map_eq_map_pi v U).symm

inductive SubmoduleExpression (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : SubmoduleExpression R A Unit
  | bot (ι : Type) [Fintype ι] : SubmoduleExpression R A ι
  | inf {ι : Type} [Fintype ι] (w w' : SubmoduleExpression R A ι) : SubmoduleExpression R A ι
  | sup {ι : Type} [Fintype ι] (w w' : SubmoduleExpression R A ι) : SubmoduleExpression R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubmoduleExpression R A ι) : SubmoduleExpression R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubmoduleExpression R A κ) : SubmoduleExpression R A ι

inductive FullRankSubmoduleExpression (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : FullRankSubmoduleExpression R A Unit
  | sum_submodule {ι κ : Type} [Fintype ι] [Fintype κ] (e : FullRankSubmoduleExpression R A ι) (e' : FullRankSubmoduleExpression R A κ) : FullRankSubmoduleExpression R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : surjective_pair_condition t) (e : FullRankSubmoduleExpression R A ι) : FullRankSubmoduleExpression R A κ
  | mixed_transform {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : FullRankSubmoduleExpression R A ι) (e' : FullRankSubmoduleExpression R A κ) :
      FullRankSubmoduleExpression R A ι

variable {R : Type} [CommRing R] {A : Type}

def SubmoduleExpression.eval {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], SubmoduleExpression R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @SubmoduleExpression.bot _ _ _ _ _ => ⊥
  | _, _, @SubmoduleExpression.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @SubmoduleExpression.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @SubmoduleExpression.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @SubmoduleExpression.comap _ _ _ _ _ _ _ t w => (w.eval U).preimage_2 t

def FullRankSubmoduleExpression.eval {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], FullRankSubmoduleExpression R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @FullRankSubmoduleExpression.sum_submodule _ _ _ _ _ _ _ e e' => (e.eval U).sum_submodule (e'.eval U)
  | _, _, @FullRankSubmoduleExpression.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @FullRankSubmoduleExpression.mixed_transform _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).preimage_2 t

theorem matroid_structure_entropy_decomposition_determinant_4.range_eval_iff_submodule {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (Set.range U) ι S ↔ ∃ w : SubmoduleExpression R A ι, w.eval U = S := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.inf w w', rfl⟩
    | sup _ _ h h' => obtain ⟨w, rfl⟩ := h; obtain ⟨w', rfl⟩ := h'; exact ⟨.sup w w', rfl⟩
    | map t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.map t w, rfl⟩
    | comap t _ h => obtain ⟨w, rfl⟩ := h; exact ⟨.comap t w, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ h h' => exact .inf h h'
    | sup _ _ h h' => exact .sup h h'
    | map t _ h => exact .map t h
    | comap t _ h => exact .comap t h

open rank_nullity_intersection in
private theorem SubmoduleExpression.strong_word_as_determinant {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) : ∃ d : valuation_matrix_data R (Option A) ι,
    ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by simp [SubmoduleExpression.eval, valuation_matrix_data.gen_eval_eq_U]⟩
  | bot ι => exact ⟨.bot_2 ι, fun M U => by simp [SubmoduleExpression.eval, valuation_matrix_data.zero_system_eval_is_bot]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.mixed_transform 1 d', fun M U => by simp [SubmoduleExpression.eval, valuation_matrix_data.contraction_eval_eq_inf_transpose, hd, hd']⟩
  | sup _ _ h h' =>
    obtain ⟨⟨d, hd⟩, ⟨d', hd'⟩⟩ := And.intro h h'
    exact ⟨d.sup_2 d', fun M U => by simp [SubmoduleExpression.eval, valuation_matrix_data.sup_eval_eq_sup_eval, hd, hd']⟩
  | map t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨d.map t, fun M U => by simp [SubmoduleExpression.eval, valuation_matrix_data.divisibility_map_eval_commutes, hd]⟩
  | comap t _ h =>
    obtain ⟨d, hd⟩ := h
    exact ⟨(valuation_matrix_data.pow none _).mixed_transform t d, fun M U => by
      simp [SubmoduleExpression.eval, valuation_matrix_data.contraction_eval_eq_inf_transpose, valuation_matrix_data.pow_eval_eq_pow_U, hd]⟩

open rank_nullity_intersection in
private theorem FullRankSubmoduleExpression.strong_word_as_determinant {ι : Type} [Fintype ι] (e : FullRankSubmoduleExpression R A ι) : ∃ d : valuation_matrix_data R A ι, d.surjective_pair_condition ∧
    ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, valuation_matrix_data.gen_is_holonomic a, fun M U => by simp [FullRankSubmoduleExpression.eval, valuation_matrix_data.gen_eval_eq_U]⟩
  | sum_submodule _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.sum_submodule d', o.sum_submodule o', fun M U => by simp [FullRankSubmoduleExpression.eval, valuation_matrix_data.product_eval_eq_product_eval, hd, hd']⟩
  | map t ht _ h =>
    obtain ⟨d, o, hd⟩ := h
    exact ⟨d.map t, o.map (right_invertible_iff_surjective.1 ht), fun M U => by
      simp [FullRankSubmoduleExpression.eval, valuation_matrix_data.divisibility_map_eval_commutes, hd]⟩
  | mixed_transform t _ _ h h' =>
    obtain ⟨⟨d, o, hd⟩, ⟨d', o', hd'⟩⟩ := And.intro h h'
    exact ⟨d.mixed_transform t d', o.mixed_transform t o', fun M U => by
      simp [FullRankSubmoduleExpression.eval, valuation_matrix_data.contraction_eval_eq_inf_transpose, hd, hd']⟩

theorem SubmoduleExpression.normal_form_exists {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit),
        w.eval U = (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (fun j => (a j).elim ⊤ U) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 k ⊥).map p := by
  obtain ⟨d, hd⟩ := SubmoduleExpression.strong_word_as_determinant.{u} w
  obtain ⟨n, m, a, k, p, -, h⟩ := rank_nullity_intersection.valuation_matrix_data.holonomic_decomposition.{u} d
  exact ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem FullRankSubmoduleExpression.normal_form_exists {ι : Type} [Fintype ι] (e : FullRankSubmoduleExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      surjective_pair_condition (Matrix.fromRows k p) ∧ ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit),
        e.eval U = (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (fun j => U (a j)) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 k ⊥).map p := by
  obtain ⟨d, hd, he⟩ := FullRankSubmoduleExpression.strong_word_as_determinant.{u} e
  obtain ⟨n, m, a, k, p, ho, h⟩ := rank_nullity_intersection.valuation_matrix_data.holonomic_decomposition.{u} d
  exact ⟨n, m, a, k, p, right_invertible_iff_surjective.2 (ho hd), fun M U => (he M U).trans (h M U)⟩

theorem SubmoduleExpression.divisibility_length_formula {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : finite_strict_complete_distance.{u} R) (U : A → M.Sub Unit), finite_strict_complete_distance.is_pow_of_succ (M := M) (w.eval U) =
        finite_strict_complete_distance.is_pow_of_succ (M := M) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun j => (a j).elim ⊤ U) -
          finite_strict_complete_distance.is_pow_of_succ (M := M) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := SubmoduleExpression.normal_form_exists.{u} w
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h M.tomatroid_structure_entropy_decomposition_determinant_4 U, rank_nullity_intersection.dim_subtraction_for_submodule_map, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_column_restriction, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_column_restriction]
theorem SubmoduleExpression.weak_word_continuity {I : Type*} (l : Filter I) (M : I → finite_strict_complete_distance.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : finite_strict_complete_distance.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => finite_strict_complete_distance.is_pow_of_succ (M := M i) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (finite_strict_complete_distance.is_pow_of_succ (M := N) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) :
    Tendsto (fun i => finite_strict_complete_distance.is_pow_of_succ (M := M i) (w.eval (U i))) l (𝓝 (finite_strict_complete_distance.is_pow_of_succ (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := SubmoduleExpression.divisibility_length_formula.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)

private theorem distance_meet_subadditive {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.D1_lt_d (a ⊓ b) (a' ⊓ b') ≤ valued_lattice.D1_lt_d a a' + valued_lattice.D1_lt_d b b' := by
  have h := valued_lattice.dist_inf_le b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [valued_lattice.edist_triangle_inequality (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), valued_lattice.dist_inf_le a a' b]
private theorem distance_join_subadditive {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    valued_lattice.D1_lt_d (a ⊔ b) (a' ⊔ b') ≤ valued_lattice.D1_lt_d a a' + valued_lattice.D1_lt_d b b' := by
  have h := valued_lattice.dist_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [valued_lattice.edist_triangle_inequality (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), valued_lattice.dist_sup_le a a' b]

theorem SubmoduleExpression.weak_word_lipschitz_bound {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι) : ∃ (l : List A), ∀ (M : finite_strict_complete_distance.{u} R)
    (U V : A → M.Sub Unit), valued_lattice.D1_lt_d (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => valued_lattice.D1_lt_d (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [SubmoduleExpression.eval]⟩
  | bot ι => exact ⟨[], fun M U V => by simp [SubmoduleExpression.eval, valued_lattice.dist_self_eq_zero_modular_lattice_metric]⟩
  | inf _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (distance_meet_subadditive _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | sup _ _ h h' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro h h'
    exact ⟨l ++ l', fun M U V => by
      rw [List.map_append, List.sum_append]
      exact (distance_join_subadditive _ _ _ _).trans (add_le_add (hl M U V) (hl' M U V))⟩
  | map t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (finite_strict_complete_distance.relation_measure_map_le t _ _).trans (hl M U V)⟩
  | comap t _ h =>
    obtain ⟨l, hl⟩ := h
    exact ⟨l, fun M U V => (finite_strict_complete_distance.relation_measure_comap_le t _ _).trans (hl M U V)⟩
theorem rational_matrix_integer_scaling_entropy_decomposition_determinant {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} ℚ) (U : κ → M.Sub Unit), matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v U = matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image (matrix_map_int_to_ring ℚ v') U := by
  have hz : ∀ j i, ∃ z : ℤ, (z : ℚ) = (∏ j', ((v j' i).den : ℚ)) * v j i := fun j i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j' => (v j' i).den) (Finset.mem_univ j)
    refine ⟨c * (v j i).num, ?_⟩
    rw [← Nat.cast_prod, hc]
    push_cast
    linear_combination (-(c : ℚ)) * Rat.mul_den_eq_num (v j i)
  choose z hz using hz
  refine ⟨Matrix.of z, fun M U => Finset.sup_congr rfl fun i _ => ?_⟩
  have hd : IsUnit (∏ j', ((v j' i).den : ℚ)) :=
    isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (v j i).den_nz)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled, ← matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map hd]
  congr 1; ext j u; simp [hz]

namespace admissible_lattice_structure_entropy_decomposition_determinant_3
variable (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R)
private theorem map_preserves_lattice_membership {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : surjective_pair_condition t)
    {S : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := right_invertible_iff_exists_right_inverse_entropy_decomposition_determinant.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem eval_membership_and_bound {U : A → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : FullRankSubmoduleExpression R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | sum_submodule _ _ h h' => exact N.sum_submodule_mem _ h _ h'
  | map t ht _ h => exact map_preserves_lattice_membership N ht h
  | mixed_transform t _ _ h h' => exact N.Q_preserved_under_inf_preimage t _ h _ h'
theorem span_second_in_B {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (boolean_component_weight : surjective_pair_condition v)
    {U : κ → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v U ∈ N.L ρ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_as_map_composition]
  refine map_preserves_lattice_membership N ?_ (iInf_comap_mem_D hU)
  obtain ⟨s, hs⟩ := boolean_component_weight
  refine ⟨fun p j => s p.2 j, fun j j' => Eq.trans ?_ (hs j j')⟩
  change ∑ p : Unit × κ, v j p.2 * s p.2 j' = ∑ i, v j i * s i j'
  rw [Fintype.sum_prod_type]; simp
def span_relation_cone_pairing_decomposition (U : A → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : FullRankSubmoduleExpression R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end admissible_lattice_structure_entropy_decomposition_determinant_3

theorem FullRankSubmoduleExpression.strong_word_as_difference_of_determinants {ι : Type} [Fintype ι] (e : FullRankSubmoduleExpression R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      surjective_pair_condition v ∧ surjective_pair_condition v' ∧ ∀ (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R) (U : A → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.lub_value (e.eval U) = N.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun j => U (a j)) - N.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, ho, h⟩ := FullRankSubmoduleExpression.normal_form_exists.{u} e
  refine ⟨n, m, a, Matrix.of fun r j => Matrix.fromRows k p r ((), j),
    Matrix.of fun r j => k r ((), j), ho.pi_indexed_submodule, ho.zmod_shift_division.pi_indexed_submodule, fun N U hU => ?_⟩
  have hS := admissible_lattice_structure_entropy_decomposition_determinant_3.span_second_in_B N ho.pi_indexed_submodule fun j => hU (a j)
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_column_restriction] at hS
  rw [h N.tomatroid_structure_entropy_decomposition_determinant_4 U, rank_nullity_intersection.rank_subtraction_for_submodule_map N _ k p hS, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_column_restriction,
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_column_restriction]
theorem FullRankSubmoduleExpression.strong_word_scaling_relation (N N' : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R) (U : A → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (U' : A → N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), surjective_pair_condition v →
      N'.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun j => U' (a j)) = c * N.lub_value (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : FullRankSubmoduleExpression R A ι) : N'.lub_value (e.eval U') = c * N.lub_value (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have key : ∀ f : FullRankSubmoduleExpression R A ι, N'.lub_value (f.eval U') = c * N.lub_value (f.eval U) := fun f => by
    obtain ⟨n, m, a, v, v', boolean_component_weight, hv', hf⟩ := FullRankSubmoduleExpression.strong_word_as_difference_of_determinants.{u} f
    rw [hf N U hU, hf N' U' hU', h v a boolean_component_weight, h v' a hv', mul_sub]
  have r : ∀ (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R) (V : A → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit), (∀ a, V a ∈ N.L Unit) →
      N.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (N.lub_value (e.eval V) - N.lub_value ((FullRankSubmoduleExpression.mixed_transform 1 e e').eval V)) := fun N V hV => by
    simp only [FullRankSubmoduleExpression.eval, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
    exact admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel ⟨_, N.eval_membership_and_bound hV e⟩ ⟨_, N.eval_membership_and_bound hV e'⟩
  refine ⟨key e, ?_⟩
  rw [r N' U' hU', r N U hU, key, key, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

end entropy_decomposition_determinant
