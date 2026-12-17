module

public import Proofs.matrix_right_inverse
public import Proofs.submodule_pow_relations
public import Proofs.submodule_rel_tendsto

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

omit [Fintype κ] in
theorem is_unit_iff_right_inverse [DecidableEq κ] {t : Matrix κ ι R} : surjective_pair_condition t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem is_unit_of_injective_embedding {f : κ → ι} (hf : Function.Injective f) : surjective_pair_condition (indicator_matrix_entropy_decomposition_determinant_2 R f) := by
  classical
  exact ⟨(indicator_matrix_entropy_decomposition_determinant_2 R f).transpose, fun j j' => by rw [indicator_matrix_injective_left_inverse hf, Matrix.one_apply]⟩

theorem is_unit_from_cols_identity [DecidableEq κ] (t : Matrix κ ι R) : surjective_pair_condition (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  is_unit_iff_right_inverse.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_eq_pow {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {t : Matrix κ ι R} (h : surjective_pair_condition t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := is_unit_iff_right_inverse.1 h
  exact sub_pow_map_eq hs U

namespace FullRankSubmoduleExpression

def expr_map (f : A → B) : ∀ {ι : Type} [Fintype ι], FullRankSubmoduleExpression R A ι → FullRankSubmoduleExpression R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @FullRankSubmoduleExpression.Sub_sum _ _ _ _ _ _ _ e e' => .Sub_sum (e.expr_map f) (e'.expr_map f)
  | _, _, @FullRankSubmoduleExpression.map _ _ _ _ _ _ _ t h e => .map t h (e.expr_map f)
  | _, _, @FullRankSubmoduleExpression.mixed_transform _ _ _ _ _ _ _ t e e' => .mixed_transform t (e.expr_map f) (e'.expr_map f)

variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R}

theorem expr_map_eval_commute (f : A → B) (U : B → M.Sub Unit) (e : FullRankSubmoduleExpression R A ι) : (e.expr_map f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | Sub_sum e e' ih ih' => simp only [expr_map, eval, ih, ih']
  | map t h e ih => simp only [expr_map, eval, ih]
  | mixed_transform t e e' ih ih' => simp only [expr_map, eval, ih, ih']

theorem expr_eval_monotone {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : FullRankSubmoduleExpression R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | Sub_sum e e' ih ih' => exact submodule_prod_mono ih ih'
  | map t _ e ih => exact sub_map_mono t ih
  | mixed_transform t e e' ih ih' => exact inf_le_inf ih (sub_comap_mono t ih')

theorem expr_eval_const_eq_pow (V : M.Sub Unit) (e : FullRankSubmoduleExpression R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (sub_pow_unit_eq_id V).symm
  | Sub_sum e e' ih ih' => rw [eval, ih, ih', pow_add_sub]
  | map t h e ih => rw [eval, ih, sub_pow_map_eq_pow h]
  | mixed_transform t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (sub_map_le_iff_le_comap.1 (sub_pow_map_le t V))]

theorem expr_nonempty (a : A) (ι : Type) [Fintype ι] : Nonempty (FullRankSubmoduleExpression R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (FullRankSubmoduleExpression R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (is_unit_of_injective_embedding e.symm.injective)⟩
  · exact ⟨(FullRankSubmoduleExpression.gen a).map _ (is_unit_of_injective_embedding (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.Sub_sum (.gen a)).map _ (is_unit_of_injective_embedding (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem is_special_scaling (a : A) (ι : Type) [Fintype ι] :
    ∃ e : FullRankSubmoduleExpression R A ι, ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := expr_nonempty (R := R) a ι
  exact ⟨e.expr_map fun _ => a, fun M U => by rw [expr_map_eval_commute]; exact expr_eval_const_eq_pow (U a) e⟩

theorem eval_relation_bounded_by_list (e : FullRankSubmoduleExpression R A ι) : ∃ l : List A, ∀ (M : distance_structure_entropy_decomposition_determinant.{u} R) (U V : A → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | Sub_sum e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.rel_prod_add]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.rel_le_of_monotone_val_preserving t _ _).trans (h M U V)⟩
  | mixed_transform t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.rel_inf_inf_le _ _ _ _).trans (add_le_add (h M U V) ((M.rel_comap_le_ultrafilter_limit_completeness_2 t _ _).trans (h' M U V)))

variable {M : distance_structure_entropy_decomposition_determinant.{u} R}

theorem eval_relation_finite {U V : A → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : FullRankSubmoduleExpression R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.eval_relation_bounded_by_list
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem eval_preserves_limit {α : Type} {l : Filter α} {U V : α → A → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}
    (h : ∀ a, M.witt_congruence_pair l (fun x => U x a) fun x => V x a) (e : FullRankSubmoduleExpression R A ι) :
    M.witt_congruence_pair l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.eval_relation_bounded_by_list
  refine .rel_tendsto_zero_of_domination ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem eval_eventually_ge_pow {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : FullRankSubmoduleExpression R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (sub_pow_unit_eq_id _).trans_le hx
  | Sub_sum e e' ih ih' => exact (ih.and ih').mono fun x hx => (pow_add_sub _).trans_le (submodule_prod_mono hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (sub_pow_map_eq_pow ht _).symm.trans_le (sub_map_mono t hx)
  | mixed_transform t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((sub_map_le_iff_le_comap.1 (sub_pow_map_le t _)).trans (sub_comap_mono t hx.2))
end FullRankSubmoduleExpression

theorem distance_structure_entropy_decomposition_determinant.relation_map_decompose (M : distance_structure_entropy_decomposition_determinant.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : surjective_pair_condition (Matrix.fromRows k p)) {P : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {V : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ reindex_T k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (sub_pow_map_eq_pow h V).symm.trans_le (sub_map_mono _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (indicator_matrix_entropy_decomposition_determinant_2 R Sum.inl) = P.map k := by
    rw [Sub.map_map_composition_hahn_series_coefficients_and_embeddings, indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2]; rfl
  have existence_of_differentiable_determinant_function : P.map (Matrix.fromRows k p) ⊓ reindex_T (indicator_matrix_entropy_decomposition_determinant_2 R Sum.inl) ⊥ =
      ((P ⊓ reindex_T k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← sub_map_inf_comap, Sub.sub_comap_comap, indicator_matrix_mul_submatrix_entropy_decomposition_determinant_2, Sub.map_map_composition_hahn_series_coefficients_and_embeddings, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine ext_of_mem fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [matrix_toLin_fromRows, matrix_toLin_fromRows, mulVec_zero_2, show base_tag_true M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.rel_decomposition_submodule_relation_properties (indicator_matrix_entropy_decomposition_determinant_2 R Sum.inl) hle, hfst, sub_pow_map_eq_pow (is_unit_of_injective_embedding Sum.inl_injective), existence_of_differentiable_determinant_function,
    M.rel_map_adjunction (Matrix.fromRows 0 1), pow_map_inverse_matrix hsplit]

end entropy_decomposition_determinant
