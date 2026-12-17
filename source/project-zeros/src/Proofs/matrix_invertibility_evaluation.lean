module
public import Proofs.matrix_right_invertibility
public import Proofs.pow_submodule_relation
public import Proofs.submodule_relation_properties

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

omit [Fintype κ] in
theorem matrix_right_invertible_iff [DecidableEq κ] {t : Matrix κ ι R} : surjective_pair_condition t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ⟨fun h => Matrix.ext fun j j' => ?_, fun h j j' => ?_⟩ <;>
    by_cases hj : j = j' <;> simp_all [Matrix.one_apply]

omit [Fintype κ] in
theorem injective_matrix_right_invertible {f : κ → ι} (hf : Function.Injective f) : surjective_pair_condition (indicator_matrix_entropy_decomposition_determinant_3 R f) := by
  classical exact matrix_right_invertible_iff.2 ⟨_, indicator_matrix_left_inverse hf⟩

theorem is_unit_from_cols_identity [DecidableEq κ] (t : Matrix κ ι R) : surjective_pair_condition (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  matrix_right_invertible_iff.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_map_eq_pow {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {t : Matrix κ ι R} (h : surjective_pair_condition t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := matrix_right_invertible_iff.1 h
  exact pow_map_eq_pow_of_right_inverse hs U

private theorem rel_monotone_under_map (M : distance_structure_entropy_decomposition_determinant.{u} R) (t : Matrix κ ι R) (B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (B.preimage_2 t) (B'.preimage_2 t) ≤ M.rel B B' := by
  rw [← M.rel_map t (B.preimage_2 t) B', ← M.rel_sup_right_eq_submodule_relation_properties B B']
  exact M.rel_monotone_left (sup_le_sup_right (submodule_preimage_map_le t B) _) _

namespace FullRankSubmoduleExpression
def expr_map (f : A → B) : ∀ {ι : Type} [Fintype ι], FullRankSubmoduleExpression R A ι → FullRankSubmoduleExpression R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @FullRankSubmoduleExpression.sum_submodule _ _ _ _ _ _ _ e e' => .sum_submodule (e.expr_map f) (e'.expr_map f)
  | _, _, @FullRankSubmoduleExpression.map _ _ _ _ _ _ _ t h e => .map t h (e.expr_map f)
  | _, _, @FullRankSubmoduleExpression.mixed_transform _ _ _ _ _ _ _ t e e' => .mixed_transform t (e.expr_map f) (e'.expr_map f)

variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R}
theorem eval_composition (f : A → B) (U : B → M.Sub Unit) (e : FullRankSubmoduleExpression R A ι) : (e.expr_map f).eval U = e.eval (U ∘ f) := by
  induction e <;> simp only [expr_map, eval, Function.comp_apply, *]

theorem eval_monotone_expression_evaluation_limits {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : FullRankSubmoduleExpression R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | sum_submodule _ _ ih ih' => exact Sub.sub_sup_monotone ih ih'
  | map t _ _ ih => exact Sub.sub_map_mono t ih
  | mixed_transform t _ _ ih ih' => exact inf_le_inf ih (Sub.sub_comap_mono t ih')

theorem eval_constant_submodule (V : M.Sub Unit) (e : FullRankSubmoduleExpression R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (sub_pow_unit_eq_id V).symm
  | sum_submodule _ _ ih ih' => simp only [eval, ih, ih', pow_sum_decomp]
  | map t h _ ih =>
    simp only [eval, ih]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_map_eq_pow h V
  | mixed_transform t _ _ ih ih' =>
    simp only [eval, ih, ih']
    exact inf_eq_left.2 (Sub.map_le_iff_le_comap_2.1 (pow_map_le_pow_interval_module_maps t V))

private theorem eval_transfer_along_injection (a : A) {ι κ : Type} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (he : ∃ e : FullRankSubmoduleExpression R A ι, ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι) :
    ∃ e : FullRankSubmoduleExpression R A κ, ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow κ :=
  let ⟨e, he⟩ := he
  ⟨.map _ (injective_matrix_right_invertible hf) e, fun M U => by
    simp only [eval, he]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_map_eq_pow (injective_matrix_right_invertible hf) _⟩

theorem eval_pointwise_exists (a : A) (ι : Type) [Fintype ι] :
    ∃ e : FullRankSubmoduleExpression R A ι, ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∃ e : FullRankSubmoduleExpression R A ι, ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι)
    (fun α β _ e h => ?_) (eval_transfer_along_injection a (f := PEmpty.elim) (fun x => x.elim)
      ⟨.gen a, fun M U => (sub_pow_unit_eq_id _).symm⟩) (fun α _ ⟨e, he⟩ => ?_) ι
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact eval_transfer_along_injection a e.symm.injective h
  · refine eval_transfer_along_injection a (Equiv.optionEquivSumPUnit.{0} α).injective
      ⟨e.sum_submodule (.gen a), fun M U => ?_⟩
    simp only [eval, he, pow_sum_decomp, sub_pow_unit_eq_id]

theorem expression_nonempty (a : A) (ι : Type) [Fintype ι] : Nonempty (FullRankSubmoduleExpression R A ι) :=
  (eval_pointwise_exists.{0} (R := R) a ι).elim fun e _ => ⟨e⟩

theorem eval_rel_bounded_by_list (e : FullRankSubmoduleExpression R A ι) : ∃ l : List A, ∀ (M : distance_structure_entropy_decomposition_determinant.{u} R) (U V : A → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | sum_submodule _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    simp only [eval, M.rel_comap_additive, List.map_append, List.sum_append]
    exact add_le_add (hl M U V) (hl' M U V)
  | map t _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l, fun M U V => le_trans ?_ (hl M U V)⟩
    simp only [eval, M.rel_map_both_sides]
    exact M.rel_antitone_right_submodule_relation_properties _ le_sup_left
  | mixed_transform t _ _ ih ih' =>
    obtain ⟨⟨l, hl⟩, ⟨l', hl'⟩⟩ := And.intro ih ih'
    refine ⟨l ++ l', fun M U V => (M.rel_inf_add_le _ _ _ _).trans ?_⟩
    simp only [List.map_append, List.sum_append]
    exact add_le_add (hl M U V) ((rel_monotone_under_map M t _ _).trans (hl' M U V))

variable {M : distance_structure_entropy_decomposition_determinant.{u} R}
theorem eval_rel_finite {U V : A → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : FullRankSubmoduleExpression R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨s, hs⟩ := eval_rel_bounded_by_list e
  refine ne_top_of_le_ne_top ?_ (hs M U V)
  clear hs
  induction s with
  | nil => simp
  | cons a s ih => simpa only [List.map_cons, List.sum_cons] using ENNReal.add_ne_top.2 ⟨h a, ih⟩

theorem eval_filter_limit {α : Type} {l : Filter α} {U V : α → A → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (h : ∀ a, M.corner_distance_structure l (fun x => U x a) fun x => V x a) (e : FullRankSubmoduleExpression R A ι) :
    M.corner_distance_structure l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := eval_rel_bounded_by_list e
  refine distance_structure_entropy_decomposition_determinant.corner_distance_structure.rel_tendsto_zero_imp_converges ?_ (.of_forall fun x => hs M (U x) (V x))
  clear hs
  induction s with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : α => (0 : ℝ≥0∞)) l (𝓝 0))
  | cons a s ih => simpa only [List.map_cons, List.sum_cons, add_zero] using (h a).add ih

theorem eval_lower_bound_filter {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : FullRankSubmoduleExpression R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => simpa only [eval, sub_pow_unit_eq_id] using h a
  | sum_submodule _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx => (pow_sum_decomp _).trans_le (Sub.sub_sup_monotone hx.1 hx.2)
  | map t ht _ ih =>
    exact ih.mono fun x hx => (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_map_eq_pow ht _).symm.trans_le (Sub.sub_map_mono t hx)
  | mixed_transform t _ _ ih ih' =>
    exact (ih.and ih').mono fun x hx =>
      le_inf hx.1 ((Sub.map_le_iff_le_comap_2.1 (pow_map_le_pow_interval_module_maps t _)).trans (Sub.sub_comap_mono t hx.2))
end FullRankSubmoduleExpression

theorem distance_structure_entropy_decomposition_determinant.rel_map_from_rows_decompose (M : distance_structure_entropy_decomposition_determinant.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : surjective_pair_condition (Matrix.fromRows k p)) {P : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {V : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ preimage_2 k ⊥).map p) (V.pow κ) := by
  classical
  have hk : indicator_matrix_entropy_decomposition_determinant_3 R (Sum.inl : μ → μ ⊕ κ) * Matrix.fromRows k p = k := by ext; simp [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3]
  have hp : indicator_matrix_entropy_decomposition_determinant_3 R (Sum.inr : κ → μ ⊕ κ) * Matrix.fromRows k p = p := by ext; simp [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3]
  have hB : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_map_eq_pow h V).symm.trans_le (Sub.sub_map_mono _ hV)
  set K := preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 R (Sum.inl : μ → μ ⊕ κ)) (⊥ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub μ)
  have existence_of_differentiable_determinant_function : K ⊓ preimage_2 (indicator_matrix_entropy_decomposition_determinant_3 R Sum.inr) ⊥ = ⊥ :=
    le_bot_iff.1 fun x hx => Sub.mem_bot_iff_x.2 <| funext fun j => by
      rw [submodule_inf_membership, sub_map_pi_iff, sub_map_pi_iff, Sub.mem_bot_iff_x, Sub.mem_bot_iff_x] at hx
      rcases j with i | i
      exacts [congrFun hx.1 i, congrFun hx.2 i]
  have hV' : (V.pow (μ ⊕ κ) ⊓ K).map (indicator_matrix_entropy_decomposition_determinant_3 R Sum.inr) = V.pow κ := by
    refine le_antisymm ((Sub.sub_map_mono _ inf_le_left).trans (pow_map_le_pow_interval_module_maps _ _)) fun y hy => ?_
    refine ⟨Sum.elim 0 y, ⟨mem_sub_pow.2 fun j => ?_, sub_map_pi_iff.2 (Sub.mem_bot_iff_x.2 rfl)⟩,
      by rw [indicator_matrix_mulVec]; rfl⟩
    rcases j with i | i
    exacts [V.1.zero_mem, mem_sub_pow.1 hy i]
  rw [M.rel_decomposition_map (indicator_matrix_entropy_decomposition_determinant_3 R (Sum.inl : μ → μ ⊕ κ)) hB, Sub.sub_map_map_comp, hk,
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_map_eq_pow (injective_matrix_right_invertible Sum.inl_injective)]
  congr 1
  rw [M.rel_meet_congr (B' := V.pow _ ⊓ K) (le_antisymm (le_inf inf_le_left (le_inf inf_le_right
      (inf_le_left.trans inf_le_right))) (inf_le_inf_left _ inf_le_left)),
    ← M.rel_map_kernel_disjoint (indicator_matrix_entropy_decomposition_determinant_3 R (Sum.inr : κ → μ ⊕ κ))
      (le_bot_iff.1 ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans existence_of_differentiable_determinant_function.le)),
    ← Sub.sub_map_inf_comap_eq, Sub.sub_comap_compose, hk, Sub.sub_map_map_comp, hp, hV']

end entropy_decomposition_determinant
