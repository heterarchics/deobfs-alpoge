module

public import Proofs.automorphic_independence
import Proofs.index_agreement_congruence

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable {Γ Δ Θ : Type}

theorem conj {Z Z' : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (h' : DependsOn Z' (I : Set pair_index_type_entropy_decomposition_determinant))
    (hl : vector_disagreement_negligible Z Z') : ∃ g : equiv_relabeling_as_monodromy_matrix, Renaming g.1 I ∧ loc_rename g Z = Z' := by
  obtain ⟨g, hg, e⟩ := exists_equiv_of_measurable I Z Z' (depends_on_iff_ker_containment.1 h) (depends_on_iff_ker_containment.1 h') fun a => by
    have l := hl a
    rw [depends_on_measure_eq_finite_sum (independent_family_measure.depends_on_composition h (independent_family_measure.relation_composition_right Z (· = a))),
      depends_on_measure_eq_finite_sum (independent_family_measure.depends_on_composition h' (independent_family_measure.relation_composition_right Z' (· = a))), approx_probability, approx_probability, holomorphic_function.probability_x, holomorphic_function.probability_x,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold fiber_count_entropy_decomposition_determinant
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩

theorem conj' {Z Z' : product_finite_type → Γ} (h : Loc Z) (h' : Loc Z') (hl : vector_disagreement_negligible Z Z') : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Z = Z' :=
  let ⟨_, hI, hI'⟩ := independent_family_measure.loc_common_support h h'
  (conj hI hI' hl).imp fun _ => And.right

namespace independent_family_measure
theorem congruence_pair_local {Z Y : product_finite_type → Γ} {Z' Y' : product_finite_type → Δ} (h : Loc (computable_pair_computable_function_closure_5_2 Z Z')) (h' : Loc (computable_pair_computable_function_closure_5_2 Y Y'))
    (hl : vector_disagreement_negligible (computable_pair_computable_function_closure_5_2 Z Z') (computable_pair_computable_function_closure_5_2 Y Y')) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Z = Y ∧ loc_rename g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩

open Classical in
theorem permutation_measure_difference {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    holomorphic_function.probability_x (fun x => f x ≠ f' (e x)) = holomorphic_function.probability_x (fun x => f x ∈ A) - holomorphic_function.probability_x fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have disjoint_spans_preserved : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← equiv_invariant_card e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold holomorphic_function.probability_x
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint disjoint_spans_preserved).symm.trans (congrArg Finset.card split.symm)
end independent_family_measure

theorem approximate_renaming {Z Z' : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (h' : DependsOn Z' (I : Set pair_index_type_entropy_decomposition_determinant)) {ε : ℝ}
    (hl : ∀ A : Set Γ, probability_x (fun ω => Z ω ∈ A) - probability_x (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, Renaming g.1 I ∧ probability_x (fun ω => loc_rename g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := independent_family_measure.permutation_measure_difference (fun x => Z (embedding_difference_extension I x)) fun x => Z' (embedding_difference_extension I x)
  obtain ⟨g, hg, act⟩ := renaming_exists_move I e
  let g' : equiv_relabeling_as_monodromy_matrix := ⟨g, I, hg⟩
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (theta_non_degenerate.agrees_on_finset_iff.1 (hg.2 _ _ (theta_non_degenerate.agrees_on_finset_iff.2 eq))))
  have move : (fun ω => loc_rename g' Z ω ≠ Z' ω) = loc_rename g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, measure_invariant_under_reindexing g' ⟨I, dep⟩, depends_on_measure_eq_finite_sum dep, depends_on_measure_eq_finite_sum (independent_family_measure.depends_on_composition h (independent_family_measure.relation_composition_right Z (· ∈ A))),
    depends_on_measure_eq_finite_sum (independent_family_measure.depends_on_composition h' (independent_family_measure.relation_composition_right Z' (· ∈ A))), approx_probability, approx_probability, approx_probability, ← he]
  refine congrArg holomorphic_function.probability_x (funext fun x => ?_)
  have : prime_homogeneity_conjecture I (g (embedding_difference_extension I x)) = e x := (funext (act _)).trans (congrArg e (independent_family_measure.reindex_roundtrip I x))
  rw [← independent_family_measure.depends_on_reindex_eq h' (g _), this]

theorem fiberwise_renaming [Fintype Γ] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E = (fun ω => e (Z ω) (E ω)) ∧ loc_rename g Z = Z :=
  let ⟨hu, hi⟩ := h.shear_map hE e
  independent_family_measure.congruence_pair_local (h.1.computable_pair_computable_function_closure_5_2 h.2.1) (hi.1.computable_pair_computable_function_closure_5_2 hi.2.1) (independent_family_measure.independent_pair_equivalence h hi (independent_family_measure.sigma_finite_independence_unique hE hu) fun _ => rfl)

theorem Renaming.renaming_fixes_disjoint {g : equiv_relabeling_as_monodromy_matrix} {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming g.1 I) (hd : Disjoint I J) {Z : product_finite_type → Γ}
    (morphism_evaluation_at_points : DependsOn Z (J : Set pair_index_type_entropy_decomposition_determinant)) : loc_rename g Z = Z :=
  funext fun ω => morphism_evaluation_at_points fun n hn => theta_non_degenerate.agree_off_iff.1 (h.inv_2.1 ω) n (Finset.disjoint_right.1 hd hn)

namespace independent_family_measure
theorem perm_symm_apply (τ : ℕ → Equiv.Perm ℕ) (ω : product_finite_type) (n : pair_index_type_entropy_decomposition_determinant) : (perm_of_family_perms τ).symm ω n = ω (apply_perm_at_index τ n) := rfl

theorem perm_self_inverse_independent_family_measure_2 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, apply_perm_at_index τ (apply_perm_at_index τ n) = n) : (perm_of_family_perms τ).symm = perm_of_family_perms τ := by
  have : ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (this n.1 n.2).symm

theorem renaming_from_involution {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, apply_perm_at_index τ (apply_perm_at_index τ n) = n) {S : Finset pair_index_type_entropy_decomposition_determinant}
    (fix : ∀ n ∉ S, apply_perm_at_index τ n = n) : Renaming (perm_of_family_perms τ) S := by
  rw [← perm_self_inverse_independent_family_measure_2 inv]
  refine ⟨fun ω => theta_non_degenerate.agree_off_iff.2 fun n hn => ?_, fun ω ω' e => theta_non_degenerate.agrees_on_finset_iff.2 fun n hn => ?_⟩
  · exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine theta_non_degenerate.agrees_on_finset_iff.1 e (apply_perm_at_index τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end independent_family_measure

theorem related_by_perm_on_finset.renaming {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : related_by_perm_on_finset g I I') : Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ independent_family_measure.renaming_from_involution inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← independent_family_measure.perm_self_inverse_independent_family_measure_2 inv]
    exact (perm_of_family_perms τ).symm_apply_apply ω

theorem exists_disjoint_renaming (I J : Finset pair_index_type_entropy_decomposition_determinant) : ∃ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I' (I ∪ J) ∧ related_by_perm_on_finset g I I' := by
  obtain ⟨σ, size, sq, disjoint_spans_preserved, fix⟩ := exists_perm_disjoint_image I J
  have inv : ∀ n, σ (σ n) = n := fun n => congrArg (fun p : Equiv.Perm pair_index_type_entropy_decomposition_determinant => p n) sq
  have pair : ∀ n : pair_index_type_entropy_decomposition_determinant, ((n.1, (σ n).2) : pair_index_type_entropy_decomposition_determinant) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ : ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ : apply_perm_at_index τ = σ := funext pair
  have inv' : ∀ n, apply_perm_at_index τ (apply_perm_at_index τ n) = n := hτ ▸ inv
  refine ⟨⟨perm_of_family_perms τ, _, independent_family_measure.renaming_from_involution inv' (hτ ▸ fix)⟩, I.image σ, Finset.union_comm J I ▸ disjoint_spans_preserved,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'

theorem related_by_perm_on_finset.depends_on_renaming_transfer {g : equiv_relabeling_as_monodromy_matrix} {I I' J : Finset pair_index_type_entropy_decomposition_determinant} (h : related_by_perm_on_finset g I I') (left_kernel_of_one_minus_eps : Disjoint J (I ∪ I')) {Z : product_finite_type → Γ}
    (morphism_evaluation_at_points : DependsOn Z ((J ∪ I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (loc_rename g Z) ((J ∪ I' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine morphism_evaluation_at_points fun n hn => ?_
  rw [hg, independent_family_measure.perm_symm_apply, independent_family_measure.perm_symm_apply]
  refine e (apply_perm_at_index τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 left_kernel_of_one_minus_eps hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn

namespace independent_family_measure
theorem local_dependency_renaming {Z : product_finite_type → Γ} (h : Loc Z) (J : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint J I' ∧ DependsOn (loc_rename g Z) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exists_disjoint_renaming I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.depends_on_renaming_transfer (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end independent_family_measure

theorem mutually_independent.pairwise_disjoint_renamings {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} (h : mutually_independent Z) :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (I : σ → Finset pair_index_type_entropy_decomposition_determinant), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (loc_rename g (Z α)) (I α : Set pair_index_type_entropy_decomposition_determinant) := by
  obtain ⟨I, hI⟩ := Loc.Sub_prod h.1
  let c : σ → ℕ := fun α => Fintype.equivFin σ α
  have inj : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k submodule_family_from_aux _ _ using fun α => exists_move_preserving_setoids (c α) I
  have disjoint_spans_preserved : Pairwise fun α β => Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift (c α))) (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (pair_index_type_entropy_decomposition_determinant.bool_inj_injective e).1).symm
  have dep : ∀ α, DependsOn (loc_rename (k α) (Z α)) (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift (c α)) : Finset pair_index_type_entropy_decomposition_determinant) := fun α => by
    rw [depends_on_iff_ker_containment, tree_node_tree_pullback_submodule.is_pull_family, ← submodule_family_from_aux α, rename_ker_eq_move, tree_node_tree_pullback_submodule.move_le_iff_le]
    exact depends_on_iff_ker_containment.1 fun _ _ e => congrFun (hI e) α
  have ind := independent_family_measure.independent_families_are_independent dep disjoint_spans_preserved
  obtain ⟨g, hg⟩ := conj' (Loc.Sub_prod h.1) (Loc.Sub_prod ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (independent_family_measure.local_transform_preserves_independence (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, disjoint_spans_preserved, fun α => ?_⟩
  have : loc_rename g (Z α) = loc_rename (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α

end entropy_decomposition_determinant.probabilistic_independence_bounds
