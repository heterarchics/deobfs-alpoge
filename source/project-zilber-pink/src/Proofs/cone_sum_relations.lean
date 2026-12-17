module
public import Proofs.cone_mollifier_construction
public import Proofs.cone_interval_gap_telescoping
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.Order
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space probabilistic_independence_bounds.modular_pair_constructions

section Flat
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X}

theorem cone_sum_in_cone (h : convex_hull_like_set 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    span_of_finset_pairwise s u ∈ 𝒦 := by
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons x l ih =>
      intro hl
      exact h.box _ (hl x (List.mem_cons_self ..)) _ (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))
  exact key s.toList fun i hi => hu i (Finset.mem_toList.1 hi)

theorem finsum_range_succ_zero (h : convex_hull_like_set 𝒦) {g : ℕ → X} (n : ℕ) (hg : ∀ i, i ≤ n → g i ∈ 𝒦) :
    span_of_finset_pairwise (Finset.range (n + 1)) g = g 0 ⊞₂ span_of_finset_pairwise (Finset.range n) fun m => g (m + 1) := by
  induction n with
  | zero => simp [span_of_finset_pairwise]
  | succ n ih =>
    have hB : span_of_finset_pairwise (Finset.range n) (fun m => g (m + 1)) ∈ 𝒦 :=
      cone_sum_in_cone h fun i hi => hg _ (by simp at hi; omega)
    have h0 := hg 0 (by omega)
    have hn := hg (n + 1) le_rfl
    rw [Finset.range_add_one, weighted_avg_insert_decompose h (by simp) fun i hi => hg i (by simp at hi; omega),
      ih fun i hi => hg i (by omega), Finset.range_add_one,
      weighted_avg_insert_decompose h (by simp) fun i hi => hg _ (by simp at hi; omega), ← h.shift_associativity hn h0 hB, op_commutativity (g (n + 1)) (g 0),
      h.shift_associativity h0 hn hB]

theorem cone_double_sum_swap (h : convex_hull_like_set 𝒦) {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    {f : ι → κ → X} (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦) :
    (span_of_finset_pairwise s fun i => span_of_finset_pairwise t (f i)) = span_of_finset_pairwise t fun j => span_of_finset_pairwise s fun i => f i j := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [span_of_finset_pairwise, Finset.toList_empty, List.map_nil, List.foldr_nil]
    exact (modular_pair_constructions.finset_sum_zero fun _ _ => rfl).symm
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [weighted_avg_insert_decompose h ha fun i hi => cone_sum_in_cone h fun j hj => hf i hi j hj, ih hf',
      modular_pair_constructions.finset_sum_distributes_over_binary_op h ha' fun j hj => cone_sum_in_cone h fun i hi => hf' i hi j hj]
    exact probabilistic_independence_bounds.finite_sum_congruence_scaled_grid_lattice_3 fun j hj => (weighted_avg_insert_decompose h ha fun i hi => hf i hi j hj).symm

end Flat

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

theorem pair_in_compact_set_at_special_points {A B : saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add A B)) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ x, Cone (S.def_dense_subspace_set n A) x → x ∈ ℒ) ∧ ∀ x, Cone (S.def_dense_subspace_set n B) x → x ∈ ℒ := by
  obtain ⟨ℒ, convex_set_exists, hmem, -⟩ := S.existence_orthogonal_cone_family (proper_analytic_action_data.vec_pair h)
  exact ⟨ℒ, convex_set_exists, fun x hx => hmem 0 x hx, fun x hx => hmem 1 x hx⟩

theorem additive_pairing_compatibility {κ : ZMod (p ^ n)} {x x' y y' : divisibility_structure W n} (hx : ∀ E, proper_analytic_action_data E → Cone (S.def_dense_subspace_set n E) (x E))
    (hx' : ∀ E, proper_analytic_action_data E → Cone (S.def_dense_subspace_set n E) (x' E)) (hy : ∀ E, proper_analytic_action_data E → Cone (S.def_dense_subspace_set n E) (y E))
    (hy' : ∀ E, proper_analytic_action_data E → Cone (S.def_dense_subspace_set n E) (y' E)) (h : cone_pairing_decomposition.approx_condition_A κ x y) (h' : cone_pairing_decomposition.approx_condition_A κ x' y') :
    cone_pairing_decomposition.approx_condition_A κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have hK := cone_pairing_decomposition.independence_add_scalar_multiple hE κ
  obtain ⟨ℒ, convex_set_exists, h₁, h₂⟩ := pair_in_compact_set_at_special_points S hK
  obtain ⟨ℒ', cone_decomp, h₁', h₂'⟩ := pair_in_compact_set_at_special_points S hE
  have hA := hK.prod_fst_x
  have hB := hE.prod_fst_x
  have hC := hE.snd
  simp only
  rw [modular_pair_constructions.convex_hull_like_set.box_add_rearrangement convex_set_exists (h₁ _ (hx _ hA)) (h₁ _ (hx' _ hA)) (h₂ _ (hy _ hC)) (h₂ _ (hy' _ hC)), h E E' hE, h' E E' hE,
    modular_pair_constructions.convex_hull_like_set.box_add_rearrangement cone_decomp (h₁' _ (hx _ hB)) (h₂' _ (hy _ hC)) (h₁' _ (hx' _ hB)) (h₂' _ (hy' _ hC))]

theorem cone_relation_finset_sum {κ : ZMod (p ^ n)} {ι : Type} [DecidableEq ι] (s : Finset ι) {x y : ι → divisibility_structure W n}
    (hx : ∀ i ∈ s, ∀ E, proper_analytic_action_data E → Cone (S.def_dense_subspace_set n E) (x i E)) (hy : ∀ i ∈ s, ∀ E, proper_analytic_action_data E → Cone (S.def_dense_subspace_set n E) (y i E))
    (h : ∀ i ∈ s, cone_pairing_decomposition.approx_condition_A κ (x i) (y i)) :
    cone_pairing_decomposition.approx_condition_A κ (fun E => span_of_finset_pairwise s fun i => x i E) fun E => span_of_finset_pairwise s fun i => y i E := by
  induction s using Finset.induction_on with
  | empty => intro E E' _; simp [span_of_finset_pairwise]
  | insert a s ha ih =>
    have hx₁ := fun i (hi : i ∈ s) => hx i (Finset.mem_insert_of_mem hi)
    have hy₁ := fun i (hi : i ∈ s) => hy i (Finset.mem_insert_of_mem hi)
    refine cone_pairing_decomposition.approx_condition_A.congr (additive_pairing_compatibility S (hx a (Finset.mem_insert_self a s)) (fun E hE => cone_sum_in_cone
      (S.cone_nonempty_and_members_in_E hE).1 fun i hi => hx₁ i hi E hE) (hy a (Finset.mem_insert_self a s)) (fun E hE => cone_sum_in_cone
      (S.cone_nonempty_and_members_in_E hE).1 fun i hi => hy₁ i hi E hE) (h a (Finset.mem_insert_self a s))
      (ih hx₁ hy₁ fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_ ?_
    · intro E hE
      exact weighted_avg_insert_decompose (S.cone_nonempty_and_members_in_E hE).1 ha fun i hi => hx i hi E hE
    · intro E hE
      exact weighted_avg_insert_decompose (S.cone_nonempty_and_members_in_E hE).1 ha fun i hi => hy i hi E hE

end additive_combinatorics_sieve.Cone.Order
