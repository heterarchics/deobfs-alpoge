module

public import Proofs.witt_submodule_filtration

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem SubmoduleExpression.weight_reindex_along_map (f : A → B) (w : SubmoduleExpression R A ι) :
    ∃ w' : SubmoduleExpression R B ι, ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.reindex_T t) (hw M U)⟩

private theorem SubmoduleExpression.weight_product_index (w : SubmoduleExpression R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubmoduleExpression R A (ι × κ),
    ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.Sub_prod fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : SubmoduleExpression R A (ι × κ), ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).reindex_T (pick_element R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(SubmoduleExpression.bot Unit).comap 0, fun _ _ => sub_comap_zero _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (pick_element R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [submodule_iinf_eq_inf_map] using key Finset.univ

private theorem SubmoduleExpression.weight_pair_product (w : SubmoduleExpression R A ι) (w' : SubmoduleExpression R A κ) : ∃ p : SubmoduleExpression R A (ι × κ),
    ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).rel_prod_x (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := SubmoduleExpression.weight_product_index.{u} w κ
  obtain ⟨b, hb⟩ := SubmoduleExpression.weight_product_index.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [rel_prod_x, ← ha, ← hb]
  rfl

theorem SubmoduleExpression.weight_eventually_in_neighborhood {I : Type*} {l : Filter I} {M : I → matroid_structure_entropy_decomposition_determinant_2.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : SubmoduleExpression R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem finite_strict_complete_distance.limit_of_weighted_submodule_product {I : Type*} {l : Filter I} [l.NeBot] {M : I → finite_strict_complete_distance.{u} R} {N : finite_strict_complete_distance.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι), Tendsto (fun i => finite_strict_complete_distance.log_cubed_bound (M := M i) (w.eval (U i))) l
      (𝓝 (finite_strict_complete_distance.log_cubed_bound (M := N) (w.eval V))))
    {𝒱 sub_index_family : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation (𝒱 i)) (c' : ∀ i, matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation (sub_index_family i))
    (h : ∀ i, (M i).Indep (𝒱 i) (sub_index_family i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ sub_index_family i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (Set.range fun a : Subtype p => V a) ι S) (hT : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (Set.range fun a : Subtype p' => V a) κ T) :
    finite_strict_complete_distance.log_cubed_bound (M := N) (S.rel_prod_x T) = finite_strict_complete_distance.log_cubed_bound S * finite_strict_complete_distance.log_cubed_bound T := by
  obtain ⟨w, rfl⟩ := (matroid_structure_entropy_decomposition_determinant_2.complete_2 _ _).1 hS
  obtain ⟨w', rfl⟩ := (matroid_structure_entropy_decomposition_determinant_2.complete_2 _ _).1 hT
  obtain ⟨s, hs⟩ := SubmoduleExpression.weight_reindex_along_map.{u} Subtype.val w
  obtain ⟨t, ht⟩ := SubmoduleExpression.weight_reindex_along_map.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := SubmoduleExpression.weight_pair_product.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [SubmoduleExpression.weight_eventually_in_neighborhood c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    SubmoduleExpression.weight_eventually_in_neighborhood c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end entropy_decomposition_determinant
