module
public import Proofs.witt_submodule_lattice

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem SubmoduleExpression.weight_eval_map (f : A → B) (w : SubmoduleExpression R A ι) :
    ∃ w' : SubmoduleExpression R B ι, ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨v, boolean_component_weight⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.inf v v', fun M U => by simp only [SubmoduleExpression.eval, boolean_component_weight, hv']⟩
  | sup _ _ h h' =>
    obtain ⟨v, boolean_component_weight⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.sup v v', fun M U => by simp only [SubmoduleExpression.eval, boolean_component_weight, hv']⟩
  | map t _ h =>
    obtain ⟨v, boolean_component_weight⟩ := h
    exact ⟨.map t v, fun M U => by simp only [SubmoduleExpression.eval, boolean_component_weight]⟩
  | comap t _ h =>
    obtain ⟨v, boolean_component_weight⟩ := h
    exact ⟨.comap t v, fun M U => by simp only [SubmoduleExpression.eval, boolean_component_weight]⟩

private theorem SubmoduleExpression.weight_finset_inf_eval {J : Type} (s : Finset J) (w : J → SubmoduleExpression R A ι) : ∃ w' : SubmoduleExpression R A ι,
    ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.comap 0 (.bot Unit), fun M U => by simp only [SubmoduleExpression.eval, sub_comap_zero_eq_top, Finset.inf_empty]⟩
  | insert j s _ h =>
    obtain ⟨v, boolean_component_weight⟩ := h
    exact ⟨.inf (w j) v, fun M U => by simp only [SubmoduleExpression.eval, boolean_component_weight, Finset.inf_insert]⟩

private theorem SubmoduleExpression.weight_fintype_prod_eval (w : SubmoduleExpression R A ι) (κ : Type) [Fintype κ] : ∃ w' : SubmoduleExpression R A (ι × κ),
    ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.iInf_mem_x fun _ : κ => w.eval U := by
  obtain ⟨v, boolean_component_weight⟩ := SubmoduleExpression.weight_finset_inf_eval (Finset.univ : Finset κ) fun j => .comap (ite_choice R fun i => (i, j)) w
  exact ⟨v, fun M U => by rw [boolean_component_weight, Sub.of_special_T]; rfl⟩

open Classical in
private theorem SubmoduleExpression.weight_pair_eval (w : SubmoduleExpression R A ι) (w' : SubmoduleExpression R A κ) : ∃ p : SubmoduleExpression R A (ι × κ),
    ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).pair_map_from_product (w'.eval U) := by
  obtain ⟨v, boolean_component_weight⟩ := SubmoduleExpression.weight_fintype_prod_eval w κ
  obtain ⟨v', hv'⟩ := SubmoduleExpression.weight_fintype_prod_eval w' ι
  exact ⟨.inf v (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v'),
    fun M U => by rw [Sub.pair_map_from_product, ← boolean_component_weight, ← hv']; rfl⟩

theorem SubmoduleExpression.weight_eval_eventually_in_filter {I : Type*} {l : Filter I} {M : I → matroid_structure_entropy_decomposition_determinant_4.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : SubmoduleExpression R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact Eventually.of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem finite_strict_complete_distance.independent_limit_measure_mul {I : Type*} {l : Filter I} [l.NeBot] {M : I → finite_strict_complete_distance.{u} R} {N : finite_strict_complete_distance.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : SubmoduleExpression R A ι), Tendsto (fun i => finite_strict_complete_distance.theta_log_map (M := M i) (w.eval (U i))) l
      (𝓝 (finite_strict_complete_distance.theta_log_map (M := N) (w.eval V))))
    {𝒱 sub_index_family : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation (𝒱 i)) (c' : ∀ i, matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation (sub_index_family i))
    (h : ∀ i, (M i).Indep (𝒱 i) (sub_index_family i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ sub_index_family i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (Set.range fun a : Subtype p => V a) ι S) (hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (Set.range fun a : Subtype p' => V a) κ T) :
    finite_strict_complete_distance.theta_log_map (M := N) (S.pair_map_from_product T) = finite_strict_complete_distance.theta_log_map S * finite_strict_complete_distance.theta_log_map T := by
  obtain ⟨w, rfl⟩ := (matroid_structure_entropy_decomposition_determinant_4.range_eval_iff_submodule _ S).1 hS
  obtain ⟨w', rfl⟩ := (matroid_structure_entropy_decomposition_determinant_4.range_eval_iff_submodule _ T).1 hT
  obtain ⟨v, boolean_component_weight⟩ := SubmoduleExpression.weight_eval_map Subtype.val w
  obtain ⟨v', hv'⟩ := SubmoduleExpression.weight_eval_map Subtype.val w'
  obtain ⟨q, hq⟩ := SubmoduleExpression.weight_pair_eval v v'
  have e := SubmoduleExpression.weight_eval_eventually_in_filter c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w
  have e' := SubmoduleExpression.weight_eval_eventually_in_filter c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'
  have key : ∀ᶠ i in l, finite_strict_complete_distance.theta_log_map (M := M i) (q.eval (U i)) = finite_strict_complete_distance.theta_log_map (v.eval (U i)) * finite_strict_complete_distance.theta_log_map (v'.eval (U i)) :=
    (e.and e').mono fun i hi => by rw [hq, boolean_component_weight, hv']; exact h i _ hi.1 _ hi.2
  have := tendsto_nhds_unique ((lim q).congr' key) ((lim v).mul (lim v'))
  rwa [hq, boolean_component_weight, hv'] at this

end entropy_decomposition_determinant
