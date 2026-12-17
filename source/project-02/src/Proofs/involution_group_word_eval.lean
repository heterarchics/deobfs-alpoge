import Proofs.cocycle_weight_differences

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms Function

variable {d D : ℕ} {V : Type} [DecidableEq V]

private theorem gen_is_involution_order_weight_and_properties {n : ℕ} (i : Fin n) : gen i * gen i = (1 : Order.involution_group n) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin n => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem list_prod_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) : product_eval (i :: l) = gen i * product_eval l := by
  simp [product_eval]

private def hom_from_involutions {m n : ℕ} (f : Fin m → Order.involution_group n) (hf : ∀ i, f i * f i = 1) :
    Order.involution_group m →* Order.involution_group n :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private theorem hom_from_involutions_sends_gen {m n : ℕ} (f : Fin m → Order.involution_group n) (hf : ∀ i, f i * f i = 1)
    (i : Fin m) : hom_from_involutions f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private theorem hom_preserves_word_prod {m n : ℕ} (φ : Order.involution_group m →* Order.involution_group n) (l : List (Fin m)) :
    φ (product_eval l) = (l.map fun p => φ (gen p)).prod := by
  induction l with
  | nil => simp [product_eval]
  | cons p l ih => rw [list_prod_cons, map_mul, ih]; simp

private theorem every_element_is_word {n : ℕ} (bounded_integer_matrix_span : rigidity_property) (g : Order.involution_group n) : ∃ l, product_eval l = g :=
  ((bounded_integer_matrix_span n g).exists).imp fun _ h => h.2

private theorem diag_sym2_cocycle_trivial {e : Sym2 V} (he : e.IsDiag) : group_cocycle_and_valuation_axioms.rmk_dual e = 1 := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    ext v
    simp [group_cocycle_and_valuation_axioms.rmk_dual]

private noncomputable def partial_inv_generator_map (j : Fin d ↪o Fin D) (p : Fin D) : Order.involution_group d :=
  ((partialInv j p).map gen).getD 1

private theorem partial_inv_generator_is_involution (j : Fin d ↪o Fin D) (p : Fin D) : partial_inv_generator_map j p * partial_inv_generator_map j p = 1 := by
  unfold partial_inv_generator_map
  cases partialInv j p <;> simp [gen_is_involution_order_weight_and_properties]

private theorem partial_inv_prod_equals_word_eval (j : Fin d ↪o Fin D) (l : List (Fin D)) :
    (l.map (partial_inv_generator_map j)).prod = product_eval (l.filterMap (partialInv j)) := by
  induction l with
  | nil => simp [product_eval]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    unfold partial_inv_generator_map
    rcases hp : partialInv j p with _ | i
    · rw [List.filterMap_cons_none hp]; simp
    · rw [List.filterMap_cons_some hp, list_prod_cons]; simp

private theorem eval_filterMap_partialInv (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : derivation_extension_property_derivation_valuation_extension j ε ε') (l : List (Fin D)) (v : V) :
    apply_swaps_along_list ε v (l.filterMap (partialInv j)) =
      ((apply_swaps_along_list ε' v l).1, (apply_swaps_along_list ε' v l).2.filterMap (partialInv j)) := by
  induction l generalizing v with
  | nil => simp [apply_swaps_along_list]
  | cons p l ih =>
    rcases hp : partialInv j p with _ | i
    · have hpr : p ∉ Set.range j := by
        rintro ⟨i, rfl⟩
        rw [partialInv_left j.injective] at hp
        exact absurd hp (by simp)
      have h_teich_first := diag_sym2_cocycle_trivial (h.2 p hpr)
      rw [List.filterMap_cons_none hp, ih]
      by_cases frame_derivative_formula : v ∈ ε' p <;> simp [apply_swaps_along_list, frame_derivative_formula, h_teich_first, hp]
    · have hji : j i = p := (j.injective.isPartialInv i p).1 hp
      subst hji
      rw [List.filterMap_cons_some hp]
      have he := (h.1 i).1
      by_cases frame_derivative_formula : v ∈ ε i
      · have hv' : v ∈ ε' (j i) := he ▸ frame_derivative_formula
        simp [apply_swaps_along_list, frame_derivative_formula, he, ih, hp]
      · have hv' : v ∉ ε' (j i) := he ▸ frame_derivative_formula
        simp [apply_swaps_along_list, frame_derivative_formula, hv', ih]

private theorem eval_map_embedding (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : derivation_extension_property_derivation_valuation_extension j ε ε') (l : List (Fin d)) (v : V) :
    apply_swaps_along_list ε' v (l.map j) = ((apply_swaps_along_list ε v l).1, (apply_swaps_along_list ε v l).2.map j) := by
  induction l generalizing v with
  | nil => simp [apply_swaps_along_list]
  | cons i l ih =>
    have he := (h.1 i).1
    by_cases frame_derivative_formula : v ∈ ε i
    · have hv' : v ∈ ε' (j i) := he ▸ frame_derivative_formula
      simp [apply_swaps_along_list, frame_derivative_formula, he, ih]
    · have hv' : v ∉ ε' (j i) := he ▸ frame_derivative_formula
      simp [apply_swaps_along_list, frame_derivative_formula, hv', ih]

private theorem finRange_filterMap_partialInv_eq_filter_preimage (j : Fin d ↪o Fin D) (S : Finset (Fin D)) :
    ((List.finRange D).filter (· ∈ S)).filterMap (partialInv j) =
      (List.finRange d).filter (· ∈ ({i | j i ∈ S} : Finset (Fin d))) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · refine List.Pairwise.filterMap _ ?_ ((List.pairwise_lt_finRange D).filter _)
    intro p q hpq i hi i' hi'
    rw [← (j.injective.isPartialInv _ _).1 hi, ← (j.injective.isPartialInv _ _).1 hi'] at hpq
    exact j.lt_iff_lt.1 hpq
  · exact (List.pairwise_lt_finRange d).filter _
  · intro i
    simp only [List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨p, hp, hpi⟩
      exact (j.injective.isPartialInv _ _).1 hpi ▸ hp
    · intro hi
      exact ⟨j i, hi, partialInv_left j.injective i⟩

theorem equivariance_property_main : hypothesis_bundle_implies_equivariance := by
  intro feasible_set_def d D V _ _ j ε ε' h
  let π := hom_from_involutions (partial_inv_generator_map j) (partial_inv_generator_is_involution j)
  let σ := hom_from_involutions (fun i => gen (j i)) fun i => gen_is_involution_order_weight_and_properties (j i)
  have hπ : ∀ l, π (product_eval l) = product_eval (l.filterMap (partialInv j)) := by
    intro l
    rw [hom_preserves_word_prod, ← partial_inv_prod_equals_word_eval]
    simp only [π, hom_from_involutions_sends_gen]
  have hσ : ∀ l, σ (product_eval l) = product_eval (l.map j) := by
    intro l
    rw [hom_preserves_word_prod]
    simp only [σ, hom_from_involutions_sends_gen, product_eval, List.map_map]
    rfl
  have hw := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2 (d := d) V ε
  have hw' := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2 (d := D) V ε'
  refine ⟨π, σ, fun i => ⟨?_, ?_⟩, fun p hp => ?_, fun S => ?_, fun v => ⟨fun g => ?_, fun g => ?_⟩⟩
  · simp only [π, hom_from_involutions_sends_gen, partial_inv_generator_map, partialInv_left j.injective, Option.map_some, Option.getD_some]
  · simp only [σ, hom_from_involutions_sends_gen]
  · have hn : partialInv j p = none := by
      rcases hq : partialInv j p with _ | i
      · rfl
      · exact absurd ⟨i, (j.injective.isPartialInv i p).1 hq⟩ hp
    simp only [π, hom_from_involutions_sends_gen, partial_inv_generator_map, hn, Option.map_none, Option.getD_none]
  · rw [involution_of_finset, involution_of_finset, hπ, finRange_filterMap_partialInv_eq_filter_preimage]
  · obtain ⟨l, rfl⟩ := every_element_is_word feasible_set_def.normalForm g
    rw [hπ, ((hw v).1 _).1, ((hw v).1 _).2, ((hw' v).1 l).1, ((hw' v).1 l).2, hπ,
      eval_filterMap_partialInv j ε ε' h]
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, rfl⟩ := every_element_is_word feasible_set_def.normalForm g
    rw [hσ, ((hw' v).1 _).1, ((hw' v).1 _).2, ((hw v).1 l).1, ((hw v).1 l).2, hσ,
      eval_map_embedding j ε ε' h]
    exact ⟨rfl, rfl⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
