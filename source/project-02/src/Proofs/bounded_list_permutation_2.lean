import Proofs.cocycle_artin_hasse

noncomputable section

open Filter Equiv

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open _root_.bounded_height_framework.height_bound_conjectures_2.Order

section section_name_21

variable {d : ℕ}

private abbrev bounded_list_subtype (d j : ℕ) : Type := {l : List (Fin d) // valuation_compatibility_lattice_reduction_main l ∧ l.length ≤ j}

private lemma bounded_list_subtype_finite (d j : ℕ) : Finite (bounded_list_subtype d j) :=
  Set.Finite.to_subtype (s := {l : List (Fin d) | valuation_compatibility_lattice_reduction_main l ∧ l.length ≤ j})
    ((List.finite_length_le (Fin d) j).subset fun _ hl => hl.2)

private def insert_or_skip_element (j : ℕ) (i : Fin d) (l : List (Fin d)) : List (Fin d) :=
  if l.head? = some i then l.tail else if l.length < j then i :: l else l

private lemma insert_or_skip_preserves_bounds {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : valuation_compatibility_lattice_reduction_main l ∧ l.length ≤ j) :
    valuation_compatibility_lattice_reduction_main (insert_or_skip_element j i l) ∧ (insert_or_skip_element j i l).length ≤ j := by
  unfold insert_or_skip_element
  split_ifs with h1 h2
  · exact ⟨h.1.tail, by simp; omega⟩
  · refine ⟨List.isChain_cons.2 ⟨?_, h.1⟩, by simp; omega⟩
    intro y hy integral_in_alg_closure
    subst integral_in_alg_closure
    exact h1 hy
  · exact h

private lemma insert_or_skip_involutive {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : valuation_compatibility_lattice_reduction_main l ∧ l.length ≤ j) :
    insert_or_skip_element j i (insert_or_skip_element j i l) = l := by
  rcases l with _ | ⟨a, l⟩
  · by_cases hj : 0 < j <;> simp [insert_or_skip_element, hj]
  · by_cases ha : a = i
    · subst ha
      have hl : l.head? ≠ some a := by
        intro hl
        exact (List.isChain_cons.1 h.1).1 a hl rfl
      have hlen := h.2
      simp only [List.length_cons] at hlen
      simp [insert_or_skip_element, hl, show l.length < j by omega]
    · by_cases hj : l.length + 1 < j <;> simp [insert_or_skip_element, ha, hj]

private def bounded_list_permutation (j : ℕ) (i : Fin d) : Perm (bounded_list_subtype d j) :=
  Function.Involutive.toPerm (fun l => ⟨insert_or_skip_element j i l.1, insert_or_skip_preserves_bounds i l.2⟩)
    fun l => Subtype.ext (insert_or_skip_involutive i l.2)

private def order_to_perm_action (d j : ℕ) : Order.involution_group d →* Perm (bounded_list_subtype d j) :=
  PresentedGroup.toGroup (f := bounded_list_permutation j) (by
    rintro _ ⟨i, rfl⟩
    ext l : 1
    simp [bounded_list_permutation]
    exact Subtype.ext (insert_or_skip_involutive i l.2))

private lemma bounded_list_action_on_generators (j : ℕ) (i : Fin d) : order_to_perm_action d j (gen i) = bounded_list_permutation j i :=
  PresentedGroup.toGroup.of _

private lemma list_prod_cons (a : Fin d) (w : List (Fin d)) : product_eval (a :: w) = gen a * product_eval w := by
  simp [product_eval]

private def empty_word_config (d j : ℕ) : bounded_list_subtype d j := ⟨[], by simp [valuation_compatibility_lattice_reduction_main], by simp⟩

private lemma word_config_reconstruction {j : ℕ} :
    ∀ w : List (Fin d), valuation_compatibility_lattice_reduction_main w → w.length ≤ j → (order_to_perm_action d j (product_eval w) (empty_word_config d j)).1 = w
  | [], _, _ => by simp [product_eval, empty_word_config]
  | a :: w, hw, hj => by
    have hlen : w.length < j := by simp only [List.length_cons] at hj; omega
    have ih := word_config_reconstruction w hw.tail hlen.le
    rw [list_prod_cons, map_mul, Perm.mul_apply, bounded_list_action_on_generators]
    have hhead : w.head? ≠ some a := fun hl => (List.isChain_cons.1 hw).1 a hl rfl
    simp only [bounded_list_permutation, Function.Involutive.coe_toPerm, insert_or_skip_element, ih]
    simp [hhead, hlen]

private lemma element_eq_one_of_trivial_action (bounded_integer_matrix_span : rigidity_property) {x : Order.involution_group d}
    (hx : ∀ j, order_to_perm_action d j x = 1) : x = 1 := by
  obtain ⟨w, ⟨hw, rfl⟩, -⟩ := bounded_integer_matrix_span d x
  have h := word_config_reconstruction w hw le_rfl
  rw [hx, Perm.one_apply] at h
  rw [← h]
  rfl

end section_name_21

section Cocycle

variable {d : ℕ} {V : Type} [DecidableEq V]

private def cocycle_set (ε : Fin d → Sym2 V) (L : Type) : Set (V → Order.involution_group d → Perm L) :=
  {c | (∀ v g h, c v (g * h) = c v g * c (transport_vertex ε v g) h) ∧ ∀ v g h, minimal_poly_product ε v g = minimal_poly_product ε v h → c v g = c v h}

private lemma cocycle_preserved_under_mul_aut [Fintype V] (carry : isomorphism_relation_axioms) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {ψ : MulAut (Order.involution_group (d + 2))} (hψ : perm_preserves_agreement_sets ψ ε ε) {c : V → Order.involution_group (d + 2) → Perm L} (hc : c ∈ cocycle_set ε L) :
    (fun v g => c v (ψ g)) ∈ cocycle_set ε L := by
  refine ⟨fun v g h => ?_, fun v g h hgh => hc.2 v _ _ ?_⟩
  · dsimp only
    rw [map_mul, hc.1, (hψ.2 v g).1]
  · exact ((((carry d V ε).2.1 ψ ε hψ).2.2 v g).1 h).2 hgh

private lemma cocycle_sends_one_to_one [Fintype V] (vanishing_ideal_implies_cocycle_axioms_2 : cocycle_action_axioms) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c : V → Order.involution_group (d + 2) → Perm L} (hc : c ∈ cocycle_set ε L) (v : V) : c v 1 = 1 := by
  have h := hc.1 v 1 1
  rw [mul_one, (vanishing_ideal_implies_cocycle_axioms_2 d V ε v).2.1] at h
  exact mul_eq_left.1 h.symm

private lemma cocycle_agreement_on_all_words [Fintype V] (vanishing_ideal_implies_cocycle_axioms_2 : cocycle_action_axioms) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c c' : V → Order.involution_group (d + 2) → Perm L} (hc : c ∈ cocycle_set ε L) (hc' : c' ∈ cocycle_set ε L)
    (h : ∀ v i, c v (gen i) = c' v (gen i)) : ∀ (l : List (Fin (d + 2))) v, c v (product_eval l) = c' v (product_eval l)
  | [], v => by
    rw [show product_eval ([] : List (Fin (d + 2))) = 1 by simp [product_eval], cocycle_sends_one_to_one vanishing_ideal_implies_cocycle_axioms_2 hc, cocycle_sends_one_to_one vanishing_ideal_implies_cocycle_axioms_2 hc']
  | i :: l, v => by rw [list_prod_cons, hc.1, hc'.1, h, cocycle_agreement_on_all_words vanishing_ideal_implies_cocycle_axioms_2 hc hc' h l]

private lemma cocycle_set_is_finite [Fintype V] (bounded_integer_matrix_span : rigidity_property) (vanishing_ideal_implies_cocycle_axioms_2 : cocycle_action_axioms) {d : ℕ}
    (ε : Fin (d + 2) → Sym2 V) (L : Type) [Finite L] : Finite (cocycle_set ε L) := by
  refine Finite.of_injective (fun c : cocycle_set ε L => fun v i => c.1 v (gen i)) fun c c' h_sum_bound_19 => ?_
  refine Subtype.ext (funext fun v => funext fun g => ?_)
  obtain ⟨l, ⟨-, rfl⟩, -⟩ := bounded_integer_matrix_span (d + 2) g
  exact cocycle_agreement_on_all_words vanishing_ideal_implies_cocycle_axioms_2 c.2 c'.2 (fun v i => congrFun (congrFun h_sum_bound_19 v) i) l v

private def subgroup_acts_on_cocycles [Fintype V] (carry : isomorphism_relation_axioms) {d : ℕ} (ε : Fin (d + 2) → Sym2 V)
    (H : Subgroup (MulAut (Order.involution_group (d + 2)))) (hH : ∀ φ ∈ H, perm_preserves_agreement_sets φ ε ε) (L : Type) :
    H →* Perm (cocycle_set ε L) where
  toFun φ :=
    { toFun := fun c => ⟨fun v g => c.1 v (φ.1⁻¹ g), cocycle_preserved_under_mul_aut carry (hH _ (H.inv_mem φ.2)) c.2⟩
      invFun := fun c => ⟨fun v g => c.1 v (φ.1 g), cocycle_preserved_under_mul_aut carry (hH _ φ.2) c.2⟩
      left_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp)
      right_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp) }
  map_one' := Equiv.ext fun c => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun c => Subtype.ext rfl

end Cocycle

theorem main_result_group_cocycle_and_valuation_axioms_3 : full_implication_chain_to_normal_subgroup_filtration := by
  intro bounded_integer_matrix_span vanishing_ideal_implies_cocycle_axioms_2 carry d V _ _ ε H hH
  let K : ℕ → Subgroup H := fun j => (subgroup_acts_on_cocycles carry ε H hH (bounded_list_subtype (d + 2) j)).ker
  have hK : ∀ j, (K j).Normal ∧ (K j).FiniteIndex := fun j => by
    have := bounded_list_subtype_finite (d + 2) j
    have := cocycle_set_is_finite bounded_integer_matrix_span vanishing_ideal_implies_cocycle_axioms_2 ε (bounded_list_subtype (d + 2) j)
    exact ⟨(subgroup_acts_on_cocycles carry ε H hH (bounded_list_subtype (d + 2) j)).normal_ker,
      inferInstanceAs (subgroup_acts_on_cocycles carry ε H hH (bounded_list_subtype (d + 2) j)).ker.FiniteIndex⟩
  refine ⟨fun j => ⨅ k : Fin (j + 1), K k, fun j j' hjj' => ?_, fun j => ?_, fun φ => ?_⟩
  · exact le_iInf fun k => iInf_le (fun k : Fin (j' + 1) => K k) ⟨k, by omega⟩
  · exact ⟨Subgroup.normal_iInf_normal fun k => (hK k).1, Subgroup.finiteIndex_iInf fun k => (hK k).2⟩
  constructor
  · intro hfix j
    refine Subgroup.mem_iInf.2 fun k => MonoidHom.mem_ker.2 (Equiv.ext fun c => Subtype.ext ?_)
    funext v g
    refine c.2.2 v _ _ ?_
    simpa [MulAut.apply_inv_self] using (hfix v (φ.1⁻¹ g)).symm
  · intro hmem v g
    have h_bound_115 : ∀ j, (fun v g => order_to_perm_action (d + 2) j (minimal_poly_product ε v g)) ∈ cocycle_set ε (bounded_list_subtype (d + 2) j) :=
      fun j => ⟨fun v g h => by dsimp only; rw [(((vanishing_ideal_implies_cocycle_axioms_2 d V ε v).2.2.2.2 g).1 h).2, map_mul],
        fun v g h hgh => by dsimp only; rw [hgh]⟩
    have key : ∀ j, order_to_perm_action (d + 2) j (minimal_poly_product ε v g) = order_to_perm_action (d + 2) j (minimal_poly_product ε v (φ.1 g)) := by
      intro j
      have hj : φ ∈ K j := Subgroup.mem_iInf.1 (hmem j) ⟨j, Nat.lt_succ_self j⟩
      have := congrArg (fun c : cocycle_set ε (bounded_list_subtype (d + 2) j) => c.1 v (φ.1 g))
        (DFunLike.congr_fun (MonoidHom.mem_ker.1 hj) ⟨_, h_bound_115 j⟩)
      simpa [subgroup_acts_on_cocycles, MulAut.inv_apply_self] using this
    have h1 := element_eq_one_of_trivial_action bounded_integer_matrix_span (x := (minimal_poly_product ε v (φ.1 g))⁻¹ * minimal_poly_product ε v g) fun j => by
      rw [map_mul, map_inv, key, inv_mul_cancel]
    exact inv_mul_eq_one.1 h1

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
