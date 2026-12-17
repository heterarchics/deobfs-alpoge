import Proofs.order_weight_cocycle_props

noncomputable section

open Filter Equiv

namespace bounded_height_framework.height_bound_conjectures_2.Order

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

private def order_to_perm_action (d j : ℕ) : involution_group d →* Perm (bounded_list_subtype d j) :=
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

private lemma finite_hom_to_perm (L : Type) [Finite L] : Finite (involution_group d →* Perm L) :=
  Finite.of_injective (fun f i => f (gen i)) fun _ _ h => PresentedGroup.ext fun i => congrFun h i

private def mul_aut_acting_on_hom_to_perm (L : Type) : MulAut (involution_group d) →* Perm (involution_group d →* Perm L) where
  toFun φ :=
    { toFun := fun f => f.comp φ.symm.toMonoidHom
      invFun := fun f => f.comp φ.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun g => by simp
      right_inv := fun f => MonoidHom.ext fun g => by simp }
  map_one' := Equiv.ext fun f => MonoidHom.ext fun g => rfl
  map_mul' _ _ := Equiv.ext fun f => MonoidHom.ext fun g => rfl

theorem order_vanishing_ideal_to_automorphism_residual : order_prop_8_order_weight_and_properties_2 := by
  intro bounded_integer_matrix_span d
  refine ⟨fun j => (mul_aut_acting_on_hom_to_perm (d := d) (bounded_list_subtype d j)).ker, fun j => ?_, ?_⟩
  · have := bounded_list_subtype_finite d j
    have := finite_hom_to_perm (d := d) (bounded_list_subtype d j)
    exact ⟨inferInstance, inferInstance⟩
  intro φ hφ
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ g := by
    by_contra! h
    exact hφ (MulEquiv.ext h)
  obtain ⟨w, ⟨hw, h_weight_eq⟩, -⟩ := bounded_integer_matrix_span d (g⁻¹ * φ g)
  have kernel_nonzero : w ≠ [] := by
    rintro rfl
    rw [product_eval, List.map_nil, List.prod_nil] at h_weight_eq
    exact hg (inv_mul_eq_one.1 h_weight_eq.symm).symm
  refine eventually_atTop.2 ⟨w.length, fun j hj hmem => kernel_nonzero ?_⟩
  have hfix : (order_to_perm_action d j).comp φ.symm.toMonoidHom = order_to_perm_action d j :=
    congrArg (· (order_to_perm_action d j)) (MonoidHom.mem_ker.1 hmem)
  have hφg : order_to_perm_action d j (φ g) = order_to_perm_action d j g := by
    simpa using (DFunLike.congr_fun hfix (φ g)).symm
  have h := word_config_reconstruction w hw hj
  rw [h_weight_eq, map_mul, hφg, map_inv, inv_mul_cancel, Perm.one_apply] at h
  exact h.symm

end bounded_height_framework.height_bound_conjectures_2.Order
