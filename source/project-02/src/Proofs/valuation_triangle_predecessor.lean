import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val.valuation_triangle_and_predecessor

open scoped NNReal Classical

variable {k : Type} [Field k] (β : Valuation k ℝ≥0) {s : ℕ} (b : Fin s → k)

theorem valuation_triangle_inequality_valuation_triangle_and_predecessor (a c e : k) : β (a - e) ≤ max (β (a - c)) (β (c - e)) := by
  have h := β.map_add (a - c) (c - e)
  rwa [sub_add_sub_cancel] at h

theorem valuation_strict_inequality_right {a c e : k} (h : β (a - c) < β (c - e)) : β (a - e) = β (c - e) := by
  have h' := β.map_add_eq_of_lt_right h
  rwa [sub_add_sub_cancel] at h'

theorem valuation_strict_inequality_left {a c e : k} (h : β (c - e) < β (a - c)) : β (a - e) = β (a - c) := by
  have h' := β.map_add_eq_of_lt_left h
  rwa [sub_add_sub_cancel] at h'

theorem injective_map_positive_valuation (hb : Function.Injective b) {i j : Fin s} (h : j ≠ i) : 0 < β (b i - b j) := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
  exact fun e => h (hb e).symm

theorem exists_minimal_valuation_predecessor (i : Fin s) : ∃ q : Fin s, (q < i ∨ (q = i ∧ ∀ j, ¬ j < i)) ∧
    (∀ j < i, β (b i - b q) ≤ β (b i - b j)) ∧
    (∀ j < i, β (b i - b j) = β (b i - b q) → q ≤ j) := by
  classical
  by_cases h : ∃ j, j < i
  · set S := Finset.univ.filter (· < i) with hS
    have kernel_nonzero : S.Nonempty := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by simp [hS, hj]⟩
    obtain ⟨ring_int_embedding, h_mem_19, hj0⟩ := S.exists_min_image (fun j => β (b i - b j)) kernel_nonzero
    set T := S.filter (fun j => ∀ j' ∈ S, β (b i - b j) ≤ β (b i - b j')) with hT
    have type_nonempty : T.Nonempty := ⟨ring_int_embedding, Finset.mem_filter.2 ⟨h_mem_19, hj0⟩⟩
    have hmem := Finset.mem_filter.1 (T.min'_mem type_nonempty)
    refine ⟨T.min' type_nonempty, ?_, ?_, ?_⟩
    · left
      simpa [hS] using hmem.1
    · intro j hj
      exact hmem.2 j (by simp [hS, hj])
    · intro j hj heq
      apply T.min'_le
      refine Finset.mem_filter.2 ⟨by simp [hS, hj], fun j' hj' => ?_⟩
      rw [heq]
      exact hmem.2 j' hj'
  · exact ⟨i, Or.inr ⟨rfl, fun j hj => h ⟨j, hj⟩⟩, fun j hj => (h ⟨j, hj⟩).elim,
      fun j hj _ => (h ⟨j, hj⟩).elim⟩

structure closest_predecessor_structure (p : Fin s → Fin s) : Prop where
  predecessor_property : ∀ i, p i < i ∨ (p i = i ∧ ∀ j, ¬ j < i)
  of_target : ∀ i, ∀ j < i, β (b i - b (p i)) ≤ β (b i - b j)
  polarization_data_result : ∀ i, ∀ j < i, β (b i - b j) = β (b i - b (p i)) → p i ≤ j

variable {β b} {p : Fin s → Fin s}

theorem closest_predecessor_structure.closest_predecessor_le_index (hp : closest_predecessor_structure β b p) (i : Fin s) : p i ≤ i := by
  rcases hp.predecessor_property i with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem closest_predecessor_structure.closest_predecessor_strict_lt (hp : closest_predecessor_structure β b p) {i : Fin s} (h : p i ≠ i) : p i < i :=
  lt_of_le_of_ne (hp.closest_predecessor_le_index i) h

theorem closest_predecessor_structure.measurable_infi_finite (hp : closest_predecessor_structure β b p) {i l : Fin s} (h : β (b l - b i) < β (b i - b (p i))) :
    i ≤ l := by
  by_contra h_ring_extension
  have hli := not_le.1 h_ring_extension
  have h1 := hp.of_target i l hli
  rw [β.map_sub_swap (b l) (b i)] at h
  exact absurd h1 (not_le.2 h)

theorem closest_predecessor_structure.le_of_tendsto_const (hp : closest_predecessor_structure β b p) {i q : Fin s}
    (h : β (b i - b q) ≤ β (b i - b (p i))) : p i ≤ q := by
  rcases lt_or_ge q i with hq | hq
  · exact hp.polarization_data_result i q hq (le_antisymm h (hp.of_target i q hq))
  · exact (hp.closest_predecessor_le_index i).trans hq

theorem closest_predecessor_structure.mem_R_iff_zero (hp : closest_predecessor_structure β b p) {i l : Fin s} (zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l) (hl : p l < l) :
    β (b l - b i) < β (b i - b (p i)) ↔ β (b (p l) - b i) < β (b i - b (p i)) := by
  constructor
  · intro h
    have hi : i < l := lt_of_le_of_ne (hp.measurable_infi_finite h) zero_set_degree_bound_degree_bounds_and_linear_dependence
    have h1 : β (b (p l) - b l) < β (b i - b (p i)) := by
      rw [β.map_sub_swap]
      exact (hp.of_target l i hi).trans_lt h
    exact (valuation_triangle_inequality_valuation_triangle_and_predecessor β _ (b l) _).trans_lt (max_lt h1 h)
  · intro h
    by_contra hn'
    have hn := not_lt.1 hn'
    have hi : i < l := (hp.measurable_infi_finite h).trans_lt hl
    have he : β (b l - b (p l)) = β (b l - b i) := by
      refine valuation_strict_inequality_left β ?_
      rw [β.map_sub_swap]
      exact h.trans_le hn
    have q_exists : i = p l := le_antisymm (hp.measurable_infi_finite h) (hp.polarization_data_result l i hi he.symm)
    subst q_exists
    have hpp : p (p l) ≠ p l := by
      intro e
      rw [e, sub_self, Valuation.map_zero] at h
      exact lt_irrefl _ h
    have hq : p (p l) < p l := hp.closest_predecessor_strict_lt hpp
    have q_ne_zero_2 : p (p l) < l := hq.trans hl
    have hle : β (b l - b (p (p l))) ≤ β (b l - b (p l)) :=
      (valuation_triangle_inequality_valuation_triangle_and_predecessor β _ (b (p l)) _).trans (max_le le_rfl hn)
    have h3 := hp.polarization_data_result l _ q_ne_zero_2 (le_antisymm hle (hp.of_target l _ q_ne_zero_2))
    exact absurd h3 (not_le.2 hq)

theorem closest_predecessor_structure.val_telemetry_sum_equals_difference (hp : closest_predecessor_structure β b p) (hb : Function.Injective b) (u : Fin s → k)
    (z : Fin s) (hz : ∀ j, z ≤ j) (l : Fin s) :
    ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) = u l - u z := by
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  rcases hp.predecessor_property l with hl | ⟨hl, exists_orthogonal_nilpotent_element⟩
  · have h_set_eq_singleton : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) =
        insert l (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : i = l
      · subst zero_set_degree_bound_degree_bounds_and_linear_dependence
        refine iff_of_true ?_ (Or.inl rfl)
        rw [sub_self, Valuation.map_zero]
        exact injective_map_positive_valuation β b hb hl.ne
      · rw [hp.mem_R_iff_zero zero_set_degree_bound_degree_bounds_and_linear_dependence hl]
        simp [zero_set_degree_bound_degree_bounds_and_linear_dependence]
    have hnot : l ∉ (Finset.univ.filter fun i => β (b (p l) - b i) < β (b i - b (p i))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => absurd (hp.measurable_infi_finite h) (not_le.2 hl)
    rw [h_set_eq_singleton, Finset.sum_insert hnot, ih (p l) hl]
    ring
  · have hz' : z = l := le_antisymm (hz l) (not_lt.1 (exists_orthogonal_nilpotent_element z))
    have h0 : (Finset.univ.filter fun i => β (b l - b i) < β (b i - b (p i))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      rcases (hp.measurable_infi_finite h).lt_or_eq with h' | h'
      · exact exists_orthogonal_nilpotent_element i h'
      · subst h'
        rw [hl, sub_self, Valuation.map_zero] at h
        exact lt_irrefl _ h
    rw [h0, Finset.sum_empty, hz', sub_self]

theorem closest_predecessor_structure.sum_index_identity (hp : closest_predecessor_structure β b p) (hb : Function.Injective b) (u r : Fin s → k)
    (hr : ∑ i, r i = 0) :
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp
  have hz : ∀ j : Fin s, (⟨0, hs⟩ : Fin s) ≤ j := fun j => Fin.mk_le_of_le_val (Nat.zero_le _)
  calc ∑ i, u i * r i = ∑ l, r l * (u l - u ⟨0, hs⟩) := by
        have h1 : (∑ l, r l * (u l - u ⟨0, hs⟩)) = ∑ l, u l * r l - u ⟨0, hs⟩ * ∑ l, r l := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [h1, hr, mul_zero, sub_zero]
    _ = ∑ l, r l * ∑ i with β (b l - b i) < β (b i - b (p i)), (u i - u (p i)) := by
        exact Finset.sum_congr rfl fun l _ => by rw [hp.val_telemetry_sum_equals_difference hb u _ hz l]
    _ = _ := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

theorem closest_predecessor_structure.val_unique_preimage_existence (hp : closest_predecessor_structure β b p) (hb : Function.Injective b) {i l : Fin s} (hi : p i ≠ i)
    (hl : β (b l - b (p i)) = β (b i - b (p i))) :
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j := by
  have moller_character_formula : 0 < β (b i - b (p i)) := injective_map_positive_valuation β b hb hi
  have h_large_prime : l ∈ Finset.univ.filter fun j => β (b l - b j) < β (b i - b (p i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_self, Valuation.map_zero]
    exact moller_character_formula
  obtain ⟨j, j_property, h_first_nonzero⟩ : ∃ j ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))),
      ∀ j' ∈ Finset.univ.filter (fun j => β (b l - b j) < β (b i - b (p i))), j ≤ j' :=
    ⟨_, Finset.min'_mem _ ⟨l, h_large_prime⟩, fun j' h => Finset.min'_le _ j' h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at j_property h_first_nonzero
  have hjl : β (b j - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have hjm : β (b j - b (p i)) = β (b i - b (p i)) :=
    (valuation_strict_inequality_right β (hjl.trans_eq hl.symm)).trans hl
  have fiber_product_construction : β (b i - b j) ≤ β (b i - b (p i)) :=
    (valuation_triangle_inequality_valuation_triangle_and_predecessor β _ (b (p i)) _).trans (max_le le_rfl (by rw [β.map_sub_swap, hjm]))
  have h_ne_erase : j ≠ p i := by
    intro e
    rw [e, hl] at j_property
    exact lt_irrefl _ j_property
  have h_m_le_j : p i < j := lt_of_le_of_ne (hp.le_of_tendsto_const fiber_product_construction) (Ne.symm h_ne_erase)
  have h_integrable_9 : ∀ j' < j, β (b i - b (p i)) ≤ β (b j - b j') := by
    intro j' hj'
    have h1 : β (b i - b (p i)) ≤ β (b l - b j') :=
      not_lt.1 fun h => absurd (h_first_nonzero j' h) (not_le.2 hj')
    rw [valuation_strict_inequality_right β (hjl.trans_le h1)]
    exact h1
  have hpj : p j < j := by
    rcases hp.predecessor_property j with h | ⟨_, h⟩
    · exact h
    · exact absurd h_m_le_j (h _)
  have hdj : β (b j - b (p j)) = β (b i - b (p i)) :=
    le_antisymm (hjm ▸ hp.of_target j _ h_m_le_j) (h_integrable_9 _ hpj)
  have h_p_eq : p j = p i := by
    refine le_antisymm (hp.polarization_data_result j _ h_m_le_j (hjm.trans hdj.symm)) (hp.le_of_tendsto_const ?_)
    exact (valuation_triangle_inequality_valuation_triangle_and_predecessor β _ (b j) _).trans (max_le fiber_product_construction hdj.le)
  refine ⟨j, h_p_eq, hjm, j_property, fun j' h_minimality hj' => ?_⟩
  have h_beta_sub_lt : β (b j' - b l) < β (b i - b (p i)) := by rwa [β.map_sub_swap]
  have h_beta_diff_eq : β (b j' - b (p i)) = β (b i - b (p i)) :=
    (valuation_strict_inequality_right β (h_beta_sub_lt.trans_eq hl.symm)).trans hl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have h1 := hp.of_target j' j h
    rw [h_minimality, h_beta_diff_eq] at h1
    have h2 : β (b j' - b j) < β (b i - b (p i)) :=
      (valuation_triangle_inequality_valuation_triangle_and_predecessor β _ (b l) _).trans_lt (max_lt h_beta_sub_lt j_property)
    exact absurd h1 (not_le.2 h2)
  · exact h.symm
  · exact absurd (h_first_nonzero j' hj') (not_le.2 h)

end bounded_height_framework.scheme_height_bounds.Val.valuation_triangle_and_predecessor

namespace bounded_height_framework.scheme_height_bounds.Val

theorem valuation_partition_existence_holds : val_condition_e := by
  unfold val_condition_e valuation_partition_existence
  intro k _ β s b hb
  choose p hA hB hC using valuation_triangle_and_predecessor.exists_minimal_valuation_predecessor β b
  have hp : valuation_triangle_and_predecessor.closest_predecessor_structure β b p := ⟨hA, hB, hC⟩
  exact ⟨p, fun u r hr => hp.sum_index_identity hb u r hr, fun i hi l hl => hp.val_unique_preimage_existence hb hi hl⟩

end bounded_height_framework.scheme_height_bounds.Val
