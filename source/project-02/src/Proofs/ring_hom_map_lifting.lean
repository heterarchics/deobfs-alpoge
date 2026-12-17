module
public import Proofs.fiber_local_to_global_lift
public import Proofs.pushforward_composition

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {R S : Type} [CommRing R] [CommRing S] {ψ φ : Type}

namespace full_data_linear_recurrence_and_polynomial_bounds

variable (t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R) (c : extended_structure_with_pivot s ψ φ)

theorem map_map_eq_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.pair_data_map f).pair_data_map g = t.pair_data_map (g.comp f) := by
  simp only [pair_data_map, coefficient_data.map_map_eq_comp, table_data.map_map_eq_comp, pair_data_linear_recurrence_and_polynomial_bounds.map_map_eq_comp,
    RingHom.comp_apply]

theorem small_element_commutes_with_map (f : R →+* S) (i : φ) : (t.pair_data_map f).small c i = f (t.small c i) := by
  unfold small
  split_ifs <;> rfl

theorem element_commutes_with_map (f : R →+* S) (i : φ) : (t.pair_data_map f).complement_value c i = f (t.complement_value c i) := by
  unfold complement_value
  split_ifs <;> rfl

theorem fiber_finite_v2 (i : ψ ⊕ φ) : (t.curry_at_pair c i).Finite := by
  rcases i with i | i
  · exact pair_data_linear_recurrence_and_polynomial_bounds.fiber_finite_v2 _ _ _ _
  · exact ((((t.classes.fiber_finite_v2 _ _ i).union ((Set.toFinite _).image _)).union (Set.finite_range _)).union
      (Set.finite_range _)).insert _

theorem image_2 (f : R →+* S) (i : ψ ⊕ φ) : (t.pair_data_map f).curry_at_pair c i = f '' t.curry_at_pair c i := by
  rcases i with i | i
  · exact pair_data_linear_recurrence_and_polynomial_bounds.image_2 _ _ _ _ f
  · simp only [curry_at_pair, Set.image_insert_eq, Set.image_union, small_element_commutes_with_map]
    rw [← table_data.image_2, ← Set.range_comp, ← Set.range_comp, Set.image_image]
    simp only [Function.comp_def, ← coefficient_data.map_compatible_with_ring_homomorphism_compatibility_5]
    rfl

theorem map_component_eq_ring_hom_apply (f : R →+* S) (i : ψ ⊕ φ) : (t.pair_data_map f).summand_weight c i = f (t.summand_weight c i) := by
  rcases i with i | i
  · rfl
  · simp only [summand_weight, element_commutes_with_map, map_mul, map_pow]
    rfl

theorem exists_finite_set_lifting [Finite ψ] [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : full_data_linear_recurrence_and_polynomial_bounds s ψ φ A, t'.pair_data_map A.subtype = t := by
  rcases t with ⟨b, k, P, u, v⟩
  obtain ⟨combined_structural_conditions_analytic_coordinate_subalgebra, h_combined_conditions, hb⟩ := b.exists_finite_set_lifting
  obtain ⟨automorphic_transfer, h_set_eq_2, hk⟩ := k.exists_finite_set_lifting
  choose small_leading_coefficient h_bound_41 hP using fun i => (P i).exists_finite_set_lifting
  refine ⟨combined_structural_conditions_analytic_coordinate_subalgebra ∪ automorphic_transfer ∪ (⋃ i, small_leading_coefficient i) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => u x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => v x.1 x.2.1 x.2.2),
    (((h_combined_conditions.union h_set_eq_2).union (Set.finite_iUnion h_bound_41)).union (Set.finite_range _)).union (Set.finite_range _),
    fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (by simp [hx])
  obtain ⟨k', hk'⟩ := hk A fun x hx => hA (by simp [hx])
  choose P' hP' using fun i => hP i A fun x hx => hA (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hx⟩))))
  refine ⟨⟨b', k', P', fun x i j => ⟨u x i j, hA (Or.inl (Or.inr ⟨(x, i, j), rfl⟩))⟩,
    fun x i j => ⟨v x i j, hA (Or.inr ⟨(x, i, j), rfl⟩)⟩⟩, ?_⟩
  simp only [pair_data_map, hb', hk', hP']
  rfl

variable {t c}

theorem validity_conditions_ring_homomorphism_compatibility.small_times_large_eq_one (h : t.validity_conditions_ring_homomorphism_compatibility c) (i : φ) : t.small c i * t.complement_value c i = 1 := by
  unfold small complement_value
  split_ifs
  · exact h.base.h_inv_2
  · rw [mul_comm]; exact h.base.h_inv_2

theorem validity_conditions_ring_homomorphism_compatibility.component_is_unit (h : t.validity_conditions_ring_homomorphism_compatibility c) (i : ψ ⊕ φ) : IsUnit (t.summand_weight c i) := by
  rcases i with i | i
  · exact IsUnit.of_mul_eq_one t.base.U (by rw [mul_comm]; exact h.base.h_inv_2)
  · exact (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.small_times_large_eq_one i)).mul
      ((IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.base.q_mul_inv_eq_one)).pow _)

theorem validity_conditions_ring_homomorphism_compatibility.map (h : t.validity_conditions_ring_homomorphism_compatibility c) (f : R →+* S) : (t.pair_data_map f).validity_conditions_ring_homomorphism_compatibility c where
  base := h.base.map f
  classes := h.classes.map h.base f
  pair i := (h.pair i).map f
  diagonal_base_case i := by
    change f _ = f _ ^ _
    rw [h.diagonal_base_case, map_pow]
  fiber_index_bound i k hk := by
    change f _ = f _ ^ _
    rw [h.fiber_index_bound i k hk, map_pow]
  part i j k hjk := by
    rw [small_element_commutes_with_map, show (t.pair_data_map f).base = t.base.pair_data_map f from rfl, coefficient_data.map_compatible_with_ring_homomorphism_compatibility_4,
      coefficient_data.map_compatible_with_ring_homomorphism_compatibility_4]
    change (f _ - f _) * _ = _ * f _
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h.part i j k hjk]
  coeff_map_4 i j k hjk := by
    rw [small_element_commutes_with_map]
    change f _ * f _ = _
    rw [← map_mul, h.coeff_map_4 i j k hjk]

theorem validity_conditions_ring_homomorphism_compatibility.t_condition_local_global {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : jointly_injective_family f) (h : ∀ o, (t.pair_data_map (f o)).validity_conditions_ring_homomorphism_compatibility c) : t.validity_conditions_ring_homomorphism_compatibility c := by
  have hb : t.base.validity_conditions_ring_homomorphism_compatibility := coefficient_data.validity_conditions_ring_homomorphism_compatibility.t_condition_local_global hf fun o => (h o).base
  refine ⟨hb, table_data.validity_conditions_ring_homomorphism_compatibility.t_condition_local_global hf hb fun o => (h o).classes,
    fun i => pair_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.t_condition_local_global hf fun o => (h o).pair i, fun i => hf.eq fun o => ?_,
    fun i k hk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_⟩
  · have := (h o).diagonal_base_case i
    rw [map_pow]
    exact this
  · have := (h o).fiber_index_bound i k hk
    rw [map_pow]
    exact this
  · have := (h o).part i j k hjk
    rw [small_element_commutes_with_map, show (t.pair_data_map (f o)).base = t.base.pair_data_map (f o) from rfl, coefficient_data.map_compatible_with_ring_homomorphism_compatibility_4,
      coefficient_data.map_compatible_with_ring_homomorphism_compatibility_4] at this
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    exact this
  · have := (h o).coeff_map_4 i j k hjk
    rw [small_element_commutes_with_map] at this
    rw [map_mul]
    exact this

end full_data_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
