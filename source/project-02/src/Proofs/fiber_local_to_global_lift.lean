module
public import Proofs.weight_ring_hom_compat
public import Proofs.cell_solution_data

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {R S : Type} [CommRing R] [CommRing S] {φ : Type}

namespace table_data

variable (t : table_data s φ R) (c : covering_data_linear_recurrence_and_polynomial_bounds s φ) (b : coefficient_data s R)

theorem map_map_eq_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.pair_data_map f).pair_data_map g = t.pair_data_map (g.comp f) := by
  cases t
  simp only [pair_data_map, hilbert_iancu_auxiliary_data.map_map_composition_hahn_series_coefficients_and_embeddings, RingHom.comp_apply]

theorem fiber_finite_v2 (i : φ) : (t.curry_at_pair c b i).Finite := by
  exact (Set.Finite.biUnion (Set.toFinite _) fun η _ => (t.table i η).lattice_finite_index_finite_field).insert _

theorem image_2 (f : R →+* S) (i : φ) : (t.pair_data_map f).curry_at_pair c (b.pair_data_map f) i = f '' t.curry_at_pair c b i := by
  simp only [curry_at_pair, pair_data_map, coefficient_data.pair_data_map, hilbert_iancu_auxiliary_data.lattice_map_underlying_set, Set.image_insert_eq, Set.image_iUnion₂,
    map_pow]

theorem exists_finite_set_lifting [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : table_data s φ A, t'.pair_data_map A.subtype = t := by
  refine ⟨(⋃ i, ⋃ η, (t.table i η).bad_prime_set) ∪ ⋃ i, Set.range (t.scale i),
    (Set.finite_iUnion fun i => Set.finite_iUnion fun η => (t.table i η).lattice_finite_index_finite_field).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  choose table' lattice_lift using fun i η => hilbert_iancu_auxiliary_data.lattice_lift_subring (A := A) (t := t.table i η)
    fun x hx => hA (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
  refine ⟨⟨fun i j => ⟨t.scale i j, hA (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩, table'⟩, ?_⟩
  cases t
  simp only [pair_data_map, lattice_lift, Subring.coe_subtype]

variable {t c b}

theorem validity_conditions_ring_homomorphism_compatibility.map (hb : b.validity_conditions_ring_homomorphism_compatibility) (h : t.validity_conditions_ring_homomorphism_compatibility c b) (f : R →+* S) :
    (t.pair_data_map f).validity_conditions_ring_homomorphism_compatibility c (b.pair_data_map f) := by
  intro i η hη
  have := (h i η hη).map (s.weight_positive_linear_recurrence_and_polynomial_bounds η) (coefficient_data.scaled_branch_condition hb.branch _ η) f
  rw [← coefficient_data.map_scaled_eq] at this
  exact this

theorem validity_conditions_ring_homomorphism_compatibility.t_condition_local_global {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : jointly_injective_family f) (hb : b.validity_conditions_ring_homomorphism_compatibility)
    (h : ∀ o, (t.pair_data_map (f o)).validity_conditions_ring_homomorphism_compatibility c (b.pair_data_map (f o))) : t.validity_conditions_ring_homomorphism_compatibility c b := by
  intro i η hη
  refine hilbert_iancu_auxiliary_data.triple_lattice_condition.t_condition_local_global hf (s.weight_positive_linear_recurrence_and_polynomial_bounds η) (coefficient_data.scaled_branch_condition hb.branch _ η) fun o => ?_
  rw [← coefficient_data.map_scaled_eq]
  exact h o i η hη

end table_data

namespace cell_solution_data

variable (t : cell_solution_data s φ R) (c : cell_data s φ)

theorem map_map_eq_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.pair_data_map f).pair_data_map g = t.pair_data_map (g.comp f) := by
  cases t
  simp only [pair_data_map, coefficient_data.map_map_eq_comp, table_data.map_map_eq_comp, RingHom.comp_apply]

theorem fiber_finite_v2 (i : φ) : (t.curry_at_pair c i).Finite := by
  exact ((t.classes.fiber_finite_v2 c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base i).union (Set.finite_range _)).union (Set.finite_range _)

theorem image_2 (f : R →+* S) (i : φ) : (t.pair_data_map f).curry_at_pair c i = f '' t.curry_at_pair c i := by
  simp only [curry_at_pair, Set.image_union, ← Set.range_comp]
  rw [show (t.pair_data_map f).classes = t.classes.pair_data_map f from rfl, show (t.pair_data_map f).base = t.base.pair_data_map f from rfl,
    table_data.image_2]
  rfl

theorem map_component_eq_ring_hom_apply (f : R →+* S) (i : φ) : (t.pair_data_map f).summand_weight c i = f (t.summand_weight c i) := by
  simp only [summand_weight, pair_data_map, coefficient_data.pair_data_map, map_mul, map_pow]

theorem exists_finite_set_lifting [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : cell_solution_data s φ A, t'.pair_data_map A.subtype = t := by
  obtain ⟨combined_structural_conditions_analytic_coordinate_subalgebra, h_combined_conditions, hb⟩ := t.base.exists_finite_set_lifting
  obtain ⟨polynomial_closure, hZc, hc⟩ := t.classes.exists_finite_set_lifting
  refine ⟨combined_structural_conditions_analytic_coordinate_subalgebra ∪ polynomial_closure ∪ (⋃ i, Set.range (t.θ i)) ∪ ⋃ i, Set.range (t.M i),
    ((h_combined_conditions.union hZc).union (Set.finite_iUnion fun i => Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (Or.inl (Or.inl (Or.inl hx)))
  obtain ⟨c', hc'⟩ := hc A fun x hx => hA (Or.inl (Or.inl (Or.inr hx)))
  refine ⟨⟨b', c', fun i j => ⟨t.θ i j, hA (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩)))⟩,
    fun i j => ⟨t.M i j, hA (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩⟩, ?_⟩
  cases t
  simp only [pair_data_map, hb', hc', Subring.coe_subtype]

variable {t c}

theorem validity_conditions_ring_homomorphism_compatibility.component_is_unit (h : t.validity_conditions_ring_homomorphism_compatibility c) (i : φ) : IsUnit (t.summand_weight c i) := by
  exact (IsUnit.of_mul_eq_one_right _ h.base.h_inv_2).mul ((IsUnit.of_mul_eq_one_right _ h.base.q_mul_inv_eq_one).pow _)

theorem validity_conditions_ring_homomorphism_compatibility.map (h : t.validity_conditions_ring_homomorphism_compatibility c) (f : R →+* S) : (t.pair_data_map f).validity_conditions_ring_homomorphism_compatibility c := by
  refine ⟨h.base.map f, h.classes.map h.base f, fun i => ?_, fun i a => ?_, fun i j hj hj' => ?_, fun i a => ?_⟩
  · simp only [pair_data_map, table_data.pair_data_map, h.scale_inr_true_eq_one, map_one]
  · simp only [pair_data_map, table_data.pair_data_map, coefficient_data.pair_data_map, ← map_mul, ← map_pow, h.theta_scale_eq]
  · simp only [pair_data_map, table_data.pair_data_map, coefficient_data.pair_data_map, ← map_pow, h.fiber_index_bound i j hj hj']
  · have := congrArg f (h.dual i a)
    simp only [map_sum, map_mul, map_pow, apply_ite f, map_zero] at this
    simpa only [pair_data_map, table_data.pair_data_map, coefficient_data.pair_data_map, hilbert_iancu_auxiliary_data.pair_data_map, coeff_map] using this

theorem validity_conditions_ring_homomorphism_compatibility.t_condition_local_global {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : jointly_injective_family f) (h : ∀ o, (t.pair_data_map (f o)).validity_conditions_ring_homomorphism_compatibility c) : t.validity_conditions_ring_homomorphism_compatibility c := by
  have hb : t.base.validity_conditions_ring_homomorphism_compatibility := coefficient_data.validity_conditions_ring_homomorphism_compatibility.t_condition_local_global hf fun o => (h o).base
  refine ⟨hb, table_data.validity_conditions_ring_homomorphism_compatibility.t_condition_local_global hf hb fun o => (h o).classes, fun i => hf.eq fun o => ?_,
    fun i a => hf.eq fun o => ?_, fun i j hj hj' => hf.eq fun o => ?_, fun i a => hf.eq fun o => ?_⟩
  · have := (h o).scale_inr_true_eq_one i
    simp only [pair_data_map, table_data.pair_data_map] at this
    rw [this, map_one]
  · have := (h o).theta_scale_eq i a
    simp only [pair_data_map, table_data.pair_data_map, coefficient_data.pair_data_map, ← map_mul, ← map_pow] at this
    exact this
  · have := (h o).fiber_index_bound i j hj hj'
    simp only [pair_data_map, table_data.pair_data_map, coefficient_data.pair_data_map, ← map_pow] at this
    exact this
  · have := (h o).dual i a
    simp only [pair_data_map, table_data.pair_data_map, coefficient_data.pair_data_map, hilbert_iancu_auxiliary_data.pair_data_map, coeff_map] at this
    simp only [map_sum, map_mul, map_pow, apply_ite (f o), map_zero]
    exact this

end cell_solution_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
