module

public import Proofs.continuous_lub_selection
public import Proofs.shift_monotone_convexity
public import Proofs.metric_space_integral_dist
public import Proofs.coupling_measure_metric
public import Proofs.step_function_integral

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.adapted_step_submodule_bounds
open entropy_decomposition_determinant MeasureTheory

theorem isLUB_sup_of_isLUB {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩)
  · intro U hU
    have hf : U ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_left.trans (hU ⟨i, rfl⟩)
    have hg : U ∈ upperBounds (Set.range g) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_right.trans (hU ⟨i, rfl⟩)
    exact sup_le (hA.2 hf) (hB.2 hg)

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem step_range_finite_of_sup {a b : step_function_structure_entropy_decomposition_determinant 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite) :
    (Set.range (a ⊔ b).step).Finite := by
  have hsub : Set.range (a ⊔ b).step ⊆
      (fun p : 𝔏 × 𝔏 => p.1 ⊔ p.2) '' (Set.range a.step ×ˢ Set.range b.step) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(a.step c, b.step c), ⟨⟨c, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩
  exact ((ha.prod hb).image _).subset hsub

theorem step_range_finite_of_scaled {b : step_function_structure_entropy_decomposition_determinant 𝔏} (hb : (Set.range b.step).Finite) (r : ℝ) :
    (Set.range (b.translate_step r).step).Finite := by
  refine hb.subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c - r, rfl⟩

theorem map_preserves_sup_pt {a b : step_function_structure_entropy_decomposition_determinant 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.stab_preserved_under (a.step c ⊔ b.step c') = v.stab_preserved_under (a.step c) ⊔ v.stab_preserved_under (b.step c')) :
    (v.step_function_map (a ⊔ b)).pt.1 = (v.step_function_map a).pt.1 ⊔ (v.step_function_map b).pt.1 := by
  have key : (fun β : ℝ => v.T.power_2 (-β) (v.stab_preserved_under ((a ⊔ b).step β))) =
      fun β => v.T.power_2 (-β) (v.stab_preserved_under (a.step β)) ⊔ v.T.power_2 (-β) (v.stab_preserved_under (b.step β)) := by
    funext β
    show v.T.power_2 (-β) (v.stab_preserved_under (a.step β ⊔ b.step β)) = _
    rw [hex, ring_like_structure_on_relation.sup_shift_lift_convexity (T := v.T) _ (v.pure _).1 (v.pure _).1]
  have h1 := v.range_finite_x (a ⊔ b) (step_range_finite_of_sup ha hb)
  rw [key] at h1
  exact h1.unique (isLUB_sup_of_isLUB (v.range_finite_x a ha) (v.range_finite_x b hb))

theorem eq_diff (a b : step_function_structure_entropy_decomposition_determinant 𝔏) (r : ℝ) : step_function_structure_entropy_decomposition_determinant.cross_rel a b r = (a ⊔ b.translate_step r).step_mean - (b.translate_step r).step_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps,
    ← integral_sub (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_3 _) (step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_3 _)]
  unfold step_function_structure_entropy_decomposition_determinant.cross_rel
  congr 1
  funext c
  have e1 : (a ⊔ b.translate_step r).step c = a.step c ⊔ b.step (c - r) := rfl
  have e2 : (b.translate_step r).step c = b.step (c - r) := rfl
  rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, e1, e2]
  ring

theorem mapped_eq_diff {a b : step_function_structure_entropy_decomposition_determinant 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.stab_preserved_under (a.step c ⊔ b.step c') = v.stab_preserved_under (a.step c) ⊔ v.stab_preserved_under (b.step c')) (r : ℝ) :
    filtration_data_field_galois_approximation.cross_rel (v.step_function_map a) (v.step_function_map b) r = (a ⊔ b.translate_step r).step_mean - (b.translate_step r).step_mean := by
  have h_approx_cond_14 : shifted_valued_lattice.shift r (v.step_function_map b).pt = (v.step_function_map (b.translate_step r)).pt := by
    apply Subtype.ext
    rw [v.translation_conjugates_f]
    show ((v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.shift r Unit) (v.step_function_map b).pt).1 = _
    rw [v.T.h_power_shift (-r) (v.step_function_map b).pt, neg_neg]
  have hex' : ∀ c c', v.stab_preserved_under (a.step c ⊔ (b.translate_step r).step c') =
      v.stab_preserved_under (a.step c) ⊔ v.stab_preserved_under ((b.translate_step r).step c') := fun c c' => hex c (c' - r)
  have hj : (v.step_function_map a).pt ⊔ (v.step_function_map (b.translate_step r)).pt = (v.step_function_map (a ⊔ b.translate_step r)).pt := by
    apply Subtype.ext
    rw [map_preserves_sup_pt v ha (step_range_finite_of_scaled hb r) hex']
    rfl
  unfold filtration_data_field_galois_approximation.cross_rel
  rw [h_approx_cond_14, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, hj]
  show v.lub_value (v.step_function_map (a ⊔ b.translate_step r)) - v.lub_value (v.step_function_map (b.translate_step r)) = _
  rw [v.f_of_f_is_identity, v.f_of_f_is_identity]

theorem dist_preserved_under_map {a b : step_function_structure_entropy_decomposition_determinant 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.stab_preserved_under (a.step c ⊔ b.step c') = v.stab_preserved_under (a.step c) ⊔ v.stab_preserved_under (b.step c')) :
    dist (v.step_function_map a) (v.step_function_map b) = dist a b := by
  have hex' : ∀ c c', v.stab_preserved_under (b.step c ⊔ a.step c') = v.stab_preserved_under (b.step c) ⊔ v.stab_preserved_under (a.step c') := fun c c' => by
    rw [sup_comm, hex, sup_comm]
  rw [filtration_data_field_galois_approximation.dist_eq_integral_sqrt, step_function_structure_entropy_decomposition_determinant.dist_eq_integral_sqrt]
  simp_rw [mapped_eq_diff v ha hb hex, mapped_eq_diff v hb ha hex', eq_diff]

end additive_combinatorics_sieve.adapted_step_submodule_bounds
