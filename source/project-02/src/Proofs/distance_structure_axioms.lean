module

public import Proofs.submodule_lattice_ops

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure distance_structure_entropy_decomposition_determinant (R : Type) [CommRing R] extends matroid_structure_entropy_decomposition_determinant_2.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], tomatroid_structure_entropy_decomposition_determinant_2.Sub ι → tomatroid_structure_entropy_decomposition_determinant_2.Sub ι → ℝ≥0∞
  rel_eq_zero_of_le_modular_lattice_metric : ∀ {ι} [Fintype ι] {A B : tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}, A ≤ B → rel A B = 0
  rel_inf_eq_rel : ∀ {ι} [Fintype ι] (A B : tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (B : tomatroid_structure_entropy_decomposition_determinant_2.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.reindex_T t)

structure distance_structure_entropy_decomposition_determinant.distance_completeness {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

structure strict_complete_distance (R : Type) [CommRing R] extends distance_structure_entropy_decomposition_determinant.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}, rel A B = 0 → A ≤ B
  complete : todistance_structure_entropy_decomposition_determinant.distance_completeness

structure finite_strict_complete_distance (R : Type) [CommRing R] extends strict_complete_distance.{u} R where
  fin : rel (⊤ : tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) ⊥ ≠ ∞

structure distance_axioms_entropy_decomposition_determinant {R : Type} [CommRing R] (M : matroid_structure_entropy_decomposition_determinant_2.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) : Prop where
  rel_eq_zero_of_le_modular_lattice_metric : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → rel A B = 0
  rel_inf_eq_rel : ∀ {ι} [Fintype ι] (A B : M.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.reindex_T t)
@[reducible] def distance_structure_entropy_decomposition_determinant.of_fintype_sum {R : Type} [CommRing R] (M : matroid_structure_entropy_decomposition_determinant_2.{u} R)
    (rel : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → ℝ≥0∞) (h : distance_axioms_entropy_decomposition_determinant M rel) : distance_structure_entropy_decomposition_determinant.{u} R where
  tomatroid_structure_entropy_decomposition_determinant_2 := M
  rel := rel
  rel_eq_zero_of_le_modular_lattice_metric := h.rel_eq_zero_of_le_modular_lattice_metric
  rel_inf_eq_rel := h.rel_inf_eq_rel
  rel_add := h.rel_add
  rel_map := h.rel_map
structure strict_complete_finite_distance {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) : Prop where
  strict : ∀ {ι} [Fintype ι] {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}, M.rel A B = 0 → A ≤ B
  complete : M.distance_completeness
  fin : M.rel (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) ⊥ ≠ ∞
@[reducible] def finite_strict_complete_distance.of_fintype_sum {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) (h : strict_complete_finite_distance M) : finite_strict_complete_distance.{u} R where
  todistance_structure_entropy_decomposition_determinant := M
  strict := h.strict
  complete := h.complete
  fin := h.fin

end entropy_decomposition_determinant
