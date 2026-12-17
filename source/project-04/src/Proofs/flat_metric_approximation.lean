module

public import Proofs.tensor_contraction_representability

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V : Type} {X : V → Type}

abbrev euclidean_plane := EuclideanSpace ℝ (Fin 2)

structure Flat extends valuation_class_entropy_decomposition_determinant_2 euclidean_plane where
  dist_eq_2 : ∀ p q, tovaluation_class_entropy_decomposition_determinant_2.d p q = dist p q

namespace Flat
variable (F : Flat)

instance : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

def diophantine_approximation_main_3 : Prop := ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

noncomputable def eval_subst_valuation {V : Type} [Fintype V] (y : V → euclidean_plane) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def exists_flat_satisfying (O : growth_class_entropy_decomposition_determinant_2) : Prop := ∃ F : Flat, F.valuation_data_structure_bounded_ackermann_dependence_framework O

abbrev exists_flat_for_default_object : Prop := exists_flat_satisfying growth_class_entropy_decomposition_determinant_2.growth_class_universal_entropy_decomposition_determinant_2

def Flat.flat_diophantine_approximation_condition (F : Flat) (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, power_2 m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(power_2 m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure minimal_flat_with_liouville_property where
  K : Set Flat
  closed : IsClosed K
  of_level_set_bound : ∀ G ∈ K, G.diophantine_approximation_main_3
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.equiv_structure F.tovaluation_class_entropy_decomposition_determinant_2 → G = F
  liouville : ∀ (L : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.support_bounded N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.flat_diophantine_approximation_condition x S s H (C * N) → v - κ * N ≤ max s 0

end entropy_decomposition_determinant
