import Mathlib

noncomputable section

open Set Filter Topology Equiv

namespace bounded_height_framework.height_bound_conjectures_2.Order

def cyclic_triplet_cost {T : Type} (c : T → T → ℝ) (r s t : T) : ℝ := c r s + c s t + c t r

def negative_type_condition {T : Type} (c : T → T → ℝ) : Prop := ∀ (k : ℕ) (x : Fin k → T) (v : Fin k → ℂ), ∑ i, v i = 0 →
  4 * Real.pi * |∑ i, ∑ j, c (x i) (x j) * (v i).re * (v j).im| ≤ (∑ i, ‖v i‖) ^ 2

structure bounded_antisymmetric_cocycle {T : Type} (c : T → T → ℝ) : Prop where
  anti : ∀ s t, c s t = -c t s
  bound : ∀ r s t, |cyclic_triplet_cost c r s t| ≤ 1 / 2
  change_of_variables_partition : negative_type_condition c

def support_function_variation : Prop := ∀ (k : ℕ) (v : Fin k → ℂ), ∑ i, v i = 0 →
  2 * Real.pi * |∑ j, ∑ i with i < j, (star (v i) * v j).im| ≤ (∑ i, ‖v i‖) ^ 2

def order_cocycle_existence : Prop := ∀ (T : Type) [LinearOrder T] (z : T ≃o T), (∀ s t, ∃ n : ℕ, t < z^[n] s) →
  ∃ c : T → T → ℝ, bounded_antisymmetric_cocycle c ∧ (∀ s t, c s (z t) = c s t + 1) ∧
    ∀ g : T → T, StrictMono g → (∀ t, g (z t) = z (g t)) → ∀ s t, c (g s) (g t) = c s t

def group_weight_difference {Γ : Type} [Group Γ] (W : Γ → ℤ) (g h : Γ) : ℤ := W g + W (g⁻¹ * h) - W h

structure weight_axioms {Γ : Type} [Group Γ] (W : Γ → ℤ) (δ : Γ) : Prop where
  inv : ∀ g, W g⁻¹ = -W g
  unit : ∀ g h, g ≠ 1 → h ≠ 1 → g ≠ h → group_weight_difference W g h = 1 ∨ group_weight_difference W g h = -1
  least : ∀ g, g ≠ 1 → g ≠ δ → group_weight_difference W δ g = 1
  integral_power_in_subalgebra : ∀ g ∉ Subgroup.zpowers δ, ∀ h ∉ Subgroup.zpowers δ, ∃ n : ℕ, group_weight_difference W (δ ^ n * g) h = 1

def group_cocycle_existence : Prop := ∀ (Γ : Type) [Group Γ] (W : Γ → ℤ) (δ : Γ), weight_axioms W δ →
  ∃ c : {g // g ∉ Subgroup.zpowers δ} → {g // g ∉ Subgroup.zpowers δ} → ℝ, bounded_antisymmetric_cocycle c ∧
    (∀ s t t', t'.1 = δ⁻¹ * t.1 * δ → c s t' = c s t + 1) ∧ ∀ φ : MulAut Γ, φ δ = δ → (∀ g, W (φ g) = W g) →
      ∀ s t s' t', s'.1 = φ s.1 → t'.1 = φ t.1 → c s' t' = c s t

abbrev complex_structure_derivation_valuation_complex (d : ℕ) : Type := PresentedGroup (range fun i : Fin d => FreeGroup.of i * FreeGroup.of i)

variable {d : ℕ}

def gen (i : Fin d) : complex_structure_derivation_valuation_complex d := PresentedGroup.of i

def product_eval (l : List (Fin d)) : complex_structure_derivation_valuation_complex d := (l.map gen).prod

def GoodValuationFamily (l : List (Fin d)) : Prop := l.IsChain (· ≠ ·)

def borel_step : Option (Fin d) → Option (Fin d) → ℤ
  | some a, some b => Int.sign (((b : ℕ) : ℤ) - (a : ℕ))
  | _, _ => 0

def list_sign_sum : List (Fin d) → ℤ
  | a :: b :: l => borel_step (some a) (some b) + list_sign_sum (b :: l)
  | _ => 0

def involution_weight (g : complex_structure_derivation_valuation_complex d) : ℤ := list_sign_sum (Classical.epsilon fun l => GoodValuationFamily l ∧ product_eval l = g)

def involution_of_finset (P : Finset (Fin d)) : complex_structure_derivation_valuation_complex d := product_eval ((List.finRange d).filter (· ∈ P))

def rigidity_property : Prop := ∀ (d : ℕ) (g : complex_structure_derivation_valuation_complex d), ∃! l, GoodValuationFamily l ∧ product_eval l = g

def weight_consistency_axioms : Prop := ∀ d : ℕ, (∀ l : List (Fin d), GoodValuationFamily l → involution_weight (product_eval l) = list_sign_sum l) ∧
  (∀ u v : List (Fin d), list_sign_sum (u ++ v) = list_sign_sum u + borel_step u.getLast? v.head? + list_sign_sum v) ∧
  (∀ g : complex_structure_derivation_valuation_complex d, involution_weight g⁻¹ = -involution_weight g) ∧
  (∀ l l' : List (Fin d), ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a) ∧
  ∀ u v w : List (Fin d), GoodValuationFamily (u ++ v) → GoodValuationFamily (u ++ w) → (∀ a, v.head? = some a → w.head? ≠ some a) →
    group_weight_difference involution_weight (product_eval (u ++ v)) (product_eval (u ++ w)) =
      borel_step u.getLast? v.head? + borel_step v.head? w.head? - borel_step u.getLast? w.head?

def conjugacy_annihilates_zpowers : Prop := ∀ (d : ℕ) (g : complex_structure_derivation_valuation_complex (d + 2)), ∀ h ∉ Subgroup.zpowers (involution_of_finset (d := d + 2) Finset.univ),
  ∃ n : ℕ, group_weight_difference involution_weight (involution_of_finset Finset.univ ^ n * g) h = 1

def holds_for_generators : Prop := ∀ d : ℕ, weight_axioms (involution_weight (d := d + 2)) (involution_of_finset Finset.univ)

def subset_generator_properties : Prop := ∀ (d : ℕ) (P : Finset (Fin d)),
  (P.Nonempty → P ≠ Finset.univ → involution_of_finset P ∉ Subgroup.zpowers (involution_of_finset (d := d) Finset.univ)) ∧
  ((∀ p ∈ P, ∀ q ∉ P, p < q) → involution_of_finset Finset.univ = involution_of_finset P * involution_of_finset Pᶜ)

def adjacent_transvection (a b : Fin d) (φ : MulAut (complex_structure_derivation_valuation_complex d)) : Prop := (b : ℕ) = a + 1 ∧ φ (gen a) = gen b ∧
  φ (gen b) = gen b * gen a * gen b ∧ ∀ i, i ≠ a → i ≠ b → φ (gen i) = gen i

def kohnen_structure (π : Perm (Fin d)) (φ : MulAut (complex_structure_derivation_valuation_complex d)) : Prop := ∀ p, φ (gen p) =
  (involution_of_finset {q | π p < q ∧ π⁻¹ q < p})⁻¹ * gen (π p) * involution_of_finset {q | π p < q ∧ π⁻¹ q < p}

def transvection_extension : Prop := ∀ (d : ℕ) (a b : Fin d), ((b : ℕ) = a + 1 → ∃ φ, adjacent_transvection a b φ) ∧ ∀ φ, adjacent_transvection a b φ →
  (∀ P : Finset (Fin d), (b ∈ P → a ∈ P) → φ (involution_of_finset P) = involution_of_finset (P.map (swap a b).toEmbedding)) ∧
  ∀ π ψ, π⁻¹ a < π⁻¹ b → kohnen_structure π ψ → kohnen_structure (swap a b * π) (φ * ψ)

def transvection_preserves_invariant : Prop := ∀ (d : ℕ) (a b : Fin d) (φ : MulAut (complex_structure_derivation_valuation_complex d)), adjacent_transvection a b φ → ∀ g, involution_weight (φ g) = involution_weight g

def induction_on_permutations : Prop := ∀ (d : ℕ) (P : Perm (Fin d) → Prop), P 1 →
  (∀ (π : Perm (Fin d)) (a b : Fin d), (b : ℕ) = a + 1 → π⁻¹ a < π⁻¹ b → P π → P (swap a b * π)) → ∀ π, P π

def order_reversing_compatible (π π' : Perm (Fin d)) : Prop := ∀ p q, p < q → π q < π p → π' (π q) < π' (π p)

def order_preserving_lift_exists : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (complex_structure_derivation_valuation_complex d),
  (∀ π π', order_reversing_compatible π π' → lift (π' * π) = lift π' * lift π) ∧ (∀ π g, involution_weight (lift π g) = involution_weight g) ∧
  ∀ (π : Perm (Fin d)) (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
    lift π (involution_of_finset P) = involution_of_finset (P.map π.toEmbedding)

def residual_finiteness {G : Type} [Group G] (N : ℕ → Subgroup G) : Prop :=
  (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ g ≠ (1 : G), ∀ᶠ j in atTop, g ∉ N j

def automorphism_group_residual : Prop := ∀ d : ℕ, ∃ N : ℕ → Subgroup (MulAut (complex_structure_derivation_valuation_complex d)), residual_finiteness N

structure cohomological_data (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : residual_finiteness N
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  w_bounded_cocycle : bounded_antisymmetric_cocycle c
  int_matrix_to_rat_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  z : Perm T
  ev_smul_eq_mul_derivations_and_valuations : ∀ (g : G) t, z (g • t) = g • z t
  cocycle_add_one : ∀ s t, c s (z t) = c s t + 1
  lift : Perm (Fin d) → G
  lift_mul : ∀ π π', order_reversing_compatible π π' → lift (π' * π) = lift π' * lift π
  low : Finset (Fin d) → T
  high : Finset (Fin d) → T
  cohomological_vanishing : ∀ P : Finset (Fin d), P.Nonempty → P ≠ Finset.univ →
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π • low P = low (P.map π.toEmbedding)) ∧
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, p < q → π p < π q) → lift π • high P = high (P.map π.toEmbedding)) ∧
    ((∀ p ∈ P, ∀ q ∉ P, q < p) → high P = low P) ∧ ((∀ p ∈ P, ∀ q ∉ P, p < q) → high P = z (low P))

attribute [instance] cohomological_data.grp cohomological_data.act

def cohomological_data_exists : Prop := ∀ d : ℕ, Nonempty (cohomological_data (d + 2))

def cone_ring_condition {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G) : Prop :=
  (∀ x, K x x = 1) ∧ ∀ x, ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'

def covering_map_from_cocycle : Prop := ∀ (B G F : Type) [TopologicalSpace B] [Group G] [MulAction G F] [Nonempty F]
  (K : B → B → G), cone_ring_condition K → ∃ t : TopologicalSpace (B × F), @IsCoveringMap (B × F) B t _ Prod.fst ∧
    ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)

end bounded_height_framework.height_bound_conjectures_2.Order
