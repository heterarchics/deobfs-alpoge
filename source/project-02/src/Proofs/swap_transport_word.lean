import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Equiv

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open Order

variable {d : ℕ} {V : Type} [DecidableEq V]

def rmk_dual (e : Sym2 V) : Perm V := Sym2.lift ⟨fun p q => swap p q, swap_comm⟩ e

def apply_swaps_along_list (ε : Fin d → Sym2 V) : V → List (Fin d) → V × List (Fin d)
  | v, [] => (v, [])
  | v, i :: l => if v ∈ ε i then ((apply_swaps_along_list ε (rmk_dual (ε i) v) l).1, i :: (apply_swaps_along_list ε (rmk_dual (ε i) v) l).2) else apply_swaps_along_list ε v l

def approx_construction (g : Order.involution_group d) : List (Fin d) := Classical.epsilon fun l => valuation_compatibility_lattice_reduction_main l ∧ product_eval l = g

def transport_vertex (ε : Fin d → Sym2 V) (v : V) (g : Order.involution_group d) : V := (apply_swaps_along_list ε v (approx_construction g)).1

def minimal_poly_product (ε : Fin d → Sym2 V) (v : V) (g : Order.involution_group d) : Order.involution_group d := product_eval (apply_swaps_along_list ε v (approx_construction g)).2

def sub_2 (S : Finset (Fin d)) : Subgroup (Order.involution_group d) := Subgroup.closure (gen '' S)

def twisted_all_steps_in_complement (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (g : Order.involution_group d) : Prop :=
  ∀ n : ℤ, minimal_poly_product ε v g ≠ minimal_poly_product ε v (involution_of_finset S ^ n)

def ring_like_structure_on_relation (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) : Prop := ∃ n : ℕ, 0 < n ∧ minimal_poly_product ε v (involution_of_finset S ^ n) = 1

def orbit_cardinality (ε : Fin d → Sym2 V) (S : Finset (Fin d)) : ℕ := Nat.card (Quot fun v w => transport_vertex ε v (involution_of_finset S) = w)

def perm_preserves_agreement_sets (φ : MulAut (Order.involution_group d)) (ε ε' : Fin d → Sym2 V) : Prop := φ (involution_of_finset .univ) = involution_of_finset .univ ∧ ∀ v g,
  transport_vertex ε' v (φ g) = transport_vertex ε v g ∧ (minimal_poly_product ε' v (φ g) = 1 ↔ minimal_poly_product ε v g = 1) ∧
    ∀ h, group_weight_difference involution_weight (minimal_poly_product ε' v (φ g)) (minimal_poly_product ε' v (φ h)) = group_weight_difference involution_weight (minimal_poly_product ε v g) (minimal_poly_product ε v h)

def is_g_invariant_measurable (φ : MulAut (Order.involution_group d)) (ε : Fin d → Sym2 V) : Prop := ∀ v g, minimal_poly_product ε v (φ g) = minimal_poly_product ε v g

def transport_object (col : Fin d → ℕ) (i : Fin d) : Finset (Fin d) := {j | col j = col i}

def smooth_bump_function (col : Fin d → ℕ) (m : ℕ) (φ : MulAut (Order.involution_group d)) : Prop :=
  ∀ i, φ (gen i) = (involution_of_finset (transport_object col i) ^ m)⁻¹ * gen i * involution_of_finset (transport_object col i) ^ m

def is_transitive_swap_config (ε : Fin d → Sym2 V) : Prop := (∀ i, ¬(ε i).IsDiag) ∧ ∀ v w, ∃ n : ℕ, transport_vertex ε v (involution_of_finset .univ ^ n) = w

def holds_free_lattice_evaluation (P : ∀ {d : ℕ} {V : Type} [DecidableEq V] [Fintype V], (Fin (d + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V), P ε

def cocycle_action_axioms : Prop := holds_free_lattice_evaluation fun {_ V} _ _ ε => ∀ v,
  (∀ l, transport_vertex ε v (product_eval l) = (apply_swaps_along_list ε v l).1 ∧ minimal_poly_product ε v (product_eval l) = product_eval (apply_swaps_along_list ε v l).2) ∧
  transport_vertex ε v 1 = v ∧ minimal_poly_product ε v 1 = 1 ∧
  (∀ i, transport_vertex ε v (gen i) = rmk_dual (ε i) v ∧ minimal_poly_product ε v (gen i) = if v ∈ ε i then gen i else 1) ∧ ∀ g,
    (∀ h, transport_vertex ε v (g * h) = transport_vertex ε (transport_vertex ε v g) h ∧ minimal_poly_product ε v (g * h) = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) h) ∧
    transport_vertex ε v (minimal_poly_product ε v g) = transport_vertex ε v g ∧ minimal_poly_product ε v (minimal_poly_product ε v g) = minimal_poly_product ε v g ∧
    (apply_swaps_along_list ε v (approx_construction (minimal_poly_product ε v g))).2 = approx_construction (minimal_poly_product ε v g) ∧ transport_vertex ε v (g ^ (Fintype.card V).factorial) = v ∧
    ∀ S, g ∈ sub_2 S → minimal_poly_product ε v g ∈ sub_2 S ∧ ∀ i ∈ approx_construction g, i ∈ S

def isomorphism_relation_axioms : Prop := holds_free_lattice_evaluation fun ε => perm_preserves_agreement_sets 1 ε ε ∧
  (∀ φ ε', perm_preserves_agreement_sets φ ε ε' → perm_preserves_agreement_sets φ⁻¹ ε' ε ∧ (∀ ψ ε'', perm_preserves_agreement_sets ψ ε' ε'' → perm_preserves_agreement_sets (ψ * φ) ε ε'') ∧
    ∀ v g, (∀ h, minimal_poly_product ε' v (φ g) = minimal_poly_product ε' v (φ h) ↔ minimal_poly_product ε v g = minimal_poly_product ε v h) ∧ (twisted_all_steps_in_complement ε' .univ v (φ g) ↔ twisted_all_steps_in_complement ε .univ v g)) ∧
  ∀ ε', (∀ i, ¬(ε i).IsDiag) → (∀ i, rmk_dual (ε' i) = rmk_dual (ε i)) → ε' = ε

def generator_swap_laws : Prop := holds_free_lattice_evaluation fun ε => ∀ a b φ ε', adjacent_transvection a b φ → ε' b = ε a → ε' a = (ε b).map (rmk_dual (ε a)) →
  ∃ u : _ → ℤ, ∀ v, ∀ g ∈ sub_2 {a, b}, transport_vertex ε' v (φ g) = transport_vertex ε v g ∧ (minimal_poly_product ε' v (φ g) = 1 ↔ minimal_poly_product ε v g = 1) ∧
    involution_weight (minimal_poly_product ε' v (φ g)) = involution_weight (minimal_poly_product ε v g) + u (transport_vertex ε v g) - u v

def pair_swap_implies_isomorphism : Prop := holds_free_lattice_evaluation fun ε => ∀ a b φ ε', adjacent_transvection a b φ → ε' b = ε a → ε' a = (ε b).map (rmk_dual (ε a)) →
  (∀ i, i ≠ a → i ≠ b → ε' i = ε i) → perm_preserves_agreement_sets φ ε ε'

def generator_map_implies_isomorphism : Prop := holds_free_lattice_evaluation fun ε => ∀ π φ ε', good_element_condition_growth_sequence_moments π φ → (∀ i, ¬(ε i).IsDiag) →
  (∀ v i, transport_vertex ε' v (φ (gen i)) = rmk_dual (ε i) v) → perm_preserves_agreement_sets φ ε ε'

def height_and_divisor_axioms : Prop := holds_free_lattice_evaluation fun ε => ∀ S v, ∀ h ∈ sub_2 S, minimal_poly_product ε v h ≠ 1 → minimal_poly_product ε v h ≠ minimal_poly_product ε v (involution_of_finset S) →
  group_weight_difference involution_weight (minimal_poly_product ε v (involution_of_finset S)) (minimal_poly_product ε v h) = 1

def chain_of_boxes : Prop := holds_free_lattice_evaluation fun ε => ∀ S v,
  (¬ring_like_structure_on_relation ε S v → (Function.Injective fun n : ℤ => minimal_poly_product ε v (involution_of_finset S ^ n)) ∧ ∀ m n : ℤ, m < n → 0 < m ∨ n < 0 →
    group_weight_difference involution_weight (minimal_poly_product ε v (involution_of_finset S ^ m)) (minimal_poly_product ε v (involution_of_finset S ^ n)) = 1) ∧
  ∀ h ∈ sub_2 S, twisted_all_steps_in_complement ε S v h → ¬ring_like_structure_on_relation ε S v ∧ ¬ring_like_structure_on_relation ε S (transport_vertex ε v h) ∧
    (∀ n : ℕ, 0 < n → group_weight_difference involution_weight (minimal_poly_product ε v (involution_of_finset S ^ n)) (minimal_poly_product ε v h) = 1 ∧
      group_weight_difference involution_weight (minimal_poly_product ε v h) (minimal_poly_product ε v (h * involution_of_finset S ^ n)) = 1) ∧
    (∀ g, ∀ᶠ n : ℕ in atTop, group_weight_difference involution_weight (minimal_poly_product ε v (involution_of_finset S ^ n * g)) (minimal_poly_product ε v h) = 1) ∧
    ∀ g ∈ sub_2 S, twisted_all_steps_in_complement ε S v g → ∀ (n : ℤ) w, transport_vertex ε w (involution_of_finset S ^ n) = v →
      group_weight_difference involution_weight (minimal_poly_product ε w (involution_of_finset S ^ n * g)) (minimal_poly_product ε w (involution_of_finset S ^ n * h)) = group_weight_difference involution_weight (minimal_poly_product ε v g) (minimal_poly_product ε v h)

def non_cancellation_axiom : Prop := holds_free_lattice_evaluation fun ε => ∀ S v, ∀ h ∈ sub_2 S, twisted_all_steps_in_complement ε S v h → ∀ r r' : ℕ, 0 < r → transport_vertex ε v (involution_of_finset S ^ r) = v →
  minimal_poly_product ε v (involution_of_finset S ^ r * h) ≠ minimal_poly_product ε v (h * involution_of_finset S ^ r')

def permutation_cycle_identities : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V)
  (S : Finset (Fin (d + 2))), (∀ i, ¬(ε i).IsDiag) → (S.card + orbit_cardinality ε S = Fintype.card V ↔ ∀ v, ring_like_structure_on_relation ε S v)

def column_fixing_implies_inner : Prop := holds_free_lattice_evaluation fun ε => ∀ φ col, perm_preserves_agreement_sets φ ε ε →
  (∀ i, φ (involution_of_finset (transport_object col i)) = involution_of_finset (transport_object col i) ∧ ∀ v, ring_like_structure_on_relation ε (transport_object col i) v) → is_g_invariant_measurable φ ε

def length_formula_axioms : Prop := holds_free_lattice_evaluation fun ε => ∀ S, (∀ v (n : ℕ), (∀ j ∈ Icc 1 (n + 1), minimal_poly_product ε v (involution_of_finset S ^ j) ≠ 1) →
    involution_weight (minimal_poly_product ε v (involution_of_finset S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
      ((approx_construction (minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ j)) (involution_of_finset S))).length : ℤ) - 2 * n - 1) ∧
  ((∀ i, ¬(ε i).IsDiag) → ∀ A : Finset _, (∀ i ∈ S, ∀ v ∈ A, rmk_dual (ε i) v ∈ A) →
    ∑ v ∈ A, (approx_construction (minimal_poly_product ε v (involution_of_finset S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i})

def stabilizer_of_fixed_point : Prop := holds_free_lattice_evaluation fun {d _} _ _ ε => ∀ col v, is_transitive_swap_config ε → Monotone col → ¬ring_like_structure_on_relation ε .univ v →
  (∃ n t : ℕ, twisted_all_steps_in_complement ε .univ v (involution_of_finset .univ ^ n * involution_of_finset {j | col j ≤ t})) ∨ ∃ i,
    (∀ j, col j ≠ col i → ∀ w, ring_like_structure_on_relation ε (transport_object col j) w) ∧ (transport_object col i).card + orbit_cardinality ε (transport_object col i) = d + 3 ∧
      ∀ w, ∀ g ∈ sub_2 (transport_object col i), ∃ n : ℕ, transport_vertex ε w g = transport_vertex ε w (involution_of_finset (transport_object col i) ^ n)

def existence_of_stabilized_element : Prop := holds_free_lattice_evaluation fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → ¬ring_like_structure_on_relation ε S v → ∃ g ∈ sub_2 S, twisted_all_steps_in_complement ε S v g

def automorphism_cocycle_preservation : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.involution_group (d + 2))), (Fintype.card V).factorial ∣ m → Monotone col →
  smooth_bump_function col m φ → ∀ v g, (minimal_poly_product ε v (φ g) = 1 ↔ minimal_poly_product ε v g = 1) ∧
    (minimal_poly_product ε v (φ g) = minimal_poly_product ε v g ∨ group_weight_difference involution_weight (minimal_poly_product ε v g) (minimal_poly_product ε v (φ g)) = 1)

def geometric_data : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.involution_group (d + 2))) (l : List (MulAut (Order.involution_group (d + 2)))), (∀ i, ¬(ε i).IsDiag) →
  0 < m → (Fintype.card V).factorial ∣ m → Monotone col → smooth_bump_function col m φ →
  (∀ ψ ∈ l, ∃ col', Monotone col' ∧ smooth_bump_function col' m ψ) → is_g_invariant_measurable (l.prod * φ) ε → ∀ i v, ring_like_structure_on_relation ε (transport_object col i) v

structure cocycle_action_structure [Fintype V] (ε₀ : Fin d → Sym2 V) (v : V) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : residual_finiteness N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  w_bounded_cocycle : bounded_antisymmetric_cocycle c
  int_matrix_to_rat_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  κ : (Fin d → Sym2 V) → MulAut (Order.involution_group d) → (Fin d → Sym2 V) → G
  pt : (Fin d → Sym2 V) → Order.involution_group d → T
  f_is_additive : ∀ ε, (∃ β, perm_preserves_agreement_sets β ε ε₀) →
    (∀ φ ε', perm_preserves_agreement_sets φ ε ε' → (∀ ψ ε'', perm_preserves_agreement_sets ψ ε' ε'' → κ ε (ψ * φ) ε'' = κ ε' ψ ε'' * κ ε φ ε') ∧
      ∀ g, twisted_all_steps_in_complement ε .univ v g → κ ε φ ε' • pt ε g = pt ε' (φ g)) ∧
    (∀ φ, perm_preserves_agreement_sets φ ε ε → (κ ε φ ε = 1 ↔ is_g_invariant_measurable φ ε)) ∧ ∀ g, twisted_all_steps_in_complement ε .univ v g → ∀ (n : ℤ) s,
      c s (pt ε ((involution_of_finset .univ ^ (Fintype.card V * n))⁻¹ * g * involution_of_finset .univ ^ (Fintype.card V * n))) = c s (pt ε g) + n

attribute [instance] cocycle_action_structure.grp cocycle_action_structure.act

def exists_invariant_real_valued_cocycle : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  is_transitive_swap_config ε → ∃ c : {t // minimal_poly_product ε v t = t ∧ twisted_all_steps_in_complement ε .univ v t} → {t // minimal_poly_product ε v t = t ∧ twisted_all_steps_in_complement ε .univ v t} → ℝ, bounded_antisymmetric_cocycle c ∧
    (∀ s t t', t'.1 = minimal_poly_product ε v ((involution_of_finset .univ ^ Fintype.card V)⁻¹ * t.1 * involution_of_finset .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, perm_preserves_agreement_sets φ ε ε → ∀ s t s' t', s'.1 = minimal_poly_product ε v (φ s.1) → t'.1 = minimal_poly_product ε v (φ t.1) → c s' t' = c s t

def exists_antitone_normal_subgroup_filtration : Prop := holds_free_lattice_evaluation fun {d _} _ _ ε => ∀ H : Subgroup (MulAut (Order.involution_group (d + 2))), (∀ φ ∈ H, perm_preserves_agreement_sets φ ε ε) →
  ∃ N : ℕ → Subgroup H, Antitone N ∧ (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ φ : H, is_g_invariant_measurable φ.1 ε ↔ ∀ j, φ ∈ N j

def nonempty_solution_under_negation : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  is_transitive_swap_config ε → ¬ring_like_structure_on_relation ε .univ v → Nonempty (cocycle_action_structure ε v)

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
