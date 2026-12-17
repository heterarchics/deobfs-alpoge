module

public import Mathlib

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

namespace entropy_decomposition_determinant

class class_with_size_at_least_two (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def Nat_index_type : Type := ℕ
instance : DecidableEq Nat_index_type := inferInstanceAs (DecidableEq ℕ)
instance : class_with_size_at_least_two Nat_index_type := ⟨fun _ => 2, fun _ => le_rfl⟩

def pair_index_type_entropy_decomposition_determinant : Type := ℕ × ℕ
instance : DecidableEq pair_index_type_entropy_decomposition_determinant := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : class_with_size_at_least_two pair_index_type_entropy_decomposition_determinant := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [class_with_size_at_least_two N] [DecidableEq N]

abbrev coordinate_function_space : Type := (n : N) → Fin (class_with_size_at_least_two.size n)

abbrev tree_node_tree_pullback_submodule : Type := Setoid (coordinate_function_space N)

variable {N}

instance (n : N) : NeZero (class_with_size_at_least_two.size n) := ⟨by have := class_with_size_at_least_two.two_le n; omega⟩

def setoid_ker_on_subset (I : Finset N) : tree_node_tree_pullback_submodule N := Setoid.ker fun (ω : coordinate_function_space N) (n : I) => ω n

def sqrt_2 (I : Finset N) : tree_node_tree_pullback_submodule N := Setoid.ker fun (ω : coordinate_function_space N) (n : {n // n ∉ I}) => ω n

def tree_node_tree_pullback_submodule.is_pull_family (Y : tree_node_tree_pullback_submodule N) (I : Finset N) : Prop := setoid_ker_on_subset I ≤ Y

def Renaming (g : Equiv.Perm (coordinate_function_space N)) (I : Finset N) : Prop :=
  (∀ ω, (sqrt_2 I) (g ω) ω) ∧ ∀ ω ω', (setoid_ker_on_subset I) ω ω' → (setoid_ker_on_subset I) (g ω) (g ω')

def is_renaming_perm (g : Equiv.Perm (coordinate_function_space N)) : Prop := ∃ I, Renaming g I

def tree_node_tree_pullback_submodule.move (g : Equiv.Perm (coordinate_function_space N)) (Y : tree_node_tree_pullback_submodule N) : tree_node_tree_pullback_submodule N := Setoid.comap g.symm Y

def embedding_difference_extension (I : Finset N) (a : (n : I) → Fin (class_with_size_at_least_two.size (n : N))) : coordinate_function_space N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
noncomputable def entropy_of_map (I : Finset N) (Y : tree_node_tree_pullback_submodule N) : ℝ :=
  𝔼 a : (n : I) → Fin (class_with_size_at_least_two.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (class_with_size_at_least_two.size (n : N)) =>
      Y (embedding_difference_extension I a) (embedding_difference_extension I b)) : ℝ)

abbrev path_x (N : Type) [class_with_size_at_least_two N] : Type := ℝ → Setoid ((n : N) → Fin (class_with_size_at_least_two.size n))

namespace path_x

def complexity_eval (x : path_x N) (I : Finset N) (t : ℝ) : tree_node_tree_pullback_submodule N := x t ⊔ setoid_ker_on_subset I

structure is_valid_path (x : path_x N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → tree_node_tree_pullback_submodule.is_pull_family (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.complexity_eval I t ⊓ sqrt_2 I

def exact_normal_structure (x : path_x N) : Prop := ∃ I, x.is_valid_path I
def chain_of_boxes (x : path_x N) : Prop := x.exact_normal_structure ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : tree_node_tree_pullback_submodule N) : path_x N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
noncomputable def transcendence_degree (Y : tree_node_tree_pullback_submodule N) (I : Finset N) : path_x N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ sqrt_2 I else ⊤
noncomputable def zero_2 : path_x N := F ⊤
noncomputable def loc_scale (ξ : ℝ) (x : path_x N) : path_x N := fun t => x (t / ξ)
noncomputable def add (x x' : path_x N) : path_x N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (coordinate_function_space N)) (x : path_x N) : path_x N := fun t => tree_node_tree_pullback_submodule.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : path_x N) : path_x N :=
  fun t => if t ≤ 0 then x.complexity_eval I (t - ϱ) ⊓ sqrt_2 I else x.complexity_eval I (t - ϱ)

def comparable_admissible_path_inner_product (I : Finset N) (x x' : path_x N) : Prop :=
  x.is_valid_path I ∧ x'.is_valid_path I ∧ ∀ s t, x.complexity_eval I s ≤ x'.complexity_eval I t ∨ x'.complexity_eval I t ≤ x.complexity_eval I s

noncomputable def step_three (x : path_x N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ entropy_of_map I (x.complexity_eval I t)}

noncomputable def step_repr_inner_product_formula (I : Finset N) (x x' : path_x N) : ℝ :=
  ∫ h in (0 : ℝ)..entropy_of_map I (setoid_ker_on_subset I), x.step_three I h * x'.step_three I h

noncomputable def distance_x (I : Finset N) (x x' : path_x N) : ℝ :=
  √(∫ h in (0 : ℝ)..entropy_of_map I (setoid_ker_on_subset I), (x.step_three I h - x'.step_three I h) ^ 2)

end path_x

structure zeta_function_structure (N : Type) [class_with_size_at_least_two N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → path_x N
  β : κ → ℝ

namespace zeta_function_structure
variable {ρ κ ρ' κ' : Type}

def valid_basis_conditions [DecidableEq ρ] (Q : path_x N → Prop) (s : zeta_function_structure N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def is_pull_family (s : zeta_function_structure N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).is_valid_path I

def transport_object (s : zeta_function_structure N ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_function_structure N ρ' κ') : zeta_function_structure N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def finsum_x (s : zeta_function_structure N ρ κ) (s' : zeta_function_structure N ρ' κ') : zeta_function_structure N (ρ ⊕ ρ') (κ ⊕ κ') := s.transport_object 0 s'

def const_map_witt_vector_valuation_filtration_2 [DecidableEq ρ] (x : ρ → path_x N) (β : ρ → ℝ) : zeta_function_structure N ρ ρ := ⟨1, x, β⟩

def map_tuples (f : path_x N → path_x N) (s : zeta_function_structure N ρ κ) : zeta_function_structure N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩

def replace_coefficients_basis_system_property_preservation (s : zeta_function_structure N ρ κ) (β : κ → ℝ) : zeta_function_structure N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def loc_scale (ξ : ℝ) (s : zeta_function_structure N ρ κ) : zeta_function_structure N ρ κ :=
  ⟨s.v, fun i => (s.x i).loc_scale ξ, fun i => ξ * s.β i⟩

def column_update [DecidableEq κ] (s : zeta_function_structure N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : zeta_function_structure N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i' + c else s.β i'⟩

def computable_pair_computable_function_closure_5_2 (x x' : path_x N) (ϑ : ℝ) : zeta_function_structure N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩

end zeta_function_structure

abbrev functional_on_states_type (N : Type) [class_with_size_at_least_two N] : Type 1 := ∀ {ρ κ : Type}, zeta_function_structure N ρ κ → ℝ

structure doubly_stochastic_support {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

noncomputable def entropy_like_sum {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

def convexity_wrt_functional {ρ κ : Type} [Fintype κ] (J : functional_on_states_type N) (s : zeta_function_structure N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.replace_coefficients_basis_system_property_preservation β)

structure entropy_admissibility (Q : path_x N → Prop) (f : functional_on_states_type N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : zeta_function_structure N ρ κ) (s' : zeta_function_structure N ρ' κ'), s.valid_basis_conditions Q → s'.valid_basis_conditions Q →
    f (s.finsum_x s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → path_x N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : zeta_function_structure N ρ κ) (s' : zeta_function_structure N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.valid_basis_conditions Q → s'.valid_basis_conditions Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  triangular_map : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : zeta_function_structure N ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_function_structure N ρ' κ'), s.valid_basis_conditions Q → s'.valid_basis_conditions Q →
    (s.transport_object u s').valid_basis_conditions Q → f (s.finsum_x s') ≤ f (s.transport_object u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ)
    (g : Equiv.Perm (coordinate_function_space N)), s.valid_basis_conditions Q → is_renaming_perm g → f (s.map_tuples (path_x.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ) (I I' : Finset N)
    (x' : path_x N), s.valid_basis_conditions Q → s.is_pull_family I → Q x' → x'.is_valid_path I' → Disjoint I I' →
    f (s.map_tuples fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ) (c : ℝ),
    s.valid_basis_conditions Q → f (s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) = f s + Fintype.card ρ * c

structure entropy_method_data (Q : path_x N → Prop) (J : functional_on_states_type N) (Δ : ℕ → functional_on_states_type N) : Prop where
  f_is_additive : ∀ ℓ, ℓ.Prime → entropy_admissibility Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : zeta_function_structure N ρ κ) (i : κ), s.valid_basis_conditions Q → (s.column_update i ℓ 1).valid_basis_conditions Q → Δ ℓ (s.column_update i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ),
    s.valid_basis_conditions Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ), s.valid_basis_conditions Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, convexity_wrt_functional J s sh ∧ doubly_stochastic_support s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ entropy_like_sum s.v w + ε

noncomputable def gaussian_truncated_expectation (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

structure entropy_axioms_full (Q : path_x N → Prop) (J : functional_on_states_type N) (Δ : ℕ → functional_on_states_type N) : Prop where
  f_is_additive : entropy_admissibility Q J
  limit_of_primewise_limit : entropy_method_data Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : zeta_function_structure N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.valid_basis_conditions Q → (s.column_update i q 0).valid_basis_conditions Q → J (s.column_update i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ) (ξ : ℝ), 0 < ξ →
    s.valid_basis_conditions Q → J (s.loc_scale ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ), s.valid_basis_conditions Q →
    ConvexOn ℝ Set.univ fun β => J (s.replace_coefficients_basis_system_property_preservation β)
  pair : ∀ (I : Finset N) (x x' : path_x N) (ϑ : ℝ), Q x → Q x' → path_x.comparable_admissible_path_inner_product I x x' →
    J (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) = ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ

noncomputable def bivariate_gaussian_probability (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end entropy_decomposition_determinant
