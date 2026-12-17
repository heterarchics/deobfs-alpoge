import Proofs.derivation_approximation

set_option autoImplicit false
noncomputable section
namespace valuation_derivation_bounds_2
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set derivation_approximation_framework Classical Pointwise
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section feasible_set_def
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def finset_has_nonzero (T : Finset R) : Prop := ∃ a ∈ T, a ≠ 0
def value_group_of_finset (O : ValuationSubring R) (T : Finset R) : O.ValueGroup := T.sup O.valuation
variable (Ω) in
structure certification_structure (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) (U : Submodule Ω R) : Prop where
  mem : insert 1 (range y) ⊆ range x
  ne : θ ≠ 0
  cert : span Ω {θ} * span_of_images Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ bounded_growth_witness Ω D x ^ e * U * span_of_images Ω x ^ N
def derivation_wronskian_galois_invariance (D : κ → Derivation Ω R R) (T : Finset R) (e : ℕ) : Prop := 0 < e ∧ finset_has_nonzero T ∧ ∃ θ ≠ 0, ∃ S : Finset R, 1 ∈ S ∧ adjoin Ω (S : Set R) = ⊤ ∧ ∀ a ∈ S, full_diophantine_data D e (value_group_of_finset · T) (θ * a)
def valuation_bound_property_valuation_derivation_bounds_2 [Algebra k L] (D : τ → Derivation k L L) (s : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) (q : ValuationSubring L → Prop) (g : L) : Prop :=
  ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → (∀ β, w O < O.valuation β ^ s → cone_small_valuation D O 1 g (O.valuation β)) ∧ (q O → cone_small_valuation D O 1 g 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (t : τ → Ω) (y : κ → R) (j : I → R →ₐ[Ω] L)
variable (k) in
def index_type_a_index_type_construction (m : ℕ) (b : Finset Ω) (T : Finset R) (g : L) : Prop :=
  ∀ D, tangent_space_structure (k := k) (Z t y j) D → full_diophantine_data D m (fun O => value_group_of_finset O (b.image (algebraMap Ω L)) * ∏ i, value_group_of_finset O (T.image (j i))) g
variable (k) in
def valuation_bound_with_finsets (s : ℕ) (b₀ : Finset Ω) (w a b : Finset R) (g : L) : Prop := ∀ D, tangent_space_structure (k := k) (Z t y j) D →
  valuation_bound_property_valuation_derivation_bounds_2 D s (fun O => ht (algebraMap Ω L ∘ t) O ^ (Fintype.card τ * s) * ∏ i, value_group_of_finset O (w.image (j i)))
    (fun O => (∀ c ∈ b₀, algebraMap Ω L c ∈ O) ∧ ∀ i, value_group_of_finset O (b.image (j i)) ≤ value_group_of_finset O (a.image (j i))) g
variable (Ω) in
structure main_structure_valuation_derivation_bounds_2 (D : κ → Derivation Ω R R) (s : ℕ) (w a b : Finset R) (V : Submodule Ω R) : Prop where
  top : adjoin Ω (range y) = ⊤
  pos : 0 < s
  gen : adjoin Ω {c | ∃ g ∈ w, ∃ g' ∈ w, c = g / g'} = ⊤
  sigma_tendsto_at_top : ∃ ρ ≠ 0, ∀ O, Over Ω O → O.valuation ρ * ht y O ^ ((Fintype.card κ + 3) * s) ≤ value_group_of_finset O w
  off : ∃ ρ ≠ 0, ∀ O, Over Ω O → value_group_of_finset O b ≤ value_group_of_finset O a → value_group_of_finset O w ≤ 1 ∧ O.valuation ρ * ht y O ≤ 1
  fg : V.FG
  mem : ∀ g, valuation_bound_property_valuation_derivation_bounds_2 D s (value_group_of_finset · w) (fun O => value_group_of_finset O b ≤ value_group_of_finset O a) g → g ∈ V
end feasible_set_def
def fintype_indexed_property (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, field_extension_finitely_generated k Ω → IsTranscendenceBasis k t → tangent_space_structure y D → algebraic_elements_in_bottom Ω R → p Ω R τ κ t y D

def derivation_valuation_transfer_valuation_derivation_bounds_2 : Prop := uniform_bound_forall fun k _ _ _ _ _ _ _ _ D => ∀ m w g, finset_has_nonzero w → full_diophantine_data D m (value_group_of_finset · w) g → ∀ O, Over k O → cone_small_valuation D O m g (value_group_of_finset O w)
def existence_of_bounding_finset : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (y : κ → R) D, tangent_space_structure (k := Ω) y D → ∀ m w (G : Finset R), finset_has_nonzero w → (∀ g ∈ G, full_diophantine_data D m (value_group_of_finset · w) g) →
  ∃ b : Finset Ω, 1 ∈ b ∧ ∀ O, Over k O → ∀ g ∈ G, cone_small_valuation D O m g (value_group_of_finset O (b.image (algebraMap Ω R)) * value_group_of_finset O w)
def valuation_product_bound_valuation_derivation_bounds_2 : Prop := char_zero_quantifier fun k _ => fintype_indexed_property k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property k Ω R I fun L _ _ _ _ j =>
  ∀ D', tangent_space_structure (k := k) (Z t y j) D' → ∀ (O : ValuationSubring L) m (g a : I → R), (∀ i, cone_small_valuation D (O.comap (j i : R →+* L)) m (g i) ((O.comap (j i : R →+* L)).valuation (a i))) →
    cone_small_valuation D' O m (∏ i, j i (g i)) (ht (algebraMap Ω L ∘ t) O ^ (2 * Fintype.card τ * m) * O.valuation (∏ i, j i (a i)))
def ideal_transfer_span : Prop := for_all_field_extensions fun k F _ K _ _ _ _ _ _ _ _ j => algebraic_elements_in_bottom k K → independent_pair_structure F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', tangent_space_structure (k := k) z D → tangent_space_structure (k := F) (j ∘ z) D' →
  ∀ m T, (∀ g, full_diophantine_data D' m (value_group_of_finset · (T.image j)) (j g) ↔ full_diophantine_data D m (value_group_of_finset · T) g) ∧ ∀ g, full_diophantine_data D' m (value_group_of_finset · (T.image j)) g → g ∈ span F (j '' {g | full_diophantine_data D m (value_group_of_finset · T) g})
def solution_span_membership : Prop := char_zero_quantifier fun k _ => fintype_indexed_property k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property k Ω R I fun _ _ _ _ _ j =>
  ∀ m b T g, index_type_a_index_type_construction k t y j m b T g → g ∈ ∏ i, (span Ω {g | full_diophantine_data D m (value_group_of_finset · T) g}).map (j i).toLinearMap
def approximation_existence_valuation_derivation_bounds_2 : Prop := uniform_bound_forall fun Ω R _ _ _ _ _ _ y D => ∀ T e, derivation_wronskian_galois_invariance D T e → ∃ l > 0, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), certification_structure Ω y (D ·) x θ (e * l) N (span Ω T ^ l)
def valuation_growth_bound_valuation_derivation_bounds_2 : Prop := uniform_bound_forall fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N (T : Finset R), certification_structure Ω y (D ·) x θ e N (span Ω T) → ∀ a, Fintype.card κ + 1 ≤ a →
  multiplicative_submultiplicative Ω (D ·) x θ a 1 ≠ ⊥ ∧ ∀ g ∈ multiplicative_submultiplicative Ω (D ·) x θ a 1, full_diophantine_data D (e * a + 1) (value_group_of_finset · (T ^ a)) g
def nonzero_solution_power : Prop := fintype_indexed_property dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ T e, derivation_wronskian_galois_invariance D T e → ∃ A > 0, ∃ b : Finset Ω,
  ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property dual_algebraic_closure_Q Ω R I fun _ _ _ _ _ j => ∃ g ≠ 0, index_type_a_index_type_construction dual_algebraic_closure_Q t y j (e * A + 1) b (T ^ A) g
def span_power_containment : Prop := uniform_bound_forall fun Ω R κ _ _ _ _ _ y D => ∀ s w a b V, main_structure_valuation_derivation_bounds_2 Ω y D s w a b V → ∃ N > 1, ∃ ρ ≠ 0,
  span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * (s * N)) ≤ span Ω (w : Set R) ^ N
def derivation_module_filtration : Prop := uniform_bound_forall fun Ω R _ _ _ _ _ _ y _ => adjoin Ω (range y) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (W : Submodule Ω R) (ρ : R) n c,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → W.FG → ρ ≠ 0 → ∃ (A : ℕ) (K : ℕ → Submodule Ω R), chain_of_boxes (δ ·) W K n ∧
    ∀ i ≤ n, K i ≠ ⊥ ∧ K i ≤ span Ω {ρ ^ (A + c)} * span Ω (insert 1 (range y)) ^ A
def linear_independent_solution : Prop := fintype_indexed_property dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, main_structure_valuation_derivation_bounds_2 Ω y D s w a b V → ∃ (r : ℕ) (ψ : Fin r → R) (h : R) (b₀ : Finset Ω),
  LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧ (∀ c ∈ insert 1 (range y), h * c ∈ span_of_images Ω ψ) ∧
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), universal_embedding_property dual_algebraic_closure_Q Ω R (Λ × Fin r) fun _ _ _ _ _ j => valuation_bound_with_finsets dual_algebraic_closure_Q t y j s b₀ w a b (g • single_element ψ j)
def product_solution_lift : Prop := char_zero_quantifier fun k _ => fintype_indexed_property k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ s > 0, ∀ (b₀ : Finset Ω) (w a b a' b' : Finset R), finset_has_nonzero w → a ⊆ b → a' ⊆ b' →
  (∀ O, Over Ω O → value_group_of_finset O b ≤ value_group_of_finset O a → value_group_of_finset O a' ≤ value_group_of_finset O w * value_group_of_finset O b') → ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property k Ω R I fun _ _ _ _ _ j =>
    ∀ g, valuation_bound_with_finsets k t y j s b₀ w a b g → ∀ c : I → R, (∀ i, c i ∈ a ^ s * a') → index_type_a_index_type_construction k t y j s b₁ (w * b ^ s * b') (g ^ s * ∏ i, j i (c i))
def fg_intersection_closed : Prop := char_zero_quantifier fun k _ => fintype_indexed_property k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ m (b₀ : Finset Ω) (T a b : Finset R), finset_has_nonzero T → finset_has_nonzero a → a ⊆ b →
  (∀ g, full_diophantine_data D m (value_group_of_finset · T) g → ∀ c ∈ b, full_diophantine_data D m (value_group_of_finset · (T * a)) (g * c)) → ∀ (I : Type) [Fintype I] [DecidableEq I], universal_embedding_property k Ω R I fun _ _ _ _ _ j => ∀ g, index_type_a_index_type_construction k t y j m b₀ T g →
    ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ c : I → R, (∀ i, c i ∈ b ∪ a * b₁.image (algebraMap Ω R)) → index_type_a_index_type_construction k t y j m (insert 1 b₀) (T * (a * b₁.image (algebraMap Ω R))) (g * ∏ i, j i (c i))
end valuation_derivation_bounds_2
