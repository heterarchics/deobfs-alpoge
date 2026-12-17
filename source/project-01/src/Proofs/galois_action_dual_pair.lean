import Proofs.abelian_torsion_points
import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open matrix_quadratic_form_bounds (fin_g_coproduct)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)
open Fintype (card)

abbrev matrix_minor (F : Type) [Field F] := Grp (CategoryTheory.Over (Spec (.of F)))
abbrev torus_embedding_data {F : Type} [Field F] (i : F →+* algebraic_closure_Q_abelian_variety_classification) (G : matrix_minor F) : Type := CategoryTheory.Over.mk (spec_map_of_ring_hom_abelian_variety_classification i) ⟶ G.X
abbrev character_type (α C : Type) [Group C] : Type := ∀ n : ℕ+, Multiplicative (α → ZMod n) →* C
abbrev stabilizer_of_intermediate_field (K : intermediate_field_Q_abelian_variety_classification) : Type := algebraic_closure_Q_abelian_variety_classification ≃ₐ[K] algebraic_closure_Q_abelian_variety_classification
def exact_character_property {α C : Type} [Group C] (t : character_type α C) : Prop :=
  ∀ n, Function.Injective (t n) ∧ ∀ P, P ∈ (t n).range ↔ P ^ (n : ℕ) = 1

section
variable {F α κ : Type} [Field F] {i : F →+* algebraic_closure_Q_abelian_variety_classification} {G H : matrix_minor F} [Fintype α] [DecidableEq α] [Fintype κ]
  (t : character_type α (torus_embedding_data i G)) (t' : character_type κ (torus_embedding_data i H))
def matrix_weighted_bound_property (f : G ⟶ H) (a : Matrix κ α ℤ) : Prop :=
  ∀ n p, t n (ofAdd p) ≫ f.hom.hom = t' n (ofAdd (integer_matrix_cocycle (ZMod n) a *ᵥ p))
structure Dual (U : AddSubgroup (Matrix κ α ℤ)) : Prop where
  mat : ∀ f, ∃ a ∈ U, matrix_weighted_bound_property t t' f a ∧ ∀ δ, vanishing_degree_property a δ → ∀ P ∈ kernel i f, P ^ δ = 1
  mor : ∀ a ∈ U, ∃ f, matrix_weighted_bound_property t t' f a
  ext : ∀ f f' a, matrix_weighted_bound_property t t' f a → matrix_weighted_bound_property t t' f' a → f = f'
  add : ∀ f f' : G ⟶ H, ∃ f'' : G ⟶ H, f''.hom.hom = f.hom.hom * f'.hom.hom
end

variable {K : intermediate_field_Q_abelian_variety_classification}
structure dual_basis_structure_galois_valuation_descent (A : proper_integral_group_scheme K) (g : ℕ) where
  L : graded_system (stabilizer_of_intermediate_field K) (fin_g_coproduct g)
  t : character_type (fin_g_coproduct g) (main_structure_unitary_approximation_setup A)
  unit_product_from_list : exact_character_property t
  law : ∀ s n p, H_det_one s (t n (ofAdd p)) = t n (ofAdd (decode_index n (L.ρ s) *ᵥ p))
variable {A : proper_integral_group_scheme K} {g : ℕ}
def split_isomorphism (u : main_structure_unitary_approximation_setup A ≃* torus_embedding_data (RingHom.id _) (d_minus A)) : Prop := ∀ P, (u P).left ≫ Limits.pullback.fst _ _ = P.left
def dual_basis_structure_galois_valuation_descent.up (Φ : dual_basis_structure_galois_valuation_descent A g) (u : main_structure_unitary_approximation_setup A ≃* torus_embedding_data (RingHom.id _) (d_minus A)) : character_type (fin_g_coproduct g) (torus_embedding_data (RingHom.id _) (d_minus A)) :=
  fun n => u.toMonoidHom.comp (Φ.t n)
def approximation_data_structure_inner_product_convergence (e : algebraic_closure_Q_abelian_variety_classification →+* ℂ) {k : field_structure_def} (r : lie_algebra_slice_axioms_bundle k →* stabilizer_of_intermediate_field K) : Prop := ∀ σ x, e (r σ x) = σ.1 (e x)
def tree_node_tree_pullback_submodule (P : ∀ {K : intermediate_field_Q_abelian_variety_classification} [NumberField K], proper_integral_group_scheme K → proper_integral_group_scheme K → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A B : proper_integral_group_scheme K), P A B

def ultrafilter_limit_structure_probabilistic_independence_bounds_2 : Prop := tree_node_tree_pullback_submodule fun A _ => ∃ u, split_isomorphism (A := A) u
def all_embeddings_extend : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) (e : algebraic_closure_Q_abelian_variety_classification →+* ℂ) (k : field_structure_def), (∀ x : K, e x ∈ k) → ∃ r : lie_algebra_slice_axioms_bundle k →* stabilizer_of_intermediate_field K, approximation_data_structure_inner_product_convergence e r
def dual_implies_ring_property : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* algebraic_closure_Q_abelian_variety_classification) (G : matrix_minor F) (t : character_type α (torus_embedding_data i G))
  U (v : GL α ℤ) (O : Subring (Matrix α α ℤ)), exact_character_property t → Dual t t U → (∀ a, a ∈ O ↔ v.1 * a * v⁻¹.1 ∈ U) → anti_isomorphism_exists G O
def bounded_dual_bound : Prop := ∀ (F α κ : Type) [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (i : F →+* algebraic_closure_Q_abelian_variety_classification)
  (G H : matrix_minor F) (t : character_type α (torus_embedding_data i G)) (t' : character_type κ (torus_embedding_data i H)) U X Y, exact_character_property t → exact_character_property t' → Dual t t' U → X ^ card α ≤ Y →
    ((∃ a ∈ U, ∃ δ, vanishing_degree_property a δ) → ∃ a ∈ U, ∃ δ ≤ X, vanishing_degree_property a δ) → witt_congruence_pair i G H Y
def cross_dual_property : Prop := tree_node_tree_pullback_submodule fun A B => ∀ g g' (Φ : dual_basis_structure_galois_valuation_descent A g) (Φ' : dual_basis_structure_galois_valuation_descent B g') X,
  (Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤) → uniform_intertwining_mod_n Φ.L Φ'.L X → torsion_map_power_factorization X A B) ∧
    (Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → structure_dominance_transitive_closure Φ.L X → sign_type_decomposition_exists_sign_decomposition_obstruction X A)
def subgroup_dual_property : Prop := tree_node_tree_pullback_submodule fun A _ => ∀ g (Φ : dual_basis_structure_galois_valuation_descent A g) X,
  Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → Sub Φ.L X → condition_P Φ.L X → galois_stable_subgroup_structure X A
def embedding_dual_bound : Prop := tree_node_tree_pullback_submodule fun {K} _ A _ => ∀ e g (Φ : dual_basis_structure_galois_valuation_descent A g) (k : field_structure_def) (r : lie_algebra_slice_axioms_bundle k →* stabilizer_of_intermediate_field K) c X Y, approximation_data_structure_inner_product_convergence e r → star_compatible_homomorphism c →
  X ^ card (fin_g_coproduct g) ≤ Y → complex_analytic_structure (Φ.L.reindex_T r) c X → bounded_torsion_count Y A
def canonical_dual_property : Prop := tree_node_tree_pullback_submodule fun A _ => ∀ (_ : dual_basis_structure_galois_valuation_descent A A.topological_krull_dim_nat_ramification_uniformization) X, bounded_torsion_count X A → prime_torsion_bound X A

end complex_torus_lattice
