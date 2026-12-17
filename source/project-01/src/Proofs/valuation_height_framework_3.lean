import Proofs.valuation_height_bounds_13
import Proofs.valuation_intermediate_field

set_option autoImplicit false
noncomputable section
namespace valuation_height_framework
open IntermediateField E291425 derivation_approximation_framework GT Set
def transcendence_degree_bound_prop : Prop := for_all_char_zero_fields fun k Ω _ _ _ => ∀ q (t : Fin q → Ω) C, AlgebraicIndependent k t → ∀ c ∈ adjoin k (range t),
  (∀ i, ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (s : Ω →+* E), Transcendental F (s (t i)) ∧ FiniteDimensional F⟮s (t i)⟯ E ∧
    (∀ a ∈ adjoin k (t '' {i}ᶜ), s a ∈ range (algebraMap F E)) ∧ degree_2 F (s c) ≤ C) →
  ∃ A B : MvPolynomial (Fin q) k, A.totalDegree ≤ q * C ∧ B.totalDegree ≤ q * C ∧ c = MvPolynomial.aeval t A / MvPolynomial.aeval t B
def ratio_in_submodule {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (U : Submodule k Ω) (w : Ω) : Prop := ∃ a ∈ U, ∃ b ∈ U, w = a / b
def sharp_bound_property : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => field_extension_finitely_generated k Ω → transcendence_basis_derivation_property Ω R → ∀ Y : Finset R, ∃ (G : Finset R) (U : Submodule k Ω), U.FG ∧
  ∀ p : R → Ω, valuation_ring_structure Ω G p → ∀ y ∈ Y, ratio_in_submodule U (p y)
def encodability_closure_axioms : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (Y : Finset R) (U : Submodule k Ω) (p : Finset R → R → Ω), adjoin Ω (Y : Set R) = ⊤ → U.FG →
  (∀ G, valuation_ring_structure Ω G (p G) ∧ ∀ y ∈ Y, ratio_in_submodule U (p G y)) → ∃ (T L : Type) (_ : Field T) (_ : Field L) (_ : Algebra k T) (_ : Algebra Ω L) (_ : Algebra k L) (_ : IsScalarTower k Ω L)
    (j : T →ₐ[k] L) (α : R →ₐ[Ω] L), field_extension_finitely_generated k T ∧ independent_pair_structure Ω j ∧ ∀ a, α a ∈ range j → ∃ G, p G a ∈ range (algebraMap k Ω)
def evaluation_limit_property : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → field_extension_finitely_generated k Ω → transcendence_basis_derivation_property Ω R → ∀ K K' : IntermediateField k R, K.FG → K'.FG →
  independent_pair_structure Ω K.val → independent_pair_structure Ω K'.val → K = K'
def main_hypothesis_bundle_valuation_height_framework : Prop := main_height_theorem_statement → subgroup_from_local_data → approximation_descent → derivative_integral_vanishing → sharp_bound_property → encodability_closure_axioms → evaluation_limit_property → property_v_valuation_ring_extension
theorem trace_embedding_properties (main_result_6_2 : dense_implies_nonempty_extension) (sub : subgroup_from_local_data) (to_function : main_height_theorem_statement) (eval_composed_with_w_nonzero : approximation_descent) (fg_implies_finite_span : adjoin_transfer_property_derivation_approximation_framework) (jet_galois_equivariance_local : derivative_integral_vanishing) (product_valuation_bound_relation_valuation_construction : algebraic_element_height_bound_valuation_height_framework) (vj : height_bound_from_derivations_valuation_height_framework) (hy : simple_height_bound) (h_simple_height_bound : nonempty_index_height_equivalence) (gen : property_extension) (word_map_in_power : sharp_bound_property) (measurable_instance : encodability_closure_axioms) (zmod_multiplication_identity : evaluation_limit_property)
    (a : main_implication_chain_one_valuation_height_framework) (u : jet_uniqueness_up_to_twist) (c : uniform_bounded_torsion_property) (b : main_hypothesis_bundle_valuation_height_framework) : field_galois_approximation :=
  ⟨(a product_valuation_bound_relation_valuation_construction).1 vj, (a product_valuation_bound_relation_valuation_construction).2 hy, u sub fg_implies_finite_span h_simple_height_bound hy, c main_result_6_2 ((a product_valuation_bound_relation_valuation_construction).1 vj), b to_function sub eval_composed_with_w_nonzero jet_galois_equivariance_local word_map_in_power measurable_instance zmod_multiplication_identity, gen, fun Ω R ι _ _ _ _ _ _ x => h_simple_height_bound Ω R ι x⟩
end valuation_height_framework
