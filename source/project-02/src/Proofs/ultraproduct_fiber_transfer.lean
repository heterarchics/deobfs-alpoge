import Proofs.almost_everywhere_ring_hom
import Proofs.valuation_main_theorems

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open Module reduced_basis_valuation IntermediateField Filter
open scoped Classical

set_option linter.unusedVariables false

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ} (b : Fin s → k)

def fiber_sum_evaluation (c : k) (ψ : valuation_subring_data_reduced_basis_valuation k K → k) : k := ∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), ψ y

def clamped_quantized_step (L : ℕ) : Set (valuation_subring_data_reduced_basis_valuation k K) := {P | P.upper_tail_sup 0 X.x ∧ P.val X.x ∉ Set.range b ∧
  ∃ (i j : Fin s) (l : ℕ), l ≤ L ∧ P.val X.x = b i + l * (b j - b i)}

def global_zeta_properties : Prop := ∀ i, (∃ n : ℕ, b i = n) ∨ ∃ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

def dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (w : ℕ) {r : ℕ} (f : Fin r → K) : Prop :=
  LinearIndependent k f ∧ Submodule.span k (.range f) = X.R w 0

def weighted_step_sum (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (φ : K) : k :=
  fiber_sum_evaluation X J.1 fun y => y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2

end One

section frame_unbounded_filtration

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i)

structure structure_good_function : Prop where
  const : almost_everywhere_ring_hom_scheme_height_bounds (U : Filter I) (B := fun _ => k) φ
  hom : almost_everywhere_ring_hom_scheme_height_bounds (U : Filter I) Φ
  comm : ∀ c, ∀ᶠ i in U, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)
  gen : ∃ z : Finset F₀, ∀ᶠ i in U, adjoin k (Φ i '' z) = ⊤

def filter_convergence_of_ideals (Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i)) (P : valuation_subring_data_reduced_basis_valuation k₀ F₀) : Prop := ∀ f, f ∈ P.R ↔ ∀ᶠ i in U, Φ i f ∈ (Q i).R

def independent_pair_structure (Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i)) : Prop := ∀ f, ∀ᶠ i in U, Φ i f ∈ (Q i).R

structure ideal_transfer_structure (sp : ∀ i, valuation_subring_data_reduced_basis_valuation k₀ F₀ → valuation_subring_data_reduced_basis_valuation k (F i)) : Prop where
  ord : ∀ P f, ∀ᶠ i in U, (sp i P).to_fin_conversion (Φ i f) = P.to_fin_conversion f
  ge : ∀ P n f, ∀ᶠ i in U, (sp i P).upper_tail_sup n (Φ i f) ↔ P.upper_tail_sup n f
  val : ∀ P f, ∀ᶠ i in U, (sp i P).val (Φ i f) = φ i (P.val f)
  inj : ∀ P P', P ≠ P' → ∀ᶠ i in U, sp i P ≠ sp i P'
  all : ∀ Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i), independent_pair_structure U Φ Q ∨ ∃ P, ∀ᶠ i in U, Q i = sp i P
  surjective_cover : ∀ f, ∀ᶠ i in U, ∀ Q : valuation_subring_data_reduced_basis_valuation k (F i), Q.to_fin_conversion (Φ i f) ≠ 0 → ∃ P, P.to_fin_conversion f ≠ 0 ∧ Q = sp i P

end frame_unbounded_filtration

def ultraproduct_transfer_framework_2 (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k), (∀ i, F₀ → F i) → Prop) : Prop :=
  ∀ (I : Type) (U : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k]
    [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [alg_closed_char_zero_with_transcendental_ext k₀ F₀] [∀ i, alg_closed_char_zero_with_transcendental_ext k (F i)] (φ : I → k₀ → k)
    (Φ : ∀ i, F₀ → F i), structure_good_function U φ Φ → p I U k₀ F₀ k F φ Φ

def ultraproduct_transfer_with_frames (p : ∀ (I : Type) (_ : Ultrafilter I) (k₀ F₀ k : Type) (F : I → Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (_ : I → k₀ → k) (_ : ∀ i, F₀ → F i) (_ : Frame k₀ F₀)
    (_ : ∀ i, Frame k (F i)), (∀ i, valuation_subring_data_reduced_basis_valuation k₀ F₀ → valuation_subring_data_reduced_basis_valuation k (F i)) → Prop) : Prop :=
  ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀) (X : ∀ i, Frame k (F i))
    (sp : ∀ i, valuation_subring_data_reduced_basis_valuation k₀ F₀ → valuation_subring_data_reduced_basis_valuation k (F i)), (∀ᶠ i in U, (X i).x = Φ i X₀.x) → ideal_transfer_structure U φ Φ sp →
      p I U k₀ F₀ k F φ Φ X₀ X sp

def derivation_preserves_bound : Prop := ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i)) (f : F₀), ∀ᶠ i in U, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

def regularity_lift_condition : Prop := ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ X₀ : Frame k₀ F₀,
  ∃ X : ∀ i, Frame k (F i), ∀ᶠ i in U, (X i).x = Φ i X₀.x

def Indep : Prop := ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (r : ℕ) (f : Fin r → F₀), LinearIndependent k₀ f →
  ∀ᶠ i in U, LinearIndependent k fun j => Φ i (f j)

def valuation_transfer_ultraproduct_transfer_framework : Prop := ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i),
  (independent_pair_structure U Φ Q ∨ ∃ P : valuation_subring_data_reduced_basis_valuation k₀ F₀, filter_convergence_of_ideals U Φ Q P) ∧ ∀ P : valuation_subring_data_reduced_basis_valuation k₀ F₀, filter_convergence_of_ideals U Φ Q P → ∀ f, ∀ᶠ i in U,
    0 < (Q i).to_fin_conversion (Φ i P.frame_K_of_other_place) ∧ (Q i).to_fin_conversion (Φ i f) = P.to_fin_conversion f * (Q i).to_fin_conversion (Φ i P.frame_K_of_other_place) ∧
      (Q i).val (Φ i f) = φ i (P.val f)

def modular_form_existence_property : Prop := ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (x : F₀) (n : ℕ) (e : Fin n → F₀),
  Submodule.span k₀⟮x⟯ (.range e) = ⊤ → ∀ᶠ i in U, Submodule.span k⟮Φ i x⟯ (.range fun j => Φ i (e j)) = ⊤

def entropy_structure : Prop := ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ x : F₀, (∀ c, x ≠ algebraMap k₀ F₀ c) →
  ∀ᶠ i in U, (∀ c, Φ i x ≠ algebraMap k (F i) c) ∧ finrank k⟮Φ i x⟯ (F i) = finrank k₀⟮x⟯ F₀

def valuation_extension_transfer_ultraproduct_transfer_framework : Prop := ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ P : valuation_subring_data_reduced_basis_valuation k₀ F₀, ∃ Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i),
  filter_convergence_of_ideals U Φ Q P ∧ (∀ᶠ i in U, (Q i).to_fin_conversion (Φ i P.frame_K_of_other_place) = 1) ∧ ∀ Q', filter_convergence_of_ideals U Φ Q' P → ∀ᶠ i in U, Q' i = Q i

def valuation_transfer_main : Prop := ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∃ sp, ideal_transfer_structure U φ Φ sp

def euler_product_convergence : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (X : Frame k K) (Q : valuation_subring_data_reduced_basis_valuation k K)
  (n : ℕ) (e : Fin n → K) (a : Fin n → Fin n → k⟮X.x⟯), Q.upper_tail_sup 0 X.x → Submodule.span k⟮X.x⟯ (.range e) = ⊤ →
  (∀ j, Q.upper_tail_sup 0 (e j) ∧ X.D (e j) = ∑ l, a j l • e l ∧ ∀ l, Q.upper_tail_sup 0 (a j l : K)) → X.K Q = 0

def v_degree_decomposition_property : Prop := ultraproduct_transfer_with_frames fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ P, ∀ᶠ i in U, (X i).K (sp i P) = X₀.K P) ∧
  (∀ᶠ i in U, ∀ Q, (X i).K Q ≠ 0 → ∃ P, X₀.K P ≠ 0 ∧ Q = sp i P) ∧ ∀ᶠ i in U, genus_2 k (F i) = genus_2 k₀ F₀

def bounded_independent_size : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (X : Frame k K) (w : ℕ),
  2 ≤ genus_2 k K → Module.Finite k (X.R w 0) ∧ (w = 1 → finrank k (X.R w 0) = genus_2 k K) ∧
    (2 ≤ w → finrank k (X.R w 0) = dim (genus_2 k K) w)

def differential_operator_structure : Prop := ultraproduct_transfer_with_frames fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ w : ℕ,
  (∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0) ∧ (2 ≤ genus_2 k₀ F₀ → 0 < w → ∀ (r : ℕ) (f : Fin r → F₀),
    dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X₀ w f → ∀ᶠ i in U, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X i) w fun j => Φ i (f j))

def special_element_transfer : Prop := ultraproduct_transfer_with_frames fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b : Fin s → k₀),
  (∀ᶠ i in U, tower_solution (X i) (fun j => φ i (b j)) ↔ tower_solution X₀ b) ∧
    (global_zeta_properties X₀ b → ∀ᶠ i in U, global_zeta_properties (X i) fun j => φ i (b j))

def higher_structure_transfer : Prop := ultraproduct_transfer_with_frames fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp =>
  (∀ (c : k₀) (h_iso_2 : valuation_subring_data_reduced_basis_valuation k₀ F₀ → k₀) (ψ : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i) → k), (∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (h_iso_2 P)) →
    ∀ᶠ i in U, fiber_sum_evaluation (X i) (φ i c) (ψ i) = φ i (fiber_sum_evaluation X₀ c h_iso_2)) ∧
  (∀ z J f, ∀ᶠ i in U, weighted_step_sum (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (weighted_step_sum X₀ z J f)) ∧
  ∀ (s : ℕ) (b : Fin s → k₀) (L : ℕ), (clamped_quantized_step X₀ b L).Finite ∧
    ∀ᶠ i in U, clamped_quantized_step (X i) (fun j => φ i (b j)) L = sp i '' clamped_quantized_step X₀ b L

def height_data_structure_ultrafilter_limit_independence : Prop := ultraproduct_transfer_with_frames fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (s : ℕ) (b u : Fin s → k₀), tower_solution X₀ b →
  ∀ η ∈ X₀.R 2 0, ∀ᶠ i in U, prod_mk_2 (X i) (fun j => φ i (b j)) (fun j => φ i (u j)) (Φ i η) = φ i (prod_mk_2 X₀ b u η)

def function_field_decomposition : Prop := ∀ (I : Type) (U : Ultrafilter I) (B : I → Type) [∀ i, Field (B i)],
  ∃ (A : Type) (_ : Field A) (π : (∀ i, B i) →+* A), Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) ∧
    ((∀ i, IsAlgClosed (B i)) → IsAlgClosed A) ∧ ((∀ i, CharZero (B i)) → CharZero A)

def Exists : Prop := ∀ (I : Type) (U : Ultrafilter I) (k : Type) (F : I → Type) [Field k] [∀ i, Field (F i)]
  [∀ i, Algebra k (F i)] [∀ i, alg_closed_char_zero_with_transcendental_ext k (F i)] (z : ∀ i, Fin 2 → F i) (G : I → MvPolynomial (Fin 2) k) (n : ℕ)
  (κ : Type) [Finite κ] (a : κ → I → k),
  (∀ i, adjoin k (Set.range (z i)) = ⊤ ∧ G i ≠ 0 ∧ MvPolynomial.aeval (z i) (G i) = 0 ∧ (G i).totalDegree ≤ n) →
  (∀ m : Fin 2 →₀ ℕ, m 0 ≤ n → m 1 ≤ n → ∃ t, ∀ i, (G i).coeff m = a t i) →
  ∃ (k₀ F₀ : Type) (_ : Field k₀) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : alg_closed_char_zero_with_transcendental_ext k₀ F₀) (_ : CharZero k₀)
    (φ : I → k₀ → k) (Φ : ∀ i, F₀ → F i) (z₀ : Fin 2 → F₀) (a₀ : κ → k₀), structure_good_function U φ Φ ∧
    adjoin k₀ (Set.range z₀) = ⊤ ∧ (∀ᶠ i in U, (∀ j, Φ i (z₀ j) = z i j) ∧ ∀ t, φ i (a₀ t) = a t i) ∧
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) k₀

def main_implication_framework : Prop := ∀ (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀] [alg_closed_char_zero_with_transcendental_ext k₀ F₀],
  (∀ (k : Type) [Field k] [IsAlgClosed k] (i : k₀ →+* k), ∃ (F : Type) (_ : Field F) (_ : Algebra k F)
    (_ : alg_closed_char_zero_with_transcendental_ext k F) (j : F₀ →+* F), structure_good_function (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => i) fun _ => j) ∧
  ∀ (i : k₀ →+* k₀) (j : F₀ ≃+* F₀), (∀ c, j (algebraMap k₀ F₀ c) = algebraMap k₀ F₀ (i c)) →
    structure_good_function (pure () : Ultrafilter Unit) (F := fun _ => F₀) (fun _ => i) fun _ => j

def implication_main_to_base : Prop := conjecture_bundle_reduced_basis_valuation → derivation_preserves_bound
def prop_alias_c : Prop := conjecture_bundle_reduced_basis_valuation → derivation_preserves_bound → regularity_lift_condition
def inter_independence_condition : Prop := conjecture_bundle_reduced_basis_valuation → derivation_preserves_bound → regularity_lift_condition → Indep
def implication_main_to_alternative : Prop := conjecture_bundle_reduced_basis_valuation → valuation_transfer_ultraproduct_transfer_framework
def definition_of_final_property : Prop := modular_form_existence_property
def prop_i_field_extension_valuation : Prop := conjecture_bundle_reduced_basis_valuation → regularity_lift_condition → Indep → valuation_transfer_ultraproduct_transfer_framework → modular_form_existence_property → entropy_structure
def implication_to_next_step : Prop := conjecture_bundle_reduced_basis_valuation → valuation_transfer_ultraproduct_transfer_framework → entropy_structure → valuation_extension_transfer_ultraproduct_transfer_framework
def implication_to_final_step : Prop := conjecture_bundle_reduced_basis_valuation → valuation_transfer_ultraproduct_transfer_framework → valuation_extension_transfer_ultraproduct_transfer_framework → valuation_transfer_main
def implication_to_auxiliary_ultraproduct_transfer_framework : Prop := conjecture_bundle_reduced_basis_valuation → counting_bound_axioms.kappa_formula_for_linear_shift → euler_product_convergence
def implication_to_secondary : Prop := conjecture_bundle_reduced_basis_valuation → derivation_preserves_bound → modular_form_existence_property → euler_product_convergence → v_degree_decomposition_property
def prop_b_implication : Prop := conjecture_bundle_reduced_basis_valuation → bounded_independent_size
def implication_to_result : Prop := conjecture_bundle_reduced_basis_valuation → Indep → v_degree_decomposition_property → bounded_independent_size → differential_operator_structure
def lattice_reduction_implication_chain_a : Prop := conjecture_bundle_reduced_basis_valuation → v_degree_decomposition_property → special_element_transfer
def lattice_reduction_implication_chain_b : Prop := conjecture_bundle_reduced_basis_valuation → higher_structure_transfer
def implication_a_e_to_f_prop : Prop := Val.frame_residue_sum_formula → Val.ring_module_structure → differential_operator_structure → special_element_transfer → higher_structure_transfer → height_data_structure_ultrafilter_limit_independence
def alias_of_prop_d : Prop := function_field_decomposition
def prop_imp_exists : Prop := conjecture_bundle_reduced_basis_valuation → function_field_decomposition → Exists
def prop_j_h_k : Prop := conjecture_bundle_reduced_basis_valuation → main_implication_framework

structure entropy_admissibility : Prop where
  deriv : derivation_preserves_bound
  frames : regularity_lift_condition
  degree : entropy_structure
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : valuation_transfer_main
  canon : v_degree_decomposition_property
  dim : bounded_independent_size
  triple_from_pair : differential_operator_structure
  conn_near_roots : special_element_transfer
  fiber_cardinality_bound_weierstrass_curve_lattice_embedding : higher_structure_transfer
  grid_pairs : height_data_structure_ultrafilter_limit_independence
  sieve_bilinear_field : Exists
  extend : main_implication_framework

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
