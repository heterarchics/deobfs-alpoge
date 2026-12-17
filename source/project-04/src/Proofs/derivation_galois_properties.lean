import Proofs.valuation_kernel_growth
import Proofs.derivation_quotient_adjoin
import Proofs.finite_field_embeddings

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.P
open MvPolynomial IntermediateField Set GT Module
open derivation_approximation_framework (uniform_bound_forall entropy_method_data tangent_space_structure field_extension_finitely_generated full_diophantine_data type_g cubic_rational_function_identity Box quotients_generate_top algebraic_elements_in_bottom independent_pair_structure ht rank_in_subset)
open derivation_frame_existence.algebraic_independence_bounding (computable_function_closure_3)
open reduction_valuation_roth (Over)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section feasible_set_def
variable {k : Type} (K : Type) {N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
def dependent_on_subset [Fintype σ] [DecidableEq σ] (D : σ → Derivation k N N) (m : ℕ) : Submodule k K := Submodule.span k {g | algebraMap K N g ∈ cubic_rational_function_identity D m}
variable (k N)
def has_weighted_order (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), tangent_space_structure (k := k) (algebraMap K N ∘ z) D ∧
  ∃ g ≠ (0 : K), full_diophantine_data D m (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N g)
end feasible_set_def
def uniform_inductive_bound (p : ∀ (k K N : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N], Prop) : Prop := entropy_method_data fun k K N _ _ _ _ _ _ => IsGalois K N → p k K N
def property_scheme (p : ∀ (k K N σ : Type) [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k N N) → Prop) : Prop :=
  uniform_inductive_bound fun k K N _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, tangent_space_structure (k := k) (algebraMap K N ∘ z) D → p k K N σ z D
def valuation_decomposition_property : Prop := property_scheme fun k K N _ _ _ _ _ _ _ _ _ z D => ∃ D₀ μ, tangent_space_structure (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧ ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g,
  type_g D₀ μ m (fun O => ht x O ^ c) g ↔ full_diophantine_data D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g)
def trace_and_integral_closure_property : Prop := property_scheme fun k K N _ _ _ _ _ _ _ _ _ _ D => (∀ m, (∀ g ∈ cubic_rational_function_identity D m, Algebra.trace K N g ∈ dependent_on_subset K D m) ∧ (dependent_on_subset K D m).FG ∧ (∀ j > 0, has_weighted_order k K N m → has_weighted_order k K N (j * m)) ∧
  (has_weighted_order k K N m ↔ dependent_on_subset K D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ dependent_on_subset K D m, ∃ g' ∈ dependent_on_subset K D m, a = g / g'}) K)) ∧
    (transcendence_basis_derivation_property k N → ∀ (ι : Type) [Fintype ι] (x : ι → N), ∃ m > 0, ∃ g ≠ (0 : K), full_diophantine_data D m (fun O => (ht x O)⁻¹) (algebraMap K N g))
def box_and_transcendence_property : Prop := property_scheme fun k K N _ _ _ _ _ _ _ _ _ _ D => ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [Algebra F N] [IsScalarTower k F K] [IsScalarTower F K N] [Algebra dual_algebraic_closure_Q k] lam W, field_extension_finitely_generated dual_algebraic_closure_Q k →
  algebraic_elements_in_bottom k N → 0 < W → Box k F (dependent_on_subset K D (lam * W) : Set K) (2 * W + 1) → (Function.Surjective (algebraMap F K) → has_weighted_order k K N (lam + 1)) ∧ (transcendence_basis_derivation_property k N → ∀ m > 0, ∀ d : ℕ, has_weighted_order F K N m →
    Algebra.trdeg F K = d → ∃ w, ∀ J, (W * J + d).choose d ≤ rank_in_subset F (dependent_on_subset K D ((lam + 1) * m * W * J + w) : Set K))
def conditional_degree_implication (v : Prop) (n m : ℕ) : Prop := uniform_inductive_bound fun k K N _ _ _ _ _ _ => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → (v → algebraic_elements_in_bottom k N) → Algebra.trdeg k N = n → transcendence_basis_derivation_property k N → has_weighted_order k K N m
def product_solution_lift : Prop := ∀ n m, conditional_degree_implication True n m → conditional_degree_implication False n m
def computable_bound_property_derivation_kernel_properties : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ n, ∀ m > 0, (∀ d < n, conditional_degree_implication True d m) → property_scheme fun k K N σ _ _ _ _ _ _ _ _ _ D => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k N → transcendence_basis_derivation_property k N →
  card σ = n → ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (dependent_on_subset K D w) → ∃ l > 0, l ≤ C n m * μ ∧ has_weighted_order k K N l
def inductive_step_property_derivation_kernel_properties : Prop := uniform_bound_forall fun k _ σ _ _ _ _ _ z D => ∀ [Algebra dual_algebraic_closure_Q k] μ, field_extension_finitely_generated dual_algebraic_closure_Q k → (∀ O, 0 < μ O) → ∀ l > 0, linear_combination_tau D μ z l 0 ≠ ⊥ → nontrivial_span D μ (card σ + 1) z
def uniform_bounded_vanishing : Prop := computable_function_closure_3 fun s a => uniform_bound_forall fun k K σ _ _ _ _ _ z D => ∀ μ, ∀ l > 2, ∀ u ≠ (0 : K), card σ ≤ s → type_g D μ l (fun O => (ht z O)⁻¹) u → nontrivial_span D μ s z →
  (∀ j > 0, (linear_combination_tau D μ z (l * j) 0).FG ∧ finrank k (linear_combination_tau D μ z (l * j) 0) ≤ (s * j) ^ card σ) → ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → u ∈ O
def galois_descent_property_derivation_kernel_properties : Prop := property_scheme fun k K N σ _ _ _ _ _ _ _ _ z D => algebraic_elements_in_bottom k N → ∀ (F L : Type) [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : N →ₐ[k] L), independent_pair_structure F j →
  ∀ K' : IntermediateField F L, K' = adjoin F (range (j ∘ algebraMap K N)) → IsGalois K' L ∧ (∀ m, has_weighted_order F K' L m ↔ has_weighted_order k K N m) ∧ ∀ D' : σ → Derivation F L L, tangent_space_structure (j ∘ algebraMap K N ∘ z) D' → ∀ m,
    (dependent_on_subset K' D' m).map K'.val.toLinearMap = Submodule.span F (j ∘ algebraMap K N '' dependent_on_subset K D m) ∧ (quotients_generate_top F (dependent_on_subset K' D' m : Set K') ↔ quotients_generate_top k (dependent_on_subset K D m : Set K))
def bounded_degree_valuation_property : Prop := computable_function_closure_3 fun s B => uniform_inductive_bound fun k K N _ _ _ _ _ _ => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k N → ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D, ∀ l > 0, ∀ u ≠ (0 : K), 0 < n →
  tangent_space_structure (k := k) (algebraMap K N ∘ z ∘ Fin.succ) D → z 0 ≠ 0 → adjoin k (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ s ∧ aeval z P = 0) →
    full_diophantine_data D l (fun O => (ht (algebraMap K N ∘ z) O)⁻¹) (algebraMap K N u) → (∀ b > 0, finrank k (dependent_on_subset K D (l * b)) ≤ (s * b) ^ n) → l ≤ B
def uniform_bounded_property : Prop := computable_function_closure_3 fun n m => 0 < m ∧ conditional_degree_implication True n m
def tower_decomposition_property : Prop := uniform_inductive_bound fun k K N _ _ _ _ _ _ => ∀ [Algebra dual_algebraic_closure_Q k] [Algebra dual_algebraic_closure_Q N] [IsScalarTower dual_algebraic_closure_Q k N], field_extension_finitely_generated k N → algebraic_elements_in_bottom k N → ∃ (k₁ : IntermediateField dual_algebraic_closure_Q k) (N₁ : IntermediateField k₁ N)
  (K₁ : IntermediateField k₁ N₁), field_extension_finitely_generated dual_algebraic_closure_Q k₁ ∧ field_extension_finitely_generated k₁ N₁ ∧ algebraic_elements_in_bottom k₁ N₁ ∧ independent_pair_structure k N₁.val ∧ IsGalois K₁ N₁ ∧ (adjoin k (range (N₁.val ∘ algebraMap K₁ N₁)) : Set N) = range (algebraMap K N)
def main_implication_from_degree : Prop := uniform_bounded_property → equivariance_preserving
def auxiliary_plus_conjecture_implies_conjecture : Prop := derivation_approximation_framework.adjugate_height_bound → equivariance_preserving → automorphism_count_bound_property
end transcendence_main_conjectures.P
