module
public import Proofs.bounded_index_witt_vector

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def shifted_j (dep : ι → ℕ) : tree_node_tree_pullback_submodule dep → ℕ := fun β => β.1.2 + 1

def weighted_finsupp_weight_graded_ideal_witt_constructions (ω : ι → ℝ) (a : spanning_communicator_condition dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

def weighted_sum_sieve_parameters_and_approximation (a : spanning_communicator_condition dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

section
variable (dep) (K : Type) [CommRing K]
def weight_le_submodule_graded_ideal_witt_constructions_3 (ω : ι → ℝ) (γ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := restrictSupport K {a | weighted_finsupp_weight_graded_ideal_witt_constructions p ω a ≤ γ}
def weight_lt_submodule_graded_ideal_witt_constructions_3 (ω : ι → ℝ) (γ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := restrictSupport K {a | weighted_finsupp_weight_graded_ideal_witt_constructions p ω a < γ}
def weight_ge_submodule_graded_ideal_witt_constructions_3 (ω : ι → ℝ) (γ : ℝ) : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) := restrictSupport K {a | γ ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def val (t : spanning_communicator_condition dep →₀ E) (ε : triplet_structure p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure multiplicative_homomorphism_structure (t : spanning_communicator_condition dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : triplet_structure p ι K, val t (ε + ε') = val t ε * val t ε'

variable [DecidableEq ι]

variable (p K) in
def span_power (t : spanning_communicator_condition dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (iterated_power_tower_bounded_height_finiteness p I) ∧ x = t I}

variable (p K) in
def span_of_frobenius_family (D : ℕ) (t : spanning_communicator_condition (shifted_j dep) →₀ E) (s : spanning_communicator_condition dep) : Submodule K E :=
  span_power p K t fun w => ∀ β, w β = p ^ D * s β

variable (p K dep) in
structure lifting_structure_graded_ideal_witt_constructions [Fintype ι] (π : ∀ N : ℝ, main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₗ[K] filtration_dual p dep K N) (e : (ι → ℤ) → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N
  e_zero_is_one : ∀ z, constantCoeff (e z) = 1
  lifting_bound : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((weight_le_submodule_graded_ideal_witt_constructions_3 p dep K (coefficients_small_mod_p T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      dual_annihilator_of_submodule p dep K N (comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K z) (coefficients_small_mod_p T) θ)
  tail_span : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K τ γ).map (π N) = dual_annihilator_of_submodule p dep K N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K τ γ)

variable (p K) in
structure Lift [Fintype ι] (D : ℕ) (t : spanning_communicator_condition (shifted_j dep) →₀ E) (e : (ι → ℤ) → main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)
    (ϱ : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₐ[K] E) (ν : tree_node_tree_pullback_submodule dep → E) : Prop where
  g_maps_into_B : ∀ β, ν β ∈ span_of_frobenius_family p K D t (Finsupp.single β 1)
  lead : ∀ a : spanning_communicator_condition dep, ∀ L : List (tree_node_tree_pullback_submodule dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : spanning_communicator_condition dep | (∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) s = weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) a) ∧ weighted_sum_sieve_parameters_and_approximation p a < weighted_sum_sieve_parameters_and_approximation p s}, span_of_frobenius_family p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ span_power p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - val t (int_to_witt_vector p K fun β : tree_node_tree_pullback_submodule dep => z β.1.1) * J ∈
      span_power p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : tree_node_tree_pullback_submodule dep, ∃ J ∈ span_power p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      val t (int_to_witt_vector p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
