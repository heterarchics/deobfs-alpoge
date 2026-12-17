module

public import Proofs.mean_width_properties
public import Proofs.weighted_sum_functions
import Proofs.coproduct_multilinear
import Proofs.tensor_pairing_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace compatible_family_truncated_gauge_approximation

theorem product_decomposition_over_index [Fintype B] [DecidableEq B] [Fintype Z] (T : compatible_family_truncated_gauge_approximation B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.nat_poly_bound_growth_bound_predicates (m * ν)).loc_product_form_transfer u' θ' x =
        ∏ s, (T.nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  weight_system_pairing.product_decomposition_over_index T m ν u θ hθ

end compatible_family_truncated_gauge_approximation

def node_preimage_positions (node : A → B) (pos : A → grid_pair) (b : B) : Set grid_pair := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace entropy_function_axioms
variable (ψ : entropy_function_axioms P B G)

theorem s_nonneg (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  weight_system_pairing.s_nonneg ψ T y
theorem pow (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.nat_poly_bound_growth_bound_predicates n) y = n * ψ.val T y :=
  weight_system_pairing.pow ψ T y n
theorem val_decreases_under_transform (T : compatible_family_truncated_gauge_approximation B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (compatible_family_truncated_gauge_approximation.weighted_sum_const B (T.loc_product_form_transfer u θ)) y ≤ ψ.val T y :=
  weight_system_pairing.val_decreases_under_transform ψ T y u θ
theorem exists_optimal_potential (hG : 0 < G) : ∃ F : valuation_class_entropy_decomposition_determinant_3 P, ψ.entropy_compatibility F id id :=
  weight_system_pairing.exists_optimal_potential ψ hG
set_option linter.unusedVariables false in
theorem complexity_additive_formula (hG : 0 < G) {T : compatible_family_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (theta_transformation_determinant_condition : B → Finset M) (hM : ∀ b, (theta_transformation_determinant_condition b).Nonempty) :
    ψ.val (T.weighted_sum_constrain node theta_transformation_determinant_condition) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (theta_transformation_determinant_condition b).card :=
  weight_system_pairing.complexity_additive_formula ψ h0 y node pos theta_transformation_determinant_condition hM
theorem fisher_info_monotone_under_map {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  weight_system_pairing.fisher_info_monotone_under_map ψ b pos f
theorem g_bounded_by_index {F : valuation_class_entropy_decomposition_determinant_3 P} (hF : ψ.entropy_compatibility F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  weight_system_pairing.g_bounded_by_index ψ hF b pos
theorem option_elim_I_inequality (hG : 0 < G) {F : valuation_class_entropy_decomposition_determinant_3 P} (hF : ψ.entropy_compatibility F id id) [Nonempty A] (b : B)
    (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  weight_system_pairing.option_elim_I_inequality ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem psi_I_lipschitz (hG : 0 < G) {F : valuation_class_entropy_decomposition_determinant_3 P} (hF : ψ.entropy_compatibility F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  weight_system_pairing.psi_I_lipschitz ψ hF b pos pos'

theorem existence_of_phi_good_function_structure {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → entropy_function_axioms P B G) :
    ∃ ψ : entropy_function_axioms P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : compatible_family_truncated_gauge_approximation B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  weight_system_pairing.existence_of_phi_good_function_structure hG 𝒰 Ψ
end entropy_function_axioms

section ext
variable {Q P₀ : Type} (F : valuation_class_entropy_decomposition_determinant_3 Q) (ι : P₀ → Q) (h_min_spec : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include h_min_spec hG

theorem existence_of_bounding_functional [Nonempty V] {T : compatible_family_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B)
    (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, bounded_entropy_condition F (T.nat_poly_bound_growth_bound_predicates n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : entropy_function_axioms P₀ B G, ψ.entropy_compatibility F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  weight_system_pairing.existence_of_bounding_functional h_min_spec (F := F.preimage_2 ι) hG h0 y node pos s r fun n M _ theta_transformation_determinant_condition u θ kernel_nonzero => by
    rw [valuation_class_entropy_decomposition_determinant_3.map_val_valuation, Sum.comp_elim]; exact h n M theta_transformation_determinant_condition u θ kernel_nonzero

theorem existence_of_bounded_character {J : Type} [Fintype J] (p₀ : P₀) {T : compatible_family_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → weighted_sum_independence_2 y φ → weighted_sum_partial_trace y φ ((T.nat_poly_bound_growth_bound_predicates n).loc_product_form_transfer u θ) ≠ 0 →
      F.val (approx_of_leq_R (weighted_sum_partial_trace y φ ((T.nat_poly_bound_growth_bound_predicates n).loc_product_form_transfer u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤
        n * s) :
    ∃ ψ : entropy_function_axioms (P₀ ⊕ J) B G, ψ.entropy_compatibility F ι Sum.inl ∧ ψ.val T y ≤ s :=
  weight_system_pairing.existence_of_bounded_character h_min_spec (F := F.preimage_2 ι) hG p₀ h0 y s h
end ext

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
