module

public import Proofs.schmidt_mean_width
public import Proofs.weighted_sum_functions
import Proofs.coprincipal_valuation_decomp
import Proofs.bounded_character_existence

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace good_tuple_structure_truncated_gauge_approximation

theorem product_decomposition_binary_function [Fintype B] [DecidableEq B] [Fintype Z] (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.power_2 (m * ν)).weighted_sum_eval_weighted_sum_operations u' θ' x =
        ∏ s, (T.power_2 ν).weighted_sum_eval_weighted_sum_operations (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  weight_system_pairing.product_decomposition_binary_function T m ν u θ hθ

end good_tuple_structure_truncated_gauge_approximation

def node_preimage_positions (node : A → B) (pos : A → euclidean_plane) (b : B) : Set euclidean_plane := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace entropy_function_axioms
variable (ψ : entropy_function_axioms P B G)

theorem nonneg_order_subring (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  weight_system_pairing.nonneg_order_subring ψ T y
theorem pow (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.power_2 n) y = n * ψ.val T y :=
  weight_system_pairing.pow ψ T y n
theorem complexity_monotone_under_map (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (T.weighted_sum_eval_weighted_sum_operations u θ)) y ≤ ψ.val T y :=
  weight_system_pairing.complexity_monotone_under_map ψ T y u θ
theorem exists_optimal_potential (hG : 0 < G) : ∃ F : valuation_class_entropy_decomposition_determinant_2 P, ψ.derivation_extension_property_derivation_valuation_extension F id id :=
  weight_system_pairing.exists_optimal_potential ψ hG
set_option linter.unusedVariables false in
theorem complexity_additive_formula (hG : 0 < G) {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (graded_module_and_diophantine_approximation : B → Finset M) (hM : ∀ b, (graded_module_and_diophantine_approximation b).Nonempty) :
    ψ.val (T.weighted_sum_constrain node graded_module_and_diophantine_approximation) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (graded_module_and_diophantine_approximation b).card :=
  weight_system_pairing.complexity_additive_formula ψ h0 y node pos graded_module_and_diophantine_approximation hM
theorem fisher_info_monotone_under_map {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  weight_system_pairing.fisher_info_monotone_under_map ψ b pos f
theorem functional_bounded_by_info_measure {F : valuation_class_entropy_decomposition_determinant_2 P} (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  weight_system_pairing.functional_bounded_by_info_measure ψ hF b pos
theorem fisher_info_option_bound (hG : 0 < G) {F : valuation_class_entropy_decomposition_determinant_2 P} (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  weight_system_pairing.fisher_info_option_bound ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem info_change_bound (hG : 0 < G) {F : valuation_class_entropy_decomposition_determinant_2 P} (hF : ψ.derivation_extension_property_derivation_valuation_extension F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  weight_system_pairing.info_change_bound ψ hF b pos pos'

theorem full_limit_construction {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → entropy_function_axioms P B G) : ∃ ψ : entropy_function_axioms P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : good_tuple_structure_truncated_gauge_approximation B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  weight_system_pairing.full_limit_construction hG 𝒰 Ψ
end entropy_function_axioms

section ext
variable {Q P₀ : Type} (F : valuation_class_entropy_decomposition_determinant_2 Q) (ι : P₀ → Q) (h_min_spec : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include h_min_spec hG

theorem existence_bounded_character_product [Nonempty V] {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, bounded_entropy_condition F (T.power_2 n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : entropy_function_axioms P₀ B G, ψ.derivation_extension_property_derivation_valuation_extension F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  weight_system_pairing.existence_bounded_character_product (F := F.reindex_T ι) h_min_spec hG h0 y node pos s r fun n M _ graded_module_and_diophantine_approximation u θ kernel_nonzero =>
    (congrArg (fun y => F.val (mk_valuation_data_entropy_decomposition_determinant _ y)) (Sum.comp_elim ..)).trans_le (h n M graded_module_and_diophantine_approximation u θ kernel_nonzero)

theorem existence_bounded_character {J : Type} [Fintype J] (p₀ : P₀) {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → weighted_sum_independence_2 y φ → weighted_sum_partial_trace y φ ((T.power_2 n).weighted_sum_eval_weighted_sum_operations u θ) ≠ 0 →
      F.val (mk_valuation_data_entropy_decomposition_determinant (weighted_sum_partial_trace y φ ((T.power_2 n).weighted_sum_eval_weighted_sum_operations u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤ n * s) :
    ∃ ψ : entropy_function_axioms (P₀ ⊕ J) B G, ψ.derivation_extension_property_derivation_valuation_extension F ι Sum.inl ∧ ψ.val T y ≤ s :=
  weight_system_pairing.existence_bounded_character (F := F.reindex_T ι) h_min_spec hG p₀ h0 y s h
end ext

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
