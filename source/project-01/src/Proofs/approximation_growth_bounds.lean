import Proofs.weighted_zero_count

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open zero_count_main

abbrev complex_valued_function (ι : Type) := (ι → ℝ) → ℂ
section
variable {I : Type} [Fintype I] [DecidableEq I]
def re_im_in_power_of_W (L : List (expressible_with_equality_constraint I)) (D : ℕ) (f : complex_valued_function I) : Prop :=
  (fun x => (f x).re) ∈ W L ^ D ∧ (fun x => (f x).im) ∈ W L ^ D
def Ext {ν : Type} (L : List (expressible_with_equality_constraint I)) (F : ν → complex_valued_function I) (L' : List (expressible_with_equality_constraint I)) : Prop :=
  ∀ f ∈ L', f ∈ L ∨ ∃ a, f = (fun x => (F a x).re) ∨ f = fun x => (F a x).im
def frobenius_composition {κ : Type} {n : ℕ} (e : Fin n × I ↪ κ) (L : List (expressible_with_equality_constraint I)) : List (expressible_with_equality_constraint κ) :=
  (List.finRange n).flatMap fun i => L.map (pull fun j => e (i, j))
def bounded_degree_property_approximation_growth_bounds (L : List (expressible_with_equality_constraint I)) (c b : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) (e : Fin n × I ↪ κ) (S : ℕ) (H : κ → expressible_with_equality_constraint κ) (P : Finset (κ → ℝ)),
    b ≤ S → Fintype.card κ ≤ S → n ≤ S → (∀ i, H i ∈ W (frobenius_composition e L) ^ S) →
    (∀ p ∈ P, (∀ i, H i p = 0) ∧ is_regular_at_valuation_homogeneous_polynomials_3 H p) → P.card ≤ iterated_power_tower_bounded_height_finiteness c S
def smooth_complex_function (f : complex_valued_function I) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def partial_derivative_complex (j : I) (f : complex_valued_function I) : complex_valued_function I := fun x => fderiv ℝ f x (Pi.single j 1)
end

def main_conjecture_approximation_growth_bounds : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (expressible_with_equality_constraint I)) (b : ℕ), 16 ≤ b → L.length ≤ b →
  chain_of_boxes b L → bounded_degree_property_approximation_growth_bounds L 4 b
def list_extension_degree_bound : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (expressible_with_equality_constraint I)) (c b : ℕ) (ν : Type) [Fintype ν]
  (φ : ν → complex_valued_function I) (q : ν → ℕ → complex_valued_function I), 16 ≤ b → bounded_degree_property_approximation_growth_bounds L c b → (∀ f ∈ L, cost_structure f) → Fintype.card ν ≤ b → (∀ a, smooth_complex_function (φ a)) →
  (∀ a k, re_im_in_power_of_W L b (q a k)) → (∀ a x, ∑ k ∈ Finset.range (b + 1), q a k x * φ a x ^ k = 0) →
  (∀ a, Dense {x | ∑ k ∈ Finset.range b, (k + 1) * q a (k + 1) x * φ a x ^ k ≠ 0}) → Ext L φ L' → bounded_degree_property_approximation_growth_bounds L' (c + 1) b
def matrix_extension_degree_bound : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (expressible_with_equality_constraint I)) (c b : ℕ) (r μ : Type) [Fintype r]
  [DecidableEq r] [Fintype μ] (G G' : (I → ℝ) → Matrix r r ℂ) (Ω : I → (I → ℝ) → Matrix r r ℂ) (ψ : μ → expressible_with_equality_constraint I),
  16 ≤ b → 2 ≤ c → bounded_degree_property_approximation_growth_bounds L c b → list_is_alpha_good b L → Fintype.card r ≤ b → Fintype.card μ ≤ b →
  (∀ a a', smooth_complex_function fun x => G x a a') → (∀ j a a', re_im_in_power_of_W L b fun x => Ω j x a a') →
  (∀ j x a a', partial_derivative_complex j (fun y => G y a a') x = (G x * Ω j x) a a') →
  (∀ x, G x * G' x = 1 ∧ ∀ a a', ‖G x a a'‖ ≤ b ∧ ‖G' x a a'‖ ≤ b) →
  (∀ l, ψ l ∈ W L ^ b ∧ ∀ x, |ψ l x| ≤ b) →
  (∀ x ξ a a', ‖fderiv ℝ (fun y => G y a a') x ξ‖ ≤ b * ∑ l, |fderiv ℝ (ψ l) x ξ|) →
  Ext L (fun (p : r × r) x => G x p.1 p.2) L' → bounded_degree_property_approximation_growth_bounds L' (c + 4) b
def list_extension_existence : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (expressible_with_equality_constraint I)) (c b : ℕ), 16 ≤ b → 2 ≤ c → list_is_alpha_good b L →
  bounded_degree_property_approximation_growth_bounds L c b → ∃ K : local_data_structure_local_embedding_approximation_2 c, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (pull e))
def degree_bound_closure_properties_approximation_growth_bounds : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (expressible_with_equality_constraint I)) (D D' : ℕ) (f f' : complex_valued_function I),
  (∀ z : ℂ, re_im_in_power_of_W L D fun _ => z) ∧ (∀ u ∈ W L ^ D, re_im_in_power_of_W L D fun x => (u x : ℂ)) ∧
  (re_im_in_power_of_W L D f → (D ≤ D' → re_im_in_power_of_W L D' f) ∧ (re_im_in_power_of_W L D f' → re_im_in_power_of_W L D (f + f')) ∧ (re_im_in_power_of_W L D' f' → re_im_in_power_of_W L (D + D') (f * f')) ∧
    (fun x => ‖f x‖ ^ 2) ∈ W L ^ (2 * D) ∧ (∀ L', (∀ u ∈ L, u ∈ L') → re_im_in_power_of_W L' D f) ∧
    ∀ α, list_is_alpha_good α L → smooth_complex_function f ∧ ∀ j, re_im_in_power_of_W L (D + α) (partial_derivative_complex j f)) ∧
  (∀ (ν : Type) (F : ν → complex_valued_function I) (P : MvPolynomial ν ℂ), (∀ a, re_im_in_power_of_W L D (F a)) → P.totalDegree ≤ D' →
    re_im_in_power_of_W L (D' * D) fun x => MvPolynomial.eval (fun a => F a x) P) ∧
  ∀ (ν : Type) [Fintype ν] (F : ν → complex_valued_function I), ∃ L', Ext L F L' ∧ (∀ u ∈ L, u ∈ L') ∧ (∀ a, re_im_in_power_of_W L' 1 (F a)) ∧
    (list_is_alpha_good D L → (∀ a, smooth_complex_function (F a) ∧ ∀ j, re_im_in_power_of_W L' D (partial_derivative_complex j (F a))) → list_is_alpha_good D L')

end approximation_growth_bounds
