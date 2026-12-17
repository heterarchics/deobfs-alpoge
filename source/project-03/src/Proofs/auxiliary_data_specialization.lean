module
public import Proofs.galois_height_implication
public import Proofs.witt_vector_coefficients_6
public import Proofs.galois_invariant_integer

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_implications.Core

abbrev index_tuple (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def index_tuple.index_tuple_exponent (f : index_tuple B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def index_tuple.sqrt_expression_nr (f : index_tuple B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def index_tuple.index_tuple_weight_bound (l c W : ℕ) (f : index_tuple B s A) : ℕ :=
  if f.2.1 = 0 then (if f.index_tuple_exponent = 0 then 0 else min (l + c + ∑ i, (f.index_tuple_exponent i).natAbs) W) else W

abbrev auxiliary_data_type (γ Φ B : Type) (s A : ℕ) :=
  polynomial_data_structure γ (Fin s ⊕ index_tuple B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s)) (index_tuple B s A)

def auxiliary_data_valid (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (l c W D₀ : ℕ) (𝒜 : auxiliary_data_type γ Φ B s A) : Prop :=
  let multi_poly_index_map := (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ index_tuple B s A × Bool)) ℤ).toRingHom
  (∀ f, 𝒜.holds_scheme_height_bounds f = false ↔ f.2.1 = 0) ∧ 𝒜.W = 𝓜.W.map multi_poly_index_map ∧ (∀ f, 𝒜.substitution_preserves_property f none = Polynomial.X ∧ 𝒜.sc_nnreal f none = 0) ∧
  (∀ f i, 𝒜.substitution_preserves_property f (some i) = (𝓜.mp (𝓜.fr f.1 i)).map multi_poly_index_map ∧ 𝒜.sc_nnreal f (some i) = (𝓜.el (𝓜.fr f.1 i)).map multi_poly_index_map) ∧
  ∀ (κ : γ → ℤ) (S : Type) [CommRing S] (x : Fin s ⊕ index_tuple B s A × Bool → S) (Θ : S),
    let D := mv_eval_with_integer_and_ring_vars κ x 𝒜.D
    let dl := mv_eval_with_integer_and_ring_vars κ (fun i => x (.inl i)) 𝓜.dl
    let el := fun a => eval_mod_p κ (fun i => x (.inl i)) Θ (𝓜.el a)
    (IsUnit D ↔ IsUnit dl ∧ ∀ v, IsUnit (x (.inr v))) ∧ ∀ f,
      let u := x (.inr (f, false))
      let ϖ := x (.inr (f, true))
      (∀ a, dl * eval_mod_p κ x Θ (𝒜.y f (.inl a)) = D * ϖ * el a) ∧ eval_mod_p κ x Θ (𝒜.y f (.inr (.inl ()))) = D * ϖ ∧
      (∀ i, dl * u ^ (-(f.index_tuple_exponent i + f.sqrt_expression_nr)).toNat * eval_mod_p κ x Θ (𝒜.y f (.inr (.inr i))) =
        D * u ^ (f.index_tuple_exponent i + f.sqrt_expression_nr).toNat * el (𝓜.inv (𝓜.fr f.1 i))) ∧
      dl ^ l * ϖ ^ D₀ * u ^ f.index_tuple_weight_bound l c W * eval_mod_p κ x Θ (𝒜.be f) = D * el (𝓜.lattice_elem_from_scalars f.1) ^ l ∧
      eval_mod_p κ x 0 (𝒜.off_diagonal_block f none) = D * u ∧
      ∀ i Ξ, dl * u ^ (f.index_tuple_exponent i).toNat * eval_mod_p κ x Ξ (𝒜.off_diagonal_block f (some i)) = D * u ^ (-f.index_tuple_exponent i).toNat * Ξ

def exists_valid_auxiliary : Prop := ∀ (γ Φ B : Type) [Fintype B] (s A l c W D₀ : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (proper_subgroup_existence : index_tuple B s A),
  ∃ 𝒜 : auxiliary_data_type γ Φ B s A, 𝒜.inf = proper_subgroup_existence ∧ auxiliary_data_valid 𝓜 l c W D₀ 𝒜

def ring_extension_with_specialization : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B),
  ∃ g : ℕ, 0 < g ∧ ∀ c : γ → ℤ, 𝓜.adjoin_simple_condition c → ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : jacobian_data_structure ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
    (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.constant_2 β = M.gen (𝓜.lattice_elem_from_scalars β)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
      (Θ : TruncatedWittVector p n S), IsUnit (mv_eval_with_integer_and_ring_vars c T 𝓜.dl) → eval_mod_p c T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, mv_eval_with_integer_and_ring_vars c T 𝓜.dl * χ (M.gen f) = eval_mod_p c T Θ (𝓜.el f)

def flat_polynomial_height : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B), 0 < s →
  ∃ c D₀ : ℕ, 0 < c ∧ ∀ (l A : ℕ) (𝒜 : auxiliary_data_type γ Φ B s A), auxiliary_data_valid 𝓜 l c (2 ^ l * s * (l + c) + c) D₀ 𝒜 →
    ∀ κ, 𝓜.adjoin_simple_condition κ → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => 2 ^ l + 1)
        (R : index_tuple B s A → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
        ∀ f, R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (D₀ + 4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          R f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          𝒜.monic_homogeneous_degree_condition κ p (2 ^ l + 1) f Q₀ (R f)

def main_implication_chain_witt_coefficient_bounds : Prop := ring_extension_with_specialization → (∀ (p : ℕ) [Fact p.Prime], main_wit_existence_statement p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) → flat_polynomial_height

def hasse_naturality_bound : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (k : ℕ), 0 < k →
  ∃ C₁ J₁ : ℕ, ∀ (J : ℝ) (κ : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), J₁ ≤ J →
    (∀ g, negation_vector (κ g) ≤ J) → 𝓜.adjoin_simple_condition κ → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → mv_eval_with_integer_and_ring_vars κ t 𝓜.dl ≠ 0 →
    eval_mod_p κ (fun i => (t i : L)) ϑ 𝓜.W = 0 →
    ∃ v : ℤ, v ≠ 0 ∧ negation_vector v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (C₁ * J)

open Classical in
def flat_index_bound_existence : Prop := ∀ (Φ B : Type) [Fintype B] (s A l c W D₀ integral_valuation_lift δ : ℕ) (L : Type) [Field L] [NumberField L]
  [IsGalois ℚ L] (x : Φ → L) (inv : Φ → Φ) (fr : B → Fin s → Φ) (lattice_elem_from_scalars : B → Φ) (w : Nat.Primes → well_typed_assignment L) (β : Nat.Primes → B)
  (τ : L →+* ℂ) (βi : B) (v E : ℤ) (H : ℝ), 0 < s → 0 < W → W + integral_valuation_lift ≤ A → v ≠ 0 → E ≠ 0 → negation_vector v ≤ H →
  (∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a) ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (x (fr (β q) i)))) →
  ∃ (a : index_tuple B s A × Bool → ℚ) (Ps : Finset Nat.Primes) (cls : Nat.Primes → index_tuple B s A)
    (proper_subgroup_existence : index_tuple B s A),
    let u := fun f => ((a (f, false) : ℚ) : L)
    let ϖ := fun f => ((a (f, true) : ℚ) : L)
    let b := fun f : index_tuple B s A => x (lattice_elem_from_scalars f.1) ^ l / (ϖ f ^ D₀ * u f ^ f.index_tuple_weight_bound l c W)
    let All := fun (f : index_tuple B s A) (P : L → Prop) => (∀ y, P (ϖ f * x y)) ∧ P (ϖ f) ∧ P (u f) ∧
      ∀ i, P (u f ^ (f.index_tuple_exponent i + f.sqrt_expression_nr) * x (inv (fr f.1 i))) ∧ P (x (fr f.1 i) * u f ^ (-f.index_tuple_exponent i))
    (∀ n, a n ≠ 0 ∧ Height.logHeight₁ (a n) ≤ 2 * H + 1) ∧ (∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    (∀ q ∈ Ps, (cls q).1 = β q ∧ All (cls q) (fun y => (w q).valuation L y ≤ 1) ∧
      ((cls q).2.1 = 0 → δ < (q : ℕ) ∧ ¬ ((q : ℕ) : ℤ) ∣ E)) ∧
    All proper_subgroup_existence (fun y => ‖τ y‖ ≤ 1) ∧
    l * ((∑ᶠ q : Nat.Primes, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (x (lattice_elem_from_scalars (β q))) -
          if ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 then 0 else 1) * Real.log (q : ℕ)) -
        Real.log ‖τ (x (lattice_elem_from_scalars βi))‖) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * (negation_vector E + δ ^ 2) ≤
      (∑ q ∈ Ps, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (b (cls q)) - 1 - if (cls q).2.1 = 0 then 0 else (integral_valuation_lift : ℝ)) * Real.log (q : ℕ)) -
        Real.log ‖τ (b proper_subgroup_existence)‖

def unit_p_adic_valuation_bound : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : well_typed_assignment L) (q : ℕ) (v : ℤ) (y y' : L), Over w q → v ≠ 0 →
  y * y' = 1 → IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') → |normalized_valuation_ratio_core_diophantine_approximation w q y| ≤ padicValInt q v

def valuation_axioms_witt_coefficient_bounds : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : well_typed_assignment L) (q : ℕ), Over w q →
  (∀ a : ℚ, a ≠ 0 → normalized_valuation_ratio_core_diophantine_approximation w q (a : L) = padicValRat q a) ∧
  (∀ y y' : L, y ≠ 0 → y' ≠ 0 → normalized_valuation_ratio_core_diophantine_approximation w q (y * y') = normalized_valuation_ratio_core_diophantine_approximation w q y + normalized_valuation_ratio_core_diophantine_approximation w q y') ∧
  ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ normalized_valuation_ratio_core_diophantine_approximation w q y) ∧ (w.valuation L y = 1 ↔ normalized_valuation_ratio_core_diophantine_approximation w q y = 0)

def integer_approximation_property_witt_coefficient_bounds_2 : Prop := ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
  ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def prime_factorization_bound_property : Prop := ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (real_inner_product_compatibility : Nat.Primes → ℕ), v ≠ 0 →
  (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → real_inner_product_compatibility q ≤ 2 * padicValInt q v) →
  ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = negation_vector v ∧
    (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * negation_vector v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = real_inner_product_compatibility q

def prime_log_sum_bound_witt_coefficient_bounds : Prop := ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
  (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
  ∑ q ∈ Ps, Real.log (q : ℕ) ≤ negation_vector v / A + negation_vector E + δ ^ 2

def auxiliary_rational_approximation : Prop := ∀ (Φ : Type) (s W D₀ l : ℕ) (L : Type) [Field L] [NumberField L] (x : Φ → L) (inv : Φ → Φ)
  (ξ : Fin s → Φ) (φ : Φ) (τ : L →+* ℂ) (H : ℝ), 0 < W → 0 ≤ H → (∀ a, x a * x (inv a) = 1 ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  ∃ (u ϖ : ℚ) (e : Fin s → ℤ), u ≠ 0 ∧ ϖ ≠ 0 ∧ Height.logHeight₁ u ≤ 2 * H + 1 ∧ Height.logHeight₁ ϖ ≤ 2 * H + 1 ∧
    (∀ i, |e i| ≤ W) ∧ (∀ a, ‖τ ((ϖ : L) * x a)‖ ≤ 1) ∧ ‖τ (ϖ : L)‖ ≤ 1 ∧ ‖τ (u : L)‖ ≤ 1 ∧
    (∀ i, ‖τ ((u : L) ^ (e i + 1) * x (inv (ξ i)))‖ ≤ 1 ∧ ‖τ (x (ξ i) * (u : L) ^ (-e i))‖ ≤ 1) ∧
    -(l * Real.log ‖τ (x φ)‖) - D₀ * (H + 1) - H - W ≤ -Real.log ‖τ (x φ ^ l / ((ϖ : L) ^ D₀ * (u : L) ^ W))‖

def implies_approximation_to_auxiliary : Prop := integer_approximation_property_witt_coefficient_bounds_2 → auxiliary_rational_approximation

def main_chain_implication_witt_coefficient_bounds : Prop := galois_invariant_element_is_integer → unit_p_adic_valuation_bound → valuation_axioms_witt_coefficient_bounds → integer_approximation_property_witt_coefficient_bounds_2 → prime_factorization_bound_property → prime_log_sum_bound_witt_coefficient_bounds → auxiliary_rational_approximation → flat_index_bound_existence

def alternative_implication_chain_witt_coefficient_bounds : Prop := exists_valid_auxiliary → flat_polynomial_height → hasse_naturality_bound → flat_index_bound_existence → prime_factorization_bound_property → core_galois_main_statement → core_height_bound_statement

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
