import Proofs.valuation_ring_extension
import Proofs.transcendence_covering_density
import Proofs.transcendence_basis_transfer_2

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set Filter Module MvPowerSeries
section feasible_set_def
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure has_derivations_and_tau (t : σ → F) (D : σ → Derivation k F F) (τ : F →ₐ[k] MvPowerSeries σ F) : Prop extends tangent_space_structure t D where
  const : ∀ f, constantCoeff (τ f) = f
  shift_deriv : ∀ f i α, coeff α (τ (D i f)) = (α i + 1) * coeff (α + Finsupp.single i 1) (τ f)
variable (τ : F →ₐ[k] MvPowerSeries σ F)
def linear_combination_tau {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) : MvPowerSeries σ K := ∑ i, C (u i) * map (algebraMap F K) (τ (c i))
def poly_degree_bound_structure (U : Set K) : Set (MvPowerSeries σ K) := {s | ∃ (n : ℕ) (u : Fin n → K) (c : Fin n → F), range u ⊆ U ∧ s = linear_combination_tau τ u c}
variable (k F) in
def Box (U : Set K) (N : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (t : σ → F) (D : _) (τ : _) (ω : σ → ℕ) (γ : σ →₀ ℕ), has_derivations_and_tau (k := k) t D τ ∧ (∀ i, 0 < ω i ∧ γ i = N) ∧
  ∃ s ∈ poly_degree_bound_structure τ U, coeff γ s ≠ 0 ∧ ∀ γ' ≠ γ, coeff γ' s ≠ 0 → Finsupp.weight ω γ < Finsupp.weight ω γ'
def algebraicity_from_order_vanishing (U : Submodule k K) (a : ℕ) : Prop := ∀ (L : Type) [Field L] [Algebra k L] (x : K →ₐ[k] L) (f : F →ₐ[k] L), (∀ j > 0, ∀ n (u : Fin n → K) c, range u ⊆ (U ^ j :) →
  (a * j : ℕ) ≤ (linear_combination_tau τ u c).order → ∑ i, x (u i) * f (c i) = 0) → ∀ c, IsAlgebraic x.fieldRange (f c)
def main_existence_theorem (U : Submodule k K) (T : ℕ) : Prop := ∀ j > 0, ∀ s ∈ poly_degree_bound_structure τ ((U ^ j :) : Set K), s ≠ 0 → s.order ≤ (T * j : ℕ)
def minimal_support_exponents [LinearOrder σ] (U : Set K) : Set (σ →₀ ℕ) := {γ | ∃ s ∈ poly_degree_bound_structure τ U, coeff γ s ≠ 0 ∧ ∀ γ', coeff γ' s ≠ 0 → toDegLex γ ≤ toDegLex γ'}
variable (F) in
def rank_in_subset (U : Set K) : ℕ := finrank F (span F U)
variable (k) in
def quotients_generate_top (U : Set K) : Prop := adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = ⊤
def cubic_rational_function_identity (D : σ → Derivation k K K) (m : ℕ) : Submodule k K := pred_intersection D m fun _ => 1
variable (k K) in
def growth_parameters (m : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), tangent_space_structure (k := k) z D ∧ ∃ g ≠ 0, full_diophantine_data D m (fun O => (ht z O)⁻¹) g
end feasible_set_def
def fintype_indexed_property (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] (q : ℕ), (F →ₐ[k] MvPowerSeries (Fin q) F) → Submodule k K → Prop) : Prop :=
  entropy_method_data fun k F K _ _ _ _ _ _ => field_extension_finitely_generated k K → algebraic_elements_in_bottom k K → ∀ q t D τ U, has_derivations_and_tau t D τ → U.FG → p k F K q τ U
def inductive_hypothesis_two_field (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ), (K →ₐ[k] MvPowerSeries (Fin n) K) → Submodule k K → Prop) : Prop :=
  uniform_bound_alg_closed fun k K _ _ _ => algebraic_elements_in_bottom k K → ∀ n t D τ U, has_derivations_and_tau t D τ → U.FG → p k K n τ U
def main_conjecture_derivation_approximation_framework : Prop := (uniform_bound_forall fun _ _ _ _ _ _ _ _ t D => (∃ τ, has_derivations_and_tau t D τ) ∧ ∀ τ, has_derivations_and_tau t D τ → ∀ i, τ (t i) = C (t i) + X i) ∧
  fintype_indexed_property fun k F K _ _ _ _ _ _ _ τ _ => ∀ n (u : Fin n → K) (c : Fin n → F), linear_combination_tau τ u c = 0 ↔ ∑ i, u i ⊗ₜ[k] c i = 0
def cross_coefficient_transfer_for_char_zero_fields : Prop := uniform_bound_alg_closed fun k L _ _ _ => ∀ (A B σ σ' ι : Type) [Field A] [Field B] [Algebra k A] [Algebra k B] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  (t : σ → A) D τ (t' : σ' → B) D' τ' (a : A →ₐ[k] L) (b : B →ₐ[k] L) (u : ι → A) (c : ι → B) (n : ℕ), has_derivations_and_tau (k := k) t D τ → has_derivations_and_tau (k := k) t' D' τ' →
    (∀ α, α.degree < n → ∑ i, a (u i) * b (coeff α (τ' (c i))) = 0) → ∀ α, α.degree < n → ∑ i, a (coeff α (τ (u i))) * b (c i) = 0
def submodule_growth_bound_derivation_approximation_framework : Prop := uniform_bound_alg_closed fun F K _ _ _ => ∀ (U : Submodule F K) (d : ℕ), U.FG → Algebra.trdeg F K ≤ d → (∃ C, ∀ j, finrank F (U ^ j :) ≤ C * (j + 1) ^ d) ∧
  (U ≠ ⊥ → ∃ᶠ j in atTop, finrank F (U ^ (3 * j) :) ≤ 2 * 3 ^ d * finrank F (U ^ j :))
def spectral_character_approximation : Prop := fintype_indexed_property fun k F K _ _ _ _ _ _ q τ U => IsLowerSet (minimal_support_exponents τ (U : Set K)) ∧ (∀ s ∈ poly_degree_bound_structure τ (U : Set K), s ≠ 0 → ∃ γ ∈ minimal_support_exponents τ (U : Set K), s.order = γ.degree) ∧
  ∀ B N, (∀ γ ∈ minimal_support_exponents τ (U : Set K), γ.degree ≤ B) → N * (B + 1) ^ (q - 1) < (minimal_support_exponents τ (U : Set K)).ncard → Box k F ((U ^ q :) : Set K) N
def order_growth_and_power_condition : Prop := inductive_hypothesis_two_field fun k K _ _ _ n τ U => (∀ b, b ^ n < finrank k U → ∃ s ∈ poly_degree_bound_structure τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) ∧ (∃ T, main_existence_theorem τ U T) ∧
  ∀ b > 0, ∀ c > 0, (∃ s ∈ poly_degree_bound_structure τ (U : Set K), s ≠ 0 ∧ (b : ℕ) ≤ s.order) → ∃ j > 0, ∃ a, b * j ≤ c * a ∧ main_existence_theorem τ (U ^ j) (2 * c * a) ∧
    ∃ s ∈ poly_degree_bound_structure τ ((U ^ j :) : Set K), s ≠ 0 ∧ (c * a : ℕ) ≤ s.order
def relation_degree_field_existence : Prop := uniform_bound_alg_closed fun k K _ _ _ => field_extension_finitely_generated k K → ∀ (ρ ρ' : ∀ (L : Type) [Field L] [Algebra k L], (K →ₐ[k] L) → (K →ₐ[k] L) → Prop) (d : ℕ),
  (∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (α : L →ₐ[k] L') x x', ρ L' (α.comp x) (α.comp x') ↔ ρ L x x') →
  (∀ (L : Type) [Field L] [Algebra k L] x x', (∀ x'', ρ L x x' → ρ L x' x'' → ρ' L x x'') ∧ (ρ' L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) ≤ d)) →
  ∀ (L : Type) [Field L] [Algebra k L] x x', ρ L x x' → Algebra.trdeg x.fieldRange (adjoin x.fieldRange (range x')) = d →
    ∃ F : IntermediateField k K, algebraic_elements_in_bottom F K ∧ Algebra.trdeg F K = d ∧ ∀ a ∈ F, IsAlgebraic x.fieldRange (x' a)
def order_to_intermediate_field : Prop := inductive_hypothesis_two_field fun k K _ _ _ n τ U => ∀ a > 0, (∃ s ∈ poly_degree_bound_structure τ (U : Set K), s ≠ 0 ∧ (2 ^ n * a : ℕ) ≤ s.order) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ algebraic_elements_in_bottom F K ∧
  ∀ q (t : Fin q → F) D τ', has_derivations_and_tau (k := k) t D τ' → algebraicity_from_order_vanishing τ' U a ∧ ∀ T, main_existence_theorem τ U T → main_existence_theorem τ' U T
def power_series_ideal_generation_derivation_approximation_framework : Prop := fintype_indexed_property fun _ _ K _ _ _ _ _ _ q τ U => ∀ a, algebraicity_from_order_vanishing τ U a → ∃ j > 0, ∃ (S : Finset (MvPowerSeries (Fin q) K)) (N : ℕ),
  (∀ s ∈ S, s ∈ poly_degree_bound_structure τ ((U ^ j :) : Set K) ∧ (a * j : ℕ) ≤ s.order) ∧ ∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))
def cardinality_inequality_powers : Prop := fintype_indexed_property fun k F K _ _ _ _ _ _ q τ U => U ≠ ⊥ → quotients_generate_top k (U : Set K) → 0 < q → ∀ (a N : ℕ) (S : Finset (MvPowerSeries (Fin q) K)), (∀ s ∈ S, s ∈ poly_degree_bound_structure τ (U : Set K) ∧ a ≤ s.order) →
  (∀ i, X i ^ N ∈ Ideal.span (S : Set (MvPowerSeries (Fin q) K))) → ∀ᶠ j in atTop, (minimal_support_exponents τ ((U ^ (3 * j) :) : Set K)).Finite →
    rank_in_subset F ((U ^ j :) : Set K) * (a * j + q - 1).choose q ≤ (minimal_support_exponents τ ((U ^ (3 * j) :) : Set K)).ncard * rank_in_subset F ((U ^ (3 * j) :) : Set K)
def uniform_box_bound : Prop := ∀ n₀, ∃ c, uniform_bound_alg_closed fun k K _ _ _ => field_extension_finitely_generated k K → algebraic_elements_in_bottom k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → quotients_generate_top k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ algebraic_elements_in_bottom F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
def main_implication_chain_derivation_approximation_framework_2 : Prop := implies_full_data → main_conjecture_derivation_approximation_framework → submodule_growth_bound_derivation_approximation_framework → spectral_character_approximation → order_growth_and_power_condition → order_to_intermediate_field → power_series_ideal_generation_derivation_approximation_framework → cardinality_inequality_powers → uniform_box_bound
def box_closure_properties : Prop := entropy_method_data fun k F K _ _ _ _ _ _ => ∀ (U : Submodule k K) N, (U ≠ ⊥ → Box k k (U : Set K) N) ∧ (Box k F (U : Set K) N →
  (∀ j, ∀ N' ≤ j * N, Box k F ((U ^ j :) : Set K) N') ∧ (∀ c ≠ 0, ∀ U' : Set K, (∀ u ∈ U, c * u ∈ U') → Box k F U' N) ∧
  ∀ (F' : Type) [Field F'] [Algebra k F'] [Algebra F F'] [Algebra F' K] [IsScalarTower k F F'] [IsScalarTower F F' K] (U' : Submodule k K),
    Box F F' (span F (U' : Set K) : Set K) N → Box k F' ((U * U' :) : Set K) N)
def span_commutes_with_embedding : Prop := for_all_field_extensions fun k F L K _ _ _ _ _ _ _ _ j => algebraic_elements_in_bottom k K → independent_pair_structure F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D' m,
  tangent_space_structure (k := k) z D → tangent_space_structure (k := F) (j ∘ z) D' → cubic_rational_function_identity D' m = span F (j '' cubic_rational_function_identity D m)
def limit_system_def : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ m, (cubic_rational_function_identity D m).FG ∧ (∀ m', cubic_rational_function_identity D m * cubic_rational_function_identity D m' ≤ cubic_rational_function_identity D (m + m')) ∧ (∀ σ' [Fintype σ'] [DecidableEq σ'] (z' : σ' → K) D', tangent_space_structure (k := k) z' D' →
    ∃ c ≠ 0, ∀ m g, g ∈ cubic_rational_function_identity D m ↔ c ^ m * g ∈ cubic_rational_function_identity D' m) ∧ (growth_parameters k K m ↔ cubic_rational_function_identity D m ≠ ⊥ ∧ Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ cubic_rational_function_identity D m, ∃ g' ∈ cubic_rational_function_identity D m, a = g / g'}) K) ∧
  (growth_parameters k K m → (∀ j > 0, growth_parameters k K (j * m)) ∧ Box k K (cubic_rational_function_identity D (Fintype.card σ * m) : Set K) 1) ∧ (transcendence_basis_derivation_property k K → ∃ m > 0, cubic_rational_function_identity D m ≠ ⊥ ∧ quotients_generate_top k (cubic_rational_function_identity D m : Set K))
end derivation_approximation_framework
