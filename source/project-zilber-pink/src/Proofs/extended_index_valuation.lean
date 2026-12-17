module
public import Proofs.galois_approximation_props
public import Proofs.exponential_weight_compatibility
public import Proofs.power_bound_approximation
public import Proofs.local_weight_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def cubic_parameter (g : Parameters) (T : ℝ) : ℝ := (g.β * T) ^ 3

abbrev prime_ideal_degree (p : transcendental_witness L) : ℕ := (p.1.P : ℕ)

def prime_ideal_conductor (p : transcendental_witness L) : ℕ := ramification_index_log L p.1.P (RingHom.ker p.1.ι)

abbrev extended_index_type_main_existence_theorem (κ : Type) (Ps : Finset (transcendental_witness L)) (n : ℕ) : Type := κ ⊕ (Ps × κ × Fin (2 * n + 1))

def extended_index_modulus {κ : Type} {Ps : Finset (transcendental_witness L)} (g : Parameters) (T : ℝ) (n : ℕ) (q : κ → ℕ) : extended_index_type_main_existence_theorem κ Ps n → ℕ :=
  Sum.elim q fun x => approximation_numerator (prime_ideal_degree x.1.1) (cubic_parameter g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical in
def valuation_weight_function {κ : Type} {Ps : Finset (transcendental_witness L)} (g : Parameters) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) :
    extended_index_type_main_existence_theorem κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (Sum.inl α, τ') => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join
  | (Sum.inr x, τ') => if σ = 1 then 0 else
      (g_interpolation_def g σ n (iA x.2.1) (commuting_subalgebra_def x.2.1) (shifted_index_lower_bound g (iA x.2.1) (prime_ideal_degree x.1.1)) (S x.2.1) (x.2.2.1 + 1) τ').iterative_join

def extended_index_from_prime {κ : Type} {Ps : Finset (transcendental_witness L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) : extended_index_type_main_existence_theorem κ Ps n :=
  if j = 0 then Sum.inl α else Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def increase_K_by_log_T (g : Parameters) (T : ℝ) : Parameters :=
  { g with K := g.K + ⌈Real.log T / g.η⌉₊ }

def scaled_schedule_condition (w : main_construction_data_additive_combinatorics_sieve L) (sc sc₂ : sieve_parameter_context) (g : Parameters) (c₂ cF : ℕ) : Prop :=
  (sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc₂.T = sc.T ^ 30) ∧ sc₂.e = (sc₂.T ^ c₂)⁻¹ ∧
    (sc₂.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc₂.τ ∧ sc₂.τ ≤ (sc₂.T ^ (4 * c₂ + 44))⁻¹) ∧
    sc₂.T ^ 10 * sc.G ≤ sc₂.G ∧ (g.β * sc₂.T) ^ cF ≤ sc₂.G ∧ w.full_approximation_property_field_sieve_construction c₂ sc₂ (increase_K_by_log_T g sc.T)

structure tiling_data_structure (w : main_construction_data_additive_combinatorics_sieve L) (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L))
    (s : κ → transcendental_witness L → ℝ) : Prop where
  jacobian_u_bound_exp : w.full_approximation_property_field_sieve_construction c sc g
  eta : sc.T⁻¹ ≤ g.η
  card : (Fintype.card κ : ℝ) ≤ sc.T
  tiles : ∀ α, iA α ≤ commuting_subalgebra_def α ∧ commuting_subalgebra_def α ≤ g.K
  phi : ∀ α i, (S α).φ i = 1
  depth : ∀ α i, (S α).f i ≤ sc.n
  below : ∀ α i, iA α ≤ i → (S α).f i = 0
  side : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α
  theta : ∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T
  equiv_extension_preserves_injectivity : proper_analytic_action_data (fun o α => (X α o, V α o))
  prime_count_in_range : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.supported_by_K_only < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((commuting_subalgebra_def α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical in
structure extended_tiling_structure (w : main_construction_data_additive_combinatorics_sieve L) (c : ℕ) (sc sc₂ : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, saturation_set → uniform_ball w.D (q α))
    (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) where
  tiling_type : Type
  [lv_component : Fintype tiling_type]
  [lv_field_component : DecidableEq tiling_type]
  Z : saturation_set → tiling_type
  equiv_extension_preserves_injectivity : proper_analytic_action_data (fun o => ((fun α => (X α o, V α o)), Z o))
  pure_shimura_bounds_composite_structure : w.W.M.F
  valid_implies_well_formed : is_nonpositive_on_special_set pure_shimura_bounds_composite_structure
  fix : stabilizer_of_coloring Z pure_shimura_bounds_composite_structure
  ball_bounds : p_adic_norm_formula pure_shimura_bounds_composite_structure ≤ sc.T ^ 4
  approx : w.approximation_sequence pure_shimura_bounds_composite_structure (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [h_lv_instance : ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n, NeZero (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ)]
  doubly_stoch_matrix_field : ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n, saturation_set → uniform_ball w.D (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ)
  left_inl_eq : ∀ α, doubly_stoch_matrix_field (Sum.inl α) = X α
  f_exists : ∀ x, ∃ f : tiling_type → uniform_ball w.D (extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)), ∀ o, doubly_stoch_matrix_field (Sum.inr x) o = f (Z o)
  proper_action_data_2 : proper_analytic_action_data (fun o => ((fun γ => doubly_stoch_matrix_field γ o), (fun α => V α o)))
  Λ : w.compatible_family_truncated_gauge_approximation sc₂ (extended_index_type_main_existence_theorem κ Ps sc.n) (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S) (sc₂.T ^ 5)⁻¹
  eq_scaled_up : Λ.scaled_y0 doubly_stoch_matrix_field = w.product_over_indexed_galois_families J X ⊞₂ pure_shimura_bounds_composite_structure
  main_inequality_estimate_main_existence_theorem : ∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
