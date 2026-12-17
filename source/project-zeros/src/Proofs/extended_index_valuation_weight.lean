module
public import Proofs.galois_approximation_properties
public import Proofs.exp_weighted_pair_construction
public import Proofs.power_bound_approximation
public import Proofs.local_weight_galois_sums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def cubic_parameter (g : Parameters) (T : ℝ) : ℝ := (g.β * T) ^ 3

abbrev prime_ideal_degree (p : place_type_measure_minkowski_constructions L) : ℕ := (p.1.P : ℕ)

def prime_ideal_conductor (p : place_type_measure_minkowski_constructions L) : ℕ := ramification_index_log L p.1.P (RingHom.ker p.1.ι)

abbrev extended_index_type_main_existence_theorem (κ : Type) (Ps : Finset (place_type_measure_minkowski_constructions L)) (n : ℕ) : Type := κ ⊕ (Ps × κ × Fin (2 * n + 1))

def extended_index_modulus {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} (g : Parameters) (T : ℝ) (n : ℕ) (q : κ → ℕ) : extended_index_type_main_existence_theorem κ Ps n → ℕ :=
  Sum.elim q fun x => approximation_numerator (prime_ideal_degree x.1.1) (cubic_parameter g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical in
def valuation_weight_function {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} (g : Parameters) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) :
    extended_index_type_main_existence_theorem κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (Sum.inl α, τ') => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join
  | (Sum.inr x, τ') => if σ = 1 then 0 else
      (g_interpolation_def g σ n (iA x.2.1) (exponential_map_definition x.2.1) (shifted_index_lower_bound g (iA x.2.1) (prime_ideal_degree x.1.1)) (S x.2.1) (x.2.2.1 + 1) τ').iterative_join

def extended_index_from_prime {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) : extended_index_type_main_existence_theorem κ Ps n :=
  if j = 0 then Sum.inl α else Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def filter_params (g : Parameters) (T : ℝ) : Parameters :=
  { g with K := g.K + ⌈Real.log T / g.η⌉₊ }

def scaled_schedule_condition (w : main_construction_data_additive_combinatorics_sieve L) (sc sc₂ : sieve_parameter_context) (g : Parameters) (c₂ cF : ℕ) : Prop :=
  (sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc₂.T = sc.T ^ 30) ∧ sc₂.e = (sc₂.T ^ c₂)⁻¹ ∧
    (sc₂.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc₂.τ ∧ sc₂.τ ≤ (sc₂.T ^ (4 * c₂ + 44))⁻¹) ∧
    sc₂.T ^ 10 * sc.G ≤ sc₂.G ∧ (g.β * sc₂.T) ^ cF ≤ sc₂.G ∧ w.full_approximation_property_field_sieve_construction c₂ sc₂ (filter_params g sc.T)

structure tiling_data_structure (w : main_construction_data_additive_combinatorics_sieve L) (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L))
    (s : κ → place_type_measure_minkowski_constructions L → ℝ) : Prop where
  beta_T_bounds : w.full_approximation_property_field_sieve_construction c sc g
  eta : sc.T⁻¹ ≤ g.η
  card : (Fintype.card κ : ℝ) ≤ sc.T
  tiles : ∀ α, iA α ≤ exponential_map_definition α ∧ exponential_map_definition α ≤ g.K
  phi : ∀ α i, (S α).φ i = 1
  depth : ∀ α i, (S α).f i ≤ sc.n
  below : ∀ α i, iA α ≤ i → (S α).f i = 0
  side : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α
  theta : ∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T
  unit_interval_measure : uniform_random_variable (fun o α => (X α o, V α o))
  prime_factors_finset_eisenstein_lattice_construction : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.supported_by_K_only < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((exponential_map_definition α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical in
structure extended_tiling_structure (w : main_construction_data_additive_combinatorics_sieve L) (c : ℕ) (sc sc₂ : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, product_finite_type → vec_mod_q w.D (q α))
    (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) where
  tiling_type : Type
  [lv_component : Fintype tiling_type]
  [lv_field_component : DecidableEq tiling_type]
  Z : product_finite_type → tiling_type
  unit_interval_measure : uniform_random_variable (fun o => ((fun α => (X α o, V α o)), Z o))
  type_e : w.W.M.F
  apply_satisfies : is_nonpositive_on_special_set type_e
  fix : stabilizer_of_coloring Z type_e
  ball_bounds : norm_from_origin type_e ≤ sc.T ^ 4
  approx : w.approximation_sequence type_e (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [h_lv_instance : ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n, NeZero (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ)]
  doubly_stoch_matrix_field : ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n, product_finite_type → vec_mod_q w.D (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ)
  left_inl_eq : ∀ α, doubly_stoch_matrix_field (Sum.inl α) = X α
  f_exists : ∀ x, ∃ f : tiling_type → vec_mod_q w.D (extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)), ∀ o, doubly_stoch_matrix_field (Sum.inr x) o = f (Z o)
  proper_action_data_4 : uniform_random_variable (fun o => ((fun γ => doubly_stoch_matrix_field γ o), (fun α => V α o)))
  Λ : w.approximation_data_field_sieve_construction sc₂ (extended_index_type_main_existence_theorem κ Ps sc.n) (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA exponential_map_definition S) (sc₂.T ^ 5)⁻¹
  point_evaluation_scalar_mult : Λ.def_height_bounds_and_constructions_3 doubly_stoch_matrix_field = w.product_over_indexed_galois_families J X ⊞₂ type_e
  main_inequality_estimate_main_existence_theorem : ∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
