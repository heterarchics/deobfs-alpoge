module

public import Proofs.boolean_free_lattice_eval

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.module_map_teichmuller
open measure_minkowski_constructions

abbrev pairing_on_zmod_type := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  galois_setting (move_type (valuation_ring_structure (ZMod (p ^ n)))) → galois_setting (move_type (valuation_ring_structure (ZMod (p ^ n)))) → ℝ
abbrev bounded_poly_property := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ), greedy_basis_inductive W n → ℝ → Prop

def one_2 : Finset (Fin 7) := {0, 1, 4, 5, 6}
def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : valuation_ring_structure A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
def element_construction_module_map_teichmuller {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : valuation_ring_structure A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def exists_floor_interval (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : galois_setting (move_type (valuation_ring_structure ℤ))) : galois_setting (move_type (valuation_ring_structure A)) :=
  x.map (move_type.map fun z l => (z l : A))

structure natural_params_struct where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  nonneg_real_field : ℝ≥0
  transition_from_sum_type : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  weighted_root_sum : ℝ

namespace natural_params_struct
variable (c : natural_params_struct)
def default_weight_vector : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.nonneg_real_field, c.transition_from_sum_type, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.nonneg_real_field, c.transition_from_sum_type, c.nonneg_real_field, c.transition_from_sum_type, 0, 0, 0]
def h {V : Type} : galois_setting (move_type V) := .atom (.c default_weight_vector c.θ)
def o (γ : ℝ) : galois_setting (move_type (valuation_ring_structure ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : galois_setting (move_type (valuation_ring_structure ℤ)) :=
  .supList (.atom (.t (sig v e 0) one_2 (5 * c.θ))) ((exists_floor_interval 3 c.B).map fun z => .atom (.t (sig v e z) one_2 (5 * c.θ)))
def d (v : Fin 3) : galois_setting (move_type (valuation_ring_structure ℤ)) :=
  .supList (.atom (.t (element_construction_module_map_teichmuller v 0) Finset.univ (3 * c.θ)))
    ((exists_floor_interval 2 c.B).map fun z => .atom (.t (element_construction_module_map_teichmuller v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : galois_setting (move_type (valuation_ring_structure ℤ)) :=
  .supList (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : galois_setting (move_type (valuation_ring_structure ℤ)) :=
  .supList (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))

structure dual_structure_bundle (D : pairing_on_zmod_type) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : valuation_ring_structure (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  corr_vanishing : ∀ (z z' : valuation_ring_structure (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  correlation_vanishing : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) one_2 (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  corr_vanishing_cond : ∀ v z, D p c.n N (.atom (.t (element_construction_module_map_teichmuller v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  unit_sum_condition : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.weighted_root_sum ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end natural_params_struct

def main_existence_statement_module_map_teichmuller (D : pairing_on_zmod_type) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (nonneg_real_field transition_from_sum_type : ℝ≥0), 1 ≤ r₀ → nonneg_real_field ≤ 3 / 5 → 1 / 2 ≤ transition_from_sum_type → transition_from_sum_type ≤ 3 / 5 →
    ∃ (c : natural_params_struct) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.nonneg_real_field = nonneg_real_field ∧ c.transition_from_sum_type = transition_from_sum_type ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.weighted_root_sum ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((nonneg_real_field + transition_from_sum_type) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.dual_structure_bundle D p N

def equidistribution_property (X : bounded_poly_property) (D : pairing_on_zmod_type) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (galois_setting (move_type V) × galois_setting (move_type V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.holds_free_lattice_evaluation move_type.density_condition_good_points_density ∧ q.2.holds_free_lattice_evaluation move_type.density_condition_good_points_density) → 0 < η →
    ∃ (s : ultrafilter_limit_structure_reduction_valuation_roth) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (σ : ℝ)
      (E : dimension_parameters n → product_finite_type → ZMod (p ^ n)) (y : V → valuation_ring_structure (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → proper_analytic_action_data (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : galois_setting (step_data_transference_main (valuation_ring_structure (ZMod (p ^ n))) n) => x.eval (step_construction ζ E σ)
      let h_prime := valued_lattice.rel (val (s.M n)) (val (s.computable_with_exp_bound n))
      v₀ ≤ h_prime ∧ ∀ q ∈ 𝒲,
        |valued_lattice.rel (val ((q.1.map (move_type.map y)).G_bind (s.S n))) (val ((q.2.map (move_type.map y)).G_bind (s.S n))) -
          h_prime * D p n (s.N * σ) (q.1.map (move_type.map y)) (q.2.map (move_type.map y))| ≤ η * h_prime

def good_sequence_properties (R : ultrafilter_growth_data) (τ : Fin 7 → ℝ≥0) (x : valuation_ring_structure integer_sequences) : Prop :=
  ∀ l, R.subexponential_growth_ultrafilter_limit_independence (x l) ∧ R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def project_x (i m : ℕ) (x : valuation_ring_structure integer_sequences) : valuation_ring_structure (ZMod m) := fun l => (x l i : ZMod m)

structure filtration_structure_module_map_teichmuller_2 (X : bounded_poly_property) (R : ultrafilter_growth_data) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : valued_complete_lattice 𝔏]
  val : step_data_transference_main (valuation_ring_structure integer_sequences) R.n → 𝔏
  Tight : valuation_ring_structure integer_sequences → Set 𝔏
  index_reindexing_map : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, good_sequence_properties R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : partition_block R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  val_in : ∀ x : step_data_transference_main (valuation_ring_structure integer_sequences) R.n, good_sequence_properties R τ x.y → x.transcendence_setup_transcendence_approximation_main → val x ∈ Tight x.y
  tight_sup_closed : ∀ z, good_sequence_properties R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  inf_closed_tight : ∀ z, good_sequence_properties R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  integer_embedding_trivial : ∀ y : valuation_ring_structure ℤ, Tight (fun l => (y l : integer_sequences)) = Tight 0
  upper_bound_sieve_tower_construction : ∀ u g S S', (place_type_measure_minkowski_constructions.fin u).density_condition_good_points_density R → 0 ≤ g → index_reindexing_map u g S S' ≤ (place_type_measure_minkowski_constructions.fin u).depth R * g * valued_lattice.rel S S'
  triangle_inequality_sieve_tower_construction_2 : ∀ u g S S' S'', (place_type_measure_minkowski_constructions.fin u).density_condition_good_points_density R → 0 ≤ g → index_reindexing_map u g S S'' ≤ index_reindexing_map u g S S' + index_reindexing_map u g S' S''
  sup_subadditivity_sieve_tower_construction : ∀ u g z S', (place_type_measure_minkowski_constructions.fin u).density_condition_good_points_density R → 0 ≤ g → good_sequence_properties R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    index_reindexing_map u g (S₁ ⊔ S₂) S' ≤ index_reindexing_map u g S₁ S' + index_reindexing_map u g S₂ S'
  inf_subadditivity : ∀ u g z S, (place_type_measure_minkowski_constructions.fin u).density_condition_good_points_density R → 0 ≤ g → good_sequence_properties R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    index_reindexing_map u g S (S₁ ⊓ S₂) ≤ index_reindexing_map u g S S₁ + index_reindexing_map u g S S₂
  con : ∀ u g z s β, (place_type_measure_minkowski_constructions.fin u).density_condition_good_points_density R → 0 < (place_type_measure_minkowski_constructions.fin u).depth R → 2 * (place_type_measure_minkowski_constructions.fin u).depth R < τ 6 → 0 ≤ g → good_sequence_properties R τ z →
    z 6 = const_nat_is_pred u → (∀ b, s b = if partition_block.fst_2 b = 6 then 1 else 0) → index_reindexing_map u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  valuation_pairing_sum_bound : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (place_type_measure_minkowski_constructions.fin (u f)).density_condition_good_points_density R ∧ 0 ≤ g f) → Pairwise (fun f f' => (place_type_measure_minkowski_constructions.fin (u f)).preserves_linear_independence_valuative_field_extensions R (.fin (u f'))) →
    good_sequence_properties R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.fst_2, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.fst_2, γ⟩ ≤ K →
    (∑ f, (place_type_measure_minkowski_constructions.fin (u f)).depth R * g f - γ) * valued_lattice.rel S K ≤ ∑ f, index_reindexing_map (u f) (g f) S K
  W : ∀ P : Nat.Primes, probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds P
  ζ : ∀ p : ℕ × Nat.Primes, greedy_basis_inductive (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, dimension_parameters R.n → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.density_zero_filter_primes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ proper_analytic_action_data fun ω α => E p α ω
  sigma_tendsto_at_top : Tendsto σ R.density_zero_filter_primes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.density_zero_filter_primes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : galois_setting (step_data_transference_main (valuation_ring_structure integer_sequences) R.n), x.holds_free_lattice_evaluation (fun a => good_sequence_properties R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main) →
    x'.holds_free_lattice_evaluation (fun a => good_sequence_properties R τ a.y ∧ a.transcendence_setup_transcendence_approximation_main) →
    Tendsto (fun p : ℕ × Nat.Primes => valued_lattice.rel ((x.map (step_data_transference_main.map (project_x p.1 _))).eval (step_construction (ζ p) (E p) (σ p)))
      ((x'.map (step_data_transference_main.map (project_x p.1 _))).eval (step_construction (ζ p) (E p) (σ p)))) R.density_zero_filter_primes (𝓝 (valued_lattice.rel (x.eval val) (x'.eval val)))

attribute [instance] filtration_structure_module_map_teichmuller_2.rk

def filtration_existence_property_module_map_teichmuller (X : bounded_poly_property) : Prop :=
  ∀ (R : ultrafilter_growth_data) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (filtration_structure_module_map_teichmuller_2 X R τ)

end entropy_decomposition_determinant.module_map_teichmuller
