import Proofs.sieve_embedding_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple flow_update good_element_structure_valuation_integral_closure_convergence)

structure auxiliary_structure_sieve_bilinear_intersection_axioms (A : masking_structure) (n : ℕ) where
  S : algebraic_cocycle_data A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ

namespace auxiliary_structure_sieve_bilinear_intersection_axioms
variable {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n)
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J
structure parameter_constraints_scaled_element_existence : Prop where
  U_at_least_100 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.cubic_rational_function_identity ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.data_structure_height_bounds_and_theta_series_approximation ∧ L.S.transpose_2 ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  error_term_def : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3) ≤ L.J
  sieve_constant : (L.U : ℝ) ^ 15 * L.S.sieve_constant ≤ L.μ₁ ∧ 40 * L.S.cubic_rational_function_identity * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  normalized_squared_norm : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π ∧ 0 ≤ L.S.linear_poly_t ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.mutual_info_fano_fintype p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ degree_dependent_constant A.F ≤ L.H ∧ 1 ≤ L.H ∧ L.U ≤ L.x

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, realizes_L Z z 0 → ∃ y, A.equivariant_module L.ρ (D + c * L.h) y ∧ L.S.multiplicative_homomorphism_structure Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure base_change_data (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  tower_one_lower_bound : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  finsupp_of_tuple : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → integer_valued_function), realizes_L Z (fun _ => z) 0 → ∃ (y : A.M.F) (R : ℕ),
  A.equivariant_module R (L.h / 2) y ∧ L.S.multiplicative_homomorphism_structure Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2) (100 * L.π) (L.μ₁ / 2)
def summand_weight (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def recursive_finset (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in recursive_finset x p (z / 2 + 3 * x) ∪ recursive_finset x p (z - Real.log (summand_weight z))
end auxiliary_structure_sieve_bilinear_intersection_axioms

def sum_elim_weight {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def sum_elim_coeff {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) : (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def indicator_card_index {r n : ℕ} (T : Finset (Fin r)) (j : ℕ) (q : {I : Finset (Fin r) // I ⊆ T} × Fin n) : ℝ≥0 :=
  if q.1.1.card + (q.2 : ℕ) = j then 1 else 0
def weight_complement {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def sum_stability_property : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.e7_structure) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (Z : 𝒜 → integer_valued_function) (Z' : 𝒜' → integer_valued_function)
  (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (w' : σ' → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W → (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.ratfunc_eval_and_deriv_pair P Z w a y e p → S.ratfunc_eval_and_deriv_pair P Z' w' a' y' e' p → dist (A.field_map P (y ⊞₂ y')) (A.field_map P y ⊞₂ A.field_map P y') ≤ t →
  S.ratfunc_eval_and_deriv_pair P (Sum.elim Z Z') (sum_elim_weight w w') (sum_elim_coeff a a') (y ⊞₂ y') (e + e' + t) p
def auxiliary_bounds_derived_inequalities : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → integer_valued_function) (Z' : 𝒜' → integer_valued_function) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (w' : σ → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : exists_renaming_subgroup) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.finite_step_range_condition y → A.D y ≤ k * D →
  L.S.multiplicative_homomorphism_structure Z w (k • a) y (k * e) (90 * L.π) m → L.S.compatible_family_truncated_gauge_approximation Z L.π → (∀ α, Loc (Z α)) → bounded_prime_predicate (transformed_process g (primrec_fst_of_tuple φ Z)) Z' L.π →
  compatible_weight_transfer φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.equivariant_module L.ρ D y' ∧ L.S.multiplicative_homomorphism_structure Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def lift_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2),
  ((∀ P, cone_relation P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2), Function.Injective f →
      z' ∘ f = z → (∀ α v, four_point_cayley_matrix w' α v = four_point_cayley_matrix w α (v ∘ f)) → L.Lift z' w' a D c
def growth_sequence_moments : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (w' : σ' → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.base_change_data (Sum.elim z z') (sum_elim_coeff a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (sum_elim_weight w w') (sum_elim_coeff a a') (D + D') (c + c' + 1)
def lift_dual_block_step : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z z' : 𝒜 → ℝ) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2)
  (a : (σ ⊕ σ) × Fin n → ℝ≥0) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (D : ℝ) (c : ℕ), L.base_change_data (Sum.elim z z') a D c → (∀ α, z' α + 2 * L.x ≤ z α) →
  (∀ α, interleave_condition (fun j => a (.inl α, j)) fun j => a (.inr α, j)) → log_house s ≤ L.H → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
  L.Lift (Sum.elim z z') (sum_elim_weight w w) a D c →
  L.Lift (Sum.elim z z') (modified_weights Sum.inl Sum.inr (fun _ => s) (sum_elim_weight w w)) a D (c + 1)
def midpoint_distance_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (y z : X) (r e : ℝ), p_adic_norm_formula z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - p_adic_norm_formula y / 2 + e ^ 2 / r
def lattice_weighted_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.base_change_data (Sum.elim z z') (indicator_pair_function j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (indicator_pair_function j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (indicator_pair_function j)
    (D + L.κ₁ * Real.log u) (c + 1)
def lift_elimination_step : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (w' : σ' → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.base_change_data z a D c → Fintype.card σ' ≤ L.U → (∀ α β, four_point_cayley_matrix w α (k β) = 0) →
  (Matrix.of fun β β' => four_point_cayley_matrix w' β (k β')).det ≠ 0 → local_height_weight (Matrix.of fun β β' => four_point_cayley_matrix w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def lift_log_shift_step : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.base_change_data (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

section Generators
variable {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) (G : auxiliary_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) L.H)
def auxiliary_structure_sieve_bilinear_intersection_axioms.lift_single_index (z : ℝ) (j : Fin n) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift (fun I => z + weight_complement L.x I) (fun _ : Unit => subset_product_x G.s ∅) (Pi.single ((), j) 1) D c
def auxiliary_structure_sieve_bilinear_intersection_axioms.graph_size_condition (p : ℕ) : Prop := 2 * 2 ^ G.r ≤ L.N ∧ 30 * (G.r + 1) ^ n * (p + 1) ^ n ≤ L.U
end Generators

def lift_subset_chain : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ (G : auxiliary_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) L.H), L.graph_size_condition G 0 →
  ∀ (T : Finset (Fin G.r)) (j : ℕ) (z : ℝ), j < n → L.x ≤ z → (∀ c : ℕ, c ≤ T.card → L.Base (z + 2 * L.x * c)) →
  L.Lift (fun I : {I // I ⊆ T} => z + 2 * L.x * ((T.card : ℝ) - I.1.card)) (fun I I' : {I // I ⊆ T} => subset_product_x G.s I.1 I'.1)
    (indicator_card_index T j) 0 (3 * (T.card + 1) ^ (j + 1) - 2)
def lift_single_index_base : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ (G : auxiliary_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) L.H), L.graph_size_condition G 0 →
  ∀ (z : ℝ) (j : Fin n), L.H + 3 * L.x ≤ z → (∀ c : ℕ, c ≤ G.r → L.Base (z + 2 * L.x * c)) →
  L.lift_single_index G z j 0 (3 * (G.r + 1) ^ n)
def lift_recursive_merge : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ (G : auxiliary_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) L.H), L.graph_size_condition G 0 →
  ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 10 * L.x ≤ z → z ≤ 2 * L.J → c + c' + 5 ≤ L.U →
  L.lift_single_index G (z / 2 + 3 * L.x) j (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.lift_single_index G (z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z)) i
    (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z))) c') →
  L.lift_single_index G z j (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
def lift_full_height : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.parameter_constraints_scaled_element_existence → ∀ (G : auxiliary_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) L.H) (p : ℕ), L.graph_size_condition G p →
  ∀ (z : ℝ) (j : Fin n), 2 ^ p * (L.H + 10 * L.x) ≤ z → z ≤ 2 * L.J →
  (∀ z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset L.x p z, ∀ c : ℕ, c ≤ G.r → L.Base (z' + 2 * L.x * c)) → L.lift_single_index G z j (((j : ℕ) + 1) * L.κ₁ * z) L.U
def dyadic_partition_bound : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z → (auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
