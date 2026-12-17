import Proofs.sieve_lift_constraints_2
import Proofs.coevaluation_degree_bound
import Proofs.bounded_generators_reduction

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system main_estimates_and_descent
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

def main_estimates_and_descent.equiv_from_composition {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 :=
  if (q.2 : ℕ) + 1 = o q.1 then 1 else 0

namespace auxiliary_structure_sieve_bilinear_intersection_axioms
variable {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n)
structure large_parameters_hypotheses : Prop where
  U_at_least_100 : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.quadratic_fourier_condition ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.hensel_lift_main ∧ L.S.sqrt_eight_lambda_eta ≤ 1 ∧
      2 * L.U ^ 13 < L.S.pmin
  error_term_def : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3) ≤ L.J
  sieve_constant : (L.U : ℝ) ^ 15 * L.S.sieve_constant ≤ L.μ₁ ∧ 40 * L.S.quadratic_fourier_condition * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  normalized_squared_norm : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π ∧ 0 ≤
      L.S.linear_poly_t ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.entropy_bound_expression p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ complexity_bound_constant A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  invariant_2 : good_coevaluation_properties A L.S.c₀ ∧ field_degree_log_bound A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.hensel_lift_main ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧
      A.dim * L.μ₁ < 𝒬.card
def lift_scale_factor : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
def adelic_transcendence_setup (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (equiv_from_composition o) (L.S.κ * D + c * L.lift_scale_factor) c
structure parameter_constraints_main_result_estimates (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  lam_ge_100 : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  complexity_card_filter : c + 10 ≤ L.U
def perm_preserves_agreement_sets {B : Type} [Fintype B] (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (top bot : B → σ) (Y : ℝ)
    (g : ℤ → exists_renaming_subgroup) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, twisted_all_steps_in_complement (transformed_process (g N) Z) (canonical_choice φ Z) L.π ∧
      compatible_weight_pair φ w (extend_weight_by_correction top bot (fun _ => N) w)
def row_op_closed_property {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, realizes_L Z z 0 → ∃ g, L.perm_preserves_agreement_sets Z w top bot Y g
def unit_point_condition (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n,
    L.adelic_transcendence_setup (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end auxiliary_structure_sieve_bilinear_intersection_axioms

namespace main_estimates_and_descent
def valid_partition_main_estimates_and_descent {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
def count_nonzero_order {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ :=
  (Finset.univ.filter fun β => o (top β) ≠ 0).card
def scale_weight_by_unit {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  fun α l => u α * w α l
def adjusted_value {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
structure bounded_basis_structure (F : Type) [Field F] [NumberField F] where
  r : ℕ
  card : 2 ^ r ≤ 4 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  one : mon ∅ = 1
  le : ∀ I, log_house (mon I) ≤ complexity_bound_constant F
  small_set_annihilator : ∀ x : 𝓞 F, ∃ c : Finset (Fin r) → ℤ, x = ∑ I, (c I : 𝓞 F) * mon I ∧ (x = 0 → c = 0) ∧
    ∀ I, |(c I : ℝ)| ≤ Real.exp (complexity_bound_constant F + log_house x)
def all_fields_have_bounded_basis : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (bounded_basis_structure F)

def lift_approximation_transfer : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → integer_valued_function) (Z' : 𝒜' → integer_valued_function) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.computable_with_exp_bound)
      (w' : σ → 𝒜' → A.computable_with_exp_bound)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : exists_renaming_subgroup) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.finite_step_range_condition y →
      A.D y ≤ k * D →
  L.S.multiplicative_homomorphism_structure Z w (k • a) y (k * e) (90 * L.π) m → L.S.good_tuple_structure_truncated_gauge_approximation Z L.π → (∀ α, Loc (Z α)) →
      twisted_all_steps_in_complement (transformed_process g (canonical_choice φ Z)) Z' L.π →
  compatible_weight_pair φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.equivariant_module L.ρ D y' ∧ L.S.multiplicative_homomorphism_structure Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def lift_basic_properties : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
        [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound),
  ((∀ P, polynomial_vanishes_on_weight_matrix P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ),
      L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f →
        (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.computable_with_exp_bound),
        Function.Injective f →
      z' ∘ f = z → (∀ α v, submodule_x w' α v = submodule_x w α (v ∘ f)) → L.Lift z' w' a D c
def growth_sequence_moments : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound)
      (w' : σ' → 𝒜' → A.computable_with_exp_bound) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' →
      L.valid_encoding_structure_conditional_midpoint_protocol (Sum.elim z z') (sum_type_weight a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (sum_elim_weight w w') (sum_type_weight a a') (D + D')
      (c + c' + 1)
def lattice_weighted_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.computable_with_exp_bound) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.valid_encoding_structure_conditional_midpoint_protocol (Sum.elim z z') (indicator_pair_function j) D c →
      (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0))
      (indicator_pair_function j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l))
      (indicator_pair_function j)
    (D + L.κ₁ * Real.log u) (c + 1)
def lift_elimination : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound) (w' : σ' → 𝒜 → A.computable_with_exp_bound) (a : (σ ⊕ σ') × Fin n → ℝ≥0)
      (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.valid_encoding_structure_conditional_midpoint_protocol z a D c → Fintype.card σ' ≤ L.U → (∀ α β, submodule_x w α (k β) = 0) →
  (Matrix.of fun β β' => submodule_x w' β (k β')).det ≠ 0 →
      normalized_norm (Matrix.of fun β β' => submodule_x w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def scaled_valuation_sum_type : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.computable_with_exp_bound)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ),
      L.valid_encoding_structure_conditional_midpoint_protocol (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

structure gram_structure {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ B : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.computable_with_exp_bound) (E : zmod_equidistribution_main A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.computable_with_exp_bound → (A.project_x P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → inner_product_form (z s) (z 0) = weighted_distance S (equiv_from_composition o) 0 ^ 2 - count_nonzero_order top o * S.κ
  def_X : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.project_x P).M.F) (s : A.computable_with_exp_bound) (t : witt_vector_over_Zp P.1),
      IsUnit (Q : witt_vector_over_Zp P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) →
        (∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1))) →
    ∑ v, weighted_distance S (equiv_from_composition o) 0 * (weighted_distance S (equiv_from_composition o) 0 - dist (u v) (z (N v * Q))) - count_nonzero_order top
        o * S.κ ≤
      inner_product_form (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.computable_with_exp_bound) (t : witt_vector_over_Zp P.1),
      IsUnit (Q : witt_vector_over_Zp P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) →
        (∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1))
        (fun v => c v • z (N v * Q)) (constant_term_to_one_point t))
      ((∑ v, c v) • z s) ≤ √(2 * (count_nonzero_order top o * S.κ))
def gram_construction : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ B : Type} [Fintype 𝒜]
    [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.computable_with_exp_bound) (E : zmod_equidistribution_main A n P 𝒜) (top bot : B → σ)
      (o : σ → ℕ), P ∈ S.W →
  polynomial_vanishes_on_weight_matrix P w → uniform_random_variable (fun ω α => E α ω) → valid_partition_main_estimates_and_descent top bot o → (∀ α, o α ≤ n) →
  gram_structure S P w E top bot o fun t => S.scaled_y0 (extend_weight_by_correction top bot (fun _ => t) w) (equiv_from_composition o) P E
def combinatorial_ordering_statement : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → weighted_distance S (equiv_from_composition o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (equiv_from_composition (n := n) o q : ℝ) ≤
      (∑ α, o α : ℕ) ∧
  (∀ α l, tag_of (fun j : Fin n => equiv_from_composition o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → atom_collection S (fun q => equiv_from_composition o q) (fun q => equiv_from_composition o' q) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), valid_partition_main_estimates_and_descent top bot o →
    (∀ β, interleave_condition (fun j : Fin n => equiv_from_composition o (top β, j)) fun j => equiv_from_composition o (bot β, j)) ∧
    ∑ β, (top_val n S.κ (fun j => equiv_from_composition o (top β, j)) - top_val n S.κ fun j => equiv_from_composition o (bot β, j)) =
        count_nonzero_order top o * S.κ
def matrix_invariance_main_estimates_and_descent : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.computable_with_exp_bound) (E : zmod_equidistribution_main A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.computable_with_exp_bound), P ∈ S.W →
      polynomial_vanishes_on_weight_matrix P w →
  uniform_random_variable (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  polynomial_vanishes_on_weight_matrix P (g * Matrix.of w) ∧ S.scaled_y0 (g * Matrix.of w) (equiv_from_composition o) P E = S.scaled_y0 w (equiv_from_composition o) P E
def weight_swap_invariance : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      (∀ α, o α ≤ n) →
  (∀ u : σ → A.computable_with_exp_bound, (∀ α, IsUnit (P.2 (u α))) →
    (S.approximation_property_sieve_approximation_properties_3 P Z (scale_weight_by_unit u w) (equiv_from_composition o) y e p ↔ S.approximation_property_sieve_approximation_properties_3 P Z w (equiv_from_composition o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : witt_vector_over_Zp P.1) →
    S.approximation_property_sieve_approximation_properties_3 P Z (extend_weight_by_correction (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (equiv_from_composition o) y e p →
    S.approximation_property_sieve_approximation_properties_3 P Z (extend_weight_by_correction (fun _ : Unit => γ) (fun _ => α) (fun _ => v)
        (scale_weight_by_unit (Function.update 1 γ M) w))
      (equiv_from_composition (o ∘ Equiv.swap α γ)) y e p

def lift_gluing_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ)
      (w : σ → 𝒜 → A.computable_with_exp_bound) (w' : σ' → 𝒜' → A.computable_with_exp_bound)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ,
      (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, submodule_x w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.row_op_closed_property (Sum.elim z z') (sum_elim_weight w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
def large_lift_construction : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F)
  (g : Fin (L.U ^ 13) → exists_renaming_subgroup) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → valid_partition_main_estimates_and_descent top bot o → A.equivariant_module L.ρ L.top y →
      L.S.almost_every_def m (fun P => polynomial_vanishes_on_weight_matrix P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.approximation_property_sieve_approximation_properties_3 P Z (extend_weight_by_correction top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w)
        (equiv_from_composition o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.step_function_structure_matrix_step_filtration_foundations (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.computable_with_exp_bound,
      log_house s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) →
        A.equivariant_module (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.ef s) ∧
      L.S.multiplicative_homomorphism_structure Z (extend_weight_by_correction top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • equiv_from_composition o) (C.ef s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
def prime_selection_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound) (o : σ → ℕ) (top bot : B → σ)
      (y y' : A.M.F) (g : ℤ → exists_renaming_subgroup)
  (t : ι → ℤ) (s : A.computable_with_exp_bound) (Y : ℝ) (c : ℕ), realizes_L Z z 0 → L.parameter_constraints_main_result_estimates z o 0 0 → c ≤ L.U → valid_partition_main_estimates_and_descent top bot o →
  A.equivariant_module L.ρ L.top y →
  L.S.multiplicative_homomorphism_structure Z w (equiv_from_composition o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.perm_preserves_agreement_sets Z w top bot Y g → Y ≤
      2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| *
      (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.equivariant_module L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → norm_from_origin y'.shift_by_neg_mean ≤ L.U * L.S.lam → s ≠ 0 → log_house s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.computable_with_exp_bound) ∧
      ∀ m : ℕ, 0 < m →
    (A.prime_subgroup q).b y' ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ≤
        m * (inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
          m * (5 * (L.U * L.ε))
def height_decomposition_bound_main_estimates_and_descent : Prop := ∀ {A : masking_structure} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F)
    (u : ι → A.M.F) (g : ι → exists_renaming_subgroup)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.dual_weighted_def q ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.dual_weighted_def q ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) (u i) + G → norm_from_origin y.shift_by_neg_mean = r →
        (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ →
      (A.prime_subgroup q).b y' ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) *
      ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
def lattice_step_insertion : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound) (o : σ → ℕ) (top bot : B → σ) (s : A.computable_with_exp_bound) (Y D : ℝ) (c : ℕ),
      L.parameter_constraints_main_result_estimates z o D c → valid_partition_main_estimates_and_descent top bot o →
  L.row_op_closed_property z w top bot Y → log_house s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
      L.adelic_transcendence_setup z w o D c →
  L.adelic_transcendence_setup z (extend_weight_by_correction top bot (fun _ => s) w) o D (c + 1)
def lattice_swap_step : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.parameter_constraints_main_result_estimates z o D (c - 5) →
      o γ + 1 = o α →
  L.row_op_closed_property z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
      L.adelic_transcendence_setup z w o D c →
  L.adelic_transcendence_setup z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)

def lattice_master_property : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.computable_with_exp_bound) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, polynomial_vanishes_on_weight_matrix P w) → L.adelic_transcendence_setup z w 0 0 0) ∧
      (L.adelic_transcendence_setup z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.adelic_transcendence_setup z w o D' c') ∧
        L.adelic_transcendence_setup z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.computable_with_exp_bound, (∀ α, o α ≤ n) → g.det ≠ 0 → normalized_norm g.det ≤ L.J →
        (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.adelic_transcendence_setup z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f →
        (∀ α, α ∉ Set.range f → o α = 0) →
      L.adelic_transcendence_setup z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.computable_with_exp_bound),
        Function.Injective f →
      (∀ α v, submodule_x w α v = submodule_x w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N →
          (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.adelic_transcendence_setup (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ)
        (w' : σ' → 𝒜' → A.computable_with_exp_bound) o' D' c',
      L.valid_encoding_structure_conditional_midpoint_protocol (Sum.elim z z') (equiv_from_composition (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.lift_scale_factor)
          (c + c') →
      L.adelic_transcendence_setup z' w' o' D' c' → L.adelic_transcendence_setup (Sum.elim z z') (sum_elim_weight w w') (Sum.elim o o') (D + D')
          (c + c' + 2))
def lattice_offset_reduction : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses → L.Base (3 * L.x) →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.computable_with_exp_bound) (o : σ → ℕ) (α : σ) (δ : A.computable_with_exp_bound) (Y D : ℝ) (c : ℕ), L.parameter_constraints_main_result_estimates z o D c →
      Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → log_house δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ,
      (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, submodule_x w β F = if α = β then N * δ else 0) →
  L.adelic_transcendence_setup z w o D c → L.adelic_transcendence_setup z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
def lift_single_coordinate_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1)
      (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z))
      (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z)
      (c + c' + 5)
def base_case_from_iterated_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses → ∀ (p : ℕ) (z : ℝ), 2 ≤
    L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset L.x p z, L.Base z') → L.unit_point_condition z (6 * n * (p + 1) ^ n)

structure tendsto_cubic_bound {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) {H T : ℝ}
    (G : main_construction_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 4 * (n ^ 5 * log_three_times_bound_plus_house A.F + complexity_bound_constant A.F + 2 * T) ≤ L.J ∧ 0 ≤
      log_three_times_bound_plus_house A.F
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.unit_point_condition (L.J - (G.ℓ + 4 * L.x) * i) c₀
def lattice_subset_sum_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {H T : ℝ} (G : main_construction_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) H T) (c₀ : ℕ), tendsto_cubic_bound L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.adelic_transcendence_setup (fun I : {I // I ⊆ S} => adjusted_value (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => subset_product_x G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * adjusted_value (L.J - (G.ℓ + 4 * L.x) * i)
        (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
def lattice_empty_subset_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {H T : ℝ} (G : main_construction_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) H T) (c₀ : ℕ), tendsto_cubic_bound L G c₀ → ∀ j ≤ n,
  L.adelic_transcendence_setup (adjusted_value L.J (G.ℓ + 4 * L.x)) (fun _ : Unit => subset_product_x G.s ∅) (fun _ => j)
    (j * L.J + (n ^ 5 * log_three_times_bound_plus_house A.F + T)) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
def lattice_constant_weight_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n), L.large_parameters_hypotheses →
    ∀ {H T : ℝ} (G : main_construction_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) H T) (c₀ : ℕ), tendsto_cubic_bound L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.computable_with_exp_bound) (z : ℝ), (∃ b, ω b = 1) →
      (∀ b, log_house (ω b) ≤ complexity_bound_constant A.F) →
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → L.x ≤ z → 4 * z ≤ L.J → ∀ j ≤ n,
      L.adelic_transcendence_setup (fun _ : C => z) (fun _ : Unit => ω)
    (fun _ => j) (j * (z + (n ^ 5 * log_three_times_bound_plus_house A.F + complexity_bound_constant A.F + 2 * T)))
        (j * (30 * n * (c₀ + 1) * (G.r + 1) ^ n))

end main_estimates_and_descent
end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
