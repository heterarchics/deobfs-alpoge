import Proofs.nonvanishing_existence
import Proofs.bounded_complexity_polynomials
import Proofs.flatness_height_transfer
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.C
open MvPolynomial Module Matrix height_chain_conjectures.approximation_germ_main
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation)
noncomputable section

abbrev monomial_map_structure (N : ℕ) : Type := E291425.homogeneous_injective_system dual_algebraic_closure_Q N
abbrev exponential_map_posdef (N : ℕ) : Type := hermitian_complex_structure dual_algebraic_closure_Q N
abbrev affine_space_over_algebraic_closure_polynomial_degree_height_tower (N : ℕ) : Type := Fin (N + 1) → dual_algebraic_closure_Q
def exterior_clifford_module_structure (f : monomial_map_structure 2) (y : affine_space_over_algebraic_closure_polynomial_degree_height_tower 2) : Prop := ∃ (m n : ℕ) (c : dual_algebraic_closure_Q), m < n ∧ f.primrec_fst_of_tuple^[n] y = c • f.primrec_fst_of_tuple^[m] y
def bounded_height_hom_structure (f : monomial_map_structure 2) (g : GL (Fin 3) dual_algebraic_closure_Q) (U : ℝ) : Prop := ∀ y, exterior_clifford_module_structure f y → weighted_sum_sieve_parameters_and_approximation (g.1 *ᵥ y) ≤ U
def poly_norm (A : exponential_map_posdef 2) : ℝ := weighted_sum_sieve_parameters_and_approximation fun α : A.support => A.coeff α
def cost_structure (f : monomial_map_structure 2) (H : ℝ) : Prop := 2 ≤ f.d ∧ 1 ≤ H ∧ bounded_height_hom_structure f 1 H ∧ ∀ i α, weighted_sum_sieve_parameters_and_approximation ![1, (f.F i).coeff α] ≤ H
def irreducible_bounded_degree (k : ℕ) (A : exponential_map_posdef 2) : Prop := complex_structure_matrix A ∧ A.totalDegree ≤ k
def equivariant_matrix (e : ℕ) (A : Fin 2 → exponential_map_posdef 2) : Prop := ∀ i, (A i).IsHomogeneous e
def fixed_point_automorphism (f : monomial_map_structure 2) (e : ℕ) (A : Fin 2 → exponential_map_posdef 2) (ψ : monomial_map_structure 1) : Prop := equivariant_matrix e A ∧ ψ.d = f.d ∧ ∀ i, f.pull (A i) = bind₁ A (ψ.F i)
def depends_on_finitely_many_coords {κ : Type} [Field κ] (A B : Fin 2 → hermitian_complex_structure κ 2) : Prop := ¬ AlgebraicIndependent κ ![adjugate_matrix_from_b (A 0) (A 1), adjugate_matrix_from_b (B 0) (B 1)]
def matrix_entries_are_polynomials_of_bounded_degree (k : ℕ) (ι : Fin 3 → exponential_map_posdef 1) (A : Fin 2 → exponential_map_posdef 2) : Prop := ∃ (k' : ℕ) (a : Fin 2 → exponential_map_posdef 1), k' ≤ k ∧ a ≠ 0 ∧
  (∀ i, (a i).IsHomogeneous k') ∧ ∑ i, a i * bind₁ ι (A i) = 0
def variety_of_ideal (ι : Fin 3 → exponential_map_posdef 1) (A : exponential_map_posdef 2) : Set poly_q := {a | eval (scaled_y0 ι a.rep) A = 0}
def cone_data_approximation_admissibility (ι : Fin 3 → exponential_map_posdef 1) (t : affine_space_over_algebraic_closure_polynomial_degree_height_tower 1) : Prop := ¬ LinearIndependent dual_algebraic_closure_Q fun (s : Fin 2) (i : Fin 3) => eval t (pderiv s (ι i))
def primitive_prime_divisor (f : monomial_map_structure 2) (E : exponential_map_posdef 2) (L : ℕ) : Prop := Prime E ∧ complex_structure_matrix E ∧
  ∀ s t, s < t → t ≤ L → ∀ V, Prime V → E ∣ (f.pow s).pull V → ¬ E ∣ (f.pow t).pull V
def four_distinct_indices (β : ℕ) (E : Fin 4 → exponential_map_posdef 2) : Prop := (∀ i, Prime (E i) ∧ irreducible_bounded_degree β (E i)) ∧ ∀ i j, E i ∣ E j → i = j
def height_bounded_divisor_existence (f : monomial_map_structure 2) (J β : ℕ) (H : ℝ) : Prop := ∃ E V : Fin 4 → exponential_map_posdef 2, four_distinct_indices β E ∧
  ∀ i, irreducible_bounded_degree β (V i) ∧ poly_norm (V i) ≤ H ∧ E i ∣ (f.pow J).pull (V i)
def valuation_bound_coefficient_valuation_bound {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] (f : E291425.homogeneous_injective_system κ 2) (b n : ℕ) (q : hermitian_complex_structure Ω 2) : Prop :=
  complex_structure_matrix q ∧ ∀ i ≤ n, ∃ r, complex_structure_matrix r ∧ r.totalDegree ≤ b ∧ q ∣ height_chain_conjectures.approximation_germ_main.up Ω (f.pow i) r
structure approx_condition_A (E : Fin 4 → exponential_map_posdef 2) (e r : ℕ) (M : Fin (r + 3) → exponential_map_posdef 2) : Prop where
  mon : ∀ k, ∃ (c : dual_algebraic_closure_Q) (a : Fin 4 → ℕ), c ≠ 0 ∧ M k = C c * ∏ i, E i ^ a i
  hom : ∀ k, (M k).IsHomogeneous e
  sum : ∑ k, M k = 0
  ind : LinearIndependent dual_algebraic_closure_Q fun k : Fin (r + 2) => M k.succ
def computable_binary_composition_computable_function_closure_5 {r : ℕ} (M : Fin (r + 3) → exponential_map_posdef 2) : Fin 2 → exponential_map_posdef 2 := ![M 1, M 2]
def exists_measurable (A : Fin 2 → exponential_map_posdef 2) (G : exponential_map_posdef 2) : exponential_map_posdef 2 := (of fun i j : Fin 3 => pderiv j (![A 0, A 1, G] i)).det
def cross_product_pair_polynomial_degree_height_tower (A H : Fin 2 → exponential_map_posdef 2) : Fin 2 → exponential_map_posdef 2 := ![exists_measurable A (H 0) * H 1, exists_measurable A (H 1) * H 0]
def has_nontrivial_linear_combination (A : Fin 2 → exponential_map_posdef 2) (E : exponential_map_posdef 2) : Prop := ∃ c : Fin 2 → dual_algebraic_closure_Q, c ≠ 0 ∧ E ∣ ∑ i, c i • A i
def auxiliary_pair_conditions (A H : Fin 2 → exponential_map_posdef 2) : Prop := (∀ i, Prime (H i) ∧ complex_structure_matrix (H i) ∧ ¬ H i ∣ exists_measurable A (H i)) ∧ ¬ H 0 ∣ H 1

def ex (δ : ℕ) : ℕ := T (220 * δ) δ
structure flatness_data (δ n : ℕ) : Type 1 where
  K : Type
  [subfield_gen : Field K]
  [reduction_map_nonvanishing_coefficient : NumberField K]
  f : height_chain_conjectures.rigid_polynomial_system K δ
  σ : K →+* dual_algebraic_closure_Q
  (D J : ℕ)
  C : height_chain_conjectures.tower_data_height_chain_conjectures f σ n D (n * (finrank ℚ K * D) ^ ex δ) (3 * J)
  g : GL (Fin 3) dual_algebraic_closure_Q
  (U τ : ℝ)
  sigma_tendsto_at_top : n * D ^ ex δ ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : height_chain_conjectures.Flat f σ g U
  low : ∀ j ≤ 3 * J, height_chain_conjectures.main_arithmetic_geometry_results τ (C.X j)
  option_condition : ¬ ∃ g', height_chain_conjectures.Flat f σ g' (n * (D : ℝ) ^ ex δ * (τ + U / (δ : ℝ) ^ J))
attribute [instance] flatness_data.subfield_gen flatness_data.reduction_map_nonvanishing_coefficient
structure auxiliary_sequence_data (f : monomial_map_structure 2) (R : ℕ) where
  m : ℕ → ℕ
  ι : ℕ → Fin 3 → exponential_map_posdef 1
  q : ℕ → exponential_map_posdef 2
  φ : ℕ → monomial_map_structure 1
  pr : ∀ j, homogeneous_prime_annihilator (m j) (ι j) (q j)
  step : ∀ j < R, (φ j).d * m (j + 1) = f.d * m j ∧ (φ j).d ≤ f.d ^ 2 ∧
    ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (f.F i)
  ne : ∀ i ≤ R, ∀ j ≤ R, q i ∣ q j → i = j
structure main_construction_polynomial_degree_height_tower (f : monomial_map_structure 2) (n J : ℕ) extends auxiliary_sequence_data f (3 * J) where
  D : ℕ
  (U θ : ℝ)
  X : ℕ → Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower 1)
  sum_is_type_fn : cost_structure f U
  le : ∀ j ≤ 3 * J, m j ≤ D
  sigma_tendsto_at_top : n * D ^ ex f.d ≤ f.d ^ J
  pos : 1 ≤ θ
  gen : ∀ j ≤ 3 * J, height_chain_conjectures.field_data (n * D) (X j)
  maps : ∀ j < 3 * J, ∀ t ∈ X j, ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ c • (φ j).primrec_fst_of_tuple t ∈ X (j + 1)
  low : ∀ j ≤ 3 * J, ∀ t ∈ X j, weighted_sum_sieve_parameters_and_approximation t ≤ θ
  t1 : ∀ j ≤ 2 * J, ∀ (k : ℕ) V, irreducible_bounded_degree k V → poly_norm V ≤ k * U → ¬ q (j + J) ∣ V → ∀ t,
    eval (scaled_y0 (ι j) t) ((f.pow J).pull V) = 0 → weighted_sum_sieve_parameters_and_approximation t ≤ (k + 2) ^ 3 * θ
  t2 : ∀ i ≤ 2 * J, ∀ j ≤ 2 * J, i ≠ j → ∀ t, eval (scaled_y0 (ι j) t) (q i) = 0 → weighted_sum_sieve_parameters_and_approximation t ≤ θ
  bound_on_bind_one_pow_height_bound_parameters : ∀ j ≤ 2 * J, ∀ k ≤ J, ∀ t, cone_data_approximation_admissibility (fun i => bind₁ (ι j) ((f.pow k).F i)) t → weighted_sum_sieve_parameters_and_approximation t ≤ θ
  one : ∀ j ≤ 3 * J, ∀ (l k : ℕ) (G : exponential_map_posdef 2) (Z : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower 2)), 0 < l → irreducible_bounded_degree k G → k * f.d ^ l ≤ n → (∀ y ∈ Z, eval y G = 0) →
    (∀ y ∈ Z, ∀ c : dual_algebraic_closure_Q, c • y ∈ Z) → (∀ y, y ∈ Z ↔ (f.pow l).primrec_fst_of_tuple y ∈ Z) → {a : poly_q | scaled_y0 (ι j) a.rep ∈ Z}.Subsingleton
  fx : ∀ l e A ψ, 0 < l → T 40 (f.d + l + e) ≤ n → fixed_point_automorphism (f.pow l) e A ψ → ∀ j ≤ 3 * J, matrix_entries_are_polynomials_of_bounded_degree 0 (ι j) A
  option_condition : ∀ g, ¬ bounded_height_hom_structure f g (n * D * θ)
def main_construction_polynomial_degree_height_tower.adic_completion_fundamentals {f n J} (c : main_construction_polynomial_degree_height_tower f n J) (k : ℕ) (A : Fin 2 → exponential_map_posdef 2) (j : ℕ) : Prop :=
  height_chain_conjectures.exists_nonvanishing_homogeneous k (c.X j) fun t => weighted_sum_sieve_parameters_and_approximation (fun i => eval (scaled_y0 (c.ι j) t) (A i)) ≤ k * c.D * c.θ

def linear_dependence_dichotomy : Prop := ∀ (K : Type) [Field K] [NumberField K] (δ n D m l e : ℕ) (f : height_chain_conjectures.rigid_polynomial_system K δ) (σ : K →+* dual_algebraic_closure_Q) (C : height_chain_conjectures.sieve_parameter_conditions σ m)
  (X : Set (height_chain_conjectures.finsupp_zmod_p K 1)) (F : monomial_map_structure 2) A ψ, 2 ≤ δ → F.d = δ → (∀ i, F.F i = map σ (f.F i)) → m ≤ D →
  height_chain_conjectures.field_data (n * (finrank ℚ K * D) ^ 1100) X → (∀ t ∈ X, f.exterior_clifford_module_structure fun i => eval t (C.ι i)) → 0 < l → T 40 (δ + l + e) ≤ n →
  fixed_point_automorphism (F.pow l) e A ψ → matrix_entries_are_polynomials_of_bounded_degree 0 (fun i => map σ (C.ι i)) A
def real_span_of_B : Prop := ∀ δ n, 2 ≤ δ → T 30 δ ≤ n → ∀ d : flatness_data δ (n * n), ∃ f : monomial_map_structure 2, f.d = δ ∧ Nonempty (main_construction_polynomial_degree_height_tower f n d.J)
def bounded_height_difference : Prop := ∀ f R (c : auxiliary_sequence_data f R) j k, j + k ≤ R → (comp (fun i => c.φ (j + i)) k).d * c.m (j + k) = f.d ^ k * c.m j ∧
  ∃ a : dual_algebraic_closure_Q, a ≠ 0 ∧ ∀ i, (comp (fun i => c.φ (j + i)) k).pull (c.ι (j + k) i) = C a * bind₁ (c.ι j) ((f.pow k).F i)
def gaussian_kernel_properties : Prop := ∀ (F : monomial_map_structure 2) (Φ : monomial_map_structure 1) m ι q (ι' : Fin 3 → exponential_map_posdef 1) (a : dual_algebraic_closure_Q), homogeneous_prime_annihilator m ι q → a ≠ 0 →
  (∀ i, Φ.pull (ι' i) = C a * bind₁ ι (F.F i)) → (variety_of_ideal ι F.to_matrix).Subsingleton → Φ.d < 2 * m
def hilbert_irreducibility_degree3 : Prop := ∀ (κ : Type) [Field κ] (e : ℕ) (A B : Fin 3 → hermitian_complex_structure κ 2) (d : Fin 3 → ℕ), (∀ i, d i ≤ e ∧ B i ≠ 0 ∧
  (A i).IsHomogeneous (d i) ∧ (B i).IsHomogeneous (d i)) → ∃ R : MvPolynomial (Fin 3) κ, R ≠ 0 ∧ R.totalDegree ≤ T 2 e ∧
    aeval (fun i => adjugate_matrix_from_b (A i) (B i)) R = 0
def class_induction_statement : Prop := ∀ e d d' A B, d ≤ e → d' ≤ e → equivariant_matrix d A → equivariant_matrix d' B → ¬ depends_on_finitely_many_coords A B → ∃ G, irreducible_bounded_degree (T 4 e) G ∧
  ∀ m ι q k, homogeneous_prime_annihilator m ι q → ¬ q ∣ G → matrix_entries_are_polynomials_of_bounded_degree k ι A → matrix_entries_are_polynomials_of_bounded_degree k ι B → m ≤ T 4 e * k
def factorization_pullback_property : Prop := ∀ (f : monomial_map_structure 2) e P, 2 ≤ f.d → equivariant_matrix e P → LinearIndependent dual_algebraic_closure_Q P → depends_on_finitely_many_coords P (fun i => f.pull (P i)) →
  (∃ e' ≤ e, ∃ A ψ, fixed_point_automorphism f e' A ψ ∧ ∃ (ρ : monomial_map_structure 1) (h : exponential_map_posdef 2), ∀ i, P i = h * bind₁ A (ρ.F i)) ∧
    (Prime (P 0) → ∃ ψ, fixed_point_automorphism f e P ψ)
def transcendence_basis_extension_main : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (k₀ : Subfield k) (f : E291425.homogeneous_injective_system k 2) (e : ℕ)
  (P : Fin 2 → hermitian_complex_structure k 2) (Y : Set (Fin 3 → k)), height_chain_conjectures.frame_data_structures.algebraically_closed_in_subfield k₀ → 2 ≤ f.d → (∀ i, (P i).IsHomogeneous e) →
  ¬ depends_on_finitely_many_coords P (fun i => f.pull (P i)) → height_chain_conjectures.field_data (T 4 (e + f.d)) Y →
  (∀ y ∈ Y, ∀ i ≤ 2, ∃ a ∈ k₀, eval (f.primrec_fst_of_tuple^[i] y) (P 0) = a * eval (f.primrec_fst_of_tuple^[i] y) (P 1)) → height_chain_conjectures.frame_data_structures.reducible_to_good_system k₀ f.d f.F
def rational_core_bound : Prop := ∀ (f : monomial_map_structure 2) (H : ℝ), 2 ≤ f.d → 1 ≤ H → (∀ i α, weighted_sum_sieve_parameters_and_approximation ![1, (f.F i).coeff α] ≤ H) → bounded_height_hom_structure f 1 ((T 10 f.d : ℕ) * H)
def height_bound_evaluation_set : Prop := ∀ (f : monomial_map_structure 2) e P (Y : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower 2)) (H : ℝ), 2 ≤ f.d → 1 ≤ H → equivariant_matrix e P → ¬ depends_on_finitely_many_coords P (fun i => f.pull (P i)) →
  height_chain_conjectures.field_data (T 6 (e + f.d)) Y → (∀ y ∈ Y, ∀ i ≤ 2, weighted_sum_sieve_parameters_and_approximation (fun s => eval (f.primrec_fst_of_tuple^[i] y) (P s)) ≤ H) →
    ∃ g, bounded_height_hom_structure f g ((T 50 (e + f.d) : ℕ) * H)
def vanishing_sequence_bound : Prop := ∀ f n J (c : main_construction_polynomial_degree_height_tower f n J) l e P, 0 < l → T 40 (f.d + l + e) ≤ n → equivariant_matrix e P → LinearIndependent dual_algebraic_closure_Q P →
  depends_on_finitely_many_coords P (fun i => (f.pow l).pull (P i)) → ∀ j ≤ 3 * J, matrix_entries_are_polynomials_of_bounded_degree 0 (c.ι j) P
def bounded_degree_vanishing_implies_membership : Prop := ∀ f n J (c : main_construction_polynomial_degree_height_tower f n J) l e k P (S : Finset ℕ), 0 < l → T 60 (f.d + l + e + k) ≤ n → equivariant_matrix e P →
  LinearIndependent dual_algebraic_closure_Q P → T 10 (f.d + l + e) < ∑ j ∈ S, c.m j → (∀ j ∈ S, j + 2 * l ≤ 3 * J ∧ ∀ i ≤ 2, c.adic_completion_fundamentals k P (j + i * l)) →
    ∀ j ≤ 3 * J, matrix_entries_are_polynomials_of_bounded_degree 0 (c.ι j) P
def decomposition_bound_beta : Prop := ∀ β E, four_distinct_indices β E → ∃ e r M, e + r ≤ T 4 β ∧ approx_condition_A E e r M
def coefficient_bound_finite_type : Prop := ∀ (τ : Type) [Fintype τ] (N : ℕ) (G : τ → exponential_map_posdef 1) (H : ℝ), 0 ≤ H → (∀ k, G k ≠ 0 ∧ (G k).IsHomogeneous N ∧
  ∀ t, eval t (G k) = 0 → weighted_sum_sieve_parameters_and_approximation t ≤ H) → ∃ a : τ → dual_algebraic_closure_Q, (∀ k, a k ≠ 0 ∧ ∀ α, weighted_sum_sieve_parameters_and_approximation ![1, a k * (G k).coeff α] ≤ N * (H + 1)) ∧
    ∀ t, weighted_sum_sieve_parameters_and_approximation (fun k => a k * eval t (G k)) ≤ Fintype.card τ * N * (H + weighted_sum_sieve_parameters_and_approximation t + 1)
def evaluation_bound_linear_combination : Prop := ∀ E e r M (Y : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower 2)) (a : Fin (r + 3) → dual_algebraic_closure_Q) (H : ℝ), approx_condition_A E e r M → height_chain_conjectures.field_data e Y → 1 ≤ H → (∀ k, a k ≠ 0) →
  (∀ y ∈ Y, weighted_sum_sieve_parameters_and_approximation (fun k => a k * eval y (M k)) ≤ H) → ∀ y ∈ Y, weighted_sum_sieve_parameters_and_approximation (fun s => eval y (computable_binary_composition_computable_function_closure_5 M s)) ≤ (r + 5) ^ 3 * H
def germ_extension_valuation : Prop := ∀ b m ι q, homogeneous_prime_annihilator m ι q → iterated_power_tower_bounded_height_finiteness (T 20 b) 1 ≤ m → ∀ A, irreducible_bounded_degree b A →
  (∀ B, irreducible_bounded_degree b B → IsRelPrime A B → (variety_of_ideal ι A ∩ variety_of_ideal ι B).encard ≤ (8 * m : ℕ)) ∧
    (Squarefree A → {a : poly_q | singular_point_of_G (bind₁ ι A) a.rep}.encard ≤ (8 * m : ℕ))
def auxiliary_sequence_data.sequence_growth_condition {f R} (c : auxiliary_sequence_data f R) (L j₀ : ℕ) : Prop :=
  L ≤ j₀ ∧ j₀ + L ≤ R ∧ iterated_power_tower_bounded_height_finiteness (T 25 L) 1 ≤ c.m j₀ ∧ ∀ i ≤ L, c.m (j₀ + i) ≤ f.d * c.m j₀
structure filter_structure_properties {f R} (c : auxiliary_sequence_data f R) (j₀ w b u : ℕ) (N : ℕ → ℕ → Set poly_q → Prop) (φ : ℕ → poly_q → poly_q) : Prop where
  app : ∀ j < j₀ + w, ∀ a, ∃ x : dual_algebraic_closure_Q, scaled_y0 (c.ι (j + 1)) (φ j a).rep = x • f.primrec_fst_of_tuple (scaled_y0 (c.ι j) a.rep)
  mono : ∀ k k' j s s', k ≤ k' → s ⊆ s' → N k j s' → N k' j s
  union : ∀ k k' j s s', N k j s → N k' j s' → N (k + k') j (s ∪ s')
  pre : ∀ k, ∀ j < j₀ + w, ∀ s, N k (j + 1) s → N (f.d * k) j (φ j ⁻¹' s)
  mapped_sub : ∀ k, ∀ j < j₀ + w, ∀ s, N k j s → N (f.d * k) (j + 1) (φ j '' s)
  card : ∀ j < j₀ + w, j₀ ≤ j → N 1 (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ (c.φ j).d}
  inj : ∀ j < j₀ + w, ∀ a a', φ j a = φ j a' → (∃ x : dual_algebraic_closure_Q, scaled_y0 (c.ι j) a'.rep = x • scaled_y0 (c.ι j) a.rep) → a ∉ variety_of_ideal (c.ι j) f.to_matrix → a = a'
  pull : ∀ j < j₀ + w, j₀ ≤ j → ∃ s, N 1 j s ∧ ∀ A, complex_structure_matrix A → ∀ a ∉ s,
    (singular_point_of_G (bind₁ (c.ι j) (f.pull A)) a.rep ↔ singular_point_of_G (bind₁ (c.ι (j + 1)) A) (φ j a).rep)
  frobenius_composition : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A B, irreducible_bounded_degree b A → irreducible_bounded_degree b B → IsRelPrime A B → N 1 j (variety_of_ideal (c.ι j) A ∩ variety_of_ideal (c.ι j) B)
  sq : ∀ j ≤ j₀ + w, j₀ ≤ j → ∀ A, irreducible_bounded_degree b A → Squarefree ((f.pow u).pull A) → N 1 j {a | singular_point_of_G (bind₁ (c.ι j) A) a.rep}
def existence_filter_structure : Prop := ∀ f R (c : auxiliary_sequence_data f R) L j₀ w b ω, 2 ≤ f.d → c.sequence_growth_condition L j₀ → f.d + w + b + ω + 5 ≤ L →
  ∃ φ, filter_structure_properties c j₀ w b (ω + 5) (fun k j s => ω * s.encard ≤ (k * c.m j : ℕ)) φ
def p_adic_quotient_completion : Prop := ∀ f R (c : auxiliary_sequence_data f R) ω L j₀ j E, 2 ≤ f.d → T (200 * f.d) (f.d + ω) ≤ L → c.sequence_growth_condition L j₀ → j₀ ≤ j → j ≤ j₀ + 4 →
  primitive_prime_divisor f E L → E ∣ f.to_matrix → (c.m j : ℕ∞) < ω * (variety_of_ideal (c.ι j) E).encard → ∃ B, T 40 (B + f.d) ≤ L ∧ valuation_bound_coefficient_valuation_bound f B (T 40 (B + f.d)) E
def holomorphic_approximation : Prop := ∀ f R (c : auxiliary_sequence_data f R) j E, 2 ≤ f.d → j + 4 ≤ R → primitive_prime_divisor f E 4 → E ∣ f.to_matrix → T 30 f.d ≤ c.m j →
  (∀ i ≤ 4, (T 20 f.d : ℕ) * (variety_of_ideal (c.ι (j + i)) E).encard ≤ c.m (j + i)) →
    ∃ e ≤ T 10 f.d, ∃ P, equivariant_matrix e P ∧ LinearIndependent dual_algebraic_closure_Q P ∧ depends_on_finitely_many_coords P fun i => f.pull (P i)
def reduction_condition_transcendence_bounded_freeness : Prop := index_type_option fun κ Ω _ _ _ f => ∀ b (q : hermitian_complex_structure Ω 2), Prime q → valuation_bound_coefficient_valuation_bound f b (T 10 (b + f.d)) q →
  (∃ a ∈ eval_tuple q, Transcendental κ a) → divisibility_condition_construction_data f b q
def height_bound_from_degree_and_divisor : Prop := ∀ f (H : ℝ) B E J, cost_structure f H → primitive_prime_divisor f E (T 40 (B + f.d)) → valuation_bound_coefficient_valuation_bound f B (T 40 (B + f.d)) E →
  height_bounded_divisor_existence f J B ((T 50 (B + f.d) : ℕ) * H)
def height_bound_or_special_polynomial : Prop := ∀ f (H : ℝ) L J, cost_structure f H → 4 ≤ J → (∀ E, E ∣ f.to_matrix → ¬ primitive_prime_divisor f E L) →
  height_bounded_divisor_existence f J (T 5 (L + f.d)) ((T 32 (L + f.d) : ℕ) * H) ∨ ∃ G, irreducible_bounded_degree (T 3 f.d) G ∧ f.to_matrix ∣ G ∧ ∀ y, eval y G = 0 ↔ eval (f.primrec_fst_of_tuple y) G = 0
def pair_data_approximation_germ_main : Prop := ∀ f n J (c : main_construction_polynomial_degree_height_tower f n J) β j, f.d ≤ β → T 80 β ≤ n → j + 15 * β ≤ 2 * J → height_bounded_divisor_existence f J β (β * c.U) →
  T 20 β ≤ c.m j → False
def non_existence_of_special_element : Prop := ∀ f n J (c : main_construction_polynomial_degree_height_tower f n J) j₀, T (300 * f.d) f.d ≤ n → j₀ ≤ J → ¬ c.sequence_growth_condition (T (220 * f.d) f.d) j₀
def auxiliary_sequence_data.auxiliary_data_transcendence_bounded_freeness {f R} (c : auxiliary_sequence_data f R) (G : exponential_map_posdef 2) (i j : ℕ) : Prop := i ≠ j ∧ ∃ y, eval y (c.q i) = 0 ∧ eval y (c.q j) = 0 ∧ eval y G ≠ 0
def root_factorization_through_map : Prop := ∀ m (ι : Fin 3 → exponential_map_posdef 1) q (y : affine_space_over_algebraic_closure_polynomial_degree_height_tower 2), homogeneous_prime_annihilator m ι q → eval y q = 0 → ∃ t, scaled_y0 ι t = y
def discrete_subgroup_structural_decomposition : Prop := ∀ f n J (c : main_construction_polynomial_degree_height_tower f n J) (a : Fin 4 → ℕ) e r M j (S : Finset ℕ), approx_condition_A (c.q ∘ a) e r M → e ≤ n → (∀ i, a i ≤ 2 * J) →
  j ≤ 2 * J → e < S.card → (∀ i ∈ S, i ≤ 2 * J ∧ c.auxiliary_data_transcendence_bounded_freeness (∏ k, c.q (a k)) i j) →
    c.adic_completion_fundamentals (T 5 (e + r)) (computable_binary_composition_computable_function_closure_5 M) j ∧ ¬ ∀ i ≤ 3 * J, matrix_entries_are_polynomials_of_bounded_degree 0 (c.ι i) (computable_binary_composition_computable_function_closure_5 M)
def pair_existence_with_linear_dependence : Prop := ∀ f R (c : auxiliary_sequence_data f R) Q j₀ w G (S : Finset ℕ), f.d ≤ Q → T 40 Q ≤ w → j₀ + w ≤ R → irreducible_bounded_degree Q G → w ≤ Q * S.card →
  (∀ j ∈ S, j₀ ≤ j ∧ j < j₀ + w ∧ c.m j ≤ Q ∧ ¬ c.q j ∣ G ∧ {i | i ∈ S ∧ c.auxiliary_data_transcendence_bounded_freeness G i j}.ncard ≤ Q) →
  ∃ a ∈ S, ∃ a' ∈ S, ∃ l ≤ T 10 Q, 0 < l ∧ a ≠ a' ∧ c.m a = c.m a' ∧
    depends_on_finitely_many_coords ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def divisor_or_special_polynomial_dichotomy : Prop := ∀ (f : monomial_map_structure 2) e A ψ, fixed_point_automorphism f e A ψ → IsRelPrime (A 0) (A 1) → 0 < e → (∃ H, auxiliary_pair_conditions A H ∧ ∀ i, H i ∣ (f.pow 2).to_matrix) ∨
  ∃ H, irreducible_bounded_degree (3 * f.d) H ∧ (∀ y, eval y H = 0 ↔ eval (f.primrec_fst_of_tuple y) H = 0) ∧ ∀ k E, Prime E → E ∣ (f.pow k).to_matrix → E ∣ H ∨ has_nontrivial_linear_combination A E
def linear_independence_and_degree_bound : Prop := ∀ e A H, equivariant_matrix e A → auxiliary_pair_conditions A H → LinearIndependent dual_algebraic_closure_Q (cross_product_pair_polynomial_degree_height_tower A H) ∧ ¬ depends_on_finitely_many_coords A (cross_product_pair_polynomial_degree_height_tower A H) ∧
  equivariant_matrix (2 * e + (H 0).totalDegree + (H 1).totalDegree - 3) (cross_product_pair_polynomial_degree_height_tower A H)
def existence_of_polynomial_with_nondivisibility : Prop := ∀ f n J (c : main_construction_polynomial_degree_height_tower f n J) l a a' ψ H β, l ≤ J → a' ≤ 2 * J → a ≤ 2 * J → a ≠ a' → f.d ^ l + c.m a ≤ β →
  fixed_point_automorphism (f.pow l) (c.m a) ![c.q a, c.q a'] ψ → auxiliary_pair_conditions ![c.q a, c.q a'] H → (∀ i, H i ∣ (f.pow l).to_matrix) → ∃ G, irreducible_bounded_degree (T 4 β) G ∧
    ∀ j ≤ 2 * J, matrix_entries_are_polynomials_of_bounded_degree 0 (c.ι j) ![c.q a, c.q a'] → ¬ c.q j ∣ G → c.adic_completion_fundamentals (T 8 β) (cross_product_pair_polynomial_degree_height_tower ![c.q a, c.q a'] H) j
def complement_existence_property : Prop := ∀ f n J (c : main_construction_polynomial_degree_height_tower f n J) l a a' β, 0 < l → a ≤ 2 * J → a' ≤ 2 * J → a ≠ a' → c.m a = c.m a' →
  f.d + l + c.m a ≤ β → T 90 β ≤ n → ¬ depends_on_finitely_many_coords ![c.q a, c.q a'] fun i => (f.pow l).pull (![c.q a, c.q a'] i)
def sharp_bound_property : Prop := ∀ f n J (c : main_construction_polynomial_degree_height_tower f n J) b j₀, f.d ≤ b → T 120 b ≤ n → j₀ + T 60 b ≤ 2 * J → ∃ i ≤ T 60 b, b < c.m (j₀ + i)
def emptiness_for_large_parameter : Prop := ∀ δ, 2 ≤ δ → ∃ n ≤ iterated_power_tower_bounded_height_finiteness (T (220 * δ + 27) δ) 1, IsEmpty (flatness_data δ n)
def transcendence_basis_extension_prop : Prop := real_span_of_B → non_existence_of_special_element → sharp_bound_property → emptiness_for_large_parameter

end
end hilbert_function_degree_bounds.C
