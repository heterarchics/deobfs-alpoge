import Proofs.valuation_height_reduction_2
import Proofs.computable_ideal_enumeration_3
import Proofs.bounded_coeff_dependence

noncomputable section

open MvPolynomial derivation_frame_existence derivation_frame_existence.primcodable_structure
open Filter hiding map

namespace ideal_saturation_main_theorems.E

section evaluation_continuity_factorization
variable {s N p : ℕ} {L J V ι : Type} [Field L] [Fintype J] [Fintype ι]

def closure_under_ops_analytic_closure_operations (Z : Set L) (b : ℕ) (q : MvPolynomial V L) : Prop := q.totalDegree ≤ b ∧ ∀ α, q.coeff α ∈ Z

def divisibility_condition_construction_data (Z : Set L) (b : ℕ) (H : J → exponential_map_posdef N L) (f : exponential_map_posdef N L) : Prop := ∃ q : J → exponential_map_posdef N L, (∀ j, closure_under_ops_analytic_closure_operations Z b (q j)) ∧ f = ∑ j, q j * H j

def extended_generator_family (c : ℕ) (G : J → exponential_map_posdef N L) : J ⊕ (Fin c → J) × (Fin c → Fin N) → exponential_map_posdef N L := Sum.elim G fun u => det_update_col_def G u.1 u.2

def zero_adjoined_range (y : ι → L) : Set L := insert 0 (Set.range y)

def build_triple (F : approximate_eigen_valuation s N L) (z : tree_node_tree_pullback_submodule s N → L) : exponential_map_posdef N L := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F

def valuation_ring_structure (G : J → exponential_map_posdef N L) (x : Fin N → L) : Prop := x ≠ 0 ∧ ∀ j, eval x (G j) = 0

def differential_relation_property (n a b e : ℕ) (G : J → exponential_map_posdef N L) : Prop := ∃ γ : atom_collection N n a L,
  (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) ∧ ∀ x, valuation_ring_structure G x → (∃ l S, eval x (γ l S) ≠ 0) ∧
    ∀ w : Fin (n + 1) → Fin N → L, (∀ i j, ∑ m, eval x (pderiv m (G j)) * w i m = 0) → ∀ l l' S S',
      x l' ^ e * (∏ t, (Matrix.of fun i j => w i (S' t j)).det) * eval x (γ l S) =
        x l ^ e * (∏ t, (Matrix.of fun i j => w i (S t j)).det) * eval x (γ l' S')

def nonvanishing_with_ideal_membership (c d e : ℕ) (G : J → exponential_map_posdef N L) : Prop := ∀ x, valuation_ring_structure G x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
  eval x (det_update_col_def G ι κ) ≠ 0 ∧ ∀ j, divisibility_condition_construction_data Set.univ (e + d)
    (Sum.elim (G ∘ ι) fun w : Fin e → Fin N => ∏ i, (X (w i) - C (x (w i)))) (G j)

def linear_independence_and_nullstellensatz (d e : ℕ) (G : J → exponential_map_posdef N L) : Prop := (∀ l : Fin N → L, (∀ x, valuation_ring_structure G x → ∑ i, l i * x i = 0) → l = 0) ∧
  (∀ g : Fin N → exponential_map_posdef N L, (∀ l, (g l).IsHomogeneous (e + 1)) →
    (∀ x, valuation_ring_structure G x → ∀ l l', x l' ^ e * eval x (g l) = x l ^ e * eval x (g l')) →
      ∃ f : Fin N → L, ∀ x, valuation_ring_structure G x → ∀ l, eval x (g l) = x l ^ e * ∑ i, f i * x i) ∧
  ∀ f : exponential_map_posdef N L, f.IsHomogeneous d → (∀ x, valuation_ring_structure G x → eval x f = 0) → divisibility_condition_construction_data Set.univ 0 G f

def approximation_sequence (n d a b e : ℕ) (G : Fin (s + 1) → exponential_map_posdef N L) : Prop := (0 < d ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧
  (∀ Y, matrix_differential_operator_ideal_saturation_main_theorems Y (matrix_determinant_polynomial_ideal_saturation_main_theorems G) = 0 → Y = 0) ∧ nonvanishing_with_ideal_membership (N - (n + 1)) d e G ∧ linear_independence_and_nullstellensatz d e G ∧
    ((∀ l, divisibility_condition_construction_data Set.univ e (extended_generator_family (N - (n + 1)) G) (X l ^ e)) → differential_relation_property n a b e G)

def coefficient_set_matrix_factorization (Z : Set L) (c e : ℕ) (F : approximate_eigen_valuation s N L) : Prop := (∀ α, F.coeff α ∈ Z) ∧ ∃ (z : Fin e → tree_node_tree_pullback_submodule s N → L)
  (m : Fin N × Fin N → Fin e → L), (∀ t, (∀ q, z t q ∈ Z) ∧ ∀ u, m u t ∈ Z) ∧
    (∀ (Y : Matrix (Fin N) (Fin N) L) u, ∑ t, m u t * eval (z t) (matrix_differential_operator_ideal_saturation_main_theorems Y F) = Y u.1 u.2) ∧
      ∀ l, divisibility_condition_construction_data Z e (extended_generator_family c fun t => build_triple F (z t)) (X l ^ e)

def gamma_degree_bound_with_ideal_conditions (Z : Set L) (n a b e e' : ℕ) (G : J → exponential_map_posdef N L) (γ : atom_collection N n a L) : Prop :=
  (∀ l S, (γ l S).IsHomogeneous (e' + a * (n + 1) + b) ∧ closure_under_ops_analytic_closure_operations Z e (γ l S)) ∧ ∀ l,
    (∃ h : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) → exponential_map_posdef N L,
      (∀ u, closure_under_ops_analytic_closure_operations Z e (h u) ∧ ∀ j, divisibility_condition_construction_data Z e (G ∘ u.1) (h u * G j)) ∧
        ∃ k ≤ e, divisibility_condition_construction_data Z e G (X l ^ k - ∑ u, h u * det_update_col_def G u.1 u.2)) ∧
    (∃ k ≤ e, divisibility_condition_construction_data Z e (Sum.elim G fun u : Fin N × _ => γ u.1 u.2) (X l ^ k)) ∧
    ∀ (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S', ∃ k ≤ e, divisibility_condition_construction_data Z e G (X l ^ k * rel e' γ (G ∘ ι) κ μ l₁ l₂ S S')

def spanning_communicator_condition (Z : Set L) (e : ℕ) (t : L) : Prop := ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ Z) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)

def exists_matrix_factorization_main_implication_chain_5 (Z : Set L) (e : ℕ) (G : J → exponential_map_posdef N L) : Prop := ∃ P P' : Matrix (Fin N) (Fin N) L, P * P' = 1 ∧
  ∀ i, (∀ j, eval (P i) (G j) = 0) ∧ ∀ j, spanning_communicator_condition Z e (P i j) ∧ spanning_communicator_condition Z e (P' i j)

def exists_nonzero_valuation_condition (n a b e : ℕ) (G : J → exponential_map_posdef N L) (y : ι → L) : Prop := ∃ u, u ≠ 0 ∧ primcodable_structure.Val e y u ∧
  (∃ e' ≤ e, ∃ γ, gamma_degree_bound_with_ideal_conditions {t | primcodable_structure.Val e y (u * t)} n a b e e' G γ) ∧ exists_matrix_factorization_main_implication_chain_5 {t | primcodable_structure.Val e y (u * t)} e G

def row_op_closed_property (e : ℕ) (F : approximate_eigen_valuation s N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ g g' : Matrix (Fin N) (Fin N) L, g * g' = 1 ∧
  (∀ i j, polynomial_data_structure e y (g i j)) ∧ ∀ α, polynomial_data_structure e τ ((matrix_substitution_polynomial g F).coeff α)

open Classical in
def inv_or_one (x : L) : L := if x = 0 then 1 else x⁻¹

open Classical in
def cond_one_or_id (t : Fin p → L) (x : L) : L := if t = 0 then 1 else x

def complex_interpolation_data_existence (E e : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ k ≤ e, ∃ q ≤ e, ∃ c ≤ e, ∃ m ≤ e, ∃ (f : Fin p → Fin k)
  (ξ : Fin k → L) (z : Fin q → L) (v : Fin q → Fin k → L) (t : Fin c → Fin q → Fin p → L) (π : (Fin m → Fin p) → L),
    primcodable_structure.independent_pair_structure E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, scaled_val_at_bound e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ scaled_val_at_bound e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ scaled_val_at_bound e y (z l) ∧ primcodable_structure.local_solution_data_group_action_analytic_solution e ξ (z l) (v l) ∧ ∀ h a, scaled_val_at_bound e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    auxiliary_structure_for_height_bound e (fun _ : Unit => (0 : L)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      inv_or_one (u.1.elim 1 τ * rel_prod_x π (t h ∘ u.2))) (fun _ _ => 0) ∧
    auxiliary_structure_for_height_bound e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => inv_or_one (u.1.elim 1 τ * rel_prod_x π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => cond_one_or_id (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

end evaluation_continuity_factorization

def homogeneous_ideal_nullstellensatz : Prop := ∀ (N r : ℕ) (k : Type) [Field k] [Infinite k] (I : Ideal (exponential_map_posdef N k)),
  (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (∀ l : Fin (r + 1) → exponential_map_posdef N k, (∀ i, (l i).IsHomogeneous 1) → ∃ R : exponential_map_posdef (r + 1) k, R ≠ 0 ∧ aeval l R ∈ I) →
    ∃ l : Fin r → exponential_map_posdef N k, (∀ i, (l i).IsHomogeneous 1) ∧
      ∀ (K : Type) [Field K] (φ : k →+* K) x, is_pull_family I φ x → ∃ i, eval₂ φ x (l i) ≠ 0

def integrality_with_independent_variables : Prop := ∀ (N c : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (ξ : Fin N → L)
  (κ : Fin c → Fin N) (G : Fin c → exponential_map_posdef N k) (σ : L), IntermediateField.adjoin k (Set.range ξ) = ⊤ →
  (∀ j, aeval ξ (G j) = 0) → (AlgebraicIndependent k fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Algebra.adjoin k (ξ '' (Set.range κ)ᶜ)) (ξ i)) → IsIntegral (Algebra.adjoin k (Set.range ξ)) σ →
    aeval ξ (det_update_col_def G id κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def forall_family_prop (Q : ∀ (N _n _a _b : ℕ) (k J : Type) [Field k] (_ : J → exponential_map_posdef N k), Prop) : Prop :=
  ∀ (N n d a b : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → exponential_map_posdef N k), (∀ j, (G j).IsHomogeneous d) →
    entropy_axioms_full n d a b (saturation_2 (gen G)) → Q N n a b k J G

def integrally_closed_adjoin : Prop := forall_family_prop fun N n _ _ k J _ G => ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (σ : L),
  IntermediateField.adjoin k (Set.range ξ) = ⊤ → (∀ f, aeval ξ f = 0 ↔ truncation_cone_approximation (gen G) f) →
  IsIntegral (Algebra.adjoin k (Set.range ξ)) σ → ∀ (ι : Fin (N - (n + 1)) → J) κ,
    aeval ξ (det_update_col_def G ι κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def bounded_by_iterate_transcendence_lift_instances : Prop := forall_family_prop fun N n a b _ _ _ G => ∀ e, (∀ l, X l ^ e ∈ gen (extended_generator_family (N - (n + 1)) G)) →
  ∃ γ, exists_good_kahler_form n a b e (gen G) γ

def induction_scheme_alg_closed (Q : ∀ (N _d : ℕ) (k J : Type) [Field k] [Fintype J] (_ : J → exponential_map_posdef N k), Prop) : Prop :=
  ∀ (N d : ℕ) (k J : Type) [Field k] [CharZero k] [IsAlgClosed k] [Fintype J] (G : J → exponential_map_posdef N k),
    (∀ j, (G j).IsHomogeneous d) → Q N d k J G

def nondegenerate_implies_isolated_zero : Prop := induction_scheme_alg_closed fun _ d _ _ _ _ G => ∀ c, strong_effective_nullstellensatz_c c G ↔ ∀ e, nonvanishing_with_ideal_membership c d e G

def span_characterization_alg_closed_main_implication_chain_5_2 : Prop := induction_scheme_alg_closed fun _ d k _ _ _ G => ∀ c, strong_effective_nullstellensatz_c c G → ((∀ e, linear_independence_and_nullstellensatz d e G) ↔ has_rational_expansion (gen G) ∧
  linear_generation_condition (saturation_2 (gen G)) ∧ ∀ f ∈ saturation_2 (gen G), f.IsHomogeneous d → f ∈ Submodule.span k (Set.range G))

def bounded_degree_equiv_alg_closed : Prop := induction_scheme_alg_closed fun N _ _ _ _ _ G => ∀ n a b e, n + 1 ≤ N → strong_effective_nullstellensatz_c (N - (n + 1)) G →
  (differential_relation_property n a b e G ↔ ∃ γ, exists_good_kahler_form n a b e (gen G) γ)

def complex_equivalence_condition : Prop := ∀ (s N n d a b : ℕ) (G : Fin (s + 1) → exponential_map_posdef N ℂ), (∀ j, (G j).IsHomogeneous d) →
  (good_polynomial_structure_ideal_saturation_main_theorems n d a b (matrix_determinant_polynomial_ideal_saturation_main_theorems G) ↔ ∀ e, approximation_sequence n d a b e G)

def homogeneous_generation_property_main_implication_chain_5 : Prop := prime_ideal_containment_set fun σ c => ∀ N ≤ σ, ∀ (k J : Type) [Field k] [Fintype J] (G : J → exponential_map_posdef N k) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j) ∧ d j ≤ σ) → (∀ (K : Type) [Field K] (φ : k →+* K) x, ¬ is_pull_family (gen G) φ x) →
    ∀ e ≥ c, ∀ f : exponential_map_posdef N k, f.IsHomogeneous e → f ∈ gen G

def valuation_ring_transfer_property : Prop := ∀ (s N c d e : ℕ) (K L : Type) [Field K] [Field L] (φ : K →+* L) (F : approximate_eigen_valuation s N K), support_bounded_by_degree_ideal_saturation_main_theorems d F →
  (∀ Z, coefficient_set_matrix_factorization Z c e F → coefficient_set_matrix_factorization (φ '' Z) c e (map φ F)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
    coefficient_set_matrix_factorization Z c e (map φ F) → ramification_condition_ramification_uniformization c d O F

def ring_injection_descent_property : Prop := ∀ (N n d a b e e' : ℕ) (A L J : Type) [CommRing A] [Field L] [Fintype J] (ι : A →+* L) (Z : Set L)
  (G : J → exponential_map_posdef N A), Function.Injective ι → Z ⊆ Set.range ι → (∀ j, (G j).IsHomogeneous d) →
  (exists_matrix_factorization_main_implication_chain_5 Z e (span_2 ι G) → has_rational_expansion (gen G)) ∧ ∀ γ, n + 1 ≤ N → gamma_degree_bound_with_ideal_conditions Z n a b e e' (span_2 ι G) γ →
    strong_effective_nullstellensatz_c (N - (n + 1)) G ∧ ∃ γ₀, (∀ l S, map ι (γ₀ l S) = γ l S) ∧ exists_good_kahler_form n a b e' (gen G) γ₀

def finite_set_approximation_property_main_implication_chain_5 : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → exponential_map_posdef N K), n + 1 ≤ N →
  homogeneous_effective_property n d a b G → ∃ (T : Set K) (e' : ℕ) (γ : atom_collection N n a K), T.Finite ∧ ∀ᶠ e in atTop, ∀ (L : Type) [Field L]
    (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → gamma_degree_bound_with_ideal_conditions Z n a b e e' (span_2 φ G) fun l S => map φ (γ l S)

end ideal_saturation_main_theorems.E
