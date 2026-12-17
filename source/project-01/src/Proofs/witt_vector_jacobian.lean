module
public import Proofs.fast_growing_dependence_bounds
public import Proofs.witt_filtration_graded
public import Proofs.witt_vector_coefficients_5
public import Proofs.witt_vector_polynomials_4

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.bounded_pole_structure bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence bounded_height_framework_2.V.primcodable_structure
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.height_bound_implications.Core (row_index)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def witt_p_weight (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def good_bound_structure_ackermann_iterate_bounds_3 {ι S : Type} [CommRing S] (w : ℕ) (P : computable_with_exp_bound S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => witt_p_weight p m v.1.2) a

def index_var {ι S : Type} [CommRing S] (w : ℕ) (P : computable_with_exp_bound S fun _ : ι => m + 1) : computable_with_exp_bound S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => witt_p_weight p m v.1.2) w P

def linear_map_preserves_reduction {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (computable_with_exp_bound S fun _ : ι => m + 1) →ₐ[S] computable_with_exp_bound S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : valuation_ring_structure p ι S) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    computable_with_exp_bound S fun _ : ι => m + 1 := ev K _ (valuation_ring_structure.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) x + teichm_ller_lift p _ S) Q

def theta_algebraicity_bound_property {ι κ S : Type} [Fintype κ] [CommRing S] (x : valuation_ring_structure p ι S) (J : ι → κ → S)
    (x' : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop := ∀ v : tree_node_tree_pullback_submodule fun _ : ι => m + 1, good_bound_structure_ackermann_iterate_bounds_3 p m (witt_p_weight p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - linear_map_preserves_reduction p m J (X v))

def wit_poly_jacobian_solvability (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : valuation_ring_structure p ι S) (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', theta_algebraicity_bound_property p m x J x' ∧ ∀ f : local_chart_data_theta_series_lie_algebra K (m + 1) ι, ev K _ x f = 0 → good_bound_structure_ackermann_iterate_bounds_3 p m t (ev K _ x' f)

def det_ratio_def {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R] (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def wit_jacobian_span_condition (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E : ℕ, (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (det_ratio_def ρ)).coeff 0 ^ E * Q ∈ Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 θ})

def wit_teichmuller_approximation (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (D k : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k, ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : valuation_ring_structure p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) → (∀ l, row_index (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def has_int_sieve_bilinear_intersection_axioms_2 {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def wit_good_polynomial (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, iterated_power_tower_bounded_height_finiteness p a l ≤ (D + 1) * p ^ m) ∧ wit_jacobian_span_condition p m K ρ θ Q ∧
    ∀ e ε N, has_int_sieve_bilinear_intersection_axioms_2 p D W e ε N → wit_teichmuller_approximation p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def wit_counting_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
  x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => Finsupp.weight (weight_exponent p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      16 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def wit_pigeonhole_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p → 64 * s * H ≤ 2 ^ 2 ^ y →
  ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (weight_exponent p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (weight_exponent p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def wit_coefficient_interpolation : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → poly_ring_galois_valuation_descent (MvPolynomial (Fin s) K) s m, (∀ v, mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) (degree_weight_witt_verschiebung_filtration p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * degree_weight_witt_verschiebung_filtration p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : valuation_ring_structure p (Fin s) A) (v : Fin s × Fin m),
      (witt_eval_hom_witt_vector_polynomial_idioms p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * degree_weight_witt_verschiebung_filtration p v) * (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom (fun v' => (witt_eval_hom_witt_vector_polynomial_idioms p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def wit_good_polynomial_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ), 0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
    ∃ Q, wit_good_polynomial p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def wit_shift_jacobian_transfer : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S] [Algebra K S]
  [Fintype κ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι S) (J : ι → κ → S) (x' : valuation_ring_structure p ι (computable_with_exp_bound S fun _ : κ => m + 1)) (w : ℕ),
  good_bound_structure_ackermann_iterate_bounds_3 p m w (shift p m x Q) → theta_algebraicity_bound_property p m x J x' →
    good_bound_structure_ackermann_iterate_bounds_3 p m w (ev K _ x' Q) ∧ index_var p m w (ev K _ x' Q) = linear_map_preserves_reduction p m J (index_var p m w (shift p m x Q))

def wit_jacobian_composition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p] [Fintype ι] [Fintype κ]
  (x : valuation_ring_structure p ι S) (J : ι → κ → S), (theta_algebraicity_bound_property p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * teichm_ller_lift p (fun _ : κ => m + 1) S k) ∧
    ∀ x', theta_algebraicity_bound_property p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      theta_algebraicity_bound_property p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def wit_partial_lifting : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω] [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : valuation_ring_structure p ι Ω) (J : ι → κ → Ω),
  (∀ i ∉ T, row_index (m + 1) (eval x (ρ i)) 0) →
  jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', theta_algebraicity_bound_property p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m, good_bound_structure_ackermann_iterate_bounds_3 p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def weight_predicate_ideal : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : valuation_ring_structure p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, row_index (m + 1) (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) 0) →
  jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    wit_poly_jacobian_solvability p m K x J

def quotient_map_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι Ω) (J : ι → κ → Ω) (w : ℕ),
  good_bound_structure_ackermann_iterate_bounds_3 p m w (shift p m x Q) → wit_poly_jacobian_solvability p m K x J → ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), linear_map_preserves_reduction p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((index_var p m w (shift p m x Q)).map (algebraMap Ω Ω')) = linear_map_preserves_reduction p m ν ((index_var p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def support_weight_bound_shifted_number_field_approximation_and_witt_vectors_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) (x : valuation_ring_structure p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), wit_jacobian_span_condition p m K ρ θ Q → (∀ i, row_index (m + 1) (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) 0) →
  (witt_eval_hom_witt_vector_polynomial_idioms p K x (det_ratio_def ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) → good_bound_structure_ackermann_iterate_bounds_3 p m w (shift p m x Q) →
    ∀ I ∈ (linear_map_preserves_reduction p m (fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0) (index_var p m w (shift p m x Q))).support,
      θ * p ^ m ≤ ∑ k, iterated_power_tower_bounded_height_finiteness p I (.inr k)

def block_matrix_determinant_condition_matrix_quadratic_forms : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S] (P : computable_with_exp_bound S fun _ : Fin n => m + 1)
  (I : spanning_communicator_condition fun _ : Fin n => m + 1) (a : Fin n → Fin n → S), (∀ I' ∈ P.support, toLex (iterated_power_tower_bounded_height_finiteness p I') ≤ toLex (iterated_power_tower_bounded_height_finiteness p I)) →
  (∀ i j, j < i → a i j = 0) → (linear_map_preserves_reduction p m a P).coeff I = (∏ i, a i i ^ iterated_power_tower_bounded_height_finiteness p I i) * P.coeff I

def weighted_degree_ideal : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p] [Fintype ι]
  [Fintype μ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : spanning_communicator_condition fun _ : μ => m + 1),
  wit_teichmuller_approximation p m K Q D k e ε N → degree_2 p 1 I ≤ θ → ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
    ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : valuation_ring_structure p ι Ω) (u : WittVector p Ω) (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      good_bound_structure_ackermann_iterate_bounds_3 p m w (shift p m x Q) → Finsupp.weight (fun v => witt_p_weight p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (linear_map_preserves_reduction p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0)) (index_var p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _ (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev extended_variable_index (ι : Type) (r' r : ℕ) : Type := ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def sc_good_map_lattice {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω) (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a, ν l a * b' a + Sum.elim (fun _ => 0) c l

def teichmuller_lift_norm_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ Fin r))
  (x : valuation_ring_structure p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), wit_good_polynomial p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i) = 0) → (witt_eval_hom_witt_vector_polynomial_idioms p K x (det_ratio_def ρ)).coeff 0 ≠ 0 → (∀ l, (x l).coeff 0 ≠ 0) →
  (wit_poly_jacobian_solvability p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ), ev K _ (Sum.elim x ν) Q' ≠ 0 ∧
    ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), has_int_sieve_bilinear_intersection_axioms_2 p D W e ε N → ¬ (p : ℤ) ∣ e₀ →
      ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : extended_variable_index (σ ⊕ Fin r) r' r => m + 1) K 1 (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ),
        ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : valuation_ring_structure p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := valuation_ring_structure.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          sc_good_map_lattice (fun l k => algebraMap Ω Ω' (A l k)) (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def main_implication_chain_1_number_field_approximation_and_witt_vectors : Prop := (∀ (p : ℕ) [Fact p.Prime], combined_convergence_bounds p) → wit_counting_bound → wit_pigeonhole_existence
def main_implication_chain_2_number_field_approximation_and_witt_vectors : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], variable_substitution_properties p K ∧
  base_case_coefficient_bound_witt_coefficient_bounds p K ∧ witt_filtration_ideal_membership p K ∧ final_coefficient_bound p K) → wit_pigeonhole_existence → wit_coefficient_interpolation → wit_good_polynomial_existence
def implication_to_number_field_approximation_and_witt_vectors_2 : Prop := wit_jacobian_composition → wit_partial_lifting
def implication_to_number_field_approximation_and_witt_vectors_3 : Prop := wit_partial_lifting → weight_predicate_ideal
def implication_to_shifted_determinant_invariance : Prop := wit_jacobian_composition → wit_shift_jacobian_transfer → quotient_map_properties
def implication_to_support_weight_bound : Prop := wit_jacobian_composition → wit_shift_jacobian_transfer → wit_partial_lifting → support_weight_bound_shifted_number_field_approximation_and_witt_vectors_3
def implication_to_evaluation_identity : Prop := wit_jacobian_composition → wit_shift_jacobian_transfer → weighted_degree_ideal
def implication_to_main_elimination_number_field_approximation_and_witt_vectors_3 : Prop := quotient_map_properties → support_weight_bound_shifted_number_field_approximation_and_witt_vectors_3 → block_matrix_determinant_condition_matrix_quadratic_forms → weighted_degree_ideal → teichmuller_lift_norm_bounds

end bounded_height_framework_2.V.four_distinct_indices
