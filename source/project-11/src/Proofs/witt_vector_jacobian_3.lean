import Proofs.fast_growing_dominance
import Proofs.weighted_euler_product
import Proofs.witt_poly_transfer
import Proofs.jacobian_witt_relations

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def weight_of_element (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def weighted_homogeneous_support_condition {ι S : Type} [CommRing S] (w : ℕ) (P : computable_with_exp_bound S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => weight_of_element p m v.1.2) a

def color_indicator {ι S : Type} [CommRing S] (w : ℕ) (P : computable_with_exp_bound S fun _ : ι => m + 1) : computable_with_exp_bound S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => weight_of_element p m v.1.2) w P

def linear_2 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (computable_with_exp_bound S fun _ : ι => m + 1) →ₐ[S] computable_with_exp_bound S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : witt_vector_family p ι S) (Q :
    number_field_height_closure.witt_polynomial_ring K (m + 1) ι) :
    computable_with_exp_bound S fun _ : ι => m + 1 := ev K _ (witt_vector_family.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) x + teichm_ller_lift p _ S) Q

def diophantine_height_bounds {ι κ S : Type} [Fintype κ] [CommRing S] (x : witt_vector_family p ι S) (J : ι → κ → S)
    (x' : witt_vector_family p ι (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
        ∀ v : tree_node_tree_pullback_submodule fun _ : ι => m + 1, weighted_homogeneous_support_condition p m (weight_of_element p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - linear_2 p m J (X v))

def witt_vector_jacobian_solvability (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : witt_vector_family p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', diophantine_height_bounds p m x J x' ∧ ∀ f : number_field_height_closure.witt_polynomial_ring K (m + 1) ι, ev K _ x f = 0
        →
        weighted_homogeneous_support_condition p m t (ev K _ x' f)

def jacobian_matrix_outside_set {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def jacobian_membership_condition (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : number_field_height_closure.witt_polynomial_ring K (m + 1) (σ
        ⊕ ν)) : Prop :=
  ∃ E : ℕ, (number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p
      (fun _ : σ ⊕ ν => m + 1) K) (jacobian_matrix_outside_set ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i =>
        number_field_height_closure.witt_eval_hom_number_field_height_closure p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 θ})

def teichmuller_lift_identity_witt_vector_approximation_2 (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : number_field_height_closure.witt_polynomial_ring K (m + 1) ι)
    (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : witt_vector_family p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, number_field_height_closure.witt_vector_prefix_eq (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def kappa_component_bounds {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def good_polynomial_condition_witt_vector_approximation_2 (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : number_field_height_closure.witt_polynomial_ring K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, level_weight p a l ≤ (D + 1) * p ^ m) ∧ jacobian_membership_condition p m K ρ θ Q ∧
    ∀ e ε N, kappa_component_bounds p D W e ε N → teichmuller_lift_identity_witt_vector_approximation_2 p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def restricted_weight_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
  0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * substitution_coefficient_estimates.weighted_sum_with_condition p (m := 2 ^ l) x
      (fun b => Finsupp.weight (number_field_height_closure.modified_weight p i) b +
          (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
          16 * substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True)

def counting_inequality_witt_vector_approximation_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
  64 * s * H ≤ 2 ^ 2 ^ y → ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p
          i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard
          <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (number_field_height_closure.secondary_exponent p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (number_field_height_closure.modified_weight p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def witt_vector_polynomial_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → number_field_height_closure.mv_polynomial_indexed (MvPolynomial (Fin s) K) s m, (∀ v, mv_polynomial_weight_bounded
      (number_field_height_closure.secondary_exponent p) (number_field_height_closure.secondary_exponent p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * number_field_height_closure.secondary_exponent p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : witt_vector_family p (Fin s) A) (v : Fin s × Fin m),
      (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (Matrix.of
          fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * number_field_height_closure.secondary_exponent p v) *
        (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def existence_of_Q_for_polynomial_system_witt_vector_approximation_2_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
    (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y → ∃ Q, good_polynomial_condition_witt_vector_approximation_2 p (2 ^ l) K ρ (l + 10 * g + 10)
        (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def shift_evaluation_compatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : number_field_height_closure.witt_polynomial_ring K (m + 1) ι) (x : witt_vector_family p ι S) (J : ι → κ → S)
      (x' : witt_vector_family p ι (computable_with_exp_bound S fun _ : κ => m + 1)) (w : ℕ),
  weighted_homogeneous_support_condition p m w (shift p m x Q) → diophantine_height_bounds p m x J x' →
    weighted_homogeneous_support_condition p m w (ev K _ x' Q) ∧ color_indicator p m w (ev K _ x' Q) = linear_2 p m J (color_indicator p m w (shift p m x Q))

def teichmuller_lift_property_witt_vector_approximation_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : witt_vector_family p ι S) (J : ι → κ → S), (diophantine_height_bounds p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * teichm_ller_lift p (fun _ : κ => m + 1) S k) ∧
    ∀ x', diophantine_height_bounds p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      diophantine_height_bounds p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def vanishing_outside_finset_lift : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : witt_vector_family p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, number_field_height_closure.witt_vector_prefix_eq (m + 1) (eval x (ρ i)) 0) →
  jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', diophantine_height_bounds p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        weighted_homogeneous_support_condition p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def weight_predicate_ideal : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : witt_vector_family p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, number_field_height_closure.witt_vector_prefix_eq (m + 1) (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (ρ i)) 0) →
  jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    witt_vector_jacobian_solvability p m K x J

def quotient_map_properties : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : number_field_height_closure.witt_polynomial_ring K (m + 1) ι) (x : witt_vector_family
      p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  weighted_homogeneous_support_condition p m w (shift p m x Q) → witt_vector_jacobian_solvability p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), linear_2 p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((color_indicator p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          linear_2 p m ν ((color_indicator p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def support_bound_with_theta : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : number_field_height_closure.witt_polynomial_ring K (m + 1) (σ ⊕ ν)) (x
      : witt_vector_family p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), jacobian_membership_condition p m K ρ θ Q →
      (∀ i, number_field_height_closure.witt_vector_prefix_eq (m + 1) (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (ρ i)) 0) →
  (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (jacobian_matrix_outside_set ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
    weighted_homogeneous_support_condition p m w (shift p m x Q) → ∀ I ∈ (linear_2 p m (fun l => Sum.elim (v l) fun k => if l =
      .inr k then c k else 0) (color_indicator p m w (shift p m x Q))).support, θ * p ^ m ≤ ∑ k,
          level_weight p I (.inr k)

def triangular_matrix_determinant_coefficient_witt_vector_approximation_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : computable_with_exp_bound S fun _ : Fin n => m + 1)
  (I : grid_index_type fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (level_weight p I') ≤ toLex (level_weight p I)) →
  (∀ i j, j < i → a i j = 0) → (linear_2 p m a P).coeff I = (∏ i, a i i ^ level_weight p I i) * P.coeff I

def weighted_degree_ideal : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : number_field_height_closure.witt_polynomial_ring K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : grid_index_type
      fun _ : μ => m + 1),
  teichmuller_lift_identity_witt_vector_approximation_2 p m K Q D k e ε N → field_extension_degree p 1 I ≤ θ →
    ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
        ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : witt_vector_family p ι Ω) (u : WittVector p Ω)
            (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      weighted_homogeneous_support_condition p m w (shift p m x Q) → Finsupp.weight (fun v => weight_of_element p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (linear_2 p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
          (color_indicator p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev index_type_for_evaluation (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def sc_good_map_lattice {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l

def teichmuller_lift_norm_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : number_field_height_closure.witt_polynomial_ring K (m + 1) (σ ⊕
      Fin r))
  (x : witt_vector_family p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), good_polynomial_condition_witt_vector_approximation_2 p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (ρ i) = 0) → (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (jacobian_matrix_outside_set ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (witt_vector_jacobian_solvability p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (number_field_height_closure.witt_eval_hom_number_field_height_closure p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
    ev K _ (Sum.elim x ν) Q' ≠ 0 ∧ ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), kappa_component_bounds p D W e ε N →
      ¬ (p : ℤ) ∣ e₀ → ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_for_evaluation (σ ⊕ Fin r) r' r => m + 1) K 1
        (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ), ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω']
            [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : witt_vector_family p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := witt_vector_family.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          sc_good_map_lattice (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def existence_of_good_measure (p : ℕ) [Fact p.Prime] : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p →
  ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
    substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
    substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
    ∀ (i : Fin s) (y : ℕ),
      2 ^ (y / 2) * substitution_coefficient_estimates.weighted_sum_with_condition p (m := 2 ^ l) x
          (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (number_field_height_closure.modified_weight p i) b) ≤
        4 * substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
      2 ^ y * substitution_coefficient_estimates.weighted_sum_with_condition p (m := 2 ^ l) x
          (fun b => Finsupp.weight (number_field_height_closure.modified_weight p i) b + y * p ^ 2 ^ l <
            l * p ^ 2 ^ l) ≤
        2 * substitution_coefficient_estimates.weighted_sum_with_condition p (s := s) (m := 2 ^ l) x (fun _ => True)

def witt_vector_frobenius_compatibility (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : Prop :=
  ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : number_field_height_closure.mv_polynomial_indexed R s m),
    (∀ N, mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) N Q →
        mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) N (number_field_height_closure.frobenius_lift_algebra_endomorphism p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (number_field_height_closure.frobenius_lift_algebra_endomorphism p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (number_field_height_closure.frobenius_lift_algebra_endomorphism p R m e i₀ Q) =
          eval₂ f (fun v => ((number_field_height_closure.witt_vector_from_head_and_tail p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else number_field_height_closure.witt_vector_from_head_and_tail p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q

def main_implication_chain_1_number_field_approximation_and_witt_vectors : Prop := (∀ (p : ℕ) [Fact p.Prime], existence_of_good_measure p) → restricted_weight_bound → counting_inequality_witt_vector_approximation_2
def conditional_main_implication_witt_vector_approximation_2 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  witt_vector_frobenius_compatibility p K ∧ number_field_height_closure.base_submodule_relation p K ∧ number_field_height_closure.inductive_submodule_relation p K ∧
      number_field_height_closure.general_submodule_relation p K) → counting_inequality_witt_vector_approximation_2 →
  witt_vector_polynomial_approximation → existence_of_Q_for_polynomial_system_witt_vector_approximation_2_2
def implication_to_number_field_approximation_and_witt_vectors_2 : Prop := teichmuller_lift_property_witt_vector_approximation_2 → vanishing_outside_finset_lift
def implication_to_number_field_approximation_and_witt_vectors_3 : Prop := vanishing_outside_finset_lift → weight_predicate_ideal
def implication_to_shifted_determinant_invariance : Prop := teichmuller_lift_property_witt_vector_approximation_2 → shift_evaluation_compatibility → quotient_map_properties
def implication_to_support_weight_bound : Prop := teichmuller_lift_property_witt_vector_approximation_2 → shift_evaluation_compatibility → vanishing_outside_finset_lift → support_bound_with_theta
def implication_to_evaluation_identity : Prop := teichmuller_lift_property_witt_vector_approximation_2 → shift_evaluation_compatibility → weighted_degree_ideal
def conditional_prop_chain : Prop := quotient_map_properties → support_bound_with_theta → triangular_matrix_determinant_coefficient_witt_vector_approximation_2 → weighted_degree_ideal →
    teichmuller_lift_norm_bounds

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
