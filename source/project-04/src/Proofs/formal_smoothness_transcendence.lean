import Proofs.wronskian_height_bounds
import Proofs.discriminant_height_main
import Proofs.tensor_decomposition_cover

noncomputable section

open Metric Set Topology Module bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation pigeonhole_large_coordinate valuation_dominance_condition_main_multivariable_approximation implicit_function_data_main_multivariable_approximation complex_analytic_data_condition eval_poly_at_point_lift_preservation_main_theorems ring_hom_from_pq map_polynomial_to_complex)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

variable (k) in
structure formally_smooth_data_structure (y : Fin d → K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) : Prop where
  mem : ∀ i, z i ∈ S ∧ z i ≠ 0
  span : ∀ w ∈ S, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
    KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)
  coprime : ∀ i, ∀ w ∈ S, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ S → w / z i ∈ S
  monomial : ∃ l, y l ≠ 0 ∧ (∀ j, y j / y l ∈ S) ∧ distance_p1X_2L (fun j => y j / y l) / ∏ i, z i ^ a i ∈ S ∧
    (∏ i, z i ^ a i) / distance_p1X_2L (fun j => y j / y l) ∈ S

def smooth_frame_structure (y : Fin d → K) (A : Subalgebra k K) (z : Fin n → K) (a : Fin n → ℕ) : Prop :=
  Algebra.FormallySmooth k A ∧ formally_smooth_data_structure k y A z a

def adjoin_inverse_eval (A : Subalgebra k K) (s : K) : Subalgebra k K := Algebra.adjoin k (insert s⁻¹ A)

variable (k) in
def ratio_field_of_valuation_conditions {M : ℕ} (w : Fin M → K) (s : K) : Subalgebra k K := Algebra.adjoin k (range fun i => w i / s)

def witness_determinant (D : Fin n → Derivation k K K) (z : Fin n → K) : K := (Matrix.of fun i j => D j (z i)).det

variable (k) in
structure covering_data_divisor_valuation_covering_data (y : Fin d → K) (n : ℕ) where
  M : ℕ
  N : ℕ
  w : Fin M → K
  o : Fin (n + 1) → Fin M
  s : Fin N → Fin M
  z : Fin N → Fin n → K
  a : Fin N → Fin n → ℕ
  D : Basis (Fin n) K (Derivation k K K)
  one : w (o 0) = 1
  basis : IsTranscendenceBasis k fun i : Fin n => w (o i.succ)
  dual : ∀ i j, D j (w (o i.succ)) = if i = j then 1 else 0
  ne : ∀ b, w (s b) ≠ 0
  top : IntermediateField.adjoin k (range w) = ⊤
  dom : ∀ i, valuation_dominance_condition_main_multivariable_approximation k (w ∘ o) (w i) ∧ valuation_dominance_condition_main_multivariable_approximation k (w ∘ s) (w i)
  invert_coordinate : ∀ b, smooth_frame_structure y (ratio_field_of_valuation_conditions k w (w (s b))) (z b) (a b)

namespace covering_data_divisor_valuation_covering_data
variable {y : Fin d → K} (A : covering_data_divisor_valuation_covering_data k y n)

def next_w (i : Fin n) : K := A.w (A.o i.succ)
def σ (b : Fin A.N) : K := A.w (A.s b)
def ring (b : Fin A.N) : Subalgebra k K := ratio_field_of_valuation_conditions k A.w (A.σ b)
def atom_2 (b : Fin A.N) : K := witness_determinant A.D (A.z b)
def cone_weight_ratio (b : Fin A.N) : K := A.atom_2 b / grid_point (A.a b) (A.z b)

def property_decomposition_potential_bounds_2 (c : ℕ) : Prop := (∀ O : ValuationSubring K, (∀ x : k, algebraMap k K x ∈ O) → ∃ b, ∀ x ∈ A.ring b, x ∈ O) ∧
  ∀ b, A.atom_2 b ≠ 0 ∧ IsTranscendenceBasis k (A.z b) ∧ IsFractionRing (A.ring b) K ∧ ∀ b',
    (∀ i, (A.σ b / A.σ b') ^ c * A.z b i ∈ A.ring b') ∧ (A.σ b / A.σ b') ^ c * (A.atom_2 b' / A.atom_2 b) ∈ A.ring b' ∧
      (A.σ b / A.σ b') ^ c * (A.cone_weight_ratio b / A.cone_weight_ratio b') ∈ A.ring b'

def tendsto_cubic_bound (R : Subalgebra k K) : Prop := (∀ i, A.w i ∈ R) ∧ (∀ i, y i ∈ R ∧ ∀ j, (y i - y j)⁻¹ ∈ R) ∧
  ∀ b, (A.σ b)⁻¹ ∈ R ∧ A.atom_2 b ∈ R ∧ (A.atom_2 b)⁻¹ ∈ R ∧ ∀ i, (A.z b i)⁻¹ ∈ R

end covering_data_divisor_valuation_covering_data

def axiom_jacobian_criterion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ),
  (∀ ξ : Fin n → K, IsTranscendenceBasis k ξ →
    ∃ D : Basis (Fin n) K (Derivation k K K), ∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧
  ∀ D : Basis (Fin n) K (Derivation k K K),
    (∀ (d : ℕ) (y : Fin d → K), Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
      ∃ b : Fin n → Fin d, IsTranscendenceBasis k (y ∘ b)) ∧
    (has_transcendence_basis k K n → ∀ z : Fin n → K, IsTranscendenceBasis k z ↔ witness_determinant D z ≠ 0) ∧
    ∀ D' : Basis (Fin n) K (Derivation k K K), ∃ c ≠ (0 : K), ∀ u, multiplicity_limsup D' u = c * multiplicity_limsup D u

def property_smooth_maximal : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (presentation_data_descent_data_frobenius_lifting k K) → has_transcendence_basis k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ Y : presentation_data_descent_data_frobenius_lifting k K, ∀ b,
    Algebra.FormallySmooth k (Y.invert_coordinate b) ∧ ∀ q : PrimeSpectrum (Y.invert_coordinate b), q.asIdeal.IsMaximal →
      ∃ (z : Fin n → K) (a : Fin n → ℕ), formally_smooth_data_structure k y (subalgebra_localization_denominators (Y.invert_coordinate b) q) z a

def property_localization : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (A : Subalgebra k K), ∀ s ∈ A, s ≠ 0 →
  (∀ x, x ∈ adjoin_inverse_eval A s ↔ ∃ e : ℕ, s ^ e * x ∈ A) ∧ (Algebra.FormallySmooth k A → Algebra.FormallySmooth k (adjoin_inverse_eval A s)) ∧
    ∀ (n d : ℕ) (y : Fin d → K) (z : Fin n → K) (a : Fin n → ℕ), formally_smooth_data_structure k y A z a → formally_smooth_data_structure k y (adjoin_inverse_eval A s) z a

def property_localization_existence : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K) (A : Subalgebra k K)
  (q : PrimeSpectrum A) (z : Fin n → K) (a : Fin n → ℕ), A.FG → formally_smooth_data_structure k y (subalgebra_localization_denominators A q) z a →
    ∃ s : A, s ∉ q.asIdeal ∧ formally_smooth_data_structure k y (adjoin_inverse_eval A s) z a

def property_discriminant_height_main_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K) (P : Subalgebra k K → Prop),
  (∀ b (q : PrimeSpectrum (Y.invert_coordinate b)), q.asIdeal.IsMaximal → ∃ s : Y.invert_coordinate b, s ∉ q.asIdeal ∧ P (adjoin_inverse_eval (Y.invert_coordinate b) s)) →
  ∃ (M N : ℕ) (w : Fin (M + 1) → K) (s : Fin N → Fin (M + 1)), w 0 = 1 ∧ IntermediateField.adjoin k (range w) = ⊤ ∧
    (∀ i, valuation_dominance_condition_main_multivariable_approximation k (w ∘ s) (w i)) ∧ ∀ b, w (s b) ≠ 0 ∧ P (ratio_field_of_valuation_conditions k w (w (s b)))

def property_existence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (presentation_data_descent_data_frobenius_lifting k K) → has_transcendence_basis k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → Nonempty (covering_data_divisor_valuation_covering_data k y n)

def property_discriminant_height_main_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (D : Basis (Fin n) K (Derivation k K K)) (z z' : Fin n → K)
  (a a' : Fin n → ℕ), Function.Injective y → formally_smooth_data_structure k y A z a → formally_smooth_data_structure k y A z' a' →
    witness_determinant D z ≠ 0 ∧ witness_determinant D z' / witness_determinant D z ∈ A ∧ witness_determinant D z' / grid_point a' z' / (witness_determinant D z / grid_point a z) ∈ A

def field_structure_main_convergence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : covering_data_divisor_valuation_covering_data k y n), Function.Injective y → ∃ c, A.property_decomposition_potential_bounds_2 c

def problem_existence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n M : ℕ) (A : Subalgebra k K)
  [IsFractionRing A K] (z : Fin n → K) (x : Fin M → K), Algebra.adjoin k (range (Sum.elim z x)) = A →
  Algebra.FormallySmooth k A → IsTranscendenceBasis k z → (∀ j, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
    KaehlerDifferential.D k K (x j) = ∑ i, c i • KaehlerDifferential.D k K (z i)) →
  ∃ (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (g : MvPolynomial (Fin n ⊕ Fin M) k),
    (∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0) ∧
    MvPolynomial.aeval (Sum.elim z x) g = 1 ∧
      ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f)

def growth_param_conditions : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (d r : ℕ) (y : Fin (d + 2) → K) (x : Fin r → K),
  y 1 = 1 → Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
    ∃ (s : K) (e : ℕ), s ≠ 0 ∧ ∀ i, valuation_dominance_condition_main_multivariable_approximation k (fun a => y a ^ e) (s * x i)

def valuation_separation_derivatives : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K) (S : Set K)
  (z : Fin n → K) (a : Fin n → ℕ) (D : Fin n → Derivation k K K) (O : ValuationSubring K), y 0 = 0 → formally_smooth_data_structure k y S z a →
  (∀ x ∈ S, x ∈ O) → ∃ u : Fin n → K, ((∀ i j, i ≠ j → O.valuation (y i - y j) = 1) → ∀ i, O.valuation (u i) = 1) ∧
    O.valuation (multiplicity_limsup D u) = O.valuation (witness_determinant D z / grid_point a z)

variable [Algebra k ℂ]

def complex_points_of_subalgebra (R : Subalgebra k K) : Type := R →ₐ[k] ℂ

open Classical in
def complex_points_of_subalgebra.val {R : Subalgebra k K} (s : K) (φ : complex_points_of_subalgebra R) : ℂ := if h : s ∈ R then (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ else 0

instance (R : Subalgebra k K) : TopologicalSpace (complex_points_of_subalgebra R) := .induced (fun φ s => φ.val s) Pi.topologicalSpace

def complex_points_of_subalgebra.to_int_finsupp {R : Subalgebra k K} {ι : Type} (s : ι → K) (φ : complex_points_of_subalgebra R) (i : ι) : ℂ := φ.val (s i)

def adjoin_with_inverted_polynomial (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) : Subalgebra k K :=
  Algebra.adjoin k (insert t (insert (MvPolynomial.aeval ξ Δ)⁻¹ (range ξ)))

def complex_points_with_data_bundle (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Ω : Set (complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ))) :
    structure_with_polynomial_data (complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ)) n := ⟨Ω, complex_points_of_subalgebra.to_int_finsupp ξ, MvPolynomial.map (algebraMap k ℂ) Δ⟩

section
variable {R : Subalgebra k K} (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n)

def derivations_stable_and_compatible (D : Fin n → Derivation k K K) : Prop := ∀ s ∈ R, ∀ j, D j s ∈ R ∧ ∀ O τ, U.local_section O τ → ∀ ζ ∈ O,
  fderiv ℂ (complex_points_of_subalgebra.val s ∘ τ) ζ (pigeonhole_large_coordinate j) = (τ ζ).val (D j s)

variable (R) in
def weak_weight_structure : Prop := ∀ (ι : Type) [Fintype ι] (g : ι → K) (f : K), (∀ i, g i ∈ R) → f ∈ R → valuation_dominance_condition_main_multivariable_approximation k g f →
  ∃ B : ℝ, ∀ φ : complex_points_of_subalgebra R, ‖φ.val f‖ ^ 2 ≤ B * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp g)

def galois_correspondence_structure : Prop := ∀ h, U.polynomial_growth_holomorphic h → (∃ φ ∈ U.Ω, h φ ≠ 0) → ∃ f ≠ (0 : K), ∀ (ι : Type) [Fintype ι] [Nonempty ι]
  (g : ι → K) (s : K) (B : ℝ), (∀ i, g i ∈ R) → s ∈ R → (∀ φ ∈ U.Ω, ‖h φ * φ.val s‖ ^ 2 ≤ B * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp g)) →
    valuation_dominance_condition_main_multivariable_approximation k g (f * s)

structure main_hypotheses_bundle_discriminant_height_main (ξ : Fin n → K) (D : Fin n → Derivation k K K) : Prop where
  fg : R.FG
  prime_homogeneous_ideal_from_evaluation : U.connected_branch_chart
  preconnected_zero_locus_dichotomy : IsClopen U.Ω
  proj : U.p = complex_points_of_subalgebra.to_int_finsupp ξ
  weakly_differentiable_of_norm_bounded : ∀ s ∈ R, U.polynomial_growth_holomorphic (complex_points_of_subalgebra.val s)
  derivations_stable : derivations_stable_and_compatible U D
  lift_growth_bounds_height_bound_implication_chain : weak_weight_structure R
  bounded_coefficient_condition : galois_correspondence_structure U

def covering_data_divisor_valuation_covering_data.action_2 {y : Fin d → K} (A : covering_data_divisor_valuation_covering_data k y n) (c : ℕ) (φ : complex_points_of_subalgebra R) : ℝ :=
  Real.log (squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp fun b => A.σ b ^ c * A.cone_weight_ratio b)) - c * U.α φ

def covering_data_divisor_valuation_covering_data.local_chart_compatibility {y : Fin d → K} (A : covering_data_divisor_valuation_covering_data k y n) (b : Fin A.N) (T : local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n) : Prop :=
  (∀ φ ∈ T.V.Ω, T.V.p φ = φ.to_int_finsupp (A.z b) ∧ T.J φ = φ.val (A.atom_2 b)) ∧ ∃ Φ : complex_vector_main_multivariable_approximation n → complex_points_of_subalgebra (A.ring b),
    ContinuousOn Φ (closedBall T.c (2 * T.r)) ∧ (∀ ζ ∈ closedBall T.c (2 * T.r), (Φ ζ).to_int_finsupp (A.z b) = ζ) ∧
      ∀ ζ ∈ T.base_preimage, ∀ s ∈ A.ring b, (T.ι ζ).val s = (Φ ζ).val s

end

def induction_on_property (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ},
    (Fin n → K) → K → MvPolynomial (Fin n) k → implicit_function_data_main_multivariable_approximation n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K) (t : K)
    (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n), complex_analytic_data_condition ξ t Δ Z → P ξ t Δ Z

def embedding_and_polynomial_approximation_discriminant_height_main_2 : Prop := induction_on_property fun {k _} _ _ _ _ {n} ξ t Δ Z =>
  IsEmbedding (fun φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) => (φ.to_int_finsupp ξ, φ.val t)) ∧
  range (fun φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ) => (φ.to_int_finsupp ξ, φ.val t)) = Z.cone_set ∧ MvPolynomial.aeval ξ Δ ≠ 0 ∧
  (∀ S : Polynomial (MvPolynomial (Fin n) k), eval_poly_at_point_lift_preservation_main_theorems ξ t S ∈ adjoin_with_inverted_polynomial ξ t Δ ∧
    ∀ φ : complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ), φ.val (eval_poly_at_point_lift_preservation_main_theorems ξ t S) = ring_hom_from_pq (map_polynomial_to_complex S) (φ.to_int_finsupp ξ, φ.val t)) ∧
  ∀ s ∈ adjoin_with_inverted_polynomial ξ t Δ, ∀ᶠ e : ℕ in Filter.atTop,
    ∃ S : Polynomial (MvPolynomial (Fin n) k), eval_poly_at_point_lift_preservation_main_theorems ξ t S = MvPolynomial.aeval ξ Δ ^ e * s

def is_full_rank_with_nonempty_solutions : Prop := induction_on_property fun ξ t Δ _ => (complex_points_with_data_bundle ξ t Δ univ).valid_branch_chart ∧
  Nonempty (complex_points_of_subalgebra (adjoin_with_inverted_polynomial ξ t Δ)) ∧ ∀ s ∈ adjoin_with_inverted_polynomial ξ t Δ, (complex_points_with_data_bundle ξ t Δ univ).polynomial_growth_holomorphic (complex_points_of_subalgebra.val s)

def derivations_dual_to_transcendence_basis : Prop := induction_on_property fun {k K} _ _ _ _ {n} ξ t Δ _ => ∀ D : Fin n → Derivation k K K,
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) → derivations_stable_and_compatible (complex_points_with_data_bundle ξ t Δ univ) D

def solution_set_is_vanishing : Prop := induction_on_property fun ξ t Δ _ => weak_weight_structure (adjoin_with_inverted_polynomial ξ t Δ)

def clopen_sets_satisfy_property : Prop := induction_on_property fun ξ t Δ _ => ∀ Ω, IsClopen Ω → galois_correspondence_structure (complex_points_with_data_bundle ξ t Δ Ω)

def existence_of_subalgebra_and_chart_discriminant_height_main : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (D : Fin n → Derivation k K K) (u : ι → K), Nonempty (presentation_data_descent_data_frobenius_lifting k K) → IsTranscendenceBasis k ξ →
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) →
    ∃ (R : Subalgebra k K) (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n), main_hypotheses_bundle_discriminant_height_main U ξ D ∧ ∀ i, u i ∈ R

def adjoin_is_closed_embedding_with_zero_set : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (A : Subalgebra k K) (x : ι → K),
  Algebra.adjoin k (range x) = A → IsClosedEmbedding (complex_points_of_subalgebra.to_int_finsupp x : complex_points_of_subalgebra A → ι → ℂ) ∧
    range (complex_points_of_subalgebra.to_int_finsupp x : complex_points_of_subalgebra A → ι → ℂ) = {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0}

def local_homeomorphism_from_transcendence_basis : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (z : Fin n → K) (a : Fin n → ℕ), A.FG → smooth_frame_structure y A z a →
    IsTranscendenceBasis k z → IsLocalHomeomorph (complex_points_of_subalgebra.to_int_finsupp z : complex_points_of_subalgebra A → complex_vector_main_multivariable_approximation n)

def compact_cover_by_local_sections : Prop := ∀ (n : ℕ) (E : Type) [TopologicalSpace E] (p : E → complex_vector_main_multivariable_approximation n) (Q : Set E),
  IsLocalHomeomorph p → IsCompact Q → ∃ (N : ℕ) (c : Fin N → complex_vector_main_multivariable_approximation n) (r : Fin N → ℝ) (Φ : Fin N → complex_vector_main_multivariable_approximation n → E),
    (∀ γ, 0 < r γ ∧ ContinuousOn (Φ γ) (closedBall (c γ) (2 * r γ)) ∧ ∀ ζ ∈ closedBall (c γ) (2 * r γ), p (Φ γ ζ) = ζ) ∧
      ∀ x ∈ Q, ∃ γ, p x ∈ ball (c γ) (r γ) ∧ Φ γ (p x) = x

def extension_with_nonvanishing_polynomial : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (A R : Subalgebra k K)
  [IsFractionRing A K] [Nonempty (complex_points_of_subalgebra R)] (z : Fin n → K), A ≤ R → R.FG → (∀ i, z i ∈ A) → IsTranscendenceBasis k z →
  ∃ (H : MvPolynomial (Fin n) ℂ) (e : complex_points_of_subalgebra A → complex_points_of_subalgebra R), H ≠ 0 ∧ ContinuousOn e {φ | MvPolynomial.eval (φ.to_int_finsupp z) H ≠ 0} ∧
    ∀ φ : complex_points_of_subalgebra A, MvPolynomial.eval (φ.to_int_finsupp z) H ≠ 0 → ∀ ψ : complex_points_of_subalgebra R, ψ = e φ ↔ ∀ s ∈ A, ψ.val s = φ.val s

def chart_refinement_with_valuation_condition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (R : Subalgebra k K)
  (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n) (ξ z : Fin n → K) (D : Fin n → Derivation k K K), main_hypotheses_bundle_discriminant_height_main U ξ D → (∀ i, z i ∈ R) →
  witness_determinant D z ≠ 0 → (witness_determinant D z)⁻¹ ∈ R → U.Indep (fun i => complex_points_of_subalgebra.val (z i)) 1 ∧ ∀ H : MvPolynomial (Fin n) ℂ, H ≠ 0 →
    ∃ V J, U.graded_automorphism V J ∧ V.Ω = {φ ∈ U.Ω | MvPolynomial.eval (φ.to_int_finsupp z) V.Δ ≠ 0} ∧
      (∀ ζ, MvPolynomial.eval ζ V.Δ ≠ 0 → MvPolynomial.eval ζ H ≠ 0) ∧
        ∀ φ ∈ V.Ω, V.p φ = φ.to_int_finsupp z ∧ J φ = φ.val (witness_determinant D z)

def induction_scheme_for_chart_properties (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {y : Fin (d + 2) → K}
    {R : Subalgebra k K}, covering_data_divisor_valuation_covering_data k y n → structure_with_polynomial_data (complex_points_of_subalgebra R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d c : ℕ) (y : Fin (d + 2) → K) (A : covering_data_divisor_valuation_covering_data k y n)
    (R : Subalgebra k K) (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n), Function.Injective y → y 0 = 0 → y 1 = 1 → A.property_decomposition_potential_bounds_2 c → A.tendsto_cubic_bound R →
      main_hypotheses_bundle_discriminant_height_main U A.next_w A.D → P A U c

def finite_decomposition_property_discriminant_height_main : Prop := induction_scheme_for_chart_properties fun A U _ => ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → local_data_structure_discriminant_height_main _ _),
  locally_factorable U T ∧ ∀ γ, A.local_chart_compatibility (b γ) (T γ)

def chart_compatibility_with_indexed_data : Prop := induction_scheme_for_chart_properties fun {_ _} _ _ _ _ {_ _ y _} A U c => U.is_admissible_tuple (complex_points_of_subalgebra.to_int_finsupp y) ∧
  ∀ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → local_data_structure_discriminant_height_main _ _), locally_factorable U T → (∀ γ, A.local_chart_compatibility (b γ) (T γ)) →
    good_data_structure_discriminant_height_main U (complex_points_of_subalgebra.to_int_finsupp y) (A.action_2 U c) T (fun γ => complex_points_of_subalgebra.val (A.σ (b γ))) (A.a ∘ b) c

def valuation_bound_from_chart_data : Prop := induction_scheme_for_chart_properties fun {k K} _ _ _ _ {_ _ y _} A U c => ∀ q : ℕ, 0 < q →
  U.algebraic_independence_bounding (A.action_2 U c - teichmuller_product (complex_points_of_subalgebra.to_int_finsupp y) + (q : ℝ)⁻¹ • U.α) → ∃ (e : ℕ) (f : K), 0 < e ∧ f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ j, ∃ i,
      O.valuation (y j ^ (e * q) * f) ≤ O.valuation (A.cone_weight_ratio b) ^ (e * q) * O.valuation (A.w (A.o i)) ^ e

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
