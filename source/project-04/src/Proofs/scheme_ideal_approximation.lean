import Proofs.multivariable_approximation
import Proofs.valuation_subring_cover
import Background.normalized_blowup_sequence

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties Filter CategoryTheory AlgebraicGeometry

namespace bounded_height_framework.main_multivariable_approximation

def finiteness_of_projective_variety : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def ideal_membership_implication : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : projective_scheme_data k) (n : ℕ), 0 < n →
  has_transcendence_basis k V.function_field_adjoin n → commutative_image_property {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.is_cone_point y} →
    property_v_valuation_subring_cover k V.function_field_adjoin n

def homogeneous_nonvanishing_implies_witness : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : projective_scheme_data k) (n e : ℕ)
  (G : MvPolynomial (Fin (V.M + 1)) k), 0 < n → has_transcendence_basis k V.function_field_adjoin n → G.IsHomogeneous e → G ∉ V.ideal →
    separated_set_condition {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.is_cone_point y} {y | aeval y G = 0} →
      property_v_valuation_subring_cover k V.function_field_adjoin n

def infinite_set_ideal_approximation_main_multivariable_approximation_2 : Prop := ∀ (F : Type) [Field F] (M : ℕ) (P : Set (Projectivization F (Fin (M + 1) → F))), P.Infinite →
  ∃ (V : projective_scheme_data F) (h : V.M = M) (n : ℕ) (Q : Set (Projectivization F (Fin (M + 1) → F))), 0 < n ∧
    has_transcendence_basis F V.function_field_adjoin n ∧ Q ⊆ P ∧ ∀ (g : MvPolynomial (Fin (M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ rename (Fin.cast (congrArg (· + 1) h.symm)) g ∈ V.ideal) ∧
        ({x ∈ Q | aeval x.rep g = 0}.Infinite → ∀ x ∈ Q, aeval x.rep g = 0) ∧ Q.Infinite

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def scheme_covering_condition (Y : presentation_data_descent_data_frobenius_lifting k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (ι : ∀ b, Spec (CommRingCat.of (Y.invert_coordinate b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X),
    (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.invert_coordinate b))) ∧
      Spec.map (CommRingCat.ofHom (Y.invert_coordinate b).val.toRingHom) ≫ ι b = η) ∧
    (∀ x : X, ∃ b q, (ι b).base q = x) ∧
    ∀ b c (q : PrimeSpectrum (Y.invert_coordinate b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.invert_coordinate b) ∉ q.asIdeal

def existence_of_scheme_covering_main_multivariable_approximation_3 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K),
  ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)), scheme_covering_condition Y f

def ideal_generation_property_main_multivariable_approximation : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (J : ∀ b, Ideal (Y.invert_coordinate b)), (∀ b c (a : Y.invert_coordinate b), a ∈ J b → ∃ (e : ℕ) (a' : Y.invert_coordinate c), a' ∈ J c ∧
    (a' : K) = a * (Y.x b / Y.x c) ^ e) → ∃ (R e : ℕ) (g : Fin R → K) (a : ∀ b, Fin R → Y.invert_coordinate b),
      ∀ b, (∀ l, (a b l : K) = g l / Y.x b ^ e) ∧ J b = Ideal.span (Set.range (a b))

def ideal_sheaf_pullback_property : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K) (X X' : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) (J : X.IdealSheafData), scheme_covering_condition Y f → ideal_sheaf_smooth_resolution.normalized_blowup π J →
    Nonempty X' → ∃ Y' : presentation_data_descent_data_frobenius_lifting k K, scheme_covering_condition Y' (π ≫ f)

def smooth_model_structure : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], Nonempty (presentation_data_descent_data_frobenius_lifting k K) →
  ∃ Y : presentation_data_descent_data_frobenius_lifting k K, ∀ b, Algebra.Smooth k (Y.invert_coordinate b)

def cone_membership_condition_main_multivariable_approximation [Algebra k ℂ] {N : ℕ} (x : Fin N → K) (S : Set (complex_vector_main_multivariable_approximation N)) : Prop := ∀ y, y ∈ S ↔ y ≠ 0 ∧
  ∀ (G : MvPolynomial (Fin N) k) (e : ℕ), G.IsHomogeneous e → aeval x G = 0 → aeval y G = 0

def cone_existence_for_smooth_main_multivariable_approximation_3 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : presentation_data_descent_data_frobenius_lifting k K),
  has_transcendence_basis k K n → (∀ b, Algebra.Smooth k (Y.invert_coordinate b)) → ∃ C : Cone (Y.M + 1) n, cone_membership_condition_main_multivariable_approximation (k := k) Y.x C.cone_set

def algebraic_elements_in_adjoin : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : projective_scheme_data k) (Y : presentation_data_descent_data_frobenius_lifting k V.function_field_adjoin)
  (S : Set (complex_vector_main_multivariable_approximation (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), cone_membership_condition_main_multivariable_approximation (k := k) Y.x S →
  G.IsHomogeneous g → G ∉ V.ideal → star_closed_conic_set_def {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.is_cone_point y} ∧
  ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
      aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
      (fun i => aeval y (a i)) ∈ insert 0 {y : complex_vector_main_multivariable_approximation (V.M + 1) | V.is_cone_point y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l

variable (k) in
def valuation_dominance_condition_main_multivariable_approximation {κ : Type} (g : κ → K) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)

variable (k) in
def bounded_degree_polynomial_family {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (E j : ℕ) (s : K) : Prop :=
  ∀ b, valuation_dominance_condition_main_multivariable_approximation k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) (s * x b ^ E)

def derivation_extension_main_multivariable_approximation {N : ℕ} (x : Fin N → K) (D : Fin n → Derivation k K K) : Fin (n + 1) → Fin N → K :=
  Fin.cons x fun j i => D j (x i)

def transcendence_basis_wronskian_condition {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin N) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, swap_properties (fun a α => algebraMap k K (l i a α)) x (derivation_extension_main_multivariable_approximation x D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, valuation_dominance_condition_main_multivariable_approximation k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * reindexed_matrix_det (derivation_extension_main_multivariable_approximation x D) α)

def matrix_shift_integrality : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ι] (n : ℕ)
  (z : ι → K) (a : ι), has_transcendence_basis k K n → z a ≠ 0 → IntermediateField.adjoin k (Set.range fun i => z i / z a) = ⊤ →
  ∃ ζ : Fin (n + 1) → K, (∀ i, ζ i ∈ Submodule.span k (Set.range z)) ∧ ζ 0 ≠ 0 ∧
    IsTranscendenceBasis k (fun i : Fin n => ζ i.succ / ζ 0) ∧ ∀ i, valuation_dominance_condition_main_multivariable_approximation k ζ (z i)

def existence_of_structured_transcendence_data : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : presentation_data_descent_data_frobenius_lifting k K),
  has_transcendence_basis k K n → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), transcendence_basis_wronskian_condition Y.x ξ D l ζ

def structured_data_implies : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ)
  (Y : presentation_data_descent_data_frobenius_lifting k K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), transcendence_basis_wronskian_condition Y.x ξ D l ζ →
    ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → bounded_degree_polynomial_family k Y.x ξ ((n + 2) * m) j s → property_v_valuation_subring_cover k K n

def bounded_linear_independence_degree : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : presentation_data_descent_data_frobenius_lifting k K)
  (ξ : Fin n → K), 0 < n → IsTranscendenceBasis k ξ → (∀ E, ∃ j s, s ≠ 0 ∧ bounded_degree_polynomial_family k Y.x ξ E j s) ∧
    ∃ C : ℕ, ∀ (E j i r : ℕ) (s : Fin r → K), (∀ t, bounded_degree_polynomial_family k Y.x ξ E j t → t = 0) → LinearIndependent k s →
      (∀ a, bounded_degree_polynomial_family k Y.x ξ E (j + i) (s a)) → r ≤ C * i * (j + i + 1) ^ (n - 1)

def eval_poly_at_point_lift_preservation_main_theorems (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) : K :=
  S.eval₂ (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

def irreducible_polynomial_characterization : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n j : ℕ) (ξ : Fin n → K) (w : K),
  AlgebraicIndependent k ξ → (valuation_dominance_condition_main_multivariable_approximation k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w ↔
    ∃ Q : Polynomial (MvPolynomial (Fin n) k), Q.Monic ∧ Irreducible Q ∧ eval_poly_at_point_lift_preservation_main_theorems ξ w Q = 0 ∧
      ∀ r, (Q.coeff r).totalDegree ≤ j * (Q.natDegree - r))

def map_polynomial_to_complex [Algebra k ℂ] (S : Polynomial (MvPolynomial (Fin n) k)) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  S.map (MvPolynomial.map (algebraMap k ℂ))

def complex_analytic_data_condition [Algebra k ℂ] (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) : Prop :=
  Z.discriminant_bound_polynomial_coefficient_height_bounds = map (algebraMap k ℂ) Δ ∧ (∃ P : Polynomial (MvPolynomial (Fin n) k), Z.eqn = map_polynomial_to_complex P ∧
    (∃ a b, a * P + b * P.derivative = Polynomial.C Δ) ∧ ∀ S, eval_poly_at_point_lift_preservation_main_theorems ξ t S = 0 ↔ P ∣ S) ∧
      ∀ s : K, ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k), h ≠ 0 ∧
        s * aeval ξ h = eval_poly_at_point_lift_preservation_main_theorems ξ t S

def orderability_in_high_dim : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (u : ι → K), Nonempty (presentation_data_descent_data_frobenius_lifting k K) → IsTranscendenceBasis k ξ →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n), complex_analytic_data_condition ξ t Δ Z ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), eval_poly_at_point_lift_preservation_main_theorems ξ t S = aeval ξ Δ * u i

def derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_3 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K)
  (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) (D : Derivation k K K) (j : Fin n) (s : K)
  (S S' : Polynomial (MvPolynomial (Fin n) k)), complex_analytic_data_condition ξ t Δ Z → (∀ i, D (ξ i) = if i = j then 1 else 0) →
    eval_poly_at_point_lift_preservation_main_theorems ξ t S = aeval ξ Δ * s → eval_poly_at_point_lift_preservation_main_theorems ξ t S' = aeval ξ Δ * D s → ∀ U τ, Z.local_section U τ → ∀ y ∈ U,
      fderiv ℂ (fun z => ring_hom_from_pq (map_polynomial_to_complex S) (z, τ z) / eval z Z.discriminant_bound_polynomial_coefficient_height_bounds) y (pigeonhole_large_coordinate j) =
        ring_hom_from_pq (map_polynomial_to_complex S') (y, τ y) / eval y Z.discriminant_bound_polynomial_coefficient_height_bounds

def bounded_ratio_of_polynomial_evaluations : Prop := ∀ (k K κ : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ] (n : ℕ)
  (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) (F : Polynomial (MvPolynomial (Fin n) k))
  (G : κ → Polynomial (MvPolynomial (Fin n) k)), complex_analytic_data_condition ξ t Δ Z →
    valuation_dominance_condition_main_multivariable_approximation k (fun j => eval_poly_at_point_lift_preservation_main_theorems ξ t (G j)) (eval_poly_at_point_lift_preservation_main_theorems ξ t F) →
      ∃ B : ℝ, ∀ p ∈ Z.cone_set, ‖ring_hom_from_pq (map_polynomial_to_complex F) p‖ ^ 2 ≤ B * squared_norm_sum_main_multivariable_approximation fun j => ring_hom_from_pq (map_polynomial_to_complex (G j)) p

def density_of_nonvanishing_homomorphisms_main_multivariable_approximation_3 : Prop := ∀ (k A ι : Type) [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι] (h : A) (a : ι → A) (z : A →ₐ[k] ℂ), h ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε

def linear_independence_from_norm_bound : Prop := ∀ (k K κ ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ]
  [Nonempty κ] [Fintype ι] (n : ℕ) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) (c : ι → ℂ)
  (F : ι → Polynomial (MvPolynomial (Fin n) k)) (G : κ → Polynomial (MvPolynomial (Fin n) k)) (B : ℝ),
  complex_analytic_data_condition ξ t Δ Z → LinearIndependent k c → (∀ p ∈ Z.cone_set, ‖∑ a, c a * ring_hom_from_pq (map_polynomial_to_complex (F a)) p‖ ^ 2 ≤
    B * squared_norm_sum_main_multivariable_approximation fun j => ring_hom_from_pq (map_polynomial_to_complex (G j)) p) → ∀ a, valuation_dominance_condition_main_multivariable_approximation k (fun j => eval_poly_at_point_lift_preservation_main_theorems ξ t (G j)) (eval_poly_at_point_lift_preservation_main_theorems ξ t (F a))

def solution_pair_condition [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Cone (M + 1) n} {Z : implicit_function_data_main_multivariable_approximation n} (u : cone_comparison_data C Z) : Prop := complex_analytic_data_condition ξ t Δ Z ∧ u.e = 1 ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num 0 i = map_polynomial_to_complex S ∧ eval_poly_at_point_lift_preservation_main_theorems ξ t S = aeval ξ Δ * x i

def nonvanishing_solution_existence : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : presentation_data_descent_data_frobenius_lifting k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), cone_membership_condition_main_multivariable_approximation (k := k) Y.x C.cone_set → transcendence_basis_wronskian_condition Y.x ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) (u : cone_comparison_data C Z), solution_pair_condition Y.x ξ t Δ u ∧
      ∀ p ∈ Z.cone_set, aeval (u.evaluation_2 p) h ≠ 0

def degree_bound_implication : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : presentation_data_descent_data_frobenius_lifting k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) (u : cone_comparison_data C Z)
  (m j : ℕ) (s : K) (δ : ℝ), cone_membership_condition_main_multivariable_approximation (k := k) Y.x C.cone_set → solution_pair_condition Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    s ≠ 0 → bounded_degree_polynomial_family k Y.x ξ ((n + 2) * m) j s →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.cone_set, eval p.1 h ≠ 0 → C.submeanish_property δ (u.evaluation_2 p)

def dual_extension_main_theorem : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Cone (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) (u : cone_comparison_data C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), solution_pair_condition x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.cone_set,
    ‖ring_hom_from_pq (S i) p‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) ^ E ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j) →
  ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, bounded_degree_polynomial_family k x ξ E j (s a)

def cone_aeval_nonvanishing_implication : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : presentation_data_descent_data_frobenius_lifting k K)
  (C : Cone (Y.M + 1) n) (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → has_transcendence_basis k K n → cone_membership_condition_main_multivariable_approximation (k := k) Y.x C.cone_set →
    aeval Y.x h ≠ 0 → (∀ y ∈ C.cone_set, aeval y h ≠ 0 → ∃ D, ∀ᶠ x in nhds y, C.derivative_bound x D) →
      property_v_valuation_subring_cover k K n

end bounded_height_framework.main_multivariable_approximation
