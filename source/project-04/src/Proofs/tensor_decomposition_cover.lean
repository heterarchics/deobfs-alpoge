import Proofs.potential_envelope_approximation
import Proofs.homogeneous_poly_finiteness

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties Filter CategoryTheory AlgebraicGeometry

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def bounded_evaluation_condition_cone_bound_implication_chain (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def tensor_decomposition_cone_bound_implication_chain (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : tensor_exterior_power k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (bounded_evaluation_condition_cone_bound_implication_chain g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => kaehler_differential_wedge k p (z a e) : tensor_exterior_power k K p m)

def good_decomposition_property (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := has_transcendence_basis k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → tensor_exterior_power k K n m), is_proportional_family k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → tensor_decomposition_cone_bound_implication_chain g d x O (ω i)

def homogeneous_nonvanishing_implies_witness : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (n s d e : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (G : MvPolynomial (Fin (Y.M + 1)) k), 0 < n →
  has_transcendence_basis k K n → (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → G.IsHomogeneous e → aeval Y.x G ≠ 0 →
  separated_set_condition {y : complex_vector_main_multivariable_approximation (Y.M + 1) | schneider_transcendence_height.specialization_property_schneider_transcendence_height Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0} →
    good_decomposition_property g d Y.x n

def finite_exceptional_set_from_witness_cone_bound_implication_chain_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → good_decomposition_property g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | schneider_transcendence_height.specialization_property_schneider_transcendence_height Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → bounded_evaluation_condition_cone_bound_implication_chain g d y.rep O}.Finite

def finite_projective_set_with_constraints_cone_bound_implication_chain_3 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N s d : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)) (g : Fin s → MvPolynomial (Fin N) k), (⊤ : IntermediateField ℚ k).FG →
  (∀ f ∈ G ∪ H, ∃ e, f.IsHomogeneous e) → (∀ l, (g l).IsHomogeneous d) →
  separated_set_condition {y : complex_vector_main_multivariable_approximation N | y ≠ 0 ∧ (∀ f ∈ G, aeval y f = 0) ∧ ∃ l, aeval y (g l) ≠ 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F] (T : Finset F),
    {x : Projectivization F (Fin N → F) | (∀ f ∈ G, aeval x.rep f = 0) ∧ (∃ h ∈ H, aeval x.rep h ≠ 0) ∧
      ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → bounded_evaluation_condition_cone_bound_implication_chain g d x.rep O}.Finite

def exists_smooth_quasi_compact_integral_scheme : Prop := ∃ R : ideal_sheaf_smooth_resolution.stratification_class.{0}, ideal_sheaf_smooth_resolution.resolution_axiom_A R

def has_log_norm_bound : Prop := ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
  [Smooth f] [QuasiCompact f] [IsIntegral X] (J : X.IdealSheafData), J ≠ ⊥ → ∃ t : ideal_sheaf_smooth_resolution.blowup_sequence X,
    Nonempty t.top ∧ Smooth (t.top_stratum_inclusion ≫ f) ∧ ideal_sheaf_smooth_resolution.locally_principal_ideal (J.comap t.top_stratum_inclusion) ∧
      ideal_sheaf_smooth_resolution.is_regular_embedding (ideal_sheaf_smooth_resolution.vanishing_ideal_pullback t.top_stratum_inclusion J.support)

def chart_cover_condition (Y : presentation_data_descent_data_frobenius_lifting k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) :
    Prop := ∃ ι : ∀ b, Spec (CommRingCat.of (Y.invert_coordinate b)) ⟶ X,
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.invert_coordinate b))) ∧
    Spec.map (CommRingCat.ofHom (Y.invert_coordinate b).val.toRingHom) ≫ ι b = η) ∧ (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.invert_coordinate b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.invert_coordinate b) ∉ q.asIdeal

def refinement_of_chart_cover : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K) (X : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) (t : ideal_sheaf_smooth_resolution.blowup_sequence X), chart_cover_condition Y f η →
    Nonempty t.top → ∃ (Y' : presentation_data_descent_data_frobenius_lifting k K) (η' : Spec (CommRingCat.of K) ⟶ t.top), chart_cover_condition Y' (t.top_stratum_inclusion ≫ f) η' ∧
      η' ≫ t.top_stratum_inclusion = η ∧ ∀ b', ∃ b, Y.invert_coordinate b ≤ Y'.invert_coordinate b'

def smooth_transcendence_witness (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ) : Prop := ∀ b,
  Algebra.Smooth k (Y.invert_coordinate b) ∧ ∃ b₀, Y₀.invert_coordinate b₀ ≤ Y.invert_coordinate b ∧ ∀ q : PrimeSpectrum (Y.invert_coordinate b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.germ_image_set b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.germ_image_set b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.germ_image_set b q → w / z i ∈ Y.germ_image_set b q) ∧
      (∀ w ∈ Y.germ_image_set b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.germ_image_set b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.germ_image_set b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.germ_image_set b q

def subalgebra_stability_under_derivations : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ : presentation_data_descent_data_frobenius_lifting k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), has_transcendence_basis k K n → (∀ l, (g l).IsHomogeneous d) →
    (∃ l, aeval Y₀.x (g l) ≠ 0) → ∃ Y, smooth_transcendence_witness Y₀ Y g d n

def uniform_submodule_generation : Prop := ∀ (k K W : Type) [Field k] [Field K] [Algebra k K] [AddCommGroup W] [Module K W]
  (Y : presentation_data_descent_data_frobenius_lifting k K) (M : ∀ b, Submodule (Y.invert_coordinate b) W), (∀ b, (M b).FG) →
  (∀ b c, ∀ w ∈ M b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ M c) → ∃ (R e : ℕ) (ν : Fin R → W),
    ∀ b, M b = Submodule.span (Y.invert_coordinate b) (Set.range fun i => (Y.x b ^ e)⁻¹ • ν i)

def valuation_bound_from_chart_data : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K) (s d e : ℕ)
  (g : Fin s → K) (w : K), (∀ b, w / Y.x b ^ (d + e) ∈ Submodule.span (Y.invert_coordinate b) (Set.range fun l => g l / Y.x b ^ d)) →
    ∀ᶠ t : ℕ in atTop, ∀ b, ∃ A : Fin s → MvPolynomial (Fin (Y.M + 1)) k, (∀ l, (A l).IsHomogeneous (e + t)) ∧
      Y.x b ^ t * w = ∑ l, aeval Y.x (A l) * g l

def derivation_lift_condition [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (C : Pair (M + 1) n)
    (ω : Fin C.P → Derivation k K K →ₗ[K] K) (ε : Fin C.P → K) : Prop := cone_membership_condition_main_multivariable_approximation (k := k) x C.cone_set ∧
  ∃ (σ : Fin C.R → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (θ : Fin C.R → Fin C.P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin C.P → MvPolynomial (Fin (M + 1)) k), (∀ i l, C.field i l = map (algebraMap k ℂ) (σ i l)) ∧
    (∀ i a, C.value i a = map (algebraMap k ℂ) (θ i a)) ∧ (∀ a, C.euler a = map (algebraMap k ℂ) (u a) ∧ ε a = aeval x (u a)) ∧
      ∀ D : Derivation k K K, ∃ c : Fin C.R → K, (∀ l, ∑ i, c i * aeval x (σ i l) = D (x l)) ∧
        ∀ a, ∑ i, c i * aeval x (θ i a) = ω a D

def cons_derivations_and_epsilon {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (D : Fin n → Derivation k K K) :
    Fin (n + 1) → Fin P → K := Fin.cons ε fun j a => ω a (D j)

def linear_independence_and_valuation_bound (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n r : ℕ) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) : Prop :=
  (∀ D : Fin n → Derivation k K K, LinearIndependent K D → ∃ α, reindexed_matrix_det (cons_derivations_and_epsilon ω ε D) α ≠ 0) ∧
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∀ b, (∀ i, Y.x i / Y.x b ∈ O) → ∃ z : Fin n → K,
    (∀ i, z i ≠ 0 ∧ (bounded_evaluation_condition_cone_bound_implication_chain g d Y₀.x O → O.valuation (z i) = 1)) ∧ ∀ α, ∃ c ∈ O, ∀ D : Fin n → Derivation k K K,
      reindexed_matrix_det (cons_derivations_and_epsilon ω ε D) α = c * Y.x b ^ r * schneider_transcendence_height.det_ratio_def D z

def main_combinatorial_geometric_existence_cone_bound_implication_chain_2 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), has_transcendence_basis k K n → (∀ l, (g l).IsHomogeneous d) → smooth_transcendence_witness Y₀ Y g d n →
  ∃ (C : Pair (Y.M + 1) n) (ω : _) (ε : _), derivation_lift_condition Y.x C ω ε ∧ linear_independence_and_valuation_bound Y₀ Y g d n ((n + 1) * (C.k + 1)) ω ε ∧
    ∀ y ∈ C.nondegenerate_locus, ∃ (a : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ) (c : K),
      (∀ i, (a i).IsHomogeneous e ∧ aeval Y.x (a i) = c * Y₀.x i) ∧ (fun i => aeval y (a i)) ≠ 0 ∧
        ∃ l, aeval (fun i => aeval y (a i)) (g l) ≠ 0

def transcendence_basis_wronskian_condition {P : ℕ} (x : Fin N → K) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (ξ : Fin n → K)
    (D : Fin n → Derivation k K K) (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin P) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, swap_properties (fun a α => algebraMap k K (l i a α)) x (cons_derivations_and_epsilon ω ε D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, valuation_dominance_condition_main_multivariable_approximation k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * reindexed_matrix_det (cons_derivations_and_epsilon ω ε D) α)

def main_existence_statement_cone_bound_implication_chain : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K)
  (n s d r P : ℕ) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K),
  has_transcendence_basis k K n → linear_independence_and_valuation_bound Y₀ Y g d n r ω ε → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
    transcendence_basis_wronskian_condition Y.x ω ε ξ D l ζ ∧ ∀ (m j : ℕ) (w : K), j < m → w ≠ 0 → bounded_degree_polynomial_family k Y.x ξ ((r + 1) * m) j w →
      good_decomposition_property g d Y₀.x n

def solution_pair_condition [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Pair (M + 1) n} {Z : implicit_function_data_main_multivariable_approximation n} (u : cone_comparison_data C Z) : Prop := complex_analytic_data_condition ξ t Δ Z ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num i = map_polynomial_to_complex S ∧ eval_poly_at_point_lift_preservation_main_theorems ξ t S = aeval ξ Δ * x i

def nonvanishing_solution_existence : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : presentation_data_descent_data_frobenius_lifting k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), derivation_lift_condition Y.x C ω ε → transcendence_basis_wronskian_condition Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) (u : cone_comparison_data C Z), solution_pair_condition Y.x ξ t Δ u ∧
      ∀ p ∈ Z.cone_set, aeval (Z.ratio_def u.num 1 p) h ≠ 0

def degree_bound_implication : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : presentation_data_descent_data_frobenius_lifting k K)
  (C : Pair (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) (u : cone_comparison_data C Z)
  (m j : ℕ) (w : K) (δ : ℝ), cone_membership_condition_main_multivariable_approximation (k := k) Y.x C.cone_set → solution_pair_condition Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    w ≠ 0 → bounded_degree_polynomial_family k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.cone_set, eval p.1 h ≠ 0 → C.submeanish_property δ (Z.ratio_def u.num 1 p)

def dual_extension_main_theorem : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Pair (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : implicit_function_data_main_multivariable_approximation n) (u : cone_comparison_data C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), solution_pair_condition x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.cone_set,
    ‖ring_hom_from_pq (S i) p‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def u.num 1 p) ^ E ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j) →
  ∃ w : Fin r → K, LinearIndependent k w ∧ ∀ a, bounded_degree_polynomial_family k x ξ E j (w a)

def order_degree_growth_property : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : presentation_data_descent_data_frobenius_lifting k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → derivation_lift_condition Y.x C ω ε → transcendence_basis_wronskian_condition Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    (∀ y ∈ C.nondegenerate_locus, aeval y h ≠ 0 → ∃ B, ∀ᶠ x in nhds y, C.derivative_bound x B) →
      ∃ (m j : ℕ) (w : K), j < m ∧ w ≠ 0 ∧ bounded_degree_polynomial_family k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
