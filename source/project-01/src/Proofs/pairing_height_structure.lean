import Proofs.injective_polynomial_tuple
import Proofs.algebraic_independence_heights
import Proofs.place_valuation_weight
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)

variable {N : ℕ}
instance reduction_map_nonvanishing_coefficient {ι : Type} [Fintype ι] (x : ι → dual_algebraic_closure_Q) : NumberField (IntermediateField.adjoin ℚ (Set.range x)) :=
  { to_finiteDimensional :=
      IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral }
def kigami_limit_function {ι : Type} [Fintype ι] (x : ι → dual_algebraic_closure_Q) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin ℚ (Set.range x))) / finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
def pair_height (u : dual_algebraic_closure_Q) : ℝ := kigami_limit_function ![u, 1]
def vector_height (a : Fin N → dual_algebraic_closure_Q) : ℝ := kigami_limit_function (cons_one_prefix a)
structure height_data_structure_algebraic_independence_heights_3 (E : IntermediateField ℚ dual_algebraic_closure_Q) (p₀ D : ℕ) (θ : ℝ) where
  X : Type
  v : X → AbsoluteValue dual_algebraic_closure_Q ℝ
  τ : X → dual_algebraic_closure_Q ≃+* dual_algebraic_closure_Q
  M : (X → ℝ) →ₗ[ℝ] ℝ
  nonarchimedean_valuation_sum_bound : ∀ x, IsNonarchimedean (v x)
  int : ∀ x (n : ℕ), 1 ≤ n → n ≤ p₀ → v x n = 1
  law : ∀ x a, τ x a ∈ E → v x a ≤ 1 → v x (τ x a - a) < 1
  distance_p1X_2L : ∀ x a, (minpoly ℚ a).natDegree ≤ D → v x a < 1 → v x a ≤ Real.exp (-1)
  bool_generator : ∀ x, ∃ ϖ, v x ϖ = Real.exp (-1)
  one : M 1 = 1
  pos : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) → 0 ≤ M f
  advance_and_pair : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) dual_algebraic_closure_Q) (f : X → ℝ), A.det ≠ 0 → (∃ C, ∀ x, |f x| ≤ C) →
    (∀ x, f x ≤ height_comparison_framework.codimension_irreducible_component_dimension_3 (v x) A) → θ * M f ≤ ∑ i, kigami_limit_function (A i) + r * Real.log r
def local_pairing_log (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (u u' : dual_algebraic_closure_Q) : ℝ :=
  Real.log (max 1 (Real.exp 1 * (v (u - u') / (max (v u) 1 * max (v u') 1))))
variable {E : IntermediateField ℚ dual_algebraic_closure_Q} {p₀ D : ℕ} {θ : ℝ}
def height_data_structure_algebraic_independence_heights_3.global_pairing (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) (a b : μ.X → dual_algebraic_closure_Q) : ℝ := μ.M fun x => local_pairing_log (μ.v x) (a x) (b x)
def height_data_structure_algebraic_independence_heights_3.weight_of_pair (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) (c : μ.X → dual_algebraic_closure_Q) (ψ : (Fin N → dual_algebraic_closure_Q) → dual_algebraic_closure_Q) (a b : Fin N → dual_algebraic_closure_Q) : ℝ :=
  μ.global_pairing (fun x => (μ.τ x).symm (c x * ψ (μ.τ x ∘ a))) fun x => c x * ψ b
def test_data (E : IntermediateField ℚ dual_algebraic_closure_Q) (T : ℕ) (ψ : (Fin N → dual_algebraic_closure_Q) → dual_algebraic_closure_Q) (B : poly_q N) : Prop := ∃ A : poly_q N, CompatibleResidueMapClass E A ∧ CompatibleResidueMapClass E B ∧
  A.totalDegree ≤ T ∧ B.totalDegree ≤ T ∧ ∀ y, eval y B ≠ 0 → ψ y = eval y A / eval y B
def approximation_existence_algebraic_independence_heights_3 {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ η : Fin N → Ω) (k : ℕ) (P : (Fin N → dual_algebraic_closure_Q) → (Fin N → dual_algebraic_closure_Q) → Prop) : Prop :=
  ∀ q : lie_adjoint_and_bilinear_forms N, q.totalDegree ≤ k → aeval (Sum.elim ξ η) q ≠ 0 → ∃ a b, P a b ∧
    witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b) ∧ eval (Sum.elim a b) q ≠ 0
def cost_structure (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (H : ℝ) (a : Fin N → dual_algebraic_closure_Q) : Prop := den Φ a ≠ 0 ∧ vector_height a ≤ H ∧ vector_height (H_det_one Φ a) ≤ H
def bounded_degree_condition_witness_weighted_valuation (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (U : ℝ) (a : Fin N → dual_algebraic_closure_Q) : Prop := den Φ a ≠ 0 ∧ vector_height a ≤ vector_height (H_det_one Φ a) + U
def commute_with_ring_hom (f : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (A : poly_q N) (m : ℕ) (y : Fin N → dual_algebraic_closure_Q) : dual_algebraic_closure_Q := eval y A / den f y ^ m
def separates_points_by_algebra_maps (f : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (n₀ : ℕ) {n : ℕ} (A : Fin n → poly_q N) (m : ℕ) : Prop := ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ,
  IsNonarchimedean v → (∀ j : ℕ, 1 ≤ j → j ≤ n₀ → v j = 1) → ∀ y y', den f y ≠ 0 → den f y' ≠ 0 → H_det_one f y = H_det_one f y' →
    (∀ i, ∃ u, v (commute_with_ring_hom f (A i) m y - u) < v u ∧ v (commute_with_ring_hom f (A i) m y' - u) < v u) → y = y'
def Lift {K : Type} [Field K] {e : ℕ} (σ : K →+* dual_algebraic_closure_Q) (f : homogeneous_injective_system K N e) (g : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) : Prop :=
  g.d = e ∧ ∀ i, g.F i = map σ (f.F i)

structure specialization_structure_main (L : Type) [Field L] [NumberField L] (p₀ : ℕ) where
  S : Finset (NumberField.FinitePlace L)
  p : NumberField.FinitePlace L → ℕ
  τ : NumberField.FinitePlace L → L ≃+* L
  prime : ∀ w ∈ S, (p w).Prime ∧ p₀ < p w ∧ w (p w : L) < 1
  law : ∀ w ∈ S, ∀ a, w (τ w a) = w a ∧ (w a ≤ 1 → w (τ w a - a) < 1)
def section_data {K : Type} [Field K] (σ σ' : K →+* dual_algebraic_closure_Q) (p₀ : ℕ) (θ : ℝ) : Prop := ∀ Y : Finset dual_algebraic_closure_Q,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* dual_algebraic_closure_Q) (s s' : K →+* L), j.comp s = σ ∧ j.comp s' = σ' ∧
    (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : specialization_structure_main L p₀, (∀ w ∈ Λ.S, ∀ a, Λ.τ w (s a) = s' a) ∧
      θ * finrank ℚ L ≤ ∑ w ∈ Λ.S, -Real.log (w (Λ.p w : L))

def cubic_height_bound : Prop := (∀ (L ι : Type) [Field L] [NumberField L] [Fintype ι] (j : L →+* dual_algebraic_closure_Q) (x : ι → L),
    kigami_limit_function (j ∘ x) = Height.logHeight x / finrank ℚ L) ∧
  (∀ N (a : Fin N → dual_algebraic_closure_Q), 0 ≤ vector_height a ∧ (∀ l, pair_height (a l) ≤ vector_height a) ∧ ∀ H : ℝ, (∀ l, pair_height (a l) ≤ H) → vector_height a ≤ N * H) ∧
  ∀ (ι : Type) (s : Finset ι) (u : dual_algebraic_closure_Q) (t : ι → dual_algebraic_closure_Q) (H : ℝ), pair_height u ≤ H → (∀ i ∈ s, pair_height (t i) ≤ H) →
    pair_height (∑ i ∈ s, (u - t i)) ≤ s.card * (2 * H + 2)
def connected_periodicity_implies_pi_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* dual_algebraic_closure_Q) (p₀ D : ℕ) (θ : ℝ)
  (E : IntermediateField ℚ dual_algebraic_closure_Q) [FiniteDimensional ℚ E], 0 < θ → 1 ≤ D → section_data σ σ' p₀ θ → ∃ μ : height_data_structure_algebraic_independence_heights_3 E p₀ D (θ / D), ∀ x a, μ.τ x (σ a) = σ' a
def approx_symmetry : Prop := ∀ (K : Type) [Field K] (p₀ : ℕ) (θ : ℝ) (σ σ' : K →+* dual_algebraic_closure_Q), section_data σ σ' p₀ θ → section_data σ' σ p₀ θ
def fixed_field_degree_bound : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ) (K₁ : IntermediateField ℚ K), 0 ≤ θ →
  (∀ σ σ' : K →+* dual_algebraic_closure_Q, section_data σ σ' p₀ θ → ∀ a ∈ K₁, σ a = σ' a) →
    log_discriminant_height_chain_conjectures K₁ ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)
def mu_valuation_properties : Prop := ∀ E p₀ D θ (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ), (∀ a b, μ.global_pairing a b = μ.global_pairing b a) ∧
  (∀ a b c, μ.global_pairing a c ≤ μ.global_pairing a b + μ.global_pairing b c) ∧ ∀ [FiniteDimensional ℚ E],
    finrank ℚ E ^ 2 ≤ D → ∀ u : μ.X → dual_algebraic_closure_Q, (∀ x, u x ∈ E) → μ.global_pairing (fun x => (μ.τ x).symm (u x)) u = 0
def vector_non_degeneracy_from_large_set : Prop := ∀ E p₀ D θ (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) [FiniteDimensional ℚ E] (M : ℕ), 0 < θ → 1 ≤ M →
  finrank ℚ E ≤ D → ∃ c : Fin (2 * M + 1) → μ.X → dual_algebraic_closure_Q, (∀ i x, c i x ∈ E) ∧ ∀ (J : Type) (s : Finset J) (u t : J → dual_algebraic_closure_Q)
    (H ε : ℝ), (∀ j ∈ s, u j ∈ E ∧ u j ≠ 0 ∧ pair_height (u j) ≤ H ∧ ∀ i, μ.global_pairing (fun x => c i x * u j) (fun x => c i x * t j) ≤ ε) →
    s.card * ((2 * M + 1) * ε + (2 * H + 4) / (θ * M)) < 1 → ∃ x, ∀ j ∈ s, μ.v x (t j - u j) < μ.v x (u j)
def log_determinant_comparison_inequality : Prop := ∀ N, ∃ c : ℕ, ∀ E p₀ D θ (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → dual_algebraic_closure_Q) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → period_lift_condition ξ → test_data E R ψ B → aeval η B ≠ 0 →
  approximation_existence_algebraic_independence_heights_3 ξ η (Φ.d ^ c) (fun a b => cost_structure Φ H a ∧ cost_structure Φ' H b ∧ μ.weight_of_pair cc ψ a b ≤ β₀) → ∃ q : lie_adjoint_and_bilinear_forms N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      cost_structure Φ H a → cost_structure Φ' H b → μ.weight_of_pair cc ψ a b ≤ β₀ + 1 / R
def pairwise_projection_bound : Prop := ∀ N, ∃ c : ℕ, ∀ (S : Set (lie_adjoint_and_bilinear_forms N)) (Φ Φ' : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → filtered_ring_structure_witt_verschiebung_filtration S R → Top S (Sum.elim ξ η) →
  period_lift_condition ξ → (∀ l, polynomial_data_structure dual_algebraic_closure_Q ξ (η l)) →
  approximation_existence_algebraic_independence_heights_3 ξ η (Φ.d ^ c) (fun a b => bounded_degree_condition_witness_weighted_valuation Φ U a ∧ bounded_degree_condition_witness_weighted_valuation Φ' U b ∧ vector_height (H_det_one Φ a) ≤ U ∧ ∀ l, pair_height (H_det_one Φ' b l) ≤ h₀) →
  ∃ q : lie_adjoint_and_bilinear_forms N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → bounded_degree_condition_witness_weighted_valuation Φ U a → bounded_degree_condition_witness_weighted_valuation Φ' U b →
      ∀ l, pair_height (H_det_one Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + vector_height (H_det_one Φ a))
def denominator_height_bound : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : homogeneous_injective_system K N e) (X Y : Set (finsupp_zmod_p K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y → field_data (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * vector_height a ≤ vector_height (H_det_one g a) + e ^ c * U
def polynomial_root_separation_bound_number_theoretic_transfer : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : homogeneous_injective_system K N e) (X Y : Set (finsupp_zmod_p K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y → field_data (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      separates_points_by_algebra_maps g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • cons_one_prefix a ∈ X → ∀ i,
        pair_height (commute_with_ring_hom g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U

def orbit_action {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (j : ℕ) (a : Fin N → Ω) (n : ℕ) : Fin N → Ω :=
  Nat.rec a (fun n b => H_det_one (f (j + n)) b) n
def density_condition_good_points_density {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (j n : ℕ) (a : Fin N → Ω) : Prop :=
  ∀ i < n, den (f (j + i)) (orbit_action f j a i) ≠ 0
structure parameter_conditions (N L W c₀ p₀ : ℕ) where
  (D : ℕ) (θ U : ℝ)
  E : IntermediateField ℚ dual_algebraic_closure_Q
  μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ
  fin : FiniteDimensional ℚ E
  (f f' : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N)
  Dg : (Fin N → dual_algebraic_closure_Q) → (Fin N → dual_algebraic_closure_Q) → Prop
  (n m : ℕ → ℕ)
  A : ∀ j, Fin (n j) → poly_q N
  finrank_conditions : finrank ℚ E ≤ W ∧ finrank ℚ E ^ 2 ≤ D
  hU : 1 ≤ U ∧ U ≤ θ * W ^ c₀
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2 ∧ (f' j).d = (f j).d ∧ ∀ i, CompatibleResidueMapClass E ((f' j).F i)
  cr : ∀ j < L, ∀ a, (den (f j) a ≠ 0 → W * vector_height a ≤ vector_height (H_det_one (f j) a) + U) ∧
    (den (f' j) a ≠ 0 → W * vector_height a ≤ vector_height (H_det_one (f' j) a) + U)
  local_ring_lift_condition : ∀ j < L, n j ≤ W ^ c₀ ∧ m j ≤ W ^ c₀ ∧ separates_points_by_algebra_maps (f' j) (W ^ c₀) (A j) (m j) ∧
    ∀ i, CompatibleResidueMapClass E (A j i) ∧ (A j i).totalDegree ≤ W ^ c₀
  dg : ∀ a b, Dg a b → density_condition_good_points_density f 0 L a ∧ density_condition_good_points_density f' 0 L b ∧ ∀ j ≤ L, vector_height (orbit_action f 0 a j) ≤ U ∧ vector_height (orbit_action f' 0 b j) ≤ U ∧
    (∀ l, orbit_action f 0 a j l ∈ E ∧ orbit_action f' 0 b j l ∈ E) ∧ (∀ x, μ.τ x ∘ orbit_action f 0 a j = orbit_action f' 0 b j) ∧
    (j < L → ∀ i, eval (orbit_action f' 0 b j) (A j i) ≠ 0 ∧ pair_height (commute_with_ring_hom (f' j) (A j i) (m j) (orbit_action f' 0 b j)) ≤ U)
def parametric_bounded_length : Prop := ∀ N c₀, ∃ L k : ℕ, ∀ W, k ≤ W → ∀ w : parameter_conditions N L W c₀ (W ^ k), ∃ (q q' : poly_q N) (G : Fin N → poly_q N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
def main_implication_chain_two_group_action_analytic_solution : Prop := ideal_dimension_formula → zilber_pink_proof → property_with_bound → bounded_nonvanishing_pair_for_split_system_algebraic_independence_heights_3_2 → filter_map_eval_ratio → cocycle_vanishing → unique_fixed_point_nearby → height_property_from_product_bound → extension_rank_statement → cubic_height_bound → mu_valuation_properties → vector_non_degeneracy_from_large_set → log_determinant_comparison_inequality → pairwise_projection_bound → parametric_bounded_length
def final_consequence_chain : Prop := cubic_height_bound → connected_periodicity_implies_pi_condition → approx_symmetry → fixed_field_degree_bound → denominator_height_bound → polynomial_root_separation_bound_number_theoretic_transfer → parametric_bounded_length → ∀ N, iterated_height_bound_statement N

end height_chain_conjectures.K
