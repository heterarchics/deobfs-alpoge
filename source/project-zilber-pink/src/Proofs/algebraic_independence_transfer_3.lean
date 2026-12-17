import Proofs.exponential_decay_covering
import Proofs.analytic_chart_polynomial_data
import Proofs.valuation_height_bounds_3
import Proofs.valuation_integral_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology Metric
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties IC monic_bounded_coeff_condition)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.N (section_retraction_structure monotone_predicate_le)
open scoped IntermediateField

abbrev gamma_existence_2 {n : ℕ} (l : ℕ) (A : sq_matrix n ℤ) : sq_matrix n (ZMod l) := A.map Int.cast
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)
def is_admissible_algebraic_number (ζ : ℂ) : Prop := IsIntegral ℤ ζ ∧ C.ζ 3 ∈ ℚ⟮ζ⟯
structure AuxiliaryDataStructure (ζ : ℂ) (m l Y : ℕ) where
  k : ℕ
  j : ℕ
  G : Subgroup (Equiv.Perm (Fin k))
  red : G →* sq_matrix D.n (ZMod l)
  ι : D.tag_of 3 →* G
  b : vec_2 D.n ℝ → Fin m × Fin k → ℂ
  card : k ≤ Y ∧ Nat.card G ≤ Y
  jet_implies : ∀ a, (fun x => b x a) ∈ D.tempered_analytic_functions
  tag_of : ∀ γ, red (ι γ) = gamma_existence_2 l γ.1.1
  co_exp_ad_eq_xi : ∀ γ, ∀ x ∈ D.X, ∀ a ω i,
    b (multiplicative_action_instance γ.1 x) (a, (ι γ).1 ω) * C.θ 3 x i ^ j = b x (a, ω) * C.θ 3 (multiplicative_action_instance γ.1 x) i ^ j
  p_adic_main_theorem : ∀ σ x x' u, σ ζ = ζ → C.is_Galois_equivariant_pair σ x x' u → ∃ g : G, red g = gamma_existence_2 l (u l) ∧ ∀ i a ω,
    σ (b x (a, ω) / C.θ 3 x i ^ j) = b x' (a, g.1 ω) / C.θ 3 x' i ^ j
  small : ∀ i, ∃ p, monic_bounded_coeff_condition p Y ∧ ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (proportional_entries_from (C.θ 3) i x)) (b x a / C.θ 3 x i ^ j) = 0
  sep : ∀ x ∈ D.X, ∀ ω ω', (∀ a, b x (a, ω) = b x (a, ω')) → ω = ω'
variable {C}
def AuxiliaryDataStructure.U {ζ m l Y} (Λ : AuxiliaryDataStructure C ζ m l Y) (c₀ : Fin (C.r 3)) (x : vec_2 D.n ℝ) (a : Fin m × Fin Λ.k) : ℂ := Λ.b x a / C.θ 3 x c₀ ^ Λ.j
def AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness {ζ m l Y} (Λ : AuxiliaryDataStructure C ζ m l Y) {F : Type} (g : Λ.G) (U : Fin m × Fin Λ.k → F) (a : Fin m × Fin Λ.k) : F := U (a.1, g.1 a.2)
variable (C)
def existence_of_zeta_m_c (ζ : ℂ) (m : ℕ) : Prop := ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ l : ℕ, l.Prime ∧ Z < l ∧ l ≤ Z ^ c ∧ ¬ l ∣ N ∧ Nonempty (AuxiliaryDataStructure C ζ m l (Z ^ c))
def condition_one_x (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ ζ m, is_admissible_algebraic_number (S.C D) ζ ∧ existence_of_zeta_m_c (S.C D) ζ m

def algebraic_independence_transfer_transcendence_main_hypotheses : Prop := ∀ (P ι κ : Type) [Fintype ι] [Fintype κ] (e : ι → P → ℂ) (f : κ → P → ℂ) (r : ι → ℂ) (s : κ → ℂ),
  (∀ p, (∀ i, IsAlgebraic ℚ (e i p)) ∧ (∀ i, IsAlgebraic ℚ (f i p)) ∧ (∑ i, r i * e i p) * (∑ i, s i * f i p) ≠ 0 ∧
    IsAlgebraic ℚ ((∑ i, r i * e i p) * ∑ i, s i * f i p)) →
  (∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i, IsAlgebraic ℚ (a i)) → (∀ i, IsAlgebraic ℚ (b i)) →
    (∀ p, (∑ i, a i * e i p) * ∑ i, b i * f i p = 0) → a = 0 ∨ b = 0) → ∀ i j, IsAlgebraic ℚ (r i * s j)
def power_series_order_bound : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (φ : κ → MvPowerSeries (Fin n) ℂ),
  (∀ i, IsAlgebraic (MvPolynomial (Fin n) ℂ) (φ i)) → ∃ c : ℕ, ∀ P : MvPolynomial κ ℂ,
    ((c * P.totalDegree : ℕ) : ℕ∞) < (aeval φ P).order → aeval φ P = 0
def filter_mul_step (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (a : ℂ) : sq_matrix D.n ℂ := a • D.filter_add_step y + a⁻¹ • D.pm y + (1 - D.filter_add_step y - D.pm y)
def existence_x : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y, D.matrix_entrywise_bounded_analytic y → ∃ (K : vector_field_and_frame_conditions) (s : List (ℂ ≃+* ℂ)), FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
  (∀ i j, D.filter_add_step y i j ∈ K ∧ D.pm y i j ∈ K) ∧ (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧
  (∀ (σ : ℂ ≃+* ℂ) a b, Commute ((filter_mul_step D y a).map σ) (filter_mul_step D y b)) ∧
  ∀ a ∈ K, a ≠ 0 → ∃ g, D.matroid_isomorphism D g ∧ map_submodule_by_linear D g y = y ∧ g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod
def reduction_and_galois_descent : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ y ∈ D.X, (∀ i j, IsAlgebraic ℚ (D.filter_add_step y i j)) → ∃ (N₀ : ℕ) (Δ : Finset (D.tag_of 3)), 0 < N₀ ∧
  ∀ (O : ValuationSubring ℂ) (w : sq_matrix D.n ℤ), O.valuation (N₀ : ℂ) = 1 → O.valuation (w.det : ℂ) = 1 →
    (∀ a i j, O.valuation ((w * ad D.L ℤ a - ad D.L ℤ (w *ᵥ a) * w) i j : ℂ) < 1) →
    (∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0) → ∀ i, O.valuation ((w *ᵥ a - a) i : ℂ) < 1) →
    (∀ δ ∈ Δ, ∀ (σ : ℂ ≃+* ℂ) i j, O.valuation (((1 - (D.filter_add_step (multiplicative_action_instance δ.1 y)).map σ) * w.map (Int.cast : ℤ → ℂ) *
      (D.filter_add_step (multiplicative_action_instance δ.1 y)).map σ : sq_matrix D.n ℂ) i j) < 1) → ∀ i j, O.valuation ((w - 1) i j : ℂ) < 1
def main_implication_chain_two_group_action_analytic_solution : Prop := Lie.main_structural_properties → Lie.coefficient_integral_formula → N.arc_relation_property → N.structural_axioms → irreducibility_and_local_analyticity → reduction_and_galois_descent
def condition_implies_main : Prop := group_action_analytic_solution.domain_topology_conditions → group_action_analytic_solution.m_property → group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution → F.zero_sum_existence → homomorphism_compatibility → sl2_decomposition_existence → algebraic_independence_transfer_transcendence_main_hypotheses → m_def_14
def main_theorem_final_transcendence_main_hypotheses : Prop := F.theta_abelian_variety_heights → F.special_element_in_closure → F.zero_sum_existence → group_action_analytic_solution.domain_topology_conditions → group_action_analytic_solution.m_property → group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution → matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property → matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → lie_lattice_transfer_property_matrix_quadratic_form_bounds → homomorphism_compatibility → m_def_14 → monic_separable_prime_divisibility → existence_x → reduction_and_galois_descent → power_series_order_bound →
  N.bounded_coefficient_growth → N.eigenform_growth_bound_property → ∀ S, condition_one_x S

def growth_bound_analytic_matrix_symplectic : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, lattice_reindexing_linear_maps T (x i) Y (2 ^ Y)) →
  Module.finrank (kernel_sub T) (IntermediateField.adjoin (kernel_sub T) (Set.range x)) ≤ Y → (∀ φ : integral_closure_with_rationals T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ 𝔪 : Ideal (over_element_in_subring T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : over_element_in_subring T) ∈ 𝔪
def h_field_automorphism_extension : Prop := ∀ (σ L F : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] [Field F] (T : σ → L)
  (E : IntermediateField (kernel_sub T) L) (φ ψ : over_element_in_subring T →+* F), IsTranscendenceBasis ℚ T → (∀ a : over_element_in_subring T, (a : L) ∈ E → φ a = ψ a) →
    ∃ ρ : L ≃ₐ[kernel_sub T] L, (∀ a ∈ E, ρ a = a) ∧ ∀ a ∈ over_element_in_subring T, val φ (ρ a) = val ψ a
def ramification_controlled_set {σ L : Type} [Field L] [CharZero L] (T : σ → L) (V : ValuationSubring L) (a : L) : Prop :=
  ∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → a ∈ O ∧ ∀ g : L ≃ₐ[kernel_sub T] L, monotone_predicate_le (eval_ring_hom_transcendence_valuation_bounds_3 T) O g → g a = a
def h_polynomial_valuation_bound : Prop := almost_complex_lattice_automorphic.N.holds_free_lattice_evaluation fun σ L _ _ _ T => ∀ (V : ValuationSubring L) (g : L ≃ₐ[kernel_sub T] L) η (Q : Polynomial (MvPolynomial σ ℤ))
  (ν : σ →₀ ℕ), (∀ i, T i ∈ V) → monotone_predicate_le (eval_ring_hom_transcendence_valuation_bounds_3 T) V g → ramification_controlled_set T V η → Q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (g η - η) = 0 → ν.degree = (Q.coeff 0).totalDegree →
    V.valuation (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : L) < 1
def h_valuation_power_law : Prop := almost_complex_lattice_automorphic.N.holds_free_lattice_evaluation fun _ L _ _ _ T => ∀ i₀ (V : ValuationSubring L) (φ : L) (A : ℕ), (∀ i, T i ∈ V) → φ ≠ 0 →
  V.valuation (A.factorial : L) = 1 → ramification_controlled_set T V φ → (∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → T i₀ ^ A / φ ∈ O) →
    ∃ a ≤ A, ∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → O.valuation φ = O.valuation (T i₀) ^ a
def coeff_ratio_eq {n : ℕ} {K : Type} [Field K] [CharZero K] (Ψ : Finset K) (N e : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ Ψ) ∧ (∀ ψ ∈ Ψ, N * ψ ∈ over_element_in_subring t) ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (j : K →+* L),
    (∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → (∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ) ∧ ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∨
      ∃ ψ ∈ Ψ, ∃ ψ' ∈ Ψ, ∃ b ∈ over_element_in_subring t, (ι (j ψ) - j ψ) * j b = N * j ψ')) ∧
    ∀ (σ : Type) [Fintype σ] (T : σ → L) (i₀ : σ) (f : Fin n ↪ σ) (W : ValuationSubring ℂ) (q : over_element_in_subring T →+* ℂ)
      (V : ValuationSubring L) (A E : ℕ), IsTranscendenceBasis ℚ T → 0 < E →
      (∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i)) → 
      (∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) →
      val q (T i₀) ≠ 0 → W.valuation (val q (T i₀)) < 1 → W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1 →
      (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) →
      ∀ O, section_retraction_structure (eval_ring_hom_transcendence_valuation_bounds_3 T) V O → ∀ ψ ∈ Ψ, O.valuation (j ψ) = O.valuation (T i₀) ^ (e * E * a ψ)
def h_existence_of_good_subset : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K),
  AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ over_element_in_subring x) → ∃ (Ψ : Finset K) (N e : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ over_element_in_subring x) ∧ ∀ a, ∃ t : Fin n → K, coeff_ratio_eq Ψ N e a t
def h_main_implication_chain : Prop := N.automorphism_power_factorization_analytic_structural_axioms → h_valuation_power_law → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.univariate_substitution_height_bound → h_existence_of_good_subset
def primitive_root_conjugation : Prop := ∀ (k : vector_field_and_frame_conditions) [NumberField k] (O : ValuationSubring ℂ) (z π t : ℂ) (l E j : ℕ), l.Prime → 0 < E → z ∈ k → π ∈ k →
  π ≠ 0 → O.valuation π < 1 → (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ j →
  ¬ l ∣ j → O.valuation (E : ℂ) = 1 → t ^ E = z → ∃ σ, matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_ring_contraction O σ ∧ (∀ x ∈ k, σ x = x) ∧
    ∀ (ε : ℂ) (i : ℕ), ε ^ E = 1 → ε ^ l ^ i = 1 → ∃ r : ℕ, ε = (σ t / t) ^ r
def h_prime_avoidance_finite_basis : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (h : Ideal R → R), (∀ P : Ideal R, P.IsPrime → h P ∉ P) →
  ∃ s : Finset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ ∀ Q : Ideal R, Q.IsPrime → ∃ P ∈ s, P ≤ Q ∧ h P ∉ Q
def uniform_predicate_hypothesis (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : D.galois_descent_data_approximation_admissibility), ℂ → Prop) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) ζ, is_admissible_algebraic_number C ζ → P D C ζ
def bounded_prime_predicate {F : Type} [CommRing F] (u : Fin (C.r 3) → F) : Prop := ∃ T ∈ C.𝒯 3, ∏ c ∈ T, u c ≠ 0
def h_zero_set_characterization : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ c₀, ∃ 𝓔 : Finset (MvPolynomial (Option (Fin (C.r 3))) ℤ), ∀ u, bounded_prime_predicate C u →
  ((∀ f ∈ 𝓔, aeval (fun o : Option _ => o.elim ζ u) f = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ proportional_entries_from (C.θ 3) c₀ x = u)
def h_linear_dependence_transfer : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ m l Y (Λ : AuxiliaryDataStructure C ζ m l Y) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, ∀ U', C.θ 3 x c₀ ≠ 0 → C.θ 3 x' c₀ ≠ 0 →
  (∀ f : MvPolynomial (Option (Fin (C.r 3)) ⊕ Fin m × Fin Λ.k) ℤ,
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (proportional_entries_from (C.θ 3) c₀ x)) (Λ.U c₀ x)) f = 0 →
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (proportional_entries_from (C.θ 3) c₀ x')) U') f = 0) → ∃ g, U' = Λ.iterated_power_tower_bounded_height_finiteness g (Λ.U c₀ x')
def h_injectivity_bound : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ m, ∃ c : ℕ, ∀ l Y (Λ : AuxiliaryDataStructure C ζ m l Y), 2 ≤ Y → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ x ∈ D.X, ∀ c₀ (O : ValuationSubring ℂ), C.θ 3 x c₀ ≠ 0 → O.valuation (N : ℂ) = 1 → (∀ c, proportional_entries_from (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def h_combined_implication : Prop := h_zero_set_characterization → h_linear_dependence_transfer → growth_bound_analytic_matrix_symplectic → h_injectivity_bound
end almost_complex_lattice_automorphic.H
