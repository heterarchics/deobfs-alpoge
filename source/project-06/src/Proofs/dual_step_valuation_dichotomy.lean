module
public import Proofs.growth_function_iterates
public import Proofs.dual_basis_jacobian_determinant

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds.Dual
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness
  bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (pair_with_basis pair_determinant_scaling transfer_predicate_across_bases_height_bound_growth_estimates_2 property_monotone_degree_transcendence_basis_existence_3_3)

theorem dual_step_increases_genus (hS : height_bound_valuation_framework.approximation_condition_weighted_triple_approximation) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : pair_good_condition g P T) : pair_transcendence_condition (g + 1) P T := by
  have hinj : Function.Injective T := fun i j h => hP.2.1.injective (congrArg P.x h)
  have hn : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hinj
  have hM : P.M + 1 ≤ g + 1 := by have := hP.1; omega
  refine ⟨(hS P.K P.n (P.x ∘ T)).1 (g + 1) ⟨hP.2.1, by omega, P.M + 1, hM, P.x,
    fun b => property_monotone_degree_transcendence_basis_existence_3_3 (Nat.le_succ g) (hP.2.2.1 b), P.adjoin_eq_top⟩, by omega, hM⟩

theorem valuation_divided_by_delta_power {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (det_ratio_eq : ∀ u : Fin P.n → P.K, P.determinant_ratio u = (pair_with_basis P b).determinant_ratio u * δ)
    (h : valuation_ring_condition_height_bound_valuation_framework P m k f) : valuation_ring_condition_height_bound_valuation_framework (pair_with_basis P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have left_kernel_of_one_minus_eps := det_ratio_eq u
  refine ⟨u, fun h0 => hu (by rw [left_kernel_of_one_minus_eps]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (pair_with_basis P b).determinant_ratio u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (pair_with_basis P b).determinant_ratio u ^ m) = f / (P.x c ^ k * P.determinant_ratio u ^ m) := by
    rw [left_kernel_of_one_minus_eps]
    ring
  rw [e]
  exact hmem

theorem dual_main_dichotomy (hS : height_bound_valuation_framework.approximation_condition_weighted_triple_approximation) {s : ℕ → ℕ} {N : ℕ → ℕ+} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (all_evals_vanish : main_approximation_property_transcendence_degree_height_bounds s N e err) {g m k r : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K}
    (hB : good_index_and_degree_bound g P T m k f) (hF : ∀ i, valuation_ring_condition_height_bound_valuation_framework P m k (f i)) (F : Type) [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (hy : zero_preserving_map P.x y) :
    has_small_degree_annihilator (e g (finrank ℚ F)) (y ∘ T) ∨
      ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K) (z : pointed_stalk_hom P.K F), δ ≠ 0 ∧
        pair_transcendence_condition (g + 1) (pair_with_basis P b) T ∧ height_bound_implication_chain.pair_orthogonality_condition (pair_with_basis P b) T ∧
        good_index_and_degree_bound g (pair_with_basis P b) T m k (fun i => f i / δ ^ m) ∧
        (∀ i, valuation_ring_condition_height_bound_valuation_framework (pair_with_basis P b) m k (f i / δ ^ m)) ∧ z.val ∘ P.x = y ∧
        good_point_structure_transcendence_degree_height_bounds (s g) (N g) (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) (pair_with_basis P b) T z := by
  obtain ⟨b, δ, hδ, hD, det_ratio_eq⟩ := pair_determinant_scaling P T hB.1
  have hT : pair_transcendence_condition (g + 1) (pair_with_basis P b) T := dual_step_increases_genus hS hB.1
  rcases all_evals_vanish g (pair_with_basis P b) T hT hB.1 hD F y hy with hE | ⟨z, hzy, hz⟩
  · exact Or.inl hE
  exact Or.inr ⟨b, δ, z, hδ, hT, hD, transfer_predicate_across_bases_height_bound_growth_estimates_2 det_ratio_eq hB, fun i => valuation_divided_by_delta_power det_ratio_eq (hF i),
    hzy, hz⟩

end bounded_height_framework.transcendence_degree_height_bounds.Dual
