import Proofs.theta_series_transcendence
import Proofs.root_of_unity_weights

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev grid_pair (G : ℕ) := Fin G × Fin G
def to_end {G : ℕ} (T : valuation_ring_structure G) (p : grid_pair G) : ℂ := T p.1 p.2
def Over {σ : Type} (K : Subfield ℂ) (P : MvPolynomial σ ℂ) : Prop := ∀ m, P.coeff m ∈ K
def algebraic_independence_degree {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ := sSup {n | ∃ j : Fin n → κ, AlgebraicIndependent K (x ∘ j)}
def limit_point_condition {κ : Type} (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ) (ξ : κ → ℂ) : Prop :=
  ∀ P, Over K P → (eval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0)
def one_point_from_gamma {κ : Type} {G : ℕ} (η : valuation_ring_structure G → κ → ℂ) (T Δ : valuation_ring_structure G) (k : κ) : ℂ := deriv (fun t : ℂ => η (T + t • Δ) k) 0
structure local_chart_data_theta_series_lie_algebra (g r M : ℕ) where
  n : ℕ
  c₀ : discrete_parameter_type g r M
  Ω : Set (valuation_ring_structure (g + r))
  φ : valuation_ring_structure (g + r) → Fin n → ℂ
  k₀ : Subfield ℂ
  homogeneous_independent_count_bound : Countable k₀ ∧ F.algebraic_closure_Q_galois_stabilizer_arithmetic ≤ k₀
  op : ∀ T ∈ Ω, T ∈ extended_siegel_domain g r ∧ co M T c₀ ≠ 0 ∧ (∀ᶠ T' in 𝓝[extended_siegel_domain g r] T, T' ∈ Ω) ∧
    ∃ ψ : (Fin (g + r) → Fin (g + r) → ℂ) → Fin n → ℂ, AnalyticAt ℂ ψ T ∧ ∀ᶠ T' : valuation_ring_structure (g + r) in 𝓝[extended_siegel_domain g r] T, φ T' = ψ T'
def local_chart_data_theta_series_lie_algebra.η {M : ℕ} (𝒥 : local_chart_data_theta_series_lie_algebra g r M) (T : valuation_ring_structure (g + r)) : grid_pair (g + r) ⊕ discrete_parameter_type g r M ⊕ Fin 𝒥.n → ℂ :=
  Sum.elim (to_end T) (Sum.elim (F.ratio_in_field (co M) 𝒥.c₀ T) (𝒥.φ T))
def local_chart_data_theta_series_lie_algebra.good_uniformization_hypotheses {M : ℕ} (𝒥 : local_chart_data_theta_series_lie_algebra g r M) : Prop :=
  ∀ (z : ℕ) (ξ : grid_pair (g + r) ⊕ discrete_parameter_type g r M ⊕ Fin 𝒥.n → ℂ) (D : Fin z → Derivation ℚ ℂ ℂ) (C : Subfield ℂ),
    (∀ t, t ∈ C ↔ ∀ j, D j t = 0) → 𝒥.k₀ ≤ C → 0 < z →
    (∀ P, Over 𝒥.k₀ P → (∀ T ∈ 𝒥.Ω, ∀ Δ : valuation_ring_structure (g + r), Δ.IsSymm → eval (Sum.elim (𝒥.η T) (one_point_from_gamma 𝒥.η T Δ)) P = 0) →
      ∀ j, eval (Sum.elim ξ fun k => D j (ξ k)) P = 0) →
    LinearIndependent ℂ (fun j k => D j (ξ (.inr (.inl k)))) →
    ∃ T ∈ 𝒥.Ω, F.ratio_in_field (co M) 𝒥.c₀ T = (fun k => ξ (.inr (.inl k))) ∧ ∃ 𝔫, compatible_tau_lie 𝔫 T ∧
      (∀ j, ∃ Δ ∈ lie_tangent_space 𝔫 T, one_point_from_gamma (F.ratio_in_field (co M) 𝒥.c₀) T Δ = fun k => D j (ξ (.inr (.inl k)))) ∧
      ex_mem_degree_sum 𝔫 T + z ≤ algebraic_independence_degree C (fun p => ξ (.inl p)) + rank_in_subset C (co M T) ∧
      (∃ T₀ ∈ shifted_set 𝔫 T, ∀ c k, co M T₀ k / co M T₀ c ∈ C) ∧
      ∀ 𝔮 T₁, good_sequence_properties 𝔮 T₁ → F.implies_loc (extended_siegel_domain g r) (co M) C T ⊆ orbit_action (main_result_5_2 g r M) (shifted_set 𝔮 T₁) →
        ∃ γ ∈ main_result_5_2 g r M, ∃ exponential_size_witness, galois_descent_data_galois_descent_framework (int_to_rat_matrix γ.1) 𝔫 exponential_size_witness ∧ exponential_size_witness ≤ 𝔮 ∧ good_sequence_properties 𝔮 (H_det_one γ.1 T)
def finite_chart_cover : Prop := ∀ g, chain_threshold_structure fun M => ∀ r, ∃ 𝒮 : Set (local_chart_data_theta_series_lie_algebra g r M), 𝒮.Finite ∧ (∀ 𝒥 ∈ 𝒮, 𝒥.good_uniformization_hypotheses) ∧
  ∀ T ∈ extended_siegel_domain g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω

def pair_containment_implies : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ), Countable K →
  (∃ ξ, limit_point_condition K 𝒰 x ξ) ∧ ∀ ξ, limit_point_condition K 𝒰 x ξ → (∀ᶠ m in (𝒰 : Filter ℕ), ∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧
    ∀ (κ' : Type) [Fintype κ'] (υ : κ' → ℂ), (∀ k, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range ξ)) (υ k)) →
      ∃ y : ℕ → κ' → ℂ, limit_point_condition K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)
def theta_log_derivative_algebraicity : Prop := (∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (ξ index_map_x : κ → ℂ),
    (∀ P, Over K P → eval ξ P = 0 → ∑ k, eval ξ (pderiv k P) * index_map_x k = 0) →
      ∃ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) ∧ ∀ k, D (ξ k) = index_map_x k) ∧
  ∀ (z : ℕ) (D : Fin z → Derivation ℚ ℂ ℂ), ∃ C : Subfield ℂ, (∀ t, t ∈ C ↔ ∀ j, D j t = 0) ∧ IsAlgClosed C ∧
    (∀ (κ : Type) [Fintype κ] (P : MvPolynomial κ ℂ) (x : κ → ℂ), Over C P → ∀ j,
      D j (eval x P) = ∑ k, eval x (pderiv k P) * D j (x k)) ∧
    ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), LinearIndependent ℂ (fun j k => D j (x k)) → z ≤ algebraic_independence_degree C x
def chart_compatibility_condition_theta_series_lie_algebra : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → ∀ (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → valuation_ring_structure (g + r)),
  Countable K → F.algebraic_closure_Q_galois_stabilizer_arithmetic ≤ K → (∀ m, p m ∈ extended_siegel_domain g r) →
  (∀ p' : ℕ → valuation_ring_structure (g + r), (∀ m, p' m ∈ extended_siegel_domain g r) → ∃ q ∈ extended_siegel_domain g r, ∃ q' ∈ extended_siegel_domain g r, ∃ c₀ c_prime, co M q c₀ ≠ 0 ∧
    co M q' c_prime ≠ 0 ∧ limit_point_condition K 𝒰 (fun m => Sum.elim (F.ratio_in_field (co M) c₀ (p m)) (F.ratio_in_field (co M) c_prime (p' m)))
      (Sum.elim (F.ratio_in_field (co M) c₀ q) (F.ratio_in_field (co M) c_prime q'))) ∧
  ∀ 𝔲 (D : cell_lifting_data g r M 𝔲), (∀ q ∈ extended_siegel_domain g r, ∀ c₀, co M q c₀ ≠ 0 →
      limit_point_condition K 𝒰 (fun m => F.ratio_in_field (co M) c₀ (p m)) (F.ratio_in_field (co M) c₀ q) → D.structure_good_function K 𝒰 p q) ∧
    ∀ q, D.structure_good_function K 𝒰 p q → (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ D.implies_loc K q) ∧ ∀ q', D.structure_good_function K 𝒰 p q' → D.implies_loc K q' = D.implies_loc K q
def analytic_parametrization_property_theta_series_lie_algebra : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → ∀ 𝔲 (D : cell_lifting_data g r M 𝔲) 𝔮,
  unit_is_type_fn g 𝔲 ≤ 𝔮 → ∀ p, good_sequence_properties 𝔮 p →
  ∃ (β : (Fin (D.specialized_dimension p) → ℂ) → valuation_ring_structure (g + r)) (ρ : ℝ), 0 < ρ ∧ (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ)) ∧
    ∀ w ∈ Metric.ball (0 : Fin (D.specialized_dimension p) → ℂ) ρ, good_sequence_properties 𝔮 (β w) ∧ β w ∈ D.implies_loc F.algebraic_closure_Q_galois_stabilizer_arithmetic p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ lie_tangent_space (unit_is_type_fn g 𝔲) (β w) → y = 0

def hilbert_nullstellensatz_type : Prop := ∀ (g r M δ : ℕ) (c ε : ℝ) (ι L κ β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype β],
  0 < M → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (X : ℝ) (S : Finset (valuation_ring_structure (g + r))) (v : valuation_ring_structure (g + r) → ι → ℤ)
    (f : β → MvPolynomial (discrete_parameter_type g r M) ℂ) (R : L → MvPolynomial (ι ⊕ grid_pair (g + r)) ℂ), 1 ≤ X →
    (∀ k, (f k).totalDegree ≤ δ) → (∀ l, (R l).totalDegree ≤ δ) →
    (∀ p ∈ S, bounded_element_condition c p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun e => (v p e : ℂ)) (to_end p)) (R l) = 0) ∧ ∀ e, |(v p e : ℝ)| ≤ X) →
    (∀ p' ∈ S, ∃ A : κ → grid_pair (g + r) → ℤ, (∀ k j, |(A k j : ℝ)| ≤ X) ∧
      (∀ Δ T : valuation_ring_structure (g + r), Δ.IsSymm → T.IsSymm → (∀ k, ∑ j, (A k j : ℂ) * to_end Δ j = 0) →
        (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (to_end T)) (R l) = 0) →
          ∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (to_end (T + Δ))) (R l) = 0) ∧
      ∀ p ∈ S, (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (to_end p)) (R l) = 0) → ∀ k, ‖∑ j, (A k j : ℂ) * to_end p j‖ ≤ X) →
    C * X ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → valuation_ring_structure (g + r)) (d : ℂ → ι → ℂ), analytic_matrix_path_property T ∧ structure_differentiable_at_zero d ∧ T 0 = p ∧
      (d 0 = fun e => (v p' e : ℂ)) ∧ is_algebraically_dependent 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (to_end (T t))) (R l) = 0
def span_dimension_of_left_right_multiplication_image {G : ℕ} (U : Set (real_matrix G ℂ)) (T : valuation_ring_structure G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => tau_matrix T * A * extract_row_from_torus T) '' U))
def bilinear_rank {G : ℕ} (U : Set (real_matrix G ℂ)) (T : valuation_ring_structure G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => (tau_matrix T * A, A * extract_row_from_torus T)) '' U))
def main_boundedness_statement : Prop := ∀ g r, (∀ (𝔥 : Lie (g + r)) T₀, good_sequence_properties 𝔥 T₀ →
    (∀ T ∈ extended_siegel_domain g r, good_sequence_properties 𝔥 T ↔ span_dimension_of_left_right_multiplication_image (cons_bit 𝔥) T ≤ span_dimension_of_left_right_multiplication_image (cons_bit 𝔥) T₀ ∧ bilinear_rank (cons_bit 𝔥) T ≤ bilinear_rank (cons_bit 𝔥) T₀) ∧
    (∀ T Δ : valuation_ring_structure (g + r), fromBlocks 0 Δ 0 0 ∈ cons_bit 𝔥 →
      span_dimension_of_left_right_multiplication_image (cons_bit 𝔥) (T + Δ) = span_dimension_of_left_right_multiplication_image (cons_bit 𝔥) T ∧ bilinear_rank (cons_bit 𝔥) (T + Δ) = bilinear_rank (cons_bit 𝔥) T) ∧
    tau_matrix T₀ * subring_of_pairs T₀ * extract_row_from_torus T₀ = 0 ∧ ∀ Δ : valuation_ring_structure (g + r),
      (tau_matrix Δ - tau_matrix 0) * subring_of_pairs T₀ * extract_row_from_torus T₀ + tau_matrix T₀ * subring_of_pairs T₀ * (extract_row_from_torus Δ - extract_row_from_torus 0) = (-2 * I) • Δ) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (𝔥 : Lie (g + r)) T, bounded_element_condition c T → good_sequence_properties 𝔥 T →
    ∃ Y ∈ cons_bit 𝔥, ∀ i j, ‖(fromBlocks 0 T 0 0 : real_matrix (g + r) ℂ) i j - Y i j‖ ≤ C
def rank_variety_polynomial_statement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ), ∃ (n : ℕ) (P : Fin n → MvPolynomial (ι × κ) ℂ),
  ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x))
def ideal_pushforward : Prop := ∀ g r (𝔩 : Lie (g + r)) T₀, compatible_tau_lie 𝔩 T₀ → ∃ 𝒬 : Set (MvPolynomial (grid_pair (g + r)) ℂ),
  (∀ P ∈ 𝒬, ∀ T ∈ shifted_set 𝔩 T₀, eval (to_end T) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (to_end (T₀ + t • Δ)) P) 0 = 0) → Δ ∈ lie_tangent_space 𝔩 T₀
def integral_basis_statement : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔥 : Lie (g + r)) T N, bounded_element_condition c T → good_sequence_properties 𝔥 T → poly_bound_inductive 𝔥 N →
  ∃ (h l : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → real_matrix (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    cons_bit 𝔥 = Submodule.span ℂ (Set.range fun k => toC (int_to_rat_matrix (h k))) ∧
    ∀ Y, Y ∈ cons_bit 𝔥 ↔ ∀ k, (toC (int_to_rat_matrix (l k)) * Y).trace = 0
def analytic_continuation_statement : Prop := set_indicator_representation fun g r M 𝔲 D => ∀ V (Z : poly_degree_bound_structure g r M 𝔲) (T : ℂ → valuation_ring_structure (g + r)), F.ring_like_structure_on_relation (extended_siegel_domain g r) D.G_composition V →
  analytic_matrix_path_property T → T 0 ∈ Z.computable_with_exp_bound → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, compatible_tau_lie 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ shifted_set 𝔩 (T 0)) →
    is_algebraically_dependent (1 + ex_mem_degree_sum (𝔩 ⊓ combined_lie_algebra 𝔲 (T 0)) (T 0)) (zero_adjoined_range T)) → D.level_relation V (T 0)
def equivalence_invariance_statement : Prop := set_indicator_representation fun g r _ _ D => ∀ V, F.ring_like_structure_on_relation (extended_siegel_domain g r) D.G_composition V → ∀ p ∈ extended_siegel_domain g r,
  (∀ p' ∈ extended_siegel_domain g r, sieve_parameter_conditions (D.θ p) (D.θ p') → D.card_product_bound_T p' = D.card_product_bound_T p ∧ (D.level_relation V p' → D.level_relation V p)) ∧
  ∀ γ, fixes_low_vectors γ → F.ring_like_structure_on_relation (extended_siegel_domain g r) D.G_composition (H_det_one γ.1 '' V) ∧ D.card_product_bound_T (H_det_one γ.1 p) = H_det_one γ.1 '' D.card_product_bound_T p ∧
    (D.level_relation (H_det_one γ.1 '' V) (H_det_one γ.1 p) → D.level_relation V p)
def spectral_data_statement : Prop := set_indicator_representation fun g r _ _ D => F.auxiliary_data_bundle (extended_siegel_domain g r) D.θ D.card_product_bound_T D.low_rank_decomposition_circuit_complexity_encoding_3

def algebraic_finiteness_statement : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_toric_image_set sp low_rank_decomposition_circuit_complexity_encoding_3 ζ,
  F.cone_data_transcendence_cone_existence X θ 𝒯 → F.Spec X θ is_toric_image_set sp low_rank_decomposition_circuit_complexity_encoding_3 ζ → F.auxiliary_data_bundle X θ sp low_rank_decomposition_circuit_complexity_encoding_3 → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ∀ V, F.ring_like_structure_on_relation X (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ E) V → ∀ c k : ℕ,
    {S | ∃ p ∈ V, (∀ c₀ i, IsAlgebraic E (F.ratio_in_field θ c₀ p i)) ∧ ¬ F.level_relation X θ sp V p ∧ S = sp p ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.frobenius_data_unitary_approximation_setup X θ σ p p' → ∀ d, F.bounded_degree_ultraproduct_valuation_measure E d (θ p') →
        low_rank_decomposition_circuit_complexity_encoding_3 (sp p') (c * d ^ k)}.Finite
def empty_columns_is_zero (r n : ℕ) : Matrix (Fin r) (Fin (r + n)) ℚ := Matrix.of fun i j => if Fin.castAdd n i = j then 1 else 0
def pair_shift {n : ℕ} (T : valuation_ring_structure (g + r)) (w : Fin n → ℂ) : valuation_ring_structure (g + (r + n)) :=
  pull (empty_columns_is_zero r n) T + corner_pair g (diagonal (Fin.addCases (fun _ => 0) w))
def filter_structure_shift_lift_convexity (cls : local_data_structure_local_embedding_approximation_2) : Prop := ∀ g r M 𝔲 V, cls g r M 𝔲 V → (∀ S ∈ 𝔲, S.IsSymm) → (∀ V' ⊆ V, cls g r M 𝔲 V') ∧
  (∃ 𝔮 T, good_sequence_properties 𝔮 T ∧ unit_is_type_fn g 𝔲 ≤ 𝔮 ∧ V ∩ extended_siegel_domain g r ⊆ orbit_action (main_result_5_2 g r M) (shifted_set 𝔮 T) ∧ cls g r M 𝔲 (orbit_action (main_result_5_2 g r M) (shifted_set 𝔮 T))) ∧
  (∀ 𝔮 h_subgroup_bound 𝔟 T, good_sequence_properties h_subgroup_bound T → h_subgroup_bound ≤ 𝔮 → good_sequence_properties 𝔮 T → V = orbit_action (main_result_5_2 g r M) (shifted_set 𝔮 T) → 𝔟 ≤ h_subgroup_bound → h_subgroup_bound ≤ 𝔟.normalizer →
    unit_is_type_fn g 𝔲 ≤ 𝔟 → ∃ h_lie_subalgebra theta_series_sub, lie_algebra_extension_property h_subgroup_bound 𝔟 h_lie_subalgebra theta_series_sub ∧ cls g r M theta_series_sub V) ∧
  ∀ n (h_sub : Sub (r + n)), (∀ S', S' ∈ h_sub ↔ ∃ S ∈ 𝔲, S' = (empty_columns_is_zero r n)ᵀ * S * empty_columns_is_zero r n) →
    ∃ 𝔮 T₀, good_sequence_properties 𝔮 T₀ ∧ unit_is_type_fn g h_sub ≤ 𝔮 ∧ cls g (r + n) M h_sub (orbit_action (main_result_5_2 g (r + n) M) (shifted_set 𝔮 T₀)) ∧
      ∀ T ∈ V ∩ extended_siegel_domain g r, ∃ γ ∈ main_result_5_2 g r M, ∀ w : Fin n → ℂ, good_sequence_properties 𝔮 (pair_shift (H_det_one γ.1 T) w)
def reduction_condition_transcendence_bounded_freeness : Prop := filter_structure_shift_lift_convexity holds_free_lattice_evaluation
def class_induction_statement : Prop := ∀ cls, filter_structure_shift_lift_convexity cls → main_counting_statement cls → parametric_bounded_length cls
def extension_rank_statement : Prop := set_indicator_representation fun g r M 𝔲 D => ∀ (n : ℕ) (h_sub : Sub (r + n)) (D' : cell_lifting_data g (r + n) M h_sub) (κ : Fin n → ℂ),
  (∀ S', S' ∈ h_sub ↔ ∃ S ∈ 𝔲, S' = (empty_columns_is_zero r n)ᵀ * S * empty_columns_is_zero r n) →
  AlgebraicIndependent ℚ κ → ∀ (K : Subfield ℂ) (w : ℕ → Fin n → ℂ), IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → (∀ k j, ex (w k j / 2) = κ j + k) →
  (∀ k, ∃ (π : discrete_parameter_type g (r + n) M → discrete_parameter_type g r M) (t : discrete_parameter_type g (r + n) M → ℂ), (∀ i, t i ∈ K) ∧
    ∀ T ∈ extended_siegel_domain g r, pair_shift T (w k) ∈ extended_siegel_domain g (r + n) ∧ ∀ i, co M (pair_shift T (w k)) i = co M T (π i) * t i) ∧
  ∀ T ∈ extended_siegel_domain g r, (∀ k, D'.specialized_dimension (pair_shift T (w k)) = rank_in_subset K (D.θ T) + n ∧
      ex_mem_degree_sum (combined_lie_algebra h_sub (pair_shift T (w k))) (pair_shift T (w k)) ≤ ex_mem_degree_sum (combined_lie_algebra 𝔲 T) T + n) ∧
    ∃ k, ex_mem_degree_sum (combined_lie_algebra 𝔲 T) T + n ≤ ex_mem_degree_sum (combined_lie_algebra h_sub (pair_shift T (w k))) (pair_shift T (w k))
def main_conjecture_statement_theta_series_lie_algebra : Prop := ∀ cls, filter_structure_shift_lift_convexity cls → parametric_bounded_length cls → morphism_pair_property cls

def main_conjecture_unfolded : Prop := ∀ g r M c 𝒯, good_basis_data g M c 𝒯 → ∀ (f : valuation_ring_structure (g + r) → ℂ) (e N : ℕ) (C : ℝ),
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ extended_siegel_domain g r} →
  (∀ T ∈ extended_siegel_domain g r, ∀ T' ∈ extended_siegel_domain g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ e * f T) →
  (∀ T ∈ extended_siegel_domain g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ‖f T‖ ≤ C * X ^ N * ‖co M T‖ ^ e) →
  F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.G_composition (co M)) {T ∈ extended_siegel_domain g r | f T = 0}
def transfer_principle_theta_series_lie_algebra : Prop := ∀ (A A' : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (is_toric_image_set : Set A → Prop) (X' : Set A') (𝓕' : Set (A' → ℂ))
  (nullstellensatz_hyp : Set A' → Prop) (φ : Set A → Set A'), F.filter_structure_irreducible_component_dimension_3 X' 𝓕' → F.least_witness_exists X' 𝓕' nullstellensatz_hyp → is_toric_image_set X →
  (∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁) → φ ∅ = ∅ →
  Set.BijOn φ {W | F.ring_like_structure_on_relation X 𝓕 W} {W' | F.ring_like_structure_on_relation X' 𝓕' W' ∧ W' ⊆ φ X} →
  (∀ W W₁, F.ring_like_structure_on_relation X 𝓕 W → F.ring_like_structure_on_relation X 𝓕 W₁ → F.ring_like_structure_on_relation X 𝓕 (W ∪ W₁)) → F.ring_like_structure_on_relation X 𝓕 ∅ →
  (∀ S, is_toric_image_set S ↔ F.ring_like_structure_on_relation X 𝓕 S ∧ nullstellensatz_hyp (φ S)) →
  F.filter_structure_irreducible_component_dimension_3 X 𝓕 ∧ F.least_witness_exists X 𝓕 is_toric_image_set ∧ F.irreducible_chain_indices X 𝓕 X = F.irreducible_chain_indices X' 𝓕' (φ X) ∧
    ((∀ V', F.is_irreducible_component_irreducible_component_dimension_3 X' 𝓕' V' → V' ⊆ φ X → {W | F.is_maximal_irreducible_in X' 𝓕' nullstellensatz_hyp V' W}.Finite) → F.finite_witness_set X 𝓕 is_toric_image_set)
def implication_to_theta_series_lie_algebra_2 : Prop := morphism_pair_property holds_free_lattice_evaluation → main_congruent_subgroup_property
def implication_to_theta_series_lie_algebra_3 : Prop := morphism_pair_property rank_one_support_property → main_theorem_statement_theta_series_lie_algebra
theorem implies_theta_series_lie_algebra_2 (h : morphism_pair_property holds_free_lattice_evaluation) : morphism_pair_property rank_one_support_property := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b r 𝔲 D V c _ => h₁ M a b r 𝔲 D V c trivial⟩
end theta_series_lie_algebra
