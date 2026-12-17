import Proofs.singular_system_scheme

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

set_option linter.unusedVariables false

def schmidt_subspace_property : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (L : ℕ) (Λ : Finset ℕ) (p : Polynomial k) (c e : k)
  (t : ℝ), β (L.factorial : k) = 1 → (∀ l ∈ Λ, l ≤ L) → p.natDegree < Λ.card → e ≠ 0 →
    (∀ l ∈ Λ, weight_function_sieve_bilinear_intersection_axioms β (p.eval (c + l * e)) ≤ t) → val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c (β e) ≤ t

def analytic_extension_into_cone : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0,
  (∀ w' : ℕ, ∀ ψ ∈ X.R w' 0, φ * ψ ∈ X.R (w + w' : ℕ) 0) ∧
  (∀ ψ ∈ X.R w 0, φ * X.D ψ - ψ * X.D φ ∈ X.R (2 * w + 1 : ℕ) 0) ∧
  (∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → y.upper_tail_sup 0 (φ * minimal_poly_product X b ^ w)) ∧
  ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → y.val X.x ∉ Set.range b → y.upper_tail_sup 0 φ ∧ y.upper_tail_sup 0 (X.D φ)

def frame_valuation_bound_property : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), degree_2 X ≤ N →
  β (N.factorial : k) = 1 → ∀ φ ∈ X.R w 0, (φ ≠ 0 → 0 < pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w φ) ∧ ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x →
    y.val X.x ∉ Set.range b → weight_function_sieve_bilinear_intersection_axioms β (y.val φ) * (⨅ l, weight_function_sieve_bilinear_intersection_axioms β (y.val X.x - b l)) ^ w ≤ pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w φ

def frame_evaluation_bound_property : Prop := property_transfer_to_separable fun k K _ _ _ X s b => ∀ (β : Valuation k ℝ≥0) (L w : ℕ), 0 < w → approximation_conditions_one_point_action_gl_transform X s w L →
  β (L.factorial : k) = 1 → ∀ φ ∈ X.R w 0, ∀ t : ℝ, 0 ≤ t →
    (∀ y ∈ clamped_quantized_step X b L, weight_function_sieve_bilinear_intersection_axioms β (y.val φ) * (⨅ l, weight_function_sieve_bilinear_intersection_axioms β (y.val X.x - b l)) ^ w ≤ t) → pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w φ ≤ t

def bounded_frame_property (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ) (_ : Fin s → k)
    (_ _ M : ℕ) (_ : Fin M → valuation_subring_data_reduced_basis_valuation k K) (r : ℕ), (Fin r → K) → Prop) : Prop :=
  property_transfer_to_separable fun k K _ _ _ X s b => ∀ (L w M : ℕ) (Q : Fin M → valuation_subring_data_reduced_basis_valuation k K) (r : ℕ) (f : Fin r → K), 0 < w →
    approximation_conditions_one_point_action_gl_transform X s w L → Set.range Q = clamped_quantized_step X b L → (∀ i, f i ∈ X.R w 0) → p k K X s b L w M Q r f

def injective_nonzero_galois_stable : Prop := bounded_frame_property fun k K _ _ _ X s b L w M Q r f =>
  (LinearIndependent k f → LinearIndependent k (exponential_weight_set Q f)) ∧
  (∀ (r' : ℕ) (g : Matrix (Fin r') (Fin r) k), exponential_weight_set Q (fun i => ∑ j, g i j • f j) = g * exponential_weight_set Q f ∧
    exponential_weight_set Q (fun i => X.D (∑ j, g i j • f j)) = g * exponential_weight_set Q fun j => X.D (f j)) ∧
  ∀ v : AbsoluteValue k ℝ, (∀ j, ∃ c, c ≠ 0 ∧ wt v b (fun j => (Q j).val X.x) w j = v c) ∧
    (IsNonarchimedean v → v (L.factorial : k) = 1 → ∀ a,
      pairwise_sup_bound v X b w (∑ i, a i • f i) = norm_from_origin v (exponential_weight_set Q f) (wt v b (fun j => (Q j).val X.x) w) a)

def finset_enumerated_by : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ L, ∃ (M : ℕ) (Q : Fin M → valuation_subring_data_reduced_basis_valuation k K), Set.range Q = clamped_quantized_step X b L

def sub_equiv_mapped_inductive : Prop := bounded_frame_property fun k K _ _ _ X s b L w M Q r f => dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f →
  (∃ (σ : Fin r → Fin M) (f' : Fin r → K), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f' ∧ (exponential_weight_set Q f').submatrix id σ = 1) ∧
  ∀ (σ : Fin r → Fin M) (f' : Fin r → K), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f' → (exponential_weight_set Q f').submatrix id σ = 1 →
    ((exponential_weight_set Q f).submatrix id σ).det ≠ 0 ∧ exponential_weight_set Q f = (exponential_weight_set Q f).submatrix id σ * exponential_weight_set Q f' ∧
      ∀ T : Subfield k, (∀ i j, exponential_weight_set Q f i j ∈ T) → ∀ i j, exponential_weight_set Q f' i j ∈ T

def descent_theorem_universal_quantifier (p : ∀ (S : hyperbolic_graph_data) (k K : Type) [Field k] [Field K] [Algebra k K], geometric_setup_linear_recurrence_and_polynomial_bounds k K S → Prop) : Prop :=
  ∀ (S : hyperbolic_graph_data) (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (D : geometric_setup_linear_recurrence_and_polynomial_bounds k K S), D.frame_data_conditions → p S k K D

def local_multiplication_closure_localization_main_results : Prop := descent_theorem_universal_quantifier fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ ν : Fin S.g,
  (∀ t, ∃ c, (D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v ν t = v c) ∧ 0 < top_determinant_sup v ((D.stab_sup_pi ν).vanishing_step ν) ((D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v ν) ∧
    ∀ η, η ∈ special_element_set_scheme_height_bounds_2 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) ν ↔
      ∃ a, norm_from_origin v ((D.stab_sup_pi ν).vanishing_step ν) ((D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v ν) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def delta_bound_property : Prop := descent_theorem_universal_quantifier fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ ν : Fin S.g, 0 ≤ (D.stab_sup_pi ν).delta v (wt v D.b D.color_count.ξ) ∧ 0 ≤ (D.stab_sup_pi ν).root_element v ν ∧
    step_case v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u ((D.stab_sup_pi ν).delta v (wt v D.b D.color_count.ξ)) ((D.stab_sup_pi ν).root_element v ν) ∧
    ∀ θ, 0 ≤ θ → step_case v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ →
      (D.stab_sup_pi ν).delta v (wt v D.b D.color_count.ξ) = 0 ∧ (D.stab_sup_pi ν).root_element v ν ≤ θ

def boundedness_under_galois_maps : Prop := ∀ (S : hyperbolic_graph_data) (K : Type) [Field K] (A : Subfield K) (z : coefficient_bundle K S) (ν : ℕ)
  (ω : valuation_data_valuation_norm_height_bounds K → ℕ → Fin S.M → ℝ), z.weight_predicate A → (∀ w j, grid_index_type A fun τ => ω τ w j) →
    is_log_ratio_of_suprema A (fun τ => (z.map τ.φ).root_element τ.v ν) ∧ is_log_ratio_of_suprema A fun τ => (z.map τ.φ).delta τ.v (ω τ)

def algebraic_integrality_boundedness : Prop := ∀ (K : Type) [Field K] (A : Subfield K),
  (∀ (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K), (∀ i, b i ∈ A) → (∀ j, ξ j ∈ A) → ∀ j,
    grid_index_type A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j) ∧
  ∀ (S : hyperbolic_graph_data) (z : solution_data_main_conjecture_and_valuation_frame K S), z.weight_predicate A → is_log_ratio_of_suprema A (fun τ => (z.map τ.φ).threshold_power τ.v) ∧ is_log_ratio_of_suprema A fun τ => (z.map τ.φ).modified_energy_functional τ.v

def trivial_square_zero_spec : Prop := ∀ (k : Type) [Field k] (s r n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k)
  (u : Fin r → Fin s → k), (singular_system_condition p b u → ∀ d : Derivation ℤ k k, ∃ c : Fin r → k, ∀ i, d (b i) = ∑ a, c a * u a i) ∧
  ∀ (I k' : Type) [Field k'] (U : Filter I) (φ : I → k → k'), almost_everywhere_ring_hom_scheme_height_bounds U (B := fun _ => k') φ →
    ∀ᶠ i in U, singular_system_condition p (fun j => φ i (b j)) (fun a j => φ i (u a j)) ↔ singular_system_condition p b u

def separable_derivation_existence : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ ∀ c, d (algebraMap L Ω c) = 0

def valuation_dimension_and_covering_bounds : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (s N w M r : ℕ) (b : Fin s → Ω) (Q : Fin M → valuation_subring_data_reduced_basis_valuation Ω F)
  (f : Fin r → F), tower_solution C.X b → 0 < w → approximation_conditions_one_point_action_gl_transform C.X s w N → Set.range Q = clamped_quantized_step C.X b N → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 C.X w f →
  admissible_norm (C.ν w) (C.X.R w 0) → ∀ ψ : ring_hom_data L t → ℝ,
    (∀ β, ψ β = Real.log (top_determinant_sup (valuation_to_absolute_value_valuation_norm_height_bounds β.1) (exponential_weight_set Q f) (wt (valuation_to_absolute_value_valuation_norm_height_bounds β.1) b (fun j => (Q j).val C.X.x) w))) →
      finite_dg_structure ψ ∧ step_mean ψ = -volume_of_submodule (C.ν w) (C.X.R w 0)

def main_structure_unitary_approximation_setup : Prop := descent_theorem_universal_quantifier fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), transcendental_extension_setup L t → main_property_statement S.g S.n₀ S.n₁ S.A → singular_system_condition p D.b D.u →
    finite_dg_structure (fun β : ring_hom_data L t => D.color_count.threshold_power (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) → 0 ≤ step_mean fun β : ring_hom_data L t => D.color_count.modified_energy_functional (valuation_to_absolute_value_valuation_norm_height_bounds β.1)

def ultraproduct_pushforward_property : Prop := ultraproduct_transfer_with_frames fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (S : hyperbolic_graph_data) (D : geometric_setup_linear_recurrence_and_polynomial_bounds k₀ F₀ S), D.X = X₀ →
  D.frame_data_conditions → ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (sp i)).frame_data_conditions ∧ (D.push (X i) (φ i) (Φ i) (sp i)).color_count = D.color_count.map (φ i)

def finite_support_adelic_weight {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] (T : Ext E) (y : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ) : Prop :=
  (Function.support fun v => y (T.fin v)).Finite

def bounded_to_subring : Prop := generic_limit_property_scheme fun I U K _ φ κ _ a => ∀ (S : hyperbolic_graph_data) (F : Type) [Field F] [Algebra K F] [alg_closed_char_zero_with_transcendental_ext K F]
  (D : geometric_setup_linear_recurrence_and_polynomial_bounds K F S) (n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.frame_data_conditions →
  main_property_statement S.g S.n₀ S.n₁ S.A → singular_system_condition p D.b D.u → D.color_count.weight_predicate A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, is_rational_over E (φ i c)) →
      finite_support_adelic_weight T (fun v => (D.color_count.map (φ i)).modified_energy_functional v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.sum_phi fun v => (D.color_count.map (φ i)).modified_energy_functional v

def adelic_height_axioms : Prop := main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, (∀ v, IsNonarchimedean (T.fin v)) ∧
  (∀ y y', finite_support_adelic_weight T y → finite_support_adelic_weight T y' → finite_support_adelic_weight T (fun v => y v + y' v) ∧ T.sum_phi (fun v => y v + y' v) = T.sum_phi y + T.sum_phi y' ∧
    ∀ c : ℝ, (∀ v, y (T.inf v) ≤ y' (T.inf v) + c) → (∀ v, y (T.fin v) ≤ y' (T.fin v)) →
      T.sum_phi y ≤ T.sum_phi y' + finrank ℚ E * c) ∧
  (∀ y (c : ℝ), finite_support_adelic_weight T y → finite_support_adelic_weight T (fun v => c * y v) ∧ T.sum_phi (fun v => c * y v) = c * T.sum_phi y) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ), (∀ i, finite_support_adelic_weight T (y i)) →
    finite_support_adelic_weight T (fun v => ∑ i, y i v) ∧ T.sum_phi (fun v => ∑ i, y i v) = ∑ i, T.sum_phi (y i)) ∧
  ∀ a, is_rational_over E a → finite_support_adelic_weight T (fun v => Real.log (v a)) ∧ T.sum_phi (fun v => Real.log (v a)) = 0

def prime_sum_bounded_measurable : Prop := ∀ (κ : Type) [Fintype κ] (a : κ → dual_algebraic_closure_Q) (h : ℝ), (∀ t, ht ![a t] ≤ h) → ht a ≤ Fintype.card κ * h

def uniform_height_bound_for_interpolation : Prop := ∀ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧ main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ (T : Ext E) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q)
  (i j : Fin s) (l : ℕ) (ξ : dual_algebraic_closure_Q), s ≤ N → l ≤ N → (∀ i, is_rational_over E (b i)) → ξ = b i + l * (b j - b i) → ξ ∉ Set.range b →
    finite_support_adelic_weight T (fun v => -Real.log (⨅ l, v (ξ - b l))) ∧
      T.sum_phi (fun v => -Real.log (⨅ l, v (ξ - b l))) ≤ finrank ℚ E * (A * (ht b + 1))

structure ext_height_bound_structure {E K : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] (T : Ext E)
    {S : hyperbolic_graph_data} (D : geometric_setup_linear_recurrence_and_polynomial_bounds dual_algebraic_closure_Q K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ) : Prop where
  fs : finite_support_adelic_weight T y ∧ finite_support_adelic_weight T l
  atom_2 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (∀ j, (Q j).upper_tail_sup 0 D.X.x) →
    Real.exp (l v) * local_weight_scheme_height_bounds v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * sup_det_log_bound (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * sup_det_log_bound (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : dual_algebraic_closure_Q) = 1 ∧
    ∃ (ν : Fin S.g) (θ : ℝ), 0 ≤ θ ∧ step_case (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ ∧ (2 * S.g - 2) *
      (θ + sup_det_log_bound (T.fin v) D.b D.u S.r - sup_det_log_bound (T.fin v) D.b D.u 1) + 3 * ν * power_ring_hom (T.fin v) (D.q ν) ≤ y (T.fin v)

def evaluation_identity_condition : Prop := bounded_frame_property fun k K _ _ _ X s b L w M Q r f => ∀ v : AbsoluteValue k ℝ,
  sup_weighted_function_def v X b L w f = top_determinant_sup v (exponential_weight_set Q f) (wt v b (fun j => (Q j).val X.x) w)

def good_frame_existence_condition {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (X : Frame dual_algebraic_closure_Q K) {s g : ℕ} (b : Fin s → dual_algebraic_closure_Q) (L : ℕ) (f : Fin g → K)
    (Z : Finset dual_algebraic_closure_Q) (V : ℝ) : Prop := dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X 1 f ∧ main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, is_rational_over E a) →
  finite_support_adelic_weight T (fun v => -Real.log (sup_weighted_function_def v X b L 1 f)) ∧ T.sum_phi (fun v => -Real.log (sup_weighted_function_def v X b L 1 f)) = finrank ℚ E * V

def finite_intermediate_fields : Prop := ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (X : Frame dual_algebraic_closure_Q K) (s g L : ℕ)
  (b : Fin s → dual_algebraic_closure_Q), tower_solution X b → approximation_conditions_one_point_action_gl_transform X s 1 L → (genus_2 dual_algebraic_closure_Q K = g → 2 ≤ g → ∃ f : Fin g → K, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X 1 f) ∧
    ∀ f : Fin g → K, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X 1 f → ∃ Z V, good_frame_existence_condition X b L f Z V

def uniform_height_bound_statement_main_conjecture_and_valuation_frame : Prop := ∀ g L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
  (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (V : ℝ), tower_solution X b → approximation_conditions_one_point_action_gl_transform X s 1 L → diophantine_approximation_main_3 X b g L V →
    V ≤ A * (ht b + 1)

def high_rank_index_type : Prop := main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ (T : Ext E) (S : hyperbolic_graph_data) (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K]
  [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (D : geometric_setup_linear_recurrence_and_polynomial_bounds dual_algebraic_closure_Q K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.frame_data_conditions →
  S.L ≤ N → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 D.X S.m f → good_frame_existence_condition D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, is_rational_over E a) → (∀ i j, is_rational_over E (exponential_weight_set D.Q' f i j)) →
  (∀ i j, is_rational_over E (exponential_weight_set D.Q₁ f₁ i j)) → ext_height_bound_structure T D N f y l → finite_support_adelic_weight T (fun v => D.color_count.modified_energy_functional v) →
    T.sum_phi (fun v => D.color_count.modified_energy_functional v) + T.sum_phi l ≤ S.m * (S.m - 1) / 2 * T.sum_phi y + finrank ℚ E * V

def local_finite_subset_existence : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (z : Fin 2 → K),
  adjoin k (Set.range z) = ⊤ → ∃ (j : Fin 2) (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
    X.x = l' + (z j - l)⁻¹ ∧ tower_solution X b ∧ global_zeta_properties X b ∧ ∀ i, b i ≠ 0

def linear_functional_existence_main_conjecture_and_valuation_frame : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (w : ℕ),
  (J.1 : k) ∉ Set.range b → ∃ μ : K →ₗ[k] k, ∀ φ ∈ X.R w 0, μ φ = weighted_step_sum X z J φ

def finite_separation_property : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w : ℕ), adjoin k (Set.range z) = ⊤ →
  ∀ φ ∈ X.R w 0, (∀ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b → weighted_step_sum X z J φ = 0) → φ = 0

def frame_determinant_invertibility : Prop := property_transfer_to_separable fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w r : ℕ) (f : Fin r → K), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f →
  (adjoin k (Set.range z) = ⊤ → ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) ∧
    (Matrix.of fun i j => weighted_step_sum X z (J j) (f i)).det ≠ 0) ∧
  ∀ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) → (Matrix.of fun i j => weighted_step_sum X z (J j) (f i)).det ≠ 0 →
    (∃ e : Fin r → K, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w e ∧ ∀ i j, weighted_step_sum X z (J j) (e i) = if i = j then 1 else 0) ∧
    (∀ f' : Fin r → K, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f' → (Matrix.of fun i j => weighted_step_sum X z (J j) (f' i)).det ≠ 0) ∧
    ∀ φ ∈ X.R w 0, ∀ ψ ∈ X.R w 0, (∀ j, weighted_step_sum X z (J j) φ = weighted_step_sum X z (J j) ψ) → φ = ψ

def congruence_subgroups_units : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (z : Fin 2 → K) (g n₀ n₁ : ℕ),
  adjoin k (Set.range z) = ⊤ → (Frame k K → genus_2 k K = g) → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N L : ℕ) (X : Frame k K)
    (s : ℕ) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K), global_zeta_properties X b ∧ frame_branch_basis_condition g n₀ n₁ N L z X b e

def base_change_mth_power : Prop := ultraproduct_transfer_with_frames fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), frame_branch_basis_condition g n₀ n₁ N L z X₀ b e →
    ∀ᶠ i in U, frame_branch_basis_condition g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) fun w j => Φ i (e w j)

def le_pow_two : Prop := ultraproduct_transfer_framework_2 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (X : ∀ i, Frame k (F i)) (e : ∀ i w, Fin (dim g w) → F i),
  (∀ᶠ i in U, frame_branch_basis_condition g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) (e i)) →
    ∃ (X₀ : Frame k₀ F₀) (e₀ : ∀ w, Fin (dim g w) → F₀), frame_branch_basis_condition g n₀ n₁ N L z X₀ b e₀ ∧
      ∀ᶠ i in U, (X i).x = Φ i X₀.x ∧ ∀ w ∈ weight_set n₀ n₁, ∀ j, e i w j = Φ i (e₀ w j)

def induction_on_degree (n : ℕ) (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K],
    integral_data F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K]
  [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (C : integral_data F K n), p F K C

def number_field_p_adic_transfer : Prop := ∀ n, induction_on_degree n fun F K _ _ _ _ _ C => ∀ (g n₀ n₁ N L : ℕ) (X : Frame dual_algebraic_closure_Q K) (s : ℕ)
  (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K), frame_branch_basis_condition g n₀ n₁ N L C.z X b e → global_zeta_properties X b →
    (∀ (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) i, ∃ j, γ (b i) = b j) ∧ C.is_fixed F X.x ∧ ∀ w ∈ weight_set n₀ n₁, ∀ j, C.is_fixed F (e w j)

def approx_pair_def : Prop := generic_limit_property_scheme fun I U' k₀ _ φ κ _ a => ∀ (U : Ultrafilter I) (F₀ : Type) (K : I → Type) [Field F₀]
  [Algebra k₀ F₀] [∀ i, Field (K i)] [∀ i, Algebra dual_algebraic_closure_Q (K i)] [alg_closed_char_zero_with_transcendental_ext k₀ F₀] [∀ i, alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q (K i)]
  (Φ : ∀ i, F₀ → K i) (X₀ : Frame k₀ F₀) (X : ∀ i, Frame dual_algebraic_closure_Q (K i)) (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), U' = U → structure_good_function U φ Φ → (∀ᶠ i in U, (X i).x = Φ i X₀.x) →
  frame_branch_basis_condition g n₀ n₁ N L z X₀ b e → ∃ C : ℝ, ∀ᶠ i in U, main_approximation_theorem.universally_over_number_fields fun F _ _ _ => (∀ t, is_rational_over F (φ i (a t))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧ ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ,
      IsNonarchimedean v → v (L.factorial : dual_algebraic_closure_Q) = 1 → ∀ w ∈ weight_set n₀ n₁,
        witt_congruence_pair v (X i) (fun j => φ i (b j)) w (fun j => Φ i (e w j)) (-Real.log (v M))

def derivation_kernel_nonzero_intersection : Prop := ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
  induction_on_degree n fun F K _ _ _ _ _ C => genus_2 dual_algebraic_closure_Q K = g → ∃ (L : ℕ) (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q)
    (e : ∀ w, Fin (dim g w) → K), frame_branch_basis_condition g n₀ n₁ N L C.z X b e ∧ MainHypothesis C g n₀ n₁ N X b e A

def uniform_property_scheme_main_conjecture_and_valuation_frame (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g _ _ _ s r _ _ _ : ℕ) (_ : Frame k K)
    (_ : Fin s → k) (_ : ∀ w, Fin (dim g w) → K), (Fin r → Fin s → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (g n₀ n₁ m s r N L L' L₁ : ℕ) (z : Fin 2 → K)
    (X : Frame k K) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K) (u : Fin r → Fin s → k),
    frame_branch_basis_condition g n₀ n₁ N L z X b e → 2 ≤ m → approximation_conditions_one_point_action_gl_transform X s m L' → approximation_conditions_one_point_action_gl_transform X s 1 L₁ → p k K g n₀ n₁ m s r L L' L₁ X b e u

def analytic_inequality_bounds : Prop := uniform_property_scheme_main_conjecture_and_valuation_frame fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (A : ℕ) (q : Fin g → k)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k), (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ weight_set n₀ n₁, (c ν w).det ≠ 0) →
    ∃ M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁, geometric_setup_linear_recurrence_and_polynomial_bounds.frame_data_conditions (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
      ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩

def permutation_agreement_data : Prop := uniform_property_scheme_main_conjecture_and_valuation_frame fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (f' : Fin (dim g m) → K)
  (f₁' : Fin g → K), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X m f' → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X 1 f₁' → ∃ Z : Finset k, ∀ T : Subfield k, (∀ a ∈ Z, a ∈ T) →
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k) M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    (∀ ν, q ν ∈ T) → (∀ ν w i j, c ν w i j ∈ T) →
    ∀ D : geometric_setup_linear_recurrence_and_polynomial_bounds k K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.frame_data_conditions →
        D.color_count.weight_predicate T ∧ (∀ i j, exponential_weight_set Q' f' i j ∈ T) ∧ ∀ i j, exponential_weight_set Q₁ f₁' i j ∈ T

def existence_of_constant_A2 : Prop := ∀ (g n n₀ n₁ A N L₁ m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  main_property_statement g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, induction_on_degree n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame dual_algebraic_closure_Q K)
    (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q) (f₁ : Fin g → K) Z V,
      frame_branch_basis_condition g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → good_frame_existence_condition X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → has_rational_expansion p b u →
        MainConclusion g n₀ n₁ N m X b e u ε (V + ε * (C.H + 1) + A₂)

def main_conjecture_prop : Prop := main_conjecture_statement_scheme_height_bounds_3

def implies_to_main_conjecture_and_valuation_frame_2 : Prop := gauss_norm_exists → schmidt_subspace_property
def prop_h_cone_bound_implication_chain : Prop := conjecture_bundle_reduced_basis_valuation → l_function_analytic → analytic_extension_into_cone
def implies_val_to : Prop := conjecture_bundle_reduced_basis_valuation → Val.entropy_admissibility → analytic_extension_into_cone → frame_valuation_bound_property
def implies_to_main_conjecture_and_valuation_frame_4 : Prop := conjecture_bundle_reduced_basis_valuation → Val.entropy_admissibility → frame_polynomial_evaluation_formula → schmidt_subspace_property → analytic_extension_into_cone → frame_evaluation_bound_property
def implies_to_main_conjecture_and_valuation_frame_5 : Prop := conjecture_bundle_reduced_basis_valuation → bounded_absolute_value_lifts_to_valuation_valuation_main_theorems_3 → analytic_extension_into_cone → frame_valuation_bound_property → frame_evaluation_bound_property → injective_nonzero_galois_stable
def implies_to_main_conjecture_and_valuation_frame_6 : Prop := conjecture_bundle_reduced_basis_valuation → l_function_analytic → finset_enumerated_by
def uniform_to_system : Prop := sigma_type_of_fin_pairs → injective_nonzero_galois_stable → sub_equiv_mapped_inductive
def span_membership_valuation_bounds : Prop := conjecture_bundle_reduced_basis_valuation → binary_tree.entropy_admissibility → analytic_extension_into_cone → injective_nonzero_galois_stable → local_multiplication_closure_localization_main_results
def implies_to_main_conjecture_and_valuation_frame_9 : Prop := base_case_property_scheme_height_bounds → binary_tree.entropy_admissibility → injective_nonzero_galois_stable → local_multiplication_closure_localization_main_results → delta_bound_property
def master_bundle_implies_galois_boundedness : Prop := binary_tree.entropy_admissibility → boundedness_under_galois_maps
def prop_a1_main_conjecture_and_valuation_frame : Prop := binary_tree.entropy_admissibility → boundedness_under_galois_maps → algebraic_integrality_boundedness
def prop_a2_main_conjecture_and_valuation_frame : Prop := sigma_type_of_fin_pairs → trivial_square_zero_spec
def prop_a3_main_conjecture_and_valuation_frame : Prop := conjecture_bundle_reduced_basis_valuation → separable_derivation_existence
def intermediate_prop_a : Prop := combined_axioms_bundle → norm_compatibility_property → binary_tree.entropy_admissibility → injective_nonzero_galois_stable → valuation_dimension_and_covering_bounds
def prop_a5_main_conjecture_and_valuation_frame : Prop := main_prop_structure → coordinate_jacobian_bound → base_case_property_scheme_height_bounds → derivation_bound_property_scheme_height_bounds → valuation_data_structure_transcendence_setup → delta_bound_property → trivial_square_zero_spec → separable_derivation_existence → valuation_dimension_and_covering_bounds → main_structure_unitary_approximation_setup
def prop_a6_main_conjecture_and_valuation_frame : Prop := ultraproduct_transfer_framework.entropy_admissibility → ultraproduct_pushforward_property
def alternative_eight_prop_implication_chain : Prop := binary_tree.entropy_admissibility → ultraproduct_transfer_framework.entropy_admissibility → algebraic_integrality_boundedness → trivial_square_zero_spec → main_structure_unitary_approximation_setup → ultraproduct_pushforward_property → bounded_to_subring
def prop_a8_main_conjecture_and_valuation_frame : Prop := bounded_absolute_value_lifts_to_valuation_valuation_main_theorems_3 → main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → adelic_height_axioms
def base_and_condition_implies_result : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → adelic_height_axioms → prime_sum_bounded_measurable
def prop_a10_main_conjecture_and_valuation_frame : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → adelic_height_axioms → uniform_height_bound_for_interpolation
def prop_a11_main_conjecture_and_valuation_frame : Prop := conjecture_bundle_reduced_basis_valuation → l_function_analytic → sigma_type_of_fin_pairs → evaluation_identity_condition
def prop_is_h : Prop := binary_tree.entropy_admissibility → ultraproduct_transfer_framework.entropy_admissibility → finset_enumerated_by → algebraic_integrality_boundedness → evaluation_identity_condition → finite_intermediate_fields
def prop_a13_main_conjecture_and_valuation_frame : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → sigma_type_of_fin_pairs → injective_nonzero_galois_stable → finset_enumerated_by → adelic_height_axioms → uniform_height_bound_for_interpolation → evaluation_identity_condition → finite_intermediate_fields → uniform_height_bound_statement_main_conjecture_and_valuation_frame
def prop_chain_to_height_implication_chain : Prop := sigma_type_of_fin_pairs → injective_nonzero_galois_stable → sub_equiv_mapped_inductive → delta_bound_property → adelic_height_axioms → evaluation_identity_condition → high_rank_index_type
def pair_implication_galois_bound : Prop := conjecture_bundle_reduced_basis_valuation → counting_bound_axioms.kappa_formula_for_linear_shift → local_finite_subset_existence
def prop_a16_main_conjecture_and_valuation_frame : Prop := conjecture_bundle_reduced_basis_valuation → l_function_analytic → analytic_extension_into_cone → linear_functional_existence_main_conjecture_and_valuation_frame
def prop_separation : Prop := conjecture_bundle_reduced_basis_valuation → Val.entropy_admissibility → frame_polynomial_evaluation_formula → analytic_extension_into_cone → finite_separation_property
def vinogradov_frame_invertibility_implication : Prop := sigma_type_of_fin_pairs → linear_functional_existence_main_conjecture_and_valuation_frame → finite_separation_property → frame_determinant_invertibility
def implication_approximation_to_step : Prop := ultraproduct_transfer_framework.entropy_admissibility → local_finite_subset_existence → frame_determinant_invertibility → congruence_subgroups_units
def hypothesis_to_opaque_result_2 : Prop := ultraproduct_transfer_framework.entropy_admissibility → base_change_mth_power
def prop_a4_implication_chain : Prop := conjecture_bundle_reduced_basis_valuation → ultraproduct_transfer_framework.entropy_admissibility → frame_determinant_invertibility → le_pow_two
def curve_bijection_implies_bounded_determinant : Prop := ultraproduct_transfer_framework.entropy_admissibility → frame_determinant_invertibility → base_change_mth_power → number_field_p_adic_transfer
def inter_prop_j : Prop := binary_tree.entropy_admissibility → ultraproduct_transfer_framework.entropy_admissibility → injective_nonzero_galois_stable → finset_enumerated_by → algebraic_integrality_boundedness → base_change_mth_power → approx_pair_def
def prop_chain_to_lattice_reduction_valuation_main_results_3 : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → binary_tree.entropy_admissibility → ultraproduct_transfer_framework.entropy_admissibility → congruence_subgroups_units → base_change_mth_power → number_field_p_adic_transfer → approx_pair_def → derivation_kernel_nonzero_intersection
def implication_chain_to_main_conjecture_and_valuation_frame_4 : Prop := ultraproduct_transfer_framework.entropy_admissibility → finset_enumerated_by → sub_equiv_mapped_inductive → analytic_inequality_bounds
def full_axioms_to_frame_compat_prop : Prop := base_case_property_scheme_height_bounds → ultraproduct_transfer_framework.entropy_admissibility → injective_nonzero_galois_stable → finset_enumerated_by → sub_equiv_mapped_inductive → permutation_agreement_data
def implication_chain_to_sieve_bilinear_intersection_axioms_5 : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → ultraproduct_transfer_framework.entropy_admissibility → trivial_square_zero_spec → ultraproduct_pushforward_property → bounded_to_subring → prime_sum_bounded_measurable → high_rank_index_type → le_pow_two → analytic_inequality_bounds → permutation_agreement_data →
  existence_of_constant_A2
def main_conjecture_five_hypotheses_prop : Prop := main_inductive_property_scheme_height_bounds → finite_intermediate_fields → derivation_kernel_nonzero_intersection → existence_of_constant_A2 → main_conjecture_prop
def main_approximation_implication_chain : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → uniform_height_bound_statement_main_conjecture_and_valuation_frame → main_conjecture_prop → galois_scheme_definitions

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
