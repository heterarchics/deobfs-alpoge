module
public import Proofs.bounded_integral_presentation
public import Proofs.weighted_homogeneous_decomp_2
public import Proofs.weighted_generator_adjoin
public import Proofs.cone_witt_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}

def simultaneous_vanishing_simultaneous_vanishing_lift (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ bounded_height_number_field_conditions s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def frame_dependent_vanishing (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  simultaneous_vanishing_simultaneous_vanishing_lift s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | symmetric_positive_definite_complex_matrix d.2} fun (o : Option (Option (upper_triangle_indices g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * theta_series_zero_linear_term M d.2 (f i)

def multi_level_vanishing (g M s : ℕ) : Prop := (∀ a : derivation_rank_kernel_structure g M, frame_dependent_vanishing s M 1 fun τ => theta_series_zero_linear_term M τ a) ∧
  (∀ f : Frame g M, frame_dependent_vanishing s M (dimension_formula_g g) fun τ => extended_frame_determinant M τ f) ∧
  (∀ E : Fin g → derivation_rank_kernel_structure g M, frame_dependent_vanishing s M (g + 2) fun τ => determinant_of_column_matrix M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → derivation_rank_kernel_structure g M),
    simultaneous_vanishing_simultaneous_vanishing_lift s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | symmetric_positive_definite_complex_matrix d.2.1}
      (Sum.elim (fun i d => d.1.1 * theta_series_zero_linear_term M d.2.1 (f i)) fun j d => d.1.2 * theta_series_with_shift_gaussian_theta_transformations_3 M d.2.1 d.2.2 (c j))

def growth_bound_vanishing (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → multi_level_vanishing g M (G (g + M))

def conjugate_form_structure (P : structure_weighted_generators g M) (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M)
    (n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ) : Prop :=
  parity_preserving_map σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → parity_preserving_map σ) ∧ (product_over_parity_maps M σ₀).1 ≠ 0 ∧
    weighted_sum_element_gaussian_theta_transformations M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1 →
      (x₂ : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def valid_params_simultaneous_vanishing_lift (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ finite_generation_property_gaussian_theta_transformations g M ∧ transcendence_degree_bound_gaussian_theta_transformations_4 g M ∧
  decomposition_property_gaussian_theta_transformations_3 g M ∧ linear_independence_preservation_gaussian_theta_transformations_3 g M ∧ ideal_radical_nonvanishing g M ∧
    ∀ P : structure_weighted_generators g M, ∃ σ₀ n₂, conjugate_form_structure P σ₀ n₂

def uniform_validity (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → valid_params_simultaneous_vanishing_lift g M

def bounded_sized_family {K ι : Type} [Field K] [CharZero K] [Fintype ι] (s : ℕ) (w : ι → K) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (y : τ → K) (h : AlgebraicIndependent ℚ y), (alg_indep_data_algebraic_independence_bounding.mk K τ y h).smooth_nonvanishing_theta_structure s w

def cone_target_map (T : ConeData g M) : (T.cone.θ ⊕ T.cone.η) ⊕ derivation_rank_kernel_structure g M → complex_extension_type g :=
  Sum.elim (fun l => fraction_ring_lift_to_target g (T.ρ (X l))) (algebra_map_coefficient M)

def global_target_map (g M : ℕ) :
    Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) ⊕ derivation_rank_kernel_structure g M → complex_extension_type g :=
  Sum.elim (fun o => alg_hom_to_extension g (o.elim (algebraMap ℂ _ (root_of_unity_exponential M))
    (Sum.elim (theta_series_with_characteristic M) (Sum.elim (frame_polynomial_gaussian_theta_transformations M) (frame_determinant_element M))))) (algebra_map_coefficient M)

structure problem_structure (P : structure_weighted_generators g M) (s : ℕ) : Prop where
  level : g + M ≤ s
  sized : bounded_sized_family s (Sum.elim (fun l => fraction_ring_lift_to_target g (P.eval_map_cyclotomic_quotient_ring_construction l)) (global_target_map g M))
  weight : ∀ y, P.wt y ≤ s
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q.Monic ∧ bounded_univariate_poly_of_mv s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.witt_eval2_map_commute ℤ) ∈ P.invariant_subspace_under_lie_action
  triple_from_pair : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧
    (∀ f, ∃ y, P.gen y = n * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f)) ∧
    ∀ E, ∃ y, P.gen y = n * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E)

structure cone_structure_simultaneous_vanishing_lift (T : ConeData g M) (s : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ s
  sized : bounded_sized_family s (cone_target_map T)
  weight : ∀ y, T.cone.wt y ≤ s
  main_conjunction_of_bounds : T.c ≤ s ∧ T.r ≤ s ∧ T.Φ.natDegree ≤ s ∧ card T.cone.A ≤ s ∧ T.N₀ ∣ s.factorial
  triple_from_pair : (∀ f, bounded_height_number_field_conditions s (T.cone.W f)) ∧ (∀ E, bounded_height_number_field_conditions s (T.D E)) ∧ (∀ k, bounded_height_number_field_conditions s (T.ch k)) ∧ bounded_height_number_field_conditions s T.root
  lift_coefficient_tuple : ∃ f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
    (∀ j, f j ∈ T.cone.I ∧ bounded_height_number_field_conditions s (f j) ∧ ∃ d, (f j).IsWeightedHomogeneous T.cone.action_2 d) ∧
    (∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ bounded_univariate_poly_of_mv s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, T.cone.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ),
      (∃ a, n ∣ s.factorial ^ a) ∧ T.cone.Δ α = n • Δ ∧ bounded_height_number_field_conditions s Δ ∧
      (Matrix.of fun i j : T.cone.bound α => pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (T.cone.eqn α))

variable (G : ℕ → ℕ)

def group_hypotheses_conjunction : Prop := approximation_condition_weighted_triple_approximation G ∧ theta_algebraicity_bound_property G ∧ finite_set_extension_ideal_saturation_main_theorems G

def valuation_bound_instance : Prop := ∀ g M s, valid_params_simultaneous_vanishing_lift g M → g + M ≤ s → multi_level_vanishing g M s → bounded_sized_family (G s) (global_target_map g M)

def subfield_membership : Prop := ∀ g M, valid_params_simultaneous_vanishing_lift g M → ∀ x ∈ cyclotomic_subfield_closure g M,
  fraction_ring_lift_to_target g x ∈ Subfield.closure (Set.range fun o => global_target_map g M (.inl o))

def implicit_function_data_gaussian_theta_transformations : Prop := ∀ g M s, valid_params_simultaneous_vanishing_lift g M → g + M ≤ s → bounded_sized_family s (global_target_map g M) →
  ∃ P : structure_weighted_generators g M, problem_structure P (G s)

def Pair : Prop := ∀ g M s (P : structure_weighted_generators g M), valid_params_simultaneous_vanishing_lift g M → problem_structure P s →
  ∃ σ₀ n₂, conjugate_form_structure P σ₀ n₂ ∧ ∀ σ, (n₂ σ).natAbs ≤ G s

def approximation_cone_lift : Prop := ∀ g M s (P : structure_weighted_generators g M), valid_params_simultaneous_vanishing_lift g M → problem_structure P s →
  ∃ T : ConeData g M, cone_structure_simultaneous_vanishing_lift T (G s)

def flatness_divisibility : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
  (y : c → E.K) (N : ℕ), E.smooth_nonvanishing_theta_structure s w → E.smooth_nonvanishing_theta_structure s y → N ≠ 0 → (G s)! ∣ N →
  let 𝔞 := RingHom.ker (aeval (R := ring_closure_with_inverse N w) y)
  (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
  (∀ a, Module.Flat (ring_closure_with_inverse N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
  ∀ (B' ν : Type) [CommRing B'] [Algebra (ring_closure_with_inverse N w) B'] (q m : ℕ), G s ≤ m →
    hahn_series_homogeneous.coeff_in_support_range (hahn_series_homogeneous.mult_by_variable_endomorphism 𝔞 (ν →₀ B')) (hahn_series_homogeneous.homogeneous_component_submodule_tensor 𝔞 (ν →₀ B')) q m

def decomposition_data_divisor_weight_renamings : Prop := ∀ g M s (T : ConeData g M), valid_params_simultaneous_vanishing_lift g M → cone_structure_simultaneous_vanishing_lift T s →
  ∃ (N : ℕ) (F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g), T.N₀ ∣ N ∧ N ∣ (G s)! ∧ F.option_condition ∣ (G s)! ∧
    F.rank ≤ G s ∧ F.helper_composition_qt ≤ G s ∧ card F.base_type ≤ s ∧ (∀ a, ∃ c, F.coord a = algebra_map_coefficient M c) ∧
    Nonempty (T.good_family_structure N F)

def affine_section_type : Prop := ∀ g M s (T : ConeData g M), valid_params_simultaneous_vanishing_lift g M → cone_structure_simultaneous_vanishing_lift T s →
  ∃ b ≤ G s, T.cone.cone_witt_vector_condition g (g * dimension_formula_g g - 2) b fun _ => G s

def cone_extension_property_simultaneous_vanishing_lift : Prop := ∀ g M s (T : ConeData g M) (e b p₀ : ℕ), cone_structure_simultaneous_vanishing_lift T s → s ≤ p₀ →
  T.cone.cone_witt_vector_condition g e b (fun _ => p₀) →
    ∃ 𝒞 : Cone, 𝒞.is_theta_compatible g M ∧ 𝒞.bounded_size_condition (2 ^ (s + dimension_formula_g g)) ∧ 𝒞.cone_witt_vector_condition g e b fun _ => p₀

def cone_for_multiplicative_function (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M →
  ∃ 𝒞 : Cone, 𝒞.is_theta_compatible g M ∧ 𝒞.bounded_size_condition (G (g + M)) ∧
    𝒞.cone_witt_vector_condition g (g * dimension_formula_g g - 2) (G (g + M)) fun _ => 2 * G (g + M)

def lift_implies_simultaneous_vanishing_lift : Prop := ∀ G G', Lift G G' → valuation_bound_instance G'
def derivations_wronskians_and_singular_points : Prop := subfield_membership → ∀ G G', Lift G G' → group_hypotheses_conjunction G → implicit_function_data_gaussian_theta_transformations G'
def lift_preserves_pair : Prop := ∀ G G', Lift G G' → group_hypotheses_conjunction G → Pair G'
def lift_preserves_simultaneous_vanishing_lift_3 : Prop := ∀ G G', Lift G G' → group_hypotheses_conjunction G → Pair G → approximation_cone_lift G'
def implies_simultaneous_vanishing_lift : Prop := ∀ G G', level_relation 1 G G' → group_hypotheses_conjunction G → flatness_divisibility G'
def lift_preserves_simultaneous_vanishing_lift_4 : Prop := ∀ G G', Lift G G' → group_hypotheses_conjunction G → flatness_divisibility G → decomposition_data_divisor_weight_renamings G'
def lift_preserves_simultaneous_vanishing_lift_5 : Prop := ∀ G G', Lift G G' → group_hypotheses_conjunction G → decomposition_data_divisor_weight_renamings G → affine_section_type G'
def combined_lift_conclusion : Prop := cone_extension_property_simultaneous_vanishing_lift → ∀ M₁ M₂ G G', Lift G G' → uniform_validity M₁ → growth_bound_vanishing M₂ G → valuation_bound_instance G →
  implicit_function_data_gaussian_theta_transformations G → approximation_cone_lift G → affine_section_type G → cone_for_multiplicative_function G' fun g => M₁ g * M₂ g

def iterated_function_with_sum (R : ℕ → ℕ) : ℕ → ℕ := iterated_99_composition^[3] fun b => iterated_exp_growth b + ∑ j ∈ Finset.range (b + 1), R j

def computability_and : Prop := ∀ M₁ M₂ R, uniform_validity M₁ → growth_bound_vanishing M₂ R →
  cone_existence_property_gaussian_theta_transformations_3 (fun g => M₁ g * M₂ g) (fun g M => iterated_function_with_sum R (g + M)) (fun g M => iterated_function_with_sum R (g + M))
    (fun g M _ => 2 * iterated_function_with_sum R (g + M)) ∧ (Computable R → Computable (iterated_function_with_sum R))

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
