module
public import Proofs.height_bound_auxiliary

@[expose] public section

namespace bounded_height_framework.derivation_valuation_main
def iterated_growth_fn_1 : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[3] V.height_bound_framework_2.iterated_triple_composition_a
def iterated_growth_fn_2 : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[3] V.height_bound_framework_2.iterated_ackermann_composition
end bounded_height_framework.derivation_valuation_main

noncomputable section
namespace bounded_height_framework.derivation_valuation_main
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.height_bound_counting_lift

def bivariate_approximation_bound (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), good_index_and_degree_bound g P T m k f → (∀ i, P.decomposition_property m k (f i)) →
    (∀ i, bounded_height_number_field_structure g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), structure_equivalence_under_substitution P.x y →
      bounded_algebraic_dependence (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def subalgebra_stability_under_derivations (E : alg_indep_data_algebraic_independence_bounding) (O : ValuationSubring E.K) (L : Set E.K) (g : ℕ) {ι : Type} (ξ : ι → E.K)
    (R : Subalgebra ℚ E.K) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ L, bounded_dependence_with_constant g E.y s → s ∈ O → s ∈ R) ∧
    ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
      (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ L, bounded_dependence_with_constant g E.y s → IsIntegral R (D s / s)

def derivation_valuation_bound_derivation_valuation_main_3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → v (d q / q) ≤ 1 → ∀ x : K, v (d x / x) ≤ 1
def integral_closure_under_division (Q : ∀ (K : Type) [Field K] [CharZero K], Subalgebra ℚ K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) (D : Derivation ℚ K K) (H x : K) (N : ℕ), Q K R → R.FG →
    (∀ r ∈ R, IsIntegral R (D r)) → H ∈ R → H ≠ 0 → IsIntegral R (D H / H) → IsAlgebraic R x →
      IsIntegral R (H ^ N * (D x / x)) → IsIntegral R (D x / x)
def field_is_finitely_generated_over_subalgebra (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) : Prop :=
  (⊤ : IntermediateField ℚ K).FG ∧ ∀ x : K, IsAlgebraic R x

variable (G : ℕ → ℕ)

def bivariate_bound_specialization_1 : Prop := bivariate_approximation_bound (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def bivariate_bound_specialization_2 : Prop := bivariate_approximation_bound (shifted_bound_function_algebraic_independence_bounding G) fun g m d L => m * (L / d) + G (g + d)
def multiplicative_bound_property_derivation_valuation_main : Prop :=
  height_bound_with_linear_coefficient (fun _ P m f => ∀ i, P.decomposition_property m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def additive_ratio_bound_property : Prop :=
  height_bound_with_linear_coefficient (fun _ P m f => ∀ i, P.decomposition_property m 0 (f i)) G (shifted_bound_function_algebraic_independence_bounding G) fun g d L => G g * (L / d) + G (g + d)
def pair_sequence_bound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  pair_good_condition g P T → (∀ i, P.decomposition_property m k (f i)) → gaussian_space_structure (G g) P m k f

def algebraic_independence_existence_derivation_valuation_main : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ] (c : γ → E.K)
  (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.good_tuple_structure_truncated_gauge_approximation g c → subalgebra_stability_under_derivations E O (gen c) (G g) ξ R →
    ∃ R', subalgebra_stability_under_derivations E O {x | IsAlgebraic (gen c) x} g ξ R'
def transcendental_extension_property_derivation_valuation_main : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ]
  (c : Option γ → E.K) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.good_tuple_structure_truncated_gauge_approximation g c →
    Transcendental (gen (c ∘ some)) (c none) → subalgebra_stability_under_derivations E O {x | IsAlgebraic (gen (c ∘ some)) x} (G g) ξ R →
      ∃ α R', IsAlgebraic (gen (c ∘ some)) α ∧ bounded_dependence_with_constant (G g) E.y (c none - α) ∧
        subalgebra_stability_under_derivations E O (gen c) g (fun o : Option ι => o.elim (c none - α) ξ) R'
def transcendence_basis_existence_derivation_valuation_main : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ),
  (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    ∃ (ι : Type) (_ : Finite ι) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), IsTranscendenceBasis ℚ ξ ∧
      (∀ j, bounded_dependence_with_constant (G g) E.y (ξ j)) ∧ subalgebra_stability_under_derivations E O Set.univ g ξ R
def derivation_valuation_membership_derivation_valuation_main : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (A : Set E.K) (h u s s' : E.K)
  (N : ℕ) (D : Derivation ℚ E.K E.K), (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    (∀ a ∈ insert h A, bounded_dependence_with_constant g E.y a ∧ a ∈ O) → h ≠ 0 → O.valuation s = 1 → O.valuation s' = 1 →
    (∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ Algebra.adjoin ℚ A) →
      derivation_vanishes_on_set E O False D Set.univ (G g) → D u / u ∈ O

def main_implication_chain_derivation_valuation_main : Prop := derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3 → derivation_valuation_bound_derivation_valuation_main_3 → integral_closure_under_division field_is_finitely_generated_over_subalgebra
def trivial_property_implication : Prop := integral_closure_under_division field_is_finitely_generated_over_subalgebra → integral_closure_under_division fun _ _ _ _ => True
def aeval_injectivity_and_height_bounds : Prop := (integral_closure_under_division fun _ _ _ _ => True) → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → finite_coefficients_bound G →
  approximability_minpoly G → algebraic_independence_existence_derivation_valuation_main G'
def lift_preserves_transcendental_extension : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → finite_coefficients_bound G → factorization_transcendental_element G → transcendental_extension_property_derivation_valuation_main G'
def unit_lift_preserves_basis : Prop := ∀ G G', level_relation 1 G G' → size_bound_class.entropy_admissibility G → algebraic_independence_existence_derivation_valuation_main G → transcendental_extension_property_derivation_valuation_main G → transcendence_basis_existence_derivation_valuation_main G'
def derivation_valuation_from_basis : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → (integral_closure_under_division fun _ _ _ _ => True) →
  ∀ G, transcendence_basis_existence_derivation_valuation_main G → derivation_valuation_membership_derivation_valuation_main G
def lift_preserves_pair_bound : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G →
  finite_coefficients_bound G → derivation_extension_algebraic_approximation_derivation_extension G → derivation_valuation_membership_derivation_valuation_main G → pair_sequence_bound G'
def dominated_function_property_transfer_derivation_valuation_main_3 : Prop := ∀ G L G', Lift G G' → (∀ b, L b ≤ G b) → pair_sequence_bound G →
  (height_bound_G_variant L → bivariate_bound_specialization_1 G') ∧ (height_bound_mL_over_d_variant L → bivariate_bound_specialization_2 G') ∧
    (counting_bound_product_form L → multiplicative_bound_property_derivation_valuation_main G') ∧ (counting_bound_ratio_form L → additive_ratio_bound_property G')

structure verification_structure_A : Prop where
  pole : derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3
  dual : derivation_logarithmic_matrix.existence_dual_derivations
  ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3
  main_result_height_bound_roth_theorem_6 : lift_preserves_property_a_approximation_derivation_extension
  root : step_base_auxiliary_bound
  minpoly : lift_preserves_property_c_approximation_derivation_extension
  factor : lift_preserves_property_e_approximation_derivation_extension
  instance_construction_discriminant_height_main : ∀ G G', level_relation 1 G G' → size_bound_class.entropy_admissibility G → polynomial_root_preservation G → approximability_minpoly G → derivation_extension_algebraic_approximation_derivation_extension G'
  computable_pred_prime_specialization : computability_preservation_algebraic_independence_bounding

structure composite_hypothesis_structure_bivariate_transcendence_valuation : Prop where
  place : derivation_valuation_bound_derivation_valuation_main_3
  finite : main_implication_chain_derivation_valuation_main
  pole : trivial_property_implication
  instance_construction_discriminant_height_main : aeval_injectivity_and_height_bounds
  simple : lift_preserves_transcendental_extension
  model : unit_lift_preserves_basis
  unit : derivation_valuation_from_basis
  gaussian_space : lift_preserves_pair_bound
  extend_nnreal_function : dominated_function_property_transfer_derivation_valuation_main_3

variable {G} in
theorem iterated_map_reaches_target (k : verification_structure_A) (s : composite_hypothesis_structure_bivariate_transcendence_valuation) (h₀ : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : lift_chain_structure G size_bound_class.entropy_admissibility) :
    lift_chain_structure (iterated_99_composition (iterated_99_composition G))^[99 ^ 1] pair_sequence_bound := by
  replace f_is_additive : lift_chain_structure G^[99 ^ 0] size_bound_class.entropy_admissibility := f_is_additive
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  have p_is_nonunit := s.pole (s.finite k.pole s.place)
  have ce := h₀.lift_induction_step 0 fun _ h => k.main_result_height_bound_roth_theorem_6 _ _ h
  have first_coord_increases := h₀.lift_induction_step 0 fun _ h => k.root _ _ h (f_is_additive.at h₀ 0)
  have sigma_fst_is_nat_fn := h₀.lift_induction_step 0 fun _ h => k.minpoly _ _ h (f_is_additive.at h₀ 0)
  have fa := h₀.lift_induction_step 1 fun _ h => k.factor _ _ h (f_is_additive.at h₀ 1) (first_coord_increases.at h₀ 1)
  have al := h₀.lift_induction_step 1 fun _ h => s.instance_construction_discriminant_height_main p_is_nonunit _ _ h (f_is_additive.at h₀ 1) (ce.at h₀ 1) (sigma_fst_is_nat_fn.at h₀ 1)
  have pointwise_sum_lift := h₀.lift_induction_step 2 fun _ h => s.simple _ _ h (f_is_additive.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have deg_lex_monomial_order := h₁.lift_base_case fun _ h => s.model _ _ h ((f_is_additive.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((pointwise_sum_lift.next h₀).at h₁ 0)
  have index_map_fin2_to_fin7 := h₁.lift_base_case fun _ h => k.instance_construction_discriminant_height_main _ _ h ((f_is_additive.next h₀).at h₁ 0) ((first_coord_increases.next h₀).at h₁ 0)
    ((sigma_fst_is_nat_fn.next h₀).at h₁ 0)
  exact h₂.lift_induction_step 0 fun _ h => s.gaussian_space k.dual k.ext _ _ h (((f_is_additive.next h₀).next h₁).at h₂ 0)
    (((ce.next h₀).next h₁).at h₂ 0) (index_map_fin2_to_fin7.at h₂ 0) (s.unit k.dual k.ext p_is_nonunit _ (deg_lex_monomial_order.at h₂ 0))

variable {G} in
theorem iterated_function_convergence (k : verification_structure_A) (s : composite_hypothesis_structure_bivariate_transcendence_valuation) (h₀ : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : lift_chain_structure G size_bound_class.entropy_admissibility) : pair_sequence_bound (iterated_99_composition^[3] G) ∧
    (height_bound_G_variant (iterated_99_composition G) → bivariate_bound_specialization_1 (iterated_99_composition^[3] G)) ∧ (height_bound_mL_over_d_variant (iterated_99_composition G) → bivariate_bound_specialization_2 (iterated_99_composition^[3] G)) ∧
    (counting_bound_product_form (iterated_99_composition G) → multiplicative_bound_property_derivation_valuation_main (iterated_99_composition^[3] G)) ∧
    (counting_bound_ratio_form (iterated_99_composition G) → additive_ratio_bound_property (iterated_99_composition^[3] G)) := by
  have fr := iterated_map_reaches_target k s h₀ f_is_additive
  have three : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[3] G = f (f (f G)) := fun _ => rfl
  rw [three]
  have h₁ := h₀.iterated_99_composition
  have low := h₁.G_le_f_omega
  have h₂ := h₁.iterated_99_composition
  generalize iterated_99_composition (iterated_99_composition G) = H at fr low h₂
  exact ⟨fr _ (h₂.pow_99_iterate_bounded_by_f_omega (by norm_num)),
    s.extend_nnreal_function _ _ _ (h₂.lift_from_iterate_dominates 1 (h₂.pow_99_iterate_bounded_by_f_omega (by norm_num)))
      (fun b => (low b).trans (h₂.iterate_monotone_exponent (i := 0) (by norm_num) b)) (fr.at h₂ 1)⟩

def equal_sums_powers_main : Prop := (Computable iterated_growth_fn_1 ∧ pair_sequence_bound iterated_growth_fn_1 ∧ bivariate_bound_specialization_1 iterated_growth_fn_1 ∧ multiplicative_bound_property_derivation_valuation_main iterated_growth_fn_1) ∧
  Computable iterated_growth_fn_2 ∧ bivariate_bound_specialization_2 iterated_growth_fn_2 ∧ additive_ratio_bound_property iterated_growth_fn_2

theorem final_composite_result (k : verification_structure_A) (s : composite_hypothesis_structure_bivariate_transcendence_valuation) (weak : height_upper_bound_property_with_derivation_valuation) (invariant_2 : height_bound_counting_lift.adelic_transcendence_setup) (w : def_convergent_sequence_a) (e : def_convergent_sequence_b) :
    equal_sums_powers_main := by
  have three : ∀ {H : ℕ → ℕ}, Computable H → Computable (iterated_99_composition^[3] H) := fun h =>
    k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ (k.computable_pred_prime_specialization _ h))
  have a := iterated_function_convergence k s w.1 fun _ h => (w.2.2 _ h).boundary_divisor_structure_holds.1
  have b := iterated_function_convergence k s e.1 fun _ h => (e.2.2 _ h).weak.boundary_divisor_structure_holds.1
  unfold height_upper_bound_property_with_derivation_valuation bound_function_1 at weak
  unfold height_bound_counting_lift.adelic_transcendence_setup bound_function_2 at invariant_2
  unfold equal_sums_powers_main iterated_growth_fn_1 iterated_growth_fn_2
  exact ⟨⟨three w.2.1, a.1, a.2.1 weak.2.1, a.2.2.2.1 weak.2.2.1⟩, three e.2.1, b.2.2.1 invariant_2.2.1, b.2.2.2.2 invariant_2.2.2⟩

end bounded_height_framework.derivation_valuation_main
