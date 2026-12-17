module
public import Proofs.height_bound_admissible
public import Proofs.symmetric_matrix_determinant_height
public import Proofs.admissible_structure
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.effective_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype Matrix simultaneous_vanishing_lift
open scoped Nat

variable {g M : ℕ}

abbrev even_indexed_pair_type (g M : ℕ) : Type := {e : derivation_rank_kernel_structure g M // ∀ j, Even (e.1 j : ℕ) ∧ Even (e.2 j : ℕ)}

def eval_even_pair (τ : Matrix (Fin g) (Fin g) ℂ) (e : even_indexed_pair_type g M) (j : Fin g) : ℂ := rational_point_lattice_term {j} M τ 0 e

def shifted_eval_sum (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M)
    (P : MvPolynomial (Fin g) ℂ) : ℂ := ∑' n : (Fin g → ℤ) × (Fin g → ℤ),
  let u : Fin g → ℝ := fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M
  let u' : Fin g → ℝ := fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M
  eval (fun j => u j + Complex.I * u' j) P * theta_function_kernel τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) u *
    theta_function_kernel τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) u'

def modified_matrix_determinant (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → even_indexed_pair_type g M) × Fin g) :
    MvPolynomial (Fin g) ℂ := ((Matrix.of fun i l => C (eval_even_pair τ (q.1 i) l)).updateRow q.2 X).det

def product_over_groups (τ : Matrix (Fin g) (Fin g) ℂ) {s D : ℕ} (q : (Fin s → derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M) ×
    (Fin D → Fin s × (Fin g → even_indexed_pair_type g M) × Fin g)) : ℂ :=
  ∏ j, shifted_eval_sum τ (q.1 j) (∏ i with (q.2 i).1 = j, modified_matrix_determinant τ (q.2 i).2)

def inductive_hypothesis_scheme_admissible_structure_main_existence (M₀ : ℕ → ℕ → ℕ) (P : ∀ (g _ M : ℕ) (_ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L]
    [NumberField L], (L →+* ℂ) → (derivation_rank_kernel_structure g M → L) → Prop) : Prop :=
  ∀ g n, 2 ≤ g → 0 < M₀ g n ∧ ∀ M, 0 < M → M₀ g n ∣ M → ∀ τ, symmetric_positive_definite_imag τ → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L), proportional_to_embedding i (theta_series_zero_linear_term M τ) y → P g n M τ L i y

variable (M₀ : ℕ → ℕ → ℕ) (G : ℕ → ℕ)

def shifted_kernel_sum_bounds : Prop := inductive_hypothesis_scheme_admissible_structure_main_existence M₀ fun g n M τ _ _ _ _ _ => ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M, shifted_eval_sum τ c P ≠ 0

def height_bound_property_admissible_structure_main_existence_2 : Prop := inductive_hypothesis_scheme_admissible_structure_main_existence M₀ fun g n M τ L _ _ i y => ∀ s D, s + D ≤ n →
  ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : _ → L'),
    i'.comp (algebraMap L L') = i ∧ proportional_to_embedding i' (product_over_groups (M := M) (s := s) (D := D) τ) w ∧
      normalized_log_height_gaussian_theta_transformations_3 L w ≤ (D * (g + 1) + 2 * s + 1) * logHeight y + G (g + n + M) * finrank ℚ L

def determinant_nonvanishing_height : Prop := inductive_hypothesis_scheme_admissible_structure_main_existence M₀ fun g n M τ L _ _ i y =>
  let D := fun E : Fin g → even_indexed_pair_type g M => determinant_of_column_matrix M τ (Subtype.val ∘ E)
  D ≠ 0 ∧ ∀ w : _ → L, proportional_to_embedding i D w →
    (g + 2 - 1 / (n + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + n + M) * finrank ℚ L

def matrix_rank_height_property : Prop := inductive_hypothesis_scheme_admissible_structure_main_existence M₀ fun g n M τ L _ _ i y => ∀ (H : even_indexed_pair_type g M → Fin g → L)
  (Λ : Matrix (Fin g) (Fin g) ℂ), (∀ e, eval_even_pair τ e = (i ∘ H e) ᵥ* Λ) → ∀ D ≤ 2 * g ^ 3,
    bracket_ratio_sum_representation H D ((D - 1 / (n + 1 : ℝ)) * logHeight y - G (g + n + M) * finrank ℚ L)

def weighted_homogeneous_identity (s : ℕ) (R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M → even_indexed_pair_type g M → derivation_rank_kernel_structure g M →
    MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ) : Prop := ∀ a e e',
  (∀ c, main_estimates_and_descent s (R a e e' c) ∧ (R a e e' c).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) ∧
  ∀ τ, symmetric_positive_definite_imag τ → let r := fun c => aeval (fun o : Option _ => o.elim (root_of_unity_exponential M) (theta_series_zero_linear_term M τ)) (R a e e' c)
    ∑ c, r c * theta_series_zero_linear_term M τ c = 0 ∧ ∀ j k, 2 ^ g * theta_series_zero_linear_term M τ a ^ 2 *
      (eval_even_pair τ e j * eval_even_pair τ e' k + eval_even_pair τ e k * eval_even_pair τ e' j) = ∑ c, r c * rational_point_lattice_term {j, k} M τ 0 c

def existence_of_special_root : Prop := ∀ g M, 0 < M → 2 ∣ M → ∃ R, weighted_homogeneous_identity (g := g) (M := M) (G (g + M)) R

def construct_cone_data (T : ConeData g M) (R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M → even_indexed_pair_type g M →
    derivation_rank_kernel_structure g M → MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : cone_polynomial_data T.cone g where
  E := even_indexed_pair_type g M
  D E := T.D (Subtype.val ∘ E)
  R a e e' c := aeval (fun o : Option _ => o.elim T.root fun b => X (.inl (T.theta_equiv.symm b))) (R (T.theta_equiv a) e e' (T.theta_equiv c))
  U := U

def inductive_property_scheme_admissible_structure_main_existence (P : ∀ (g M _ : ℕ) (T : ConeData g M), cone_polynomial_data T.cone g → Prop) : Prop :=
  ∀ (g M s : ℕ) (T : ConeData g M) R U, valid_params_simultaneous_vanishing_lift g M → cone_structure_simultaneous_vanishing_lift T s → weighted_homogeneous_identity s R →
    (∀ α, main_estimates_and_descent s (U α) ∧ ∃ n a : ℕ, n ∣ s ! ^ a ∧ T.cone.Δ α = n • U α) → P g M s T (construct_cone_data T R U)

def property_holds_admissible_structure_main_existence_2 : Prop := inductive_property_scheme_admissible_structure_main_existence fun _ _ s _ 𝓗 => 𝓗.conditions (G s)

def commutativity_under_representation_2 : Prop := inductive_property_scheme_admissible_structure_main_existence fun _ _ _ _ 𝓗 => 𝓗.entropy_admissibility

def bounded_module_existence : Prop := inductive_property_scheme_admissible_structure_main_existence fun g M s T 𝓗 =>
  ∃ (N : ℕ) (F : geometric_data_bundle T.cone.quotient_ring_2 (complex_extension_type g) g) (ι : 𝓗.E → F.base_type_2), T.N₀ ∣ N ∧ N ∣ (G s)! ∧
    F.option_condition ∣ (G s)! ∧ F.rank ≤ G s ∧ F.helper_composition_qt ≤ G s ∧ card F.base_type ≤ s ∧
    (∀ a, ∃ c, F.coord a = algebra_map_coefficient M c) ∧ Nonempty (T.cone_fibration_structure N F) ∧
    char_zero_lambda_condition F ι (𝓗.cone_target_map rfl (Ideal.Quotient.mk T.cone.I))

def bounded_degree_existence_admissible_structure_main_existence : Prop := inductive_property_scheme_admissible_structure_main_existence fun _ _ s _ 𝓗 => ∃ b ≤ G s, 𝓗.matrix_data_bundle b (G s)

def dual_number_derivation_2 : Prop := ∀ (g M : ℕ) (T : ConeData g M) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), symmetric_positive_definite_imag τ → κ ≠ 0 →
  (∃ E, determinant_of_column_matrix M τ E ≠ 0) → ∃ x : T.cone.θ ⊕ T.cone.η → ℂ, (∀ P ∈ T.cone.I, aeval x P = 0) ∧
    (∀ a, x (.inl a) = κ * theta_series_zero_linear_term M τ (T.theta_equiv a)) ∧ aeval x T.root = root_of_unity_exponential M ∧
    (∀ f, aeval x (T.cone.W f) = T.c * κ ^ dimension_formula_g g * extended_frame_determinant M τ (T.phi_equiv_frame f)) ∧
    (∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * determinant_of_column_matrix M τ E) ∧ (∃ α, aeval x (T.cone.Δ α) ≠ 0) ∧
    ∀ v, cone_polynomial_data.busemann_retraction_structure T.cone x v → ∃ (μ : ℂ) (B : Matrix (Fin g) (Fin g) ℂ), B.IsSymm ∧
      ∀ a, v (.inl a) = μ * x (.inl a) + ∑ j, ∑ k, B j k * rational_point_lattice_term {j, k} M τ 0 (T.theta_equiv a)

def number_field_extension_property_admissible_structure_main_existence : Prop := inductive_property_scheme_admissible_structure_main_existence fun g M s T 𝓗 => ∀ N, M₀ g N ∣ M → ∀ τ, symmetric_positive_definite_imag τ → ∀ (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L) a₀, proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
  y (T.theta_equiv a₀) = 1 → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (x : _ → L') (E₀ : _),
    𝓗.good_function_structure_probabilistic_independence_bounds N (G (s + N + finrank ℚ L)) (y ∘ T.theta_equiv) x a₀ E₀

def modulus_growth_condition_admissible_structure_main_existence (M₁ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₁ g ∧ ∀ M, 0 < M → M₁ g ∣ M →
  valid_params_simultaneous_vanishing_lift g M ∧ ∀ s₀, ∃ s, s₀ ≤ s ∧ s ≤ G (g + M + s₀) ∧ ∃ T : ConeData g M, cone_structure_simultaneous_vanishing_lift T s

def bounding_function_admissible_structure_main_existence (g n : ℕ) : ℕ := 100 * (g + 1) ^ 8 * (n + 1)

def base_lift_conditions : Prop := shifted_kernel_sum_bounds M₀ ∧ ∀ G G', level_relation 1 G G' → height_bound_property_admissible_structure_main_existence_2 M₀ G' ∧ determinant_nonvanishing_height M₀ G'
def combined_threshold_property : Prop := ∀ M₁ G G', Lift G G' → shifted_kernel_sum_bounds M₁ → height_bound_property_admissible_structure_main_existence_2 M₁ G → determinant_nonvanishing_height M₁ G →
  matrix_rank_height_property (fun g n => M₁ g (bounding_function_admissible_structure_main_existence g n)) G'
def lift_preserves_existence_root : Prop := ∀ G G', Lift G G' → existence_of_special_root G'
def lift_preserves_admissible_structure_main_existence_3 : Prop := ∀ G G', Lift G G' → property_holds_admissible_structure_main_existence_2 G'
def lift_preserves_bounded_module : Prop := ∀ G G', Lift G G' → group_hypotheses_conjunction G → flatness_divisibility G → bounded_module_existence G'
def lift_preserves_multiplicative_bound : Prop := char_zero_construction → main_existence_statement_admissible_structure_main_existence → weighted_homogeneous_quotient_lift →
  ∀ G G', Lift G G' → group_hypotheses_conjunction G → bounded_module_existence G → bounded_degree_existence_admissible_structure_main_existence G'
def weighted_homogeneous_main_theorem : Prop := dual_number_derivation_2 → ∀ M₁ M₂ M₃ G G', Lift G G' →
  (uniform_height_bound_gte2 M₁ fun g n M d => G (g + n + M) * d) → determinant_nonvanishing_height M₂ G → matrix_rank_height_property M₃ G →
    number_field_extension_property_admissible_structure_main_existence (fun g n => M₁ g n * M₂ g n * M₃ g n) G'
def degree_height_monotonicity : Prop := genus2_frame_multiplicativity_gaussian_theta_transformations_3 → commutativity_under_representation_2 → ∀ M₁ M₂ G G', Lift G G' → (∀ g n, 2 ≤ g → 0 < M₂ g n) →
  modulus_growth_condition_admissible_structure_main_existence G M₁ → existence_of_special_root G → property_holds_admissible_structure_main_existence_2 G → bounded_degree_existence_admissible_structure_main_existence G → number_field_extension_property_admissible_structure_main_existence M₂ G → diophantine_approximation_main_6 G →
    height_bound_property_admissible_structure_main_existence_3 (fun g n => M₁ (max g 2) * M₂ (max g 2) (aux_bound_g_n (max g 2) n)) fun g n M d => G' (g + n + M + d)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
