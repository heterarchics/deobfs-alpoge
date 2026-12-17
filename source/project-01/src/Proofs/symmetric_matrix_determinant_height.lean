module
public import Proofs.cone_height_tangent
public import Proofs.gaussian_theta_degree_bound
public import Proofs.strong_growth_ackermann_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework_2.V.primcodable_structure NumberField Height Module Fintype Matrix

def symmetric_matrix_nonsingular_combination : Prop := ∀ (F τ : Type) [Field F] [CharZero F] [Finite τ] (k : ℕ)
  (B : τ → Matrix (Fin k) (Fin k) F), (∀ t, (B t).IsSymm) → (∀ x, (∀ t, B t *ᵥ x = 0) → x = 0) →
    ∃ N ∈ Submodule.span F (Set.range B ∪ {N | ∃ t t' C, N = B t * C * B t' - B t' * C * B t}), N.det ≠ 0

def height_correction_term_height_correction_bilinear_congruence {E τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] {g : ℕ} (B : τ → Matrix (Fin g) (Fin g) F)
    (H : E → Fin g → F) (q : τ → E × E) : F := (Matrix.of fun s t => H (q t).1 ⬝ᵥ B s *ᵥ H (q t).2).det

def maximal_nonvanishing_column {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) : Prop :=
  submatrix_det N col ≠ 0 ∧ ∀ col' : Fin (k + 1) → κ, submatrix_det N col' = 0

variable (G : ℕ → ℕ)

def height_bound_with_bilinear_form : Prop := ∀ (s g : ℕ) (θ E τ F : Type) [Fintype θ] [Fintype E] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (y : θ → F) (v : τ → θ → F) (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F)
  (r : θ × E × E × θ → F), card θ + card τ ≤ s → height_correction_term_height_correction_bilinear_congruence B H ≠ 0 → (∀ a e e', ∑ c, r (a, e, e', c) * y c = 0) →
  (∀ a e e' t, y a ^ 2 * (H e ⬝ᵥ B t *ᵥ H e') = ∑ c, r (a, e, e', c) * v t c) → y ≠ 0 →
    logHeight (height_correction_term_height_correction_bilinear_congruence B H) + (2 * card τ + 1) * logHeight y ≤
      logHeight (gauss_norm y v) + card τ * logHeight r + G s * finrank ℚ F

def height_bound_with_column_condition : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [NumberField F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E) (A : ℝ),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  maximal_nonvanishing_column N col → derivation_independence_property H ((2 * card τ - 2) * k) A →
    height_correction_term_height_correction_bilinear_congruence B H ≠ 0 ∧ 2 * logHeight (submatrix_det N col) + A ≤ k * logHeight (height_correction_term_height_correction_bilinear_congruence B H) + G s * finrank ℚ F

def growth_bound_G_of_sum : Prop := computable_bound_property_gaussian_theta_transformations fun N d n => G (N + d + n)

def valuation_integrality_condition_admissible_structure_main_existence (p : ℕ) {α S : Type} [Field S] (O : ValuationSubring S) (x ξ : α → S) (a : α) : Prop :=
  x a ≠ 0 ∧ ∀ b, x b / x a ∈ O ∧ (x a ^ p * ξ b - x b ^ p * ξ a) / x a ^ (2 * p) ∈ O

def polynomial_approximation_property_admissible_structure_main_existence (s ρ b : ℕ) {ι α β γ K : Type} [Field K] [CharZero K] (w : ι → K) (θ : α → ι) (u : β → ι)
    (v : γ → ι) : Prop := ∀ (p : ℕ) [Fact p.Prime], s < p → ∀ (d : ℕ) (z : Fin d → ι → entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p),
  (∀ j, zero_preserving_map w (z j)) → ∃ c : MvPolynomial ι (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p), (∀ j, aeval (z j) c ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) S] (O : ValuationSubring S) (x : ι → S) δ a,
      zero_preserving_map w x → is_good_delta p (bounded_integral_presentation.kernel_eval_hom w) x δ → valuation_integrality_condition_admissible_structure_main_existence p O (x ∘ θ) (fun b => δ (X (θ b))) a →
        ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))

def weighted_homogenization_evaluation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (s ρ b : ℕ) (ι α β γ : Type) [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (v : γ → ι) (T : E.τ → α), E.smooth_nonvanishing_theta_structure s w →
  card α + card β + card γ + ρ + b ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
  polynomial_approximation_property_admissible_structure_main_existence s ρ b w θ u v → ∀ (F : Type) [Field F] [NumberField F] (x : ι → F), finrank ℚ F ≤ s →
    zero_preserving_map w x → has_small_degree_annihilator (G s) (x ∘ θ ∘ T) ∨ logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

structure good_hypothesis (s : ℕ) (E : alg_indep_data_algebraic_independence_bounding) [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F] (w : ι → E.K) (a₀ : ι)
    (T : E.τ → ι) (shift_deriv : E.τ → Derivation ℚ E.K E.K) (x : ι → F) (v : E.τ → ι → F) : Prop where
  fg_implies_finite_span : E.smooth_nonvanishing_theta_structure s w
  one : w a₀ = 1
  free : w ∘ T = E.y
  dual : ∀ t t', shift_deriv t (E.y t') = if t = t' then 1 else 0
  evaluation_ratio_identity : zero_preserving_map (Sum.elim w fun q : E.τ × ι => shift_deriv q.1 (w q.2)) (Sum.elim x fun q => v q.1 q.2)

def cone_height_inequality : Prop := ∀ (s g b k : ℕ) (𝒞 : Cone) (𝓗 : cone_polynomial_data 𝒞 g) (E : alg_indep_data_algebraic_independence_bounding) [DecidableEq E.τ] [Nonempty E.τ]
  (F : Type) [Field F] [NumberField F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) a₀ (T : E.τ → 𝒞.θ) shift_deriv (x : 𝒞.θ ⊕ 𝒞.η → F) v E₀
  (col : Fin k → E.τ × 𝓗.E), 𝓗.conditions s → 𝓗.entropy_admissibility → b ≤ s → 𝓗.matrix_data_bundle b s → finrank ℚ F ≤ s →
  good_hypothesis s E w (.inl a₀) (.inl ∘ T) shift_deriv x v → 𝓗.is_open_point w → aeval w (𝓗.D E₀) ≠ 0 → (∃ f, aeval w (𝒞.W f) ≠ 0) →
  maximal_nonvanishing_column (fun e q => 𝓗.swap_properties w a₀ (fun l => shift_deriv q.1 (w l)) e q.2) col →
  let π := submatrix_det (fun e (q : E.τ × 𝓗.E) => 𝓗.swap_properties x a₀ (v q.1) e q.2) col
  has_small_degree_annihilator (G s) (x ∘ .inl ∘ T) ∨ logHeight (fun E => aeval x (𝓗.D E)) +
    (g - k) * logHeight (fun f => aeval x (𝒞.W f)) ≤ logHeight π + (g - k) * (𝒞.k₁ + 1) * logHeight (x ∘ .inl) +
      (logHeight π + logHeight (x ∘ .inl) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

def field_extension_height_bound_admissible_structure_main_existence : Prop := ∀ (s : ℕ) (θ : Type) [Fintype θ] (E : alg_indep_data_algebraic_independence_bounding) [DecidableEq E.τ] (L L' : Type) [Field L]
  [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (w : θ → E.K) a₀ T shift_deriv (y : θ → L) (v : E.τ → θ → L'),
  finrank ℚ L ≤ s → good_hypothesis s E w a₀ T shift_deriv (algebraMap L L' ∘ y) v → has_small_degree_annihilator (G s) (y ∘ T) ∨
    normalized_log_height_gaussian_theta_transformations_3 L (gauss_norm (algebraMap L L' ∘ y) v) ≤
      (card E.τ + 1 + 1 / (s + 1 : ℝ)) * logHeight y + Real.log |(discr L : ℝ)| + G s

def algebraic_independence_or_height_bound : Prop := ∀ (s : ℕ) (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (a₀ : ι), card ι ≤ s → (∀ i, bounded_height_number_field_conditions s (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → x a₀ = 1 →
  has_small_degree_annihilator (G s) (fun t : T => x t) ∨ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K)
    (h : AlgebraicIndependent ℚ fun t : T => w t) (shift_deriv : T → Derivation ℚ K K) (v : T → ι → F),
      good_hypothesis (G s) (alg_indep_data_algebraic_independence_bounding.mk K T _ h) w a₀ Subtype.val shift_deriv x v

def aux_bound_g_n (g n : ℕ) : ℕ := 100 * (g + 1) ^ 2 * (n + 1)

def universal_quantifier_over_fields (P : ∀ (_ _ _ : ℕ) (θ η L L' : Type) [Fintype θ] [Fintype η] [Field L] [NumberField L] [Field L'],
    (θ → L) → (θ ⊕ η → L') → Prop) : Prop :=
  ∀ (s g n b : ℕ) (𝒞 : Cone) (𝓗 : cone_polynomial_data 𝒞 g) (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀, 𝓗.conditions s → 𝓗.entropy_admissibility → b + n ≤ s → 𝓗.matrix_data_bundle b s →
    𝓗.good_basis_data (aux_bound_g_n g n) s y x a₀ E₀ → P s g n 𝒞.θ 𝒞.η L L' y x

def equiv_structure (g n C : ℕ) {θ L : Type} [Field L] [NumberField L] (y : θ → L) : Prop :=
  2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C

def matrix_reduction_relation : Prop := universal_quantifier_over_fields fun s g n θ η _ _ _ _ _ _ _ y x => ∀ s', s ≤ s' → ∀ (T : Finset (θ ⊕ η))
  (ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ), (∀ t ∈ T, t.isLeft) → (∀ i, bounded_height_number_field_conditions s' (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding T ρ x →
    has_small_degree_annihilator (G s') (fun t : T => x t) ∨ equiv_structure g n (G s') y

def diophantine_approximation_main_4 : Prop := universal_quantifier_over_fields fun s g n _ _ _ _ _ _ _ _ _ y _ => equiv_structure g n (G s) y

def combined_conclusion_height_bound_roth_theorem : Prop := bounded_integral_presentation.approximation_condition_weighted_triple_approximation G ∧ bounded_integral_presentation.theta_algebraicity_bound_property G ∧ bounded_integral_presentation.finite_set_extension_ideal_saturation_main_theorems G ∧ bounded_integral_presentation.bounded_integer_combination_independence G ∧
  bounded_integral_presentation.bounded_integer_combination_adjoin G ∧ bounded_integral_presentation.polynomial_height_bound_bounded_integral_presentation G

def lift_implies_target : Prop := ∀ G G', Lift G G' → height_bound_with_bilinear_form G'
def polynomial_homogenization_lift : Prop := ∀ G G', Lift G G' → combined_conclusion_height_bound_roth_theorem G → V.height_bound_framework_2.shift_difference_property G → field_extension_height_bound_admissible_structure_main_existence G'
def lift_preserves_independence_bound : Prop := ∀ G G', Lift G G' → combined_conclusion_height_bound_roth_theorem G → algebraic_independence_or_height_bound G'
def prop_chain_2 : Prop := ∀ G G', level_relation 1 G G' → matrix_reduction_relation G → diophantine_approximation_main_4 G'

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
