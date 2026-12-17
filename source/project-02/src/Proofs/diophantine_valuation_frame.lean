import Proofs.diophantine_approximation_conjecture
import Proofs.scheme_height_bounds
import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

set_option linter.unusedVariables false

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s : ℕ} (b : Fin s → k)

def tree_truncation_data (N w : ℕ) (φ : K) : Prop := ∀ Q, frame_point_condition X b N Q → v (Q.val φ) * (⨅ l, v (Q.val X.x - b l)) ^ w ≤ 1

def bounded_dependence_structure (p : k[X]) (m : ℕ) (a A : ℝ) : Prop := ∀ i j, j ≠ i → a * val_ev_dominated_by_const v p (b i) (v (b i - b j)) ≤
  A * (∏ l ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l))) ^ m

def eventually_proj_converges (r R : ℝ) : Prop := 0 < r ∧ ∀ i j, j ≠ i → r ≤ v (b i - b j) ∧ v (b i - b j) ≤ R

end

section

variable {E K : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] (A : Set K)
  (X : Frame dual_algebraic_closure_Q K) (m : ℕ)

structure matrix_valuation_structure {N : ℕ} (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E)
    (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E) : Prop where
  mem : ∀ j, f j ∈ A
  basis : LinearIndependent dual_algebraic_closure_Q f ∧ Submodule.span dual_algebraic_closure_Q (.range f) = X.R m 0
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : dual_algebraic_closure_Q →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    lindelof_integral σ m (∑ j, up (γ v i j) • f j) X.x ≤ 1
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue dual_algebraic_closure_Q ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    valuation_subring_iff_abs_val_le_one V v' → ∃ c ∈ V, ∃ u ∈ A, ∑ j, up (γ' v i j) • f j = c * (X.D u / u) ^ m
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

variable (E) in
def height_bound_property_diophantine_approximation_main_8 (h : ℝ) : Prop := ∀ (N : ℕ) (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) γ',
  matrix_valuation_structure A X m f γ γ' → atom_2 γ γ' ≤ h

def canonical_submodule_pair (C : smooth_proper_integral_curve E) (j : C.field →+* K) : Prop :=
  (∀ a : E, j (algebraMap E _ a) = algebraMap dual_algebraic_closure_Q K (up a)) ∧ adjoin dual_algebraic_closure_Q (Set.range j) = ⊤

end

def bounded_frame_property (N₀ N w : ℕ) (p : ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] (_ : Frame dual_algebraic_closure_Q K) (s : ℕ),
    (Fin s → dual_algebraic_closure_Q) → Prop) : Prop :=
  universal_quantification_over_frames_main_approximation_theorem fun K _ _ X s b => degree_2 X + s ≤ N₀ → w * N₀ ^ 2 + N₀ ≤ N → 0 < w → p K X s b

def frame_invariant_predicate (p : ∀ (E K : Type) [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K]
    (C : smooth_proper_integral_curve E), (C.field →+* K) → Prop) : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q]
  [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (C : smooth_proper_integral_curve E) (j : C.field →+* K), canonical_submodule_pair C j → p E K C j

def bounded_by_Q : Prop := ∀ N₀ N w, bounded_frame_property N₀ N w fun K _ _ X _ b => {Q | frame_point_condition X b N Q}.Finite ∧
  ∀ (r : ℕ) (f : Fin r → K), LinearIndependent dual_algebraic_closure_Q f → (∀ j, f j ∈ X.R w 0) → ∃ Q : Fin r → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K,
    (∀ j, frame_point_condition X b N (Q j) ∧ (Q j).val X.x ∉ Set.range b) ∧ (Matrix.of fun i j => (Q j).val (f i)).det ≠ 0

def valuation_matrix_supremum_identity : Prop := ∀ (E P : Type) [Field E] [Finite P] (v : AbsoluteValue E ℝ) (r : ℕ) (a : Fin r → P → E),
  (∃ Q : Fin r → P, (Matrix.of fun i j => a i (Q j)).det ≠ 0) → ∃ γ : Matrix (Fin r) (Fin r) E,
    v γ.det * ⨆ Q : Fin r → P, v (Matrix.of fun i j => a i (Q j)).det = 1 ∧ ∀ i y, v (∑ j, γ i j * a j y) ≤ 1

def bounded_eval_degree_bound : Prop := ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (p : dual_algebraic_closure_Q[X]) (c e : dual_algebraic_closure_Q) (N : ℕ) (Λ : Finset ℕ) (t : ℝ), e ≠ 0 →
  (∀ l ∈ Λ, l ≤ N ∧ v (p.eval (c + l * e)) ≤ t) → p.natDegree < Λ.card →
    (IsNonarchimedean v → v N.factorial ^ N * val_ev_dominated_by_const v p c (v e) ≤ t) ∧
      ((∀ j : ℕ, v j = j) → val_ev_dominated_by_const v p c (v e) ≤ (N + 1) ^ (N + 1) * t)

def nonarchimedean_valuation_bound_diophantine_approximation_main_8 : Prop := ∀ N₀ N w, ∃ A : ℝ, bounded_frame_property N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ), ∀ φ ∈ X.R w 0,
  tree_truncation_data v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → bounded_dependence_structure v b (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → bounded_dependence_structure v b (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i)) (w * i) 1 A)

def nonarchimedean_density_approximation : Prop := ∀ N₀ N w, bounded_frame_property N₀ N w fun K _ _ X _ b => ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ), IsNonarchimedean v →
  ∀ φ ∈ X.R w 0, tree_truncation_data v X b N w φ → ∀ V, valuation_subring_iff_abs_val_le_one V v →
    ∃ i, (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap dual_algebraic_closure_Q K (b i)) ^ w ∈ V

def vanishing_at_points : Prop := universal_quantification_over_frames_main_approximation_theorem fun _ _ _ X _ b => ∀ w i : ℕ, 0 < w → 0 < i → ∀ φ ∈ X.R w 0, ∀ l,
  (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i)).eval (b l) = 0

def is_convex_comb_tag : Prop := ∀ (s m : ℕ) (b : Fin s → ℂ) (p : ℂ[X]) (A r R : ℝ) (T : ℂ) (i : Fin s), 2 ≤ s → 0 < m →
  eventually_proj_converges (fun z : ℂ => ‖z‖) b r R → p.natDegree ≤ (s - 2) * m → p.eval (b i) = 0 → bounded_dependence_structure (fun z : ℂ => ‖z‖) b p m 1 A →
  (∀ l, ‖T - b i‖ ≤ ‖T - b l‖) → ‖p.eval T‖ ≤ (s * m + 1) * 2 ^ (s * m) * A *
    (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m * min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))

def complex_embedding_bound : Prop := ∀ N₀ N w, ∃ A : ℝ, bounded_frame_property N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  tree_truncation_data (fun a => ‖χ (algebraMap dual_algebraic_closure_Q K a)‖) X b N w φ → eventually_proj_converges (fun a => ‖χ (algebraMap dual_algebraic_closure_Q K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap dual_algebraic_closure_Q K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def complex_integral_bound : Prop := ∀ δ > (0 : ℝ), ∃ A : ℝ, ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def rational_scaling_bound : Prop := ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, bounded_frame_property N₀ N w fun K _ _ X _ b => ∀ (σ : dual_algebraic_closure_Q →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, tree_truncation_data (fun a => ‖σ a‖) X b N w φ → eventually_proj_converges (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → lindelof_integral σ w ((q : dual_algebraic_closure_Q) • φ) X.x ≤ 1

def has_basis_decomposition : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ S : Finset K, ∃ Z : Finset dual_algebraic_closure_Q,
  universally_over_number_fields fun E _ _ _ => (∀ a ∈ Z, is_rational_over E a) → ∀ φ ∈ S, C.is_fixed E φ

def height_sum_bound_diophantine_approximation_main_8 : Prop := ∀ N₀ : ℕ, ∃ A : ℝ, universally_over_number_fields fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ eventually_proj_converges v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def linear_independence_determinant : Prop := ∀ N₀ N w, bounded_frame_property N₀ N w fun K _ _ X _ b => ∀ (r : ℕ) (f : Fin r → K),
  LinearIndependent dual_algebraic_closure_Q f → (∀ j, f j ∈ X.R w 0) → ∃ Z : Finset dual_algebraic_closure_Q, universally_over_number_fields fun E _ _ _ => (∀ a ∈ Z, is_rational_over E a) →
    (∀ T : Ext E, {v | sup_weighted_function_def (T.fin v) X b N w f ≠ 1}.Finite) ∧
    ∀ v : AbsoluteValue E ℝ, ∃ γ : Matrix (Fin r) (Fin r) E, ∀ v' : AbsoluteValue dual_algebraic_closure_Q ℝ, (∀ a, v' (up a) = v a) →
      v γ.det * sup_weighted_function_def v' X b N w f = 1 ∧ ∀ i, tree_truncation_data v' X b N w (∑ j, up (γ i j) • f j)

def genus_bound_with_ratios : Prop := ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ,
  induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (f : Fin r → K),
  frame_branch_points_bound C X b N₀ → LinearIndependent dual_algebraic_closure_Q f → Submodule.span dual_algebraic_closure_Q (.range f) = X.R w 0 → ∃ Z : Finset dual_algebraic_closure_Q,
    universally_over_number_fields fun E _ _ _ => is_rational_over F ≤ is_rational_over E → (∀ a ∈ Z, is_rational_over E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), matrix_valuation_structure {y | C.is_fixed E y} X w f γ γ' ∧
        T.sum_phi (fun v => -Real.log (sup_weighted_function_def v X b N w f)) ≤ atom_2 γ γ' + finrank ℚ E * (ε * ht b + A)

def frame_existence_diophantine_approximation_main_8 : Prop := induction_on_degree fun _ K _ _ _ _ _ _ C =>
  ∃ (X : Frame dual_algebraic_closure_Q K) (s N₀ : ℕ) (b : Fin s → dual_algebraic_closure_Q), frame_branch_points_bound C X b N₀

def evaluation_compatibility_diophantine_approximation_main_8 : Prop := frame_invariant_predicate fun E _ _ _ _ _ _ C j => ∀ (σ : dual_algebraic_closure_Q →+* ℂ) (m : ℕ) (φ t : C.field),
  lindelof_integral σ m (j φ) (j t) = lindelof_integral (σ.comp (algebraMap E dual_algebraic_closure_Q)) m φ t

def polynomial_valuation_transfer_diophantine_approximation_main_8 : Prop := frame_invariant_predicate fun E K _ _ _ _ _ C j => ∀ (F : Type) [Field F] [Algebra F dual_algebraic_closure_Q] (n : ℕ)
  (P : integral_data F K n) (X : Frame dual_algebraic_closure_Q K) (σ : dual_algebraic_closure_Q →+* ℂ) (m : ℕ), (∀ y, P.is_fixed F y → y ∈ Set.range j) → P.is_fixed F X.x →
  ∀ φ ∈ Set.range j, lindelof_integral σ m φ X.x ≤ 1 → (2 ≤ m → trace_integral_bound P X σ m φ) ∧ (0 < m → trace_integral_bound P X σ (m * 2) (φ ^ 2))

def high_rank_index_type : Prop := induction_on_degree fun F K _ _ _ _ _ _ P => ∀ (X : Frame dual_algebraic_closure_Q K) (s N₀ m : ℕ) (b : Fin s → dual_algebraic_closure_Q),
  frame_branch_points_bound P X b N₀ → 0 < m → ∃ B : ℝ, universally_over_number_fields fun E _ _ _ => ∀ (C : smooth_proper_integral_curve E) (j : C.field →+* K), canonical_submodule_pair C j →
    (∀ y, P.is_fixed F y → y ∈ Set.range j) → height_bound_property_diophantine_approximation_main_8 E (Set.range j) X m (finrank ℚ E * B)

def frame_height_equivalence : Prop := frame_invariant_predicate fun E K _ _ _ _ _ C j => ∀ (X : Frame dual_algebraic_closure_Q K) (m : ℕ) (h : ℝ), X.x ∈ Set.range j →
  0 < m → (mordell_weil_height_bound C m h ↔ height_bound_property_diophantine_approximation_main_8 E (Set.range j) X m h)

def exists_polynomial_solution : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F),
  ∃ (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), quadratic_extension_data n z G

def Base : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (n : ℕ) (z : Fin 2 → C.field)
  (G : MvPolynomial (Fin 2) F), quadratic_extension_data n z G → ∃ (K : Type) (_ : Field K) (_ : Algebra F dual_algebraic_closure_Q) (_ : Algebra dual_algebraic_closure_Q K)
    (_ : alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K) (j : C.field →+* K) (P : integral_data F K n), canonical_submodule_pair C j ∧ genus_2 dual_algebraic_closure_Q K = C.genus_2 ∧
      finrank ℚ F * P.H ≤ sum_log_height_coefficients G ∧ 0 ≤ P.H ∧ ∀ y, P.is_fixed F y ↔ y ∈ Set.range j

def valuation_frame_condition_diophantine_approximation_main_8 : Prop := frame_invariant_predicate fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : integral_data F K n) (X : Frame dual_algebraic_closure_Q K)
  (l : FinitePlace F) (ν : ℕ), 2 ≤ genus_2 dual_algebraic_closure_Q K → (∀ y, P.is_fixed F y ↔ y ∈ Set.range j) → P.is_fixed F X.x →
    exists_bounded_formally_smooth_model C (l.maximalIdeal.valuation F).valuationSubring ν → special_place_condition P X (genus_2 dual_algebraic_closure_Q K) l ν

def structure_embedding : Prop := frame_invariant_predicate fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : integral_data F K n),
  (∀ y, P.is_fixed F y ↔ y ∈ Set.range j) → universally_over_number_fields fun E _ _ _ => ∀ [Algebra F E] (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X),
    (∀ a : F, up (algebraMap F E a) = up a) → scheme_pullback_condition p →
      ∃ j' : C'.field →+* K, canonical_submodule_pair C' j' ∧ ∀ y, P.is_fixed E y ↔ y ∈ Set.range j'

def has_disjoint_union_axioms : Prop := ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, frame_invariant_predicate fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : integral_data F K n)
  (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (V : ℝ), (∀ y, P.is_fixed F y ↔ y ∈ Set.range j) → frame_branch_points_bound P X b N₀ →
    scheme_height_bounds.diophantine_approximation_main_3 X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ height_one_set C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

def theorem_type_1_lattice_reduction_implies_bounded : Prop := conjecture_bundle_reduced_basis_valuation → Val.entropy_admissibility → bounded_by_Q
def theorem_type_2_valuation_matrix_supremum : Prop := valuation_matrix_supremum_identity
def theorem_type_3_bounded_eval_degree : Prop := bounded_eval_degree_bound
def theorem_type_4 : Prop := conjecture_bundle_reduced_basis_valuation → Val.entropy_admissibility → existence_of_recurrence_for_frame_elements → bounded_eval_degree_bound → nonarchimedean_valuation_bound_diophantine_approximation_main_8
def theorem_type_5 : Prop := Val.entropy_admissibility → Val.valuation_subring_membership_criterion_valuation_main_theorems → nonarchimedean_valuation_bound_diophantine_approximation_main_8 → nonarchimedean_density_approximation
def theorem_type_6 : Prop := conjecture_bundle_reduced_basis_valuation → Val.entropy_admissibility → vanishing_at_points
def prop_6_premise_chain : Prop := is_convex_comb_tag
def theorem_type_8 : Prop := Val.entropy_admissibility → nonarchimedean_valuation_bound_diophantine_approximation_main_8 → vanishing_at_points → is_convex_comb_tag → complex_embedding_bound
def theorem_type_9_complex_integral_bound : Prop := complex_integral_bound
def theorem_type_10 : Prop := Val.entropy_admissibility → complex_embedding_bound → complex_integral_bound → rational_scaling_bound
def theorem_type_10_lattice_axioms_to_valuation_compat : Prop := has_basis_decomposition
def prop_implies_diophantine_approximation_main_8 : Prop := main_hypotheses_bundle_main_approximation_theorem → height_sum_bound_diophantine_approximation_main_8
def prop_chain_to_diophantine_approximation_main_8_2 : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_recurrence_for_frame_elements → bounded_by_Q → valuation_matrix_supremum_identity → linear_independence_determinant
def prop_chain_to_diophantine_approximation_main_8_3 : Prop := main_hypotheses_bundle_main_approximation_theorem → nonarchimedean_density_approximation → rational_scaling_bound → has_basis_decomposition → height_sum_bound_diophantine_approximation_main_8 → linear_independence_determinant → genus_bound_with_ratios
def prop_chain_to_diophantine_approximation_main_8_4 : Prop := conjecture_bundle_reduced_basis_valuation → scalar_compatibility_main_approximation_theorem → frame_existence_diophantine_approximation_main_8
def prop_scheme_implies_diophantine_approximation_main_8_2 : Prop := Scheme.scheme_data_bundle → evaluation_compatibility_diophantine_approximation_main_8
def prop_scheme_chain_to_diophantine_approximation_main_8_2 : Prop := conjecture_bundle_reduced_basis_valuation → Scheme.scheme_data_bundle → Scheme.transcendental_derivation_structure → Scheme.frame_integral_criterion → evaluation_compatibility_diophantine_approximation_main_8 → polynomial_valuation_transfer_diophantine_approximation_main_8
def prop_chain_to_height_implication_chain : Prop := conjecture_bundle_reduced_basis_valuation → main_hypotheses_bundle_main_approximation_theorem → frame_extension_data_bundle → local_determinant_bound → bounded_by_Q → polynomial_valuation_transfer_diophantine_approximation_main_8 → high_rank_index_type
def prop_scheme_chain_to_diophantine_approximation_main_8_3 : Prop := conjecture_bundle_reduced_basis_valuation → main_hypotheses_bundle_main_approximation_theorem → Scheme.scheme_data_bundle → Scheme.transcendental_derivation_structure → Scheme.galois_automorphisms_alg_closure → Scheme.frame_membership_condition →
  Scheme.frame_span_and_basis_condition → Scheme.valuation_subring_extension_scheme_theoretic_main → Scheme.transcendental_derivative_proportionality → evaluation_compatibility_diophantine_approximation_main_8 → frame_height_equivalence
def prop_scheme_implies_diophantine_approximation_main_8_3 : Prop := Scheme.scheme_data_bundle → exists_polynomial_solution
def tower_bound_monotonicity : Prop := Scheme.scheme_data_bundle → Scheme.transcendental_derivation_structure → Scheme.galois_automorphisms_alg_closure → Scheme.frame_span_and_basis_condition → Scheme.frame_height_bound_existence →
  Scheme.dynamical_system_data → Base
def prop_scheme_chain_to_diophantine_approximation_main_8_4 : Prop := conjecture_bundle_reduced_basis_valuation → Scheme.scheme_data_bundle → Scheme.transcendental_derivation_structure → Scheme.chart_data_matrix_quadratic_forms → Scheme.frame_transfer_condition → valuation_frame_condition_diophantine_approximation_main_8
def multi_implication_prop : Prop := Scheme.scheme_data_bundle → main_hypotheses_bundle_main_approximation_theorem → structure_embedding
def statement_triple_implies_k : Prop := smooth_proper_integral_curve.base_change_compatibility_condition → main_hypotheses_bundle_main_approximation_theorem → genus_bound_with_ratios → frame_height_equivalence → structure_embedding → has_disjoint_union_axioms
def prop_long_chain_to : Prop := conjecture_bundle_reduced_basis_valuation → smooth_proper_integral_curve.base_change_compatibility_condition → main_hypotheses_bundle_main_approximation_theorem → genus_bound_with_ratios → frame_existence_diophantine_approximation_main_8 → high_rank_index_type → frame_height_equivalence →
  exists_polynomial_solution → Base → structure_embedding → height_set_well_defined
def prop_longest_chain_to : Prop := main_hypotheses_bundle_main_approximation_theorem → Scheme.zero_length_chain_from_property → polynomial_valuation_transfer_diophantine_approximation_main_8 → frame_height_equivalence → Base → valuation_frame_condition_diophantine_approximation_main_8 → structure_embedding →
  has_disjoint_union_axioms → height_set_well_defined → (∀ g, 2 ≤ g → smooth_proper_integral_curve.uniform_height_bound_conjecture_field_extension_valuation g) → uniform_height_bound_statement_scheme_height_bounds → height_difference_bound_scheme_height_bounds_2

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
