import Proofs.height_conjecture_bundle_2

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup
open bounded_height_framework.V.adelic_transcendence_setup.weighted_family bounded_height_framework.V.height_bound_framework_2
open Fintype (card)

def mv_polynomial_var_image (X : reduction_problem_data) : Fin (X.m + X.s) → X.K := X.y ∘ finSumFinEquiv.symm

structure derivation_structure_height_conjecture_bundle (X : reduction_problem_data) where
  shift_deriv : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K)
  basis : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (mv_polynomial_var_image X)
  fg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG
  top_fg : (⊤ : IntermediateField ℚ X.K).FG
  dual : ∀ i j, shift_deriv i (mv_polynomial_var_image X j) = if i = j then 1 else 0
  vertical : ∀ a, shift_deriv (Fin.natAdd X.m a) = X.D a

abbrev derivation_structure_height_conjecture_bundle.local_deriv_bound {X : reduction_problem_data} (A : derivation_structure_height_conjecture_bundle X) : reduction_problem_data where
  K := X.K
  κ := ⊥
  fg_condition := IntermediateField.fg_bot
  fg := A.fg
  s := X.m + X.s
  T := mv_polynomial_var_image X
  basis := A.basis
  D := A.shift_deriv
  vertical i x hx := by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact (A.shift_deriv i).map_algebraMap q
  dual := A.dual
  γ := Empty
  ι := X.γ ⊕ X.ι
  c := Empty.elim
  w := Sum.elim X.c X.w
  m := 0
  j := Fin.elim0
  z := X.z
  isLocal := X.isLocal
  mem := ⟨fun k => k.elim, Sum.rec X.mem.1 X.mem.2.1, fun i => by
    unfold mv_polynomial_var_image
    rcases h : finSumFinEquiv.symm i with k | a
    · simpa [h, reduction_problem_data.y] using X.mem.1 (X.j k)
    · simpa [h, reduction_problem_data.y] using X.mem.2.2 a⟩

def transcendence_basis_derivations_2 : Prop := ∀ (X : reduction_problem_data) (g : ℕ), X.has_nat_size g → ∃ A : derivation_structure_height_conjecture_bundle X, A.local_deriv_bound.has_nat_size (2 * g) ∧
  IsTranscendenceBasis ℚ X.y ∧ ∀ (R : Type) [CommRing R] (φ : X.K → R) (e : ℕ),
    (bounded_algebraic_dependence e (φ ∘ A.local_deriv_bound.y) ↔ bounded_algebraic_dependence e (φ ∘ X.y)) ∧
      ∀ f, bounded_dependence_with_constant e (φ ∘ A.local_deriv_bound.y) f ↔ bounded_dependence_with_constant e (φ ∘ X.y) f

def matrix_det_block_formula : Prop := ∀ (F : Type) [Field F] (m s : ℕ) (k : Fin m) (d : Fin m → F)
  (M : Matrix (Fin (m + s)) (Fin (m + s)) F) (c : Fin s → F),
  (∀ i ≠ k, ∀ r, M r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0) →
  (∀ b, M (Fin.castAdd s k) (Fin.natAdd m b) + ∑ a, c a * M (Fin.natAdd m a) (Fin.natAdd m b) = 0) →
    M.det = (∏ i ∈ Finset.univ.erase k, d i) * (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det *
      (M (Fin.castAdd s k) (Fin.castAdd s k) + ∑ a, c a * M (Fin.natAdd m a) (Fin.castAdd s k))

def approximation_by_ring_integers : Prop := ∀ (Φ κ τ : Type) [Fintype Φ] [Fintype κ] [Fintype τ] (E : Finset Nat.Primes) (Λ : ℝ)
  (f : Φ → ℚ) (m : Φ → τ → ℚ) (h : Φ → κ → ℚ), small_element_factorization E Λ f m →
  (∀ k w, ∃ c : τ → ℚ, ∀ φ, weighted_norm_adelic_transcendence_setup w (h φ k + ∑ a, c a * m φ a) ≤ bound Λ w) →
    ∃ c : κ → τ → ℚ, small_element_factorization E (Λ + card τ) f fun φ => Sum.elim (fun k => h φ k + ∑ a, c k a * m φ a) (m φ)

def matrix_height_transfer : Prop := ∀ (F ι Φ τ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype Φ] [Fintype τ] (N : ℕ)
  (E : Finset Nat.Primes) (Λ : ℝ) (x : ι → F) (ℓ : ι → τ → F) (f : Φ → ℚ) (m : Φ → τ → ℚ) (e : Matrix τ τ ℚ), 0 < N →
  (∀ l, x l ≠ 0) → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → (small_element_factorization E Λ f fun φ => e *ᵥ m φ) →
  (∀ l, compatible_extension N (x l) (ℓ l) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    MainHypothesis (Λ + 2 * N + card Φ) x fun a l => N * ∑ b, (e a b : F) * (x l * ℓ l b)

def finite_place_uniformizer : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  ∃ π : F, w π = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹

variable (G : ℕ → ℕ)

def row_height_bound_property : Prop := ∀ (X : reduction_problem_data) (A : derivation_structure_height_conjecture_bundle X) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J →
  X.fiber_data_structure g Φ → ∀ k : Fin X.m, ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
    weighted_norm_adelic_transcendence_setup w (t * X.row A.shift_deriv f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w

def approximation_bounds_2 : Prop := ∀ (X : reduction_problem_data) (A : derivation_structure_height_conjecture_bundle X) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  X.commutator_square_condition G g J → uniform_measure_bound g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ, e.det ≠ 0 ∧
    small_element_factorization E (top_val E + J / (g + 1)) (fun f : Φ => X.z.val f) fun f : Φ => e *ᵥ X.row A.shift_deriv f

def lifted_derivative_evaluation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) [DecidableEq E.τ] (g : ℕ) (ι F : Type) [Fintype ι] [Field F] (x : ι → E.K)
  (D : E.τ → Derivation ℚ E.K E.K) (z : pointed_stalk_hom E.K F), IsTranscendenceBasis ℚ E.y →
  (∀ i j, D i (E.y j) = if i = j then 1 else 0) → E.good_tuple_structure_truncated_gauge_approximation g x → exponent_bound_membership (G g) E.y z →
    (∀ a l, z.val (D a (x l) / x l) = z.val (D a (x l)) / z.val (x l)) ∧
    (∀ a, tangent_direction_condition g (z.val ∘ x) fun l => z.val (D a (x l))) ∧
      basis_decomposition_data g (G g) (z.val ∘ x) fun a l => z.val (D a (x l))

def minpoly_height_bound_property : Prop := ∀ (X : reduction_problem_data) (g : ℕ) (J : ℝ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F)
  (α : ι → Fin (finrank ℚ F + 1) → X.ι), X.commutator_square_condition G g J → card ι ≤ g → finrank ℚ F ≤ g → (∀ l, x l ≠ 0) →
  (∀ l k, X.z.val (X.w (α l k)) = (minpoly ℚ (x l)).coeff k) → auxiliary_system_exists_height_conjecture_bundle g (G g) (J / (g + 1)) x

def poly_height_lift : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
  (finrank ℚ F ≤ g → ht x ≤ g → bounded_algebraic_dependence (G g) fun _ : Fin 1 => x) ∧
    ((bounded_algebraic_dependence g fun _ : Fin 1 => x) → ht x ≤ G g)

def log_height_inequality_height_conjecture_bundle : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (a : F), finrank ℚ F ≤ g → a ≠ 0 → a ≠ 1 →
  logHeight₁ a ≤ (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), chart_data_matrix_quadratic_forms.cone_height w) + Real.log |(discr F : ℝ)| +
    logHeight₁ a / (g + 1) + G g

def main_theorem_implication_chain_height_conjecture_bundle : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → finite_places_bijection.derivation_span_by_transcendence_basis → transcendence_basis_derivations_2
def matrix_height_implication_height_conjecture_bundle_3 : Prop := finite_place_evaluation → matrix_height_transfer
def lift_preserves_property_a_height_conjecture_bundle : Prop := matrix_det_block_formula → adelic_transcendence_setup.modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G →
  field_derivative_bound G → row_height_bound_property G'
def lift_preserves_property_b_height_conjecture_bundle_3 : Prop := bound_transfer_lemma → height_bound_framework_2.modular_forms_eisenstein_galois.finite_set_extension_to_large_set → approximation_by_ring_integers → ∀ G G', Lift G G' →
  evaluation_at_maximal_ideal G → row_height_bound_property G → height_bound_framework_2.weighted_family.padic_matrix_existence G → approximation_bounds_2 G'
def lift_preserves_property_c_height_conjecture_bundle_3 : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G →
  has_nat_size.cramer_rule_determinant G → lifted_derivative_evaluation G'
def lift_preserves_property_d_height_conjecture_bundle_3 : Prop := bound_transfer_lemma → transcendence_basis_derivations_2 → matrix_height_transfer → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G →
  height_bound_framework_2.weighted_family.auxiliary_transfer_statement G → transcendence_height_bounds.number_field_valuation_bound_approximation_derivation_extension G → approximation_bounds_2 G → lifted_derivative_evaluation G → minpoly_height_bound_property G'
def lift_preserves_property_e_height_conjecture_bundle : Prop := height_bound_framework_2.weighted_family.minpoly_coeff_height_bound_height_bounds_transfer → ∀ G G', Lift G G' → parametrized_height_bounds.log_height_bounds_2 G → poly_height_lift G'
def lift_preserves_property_f_height_conjecture_bundle : Prop := recursive_height_bound_chain.exists_good_structure → height_bound_framework_2.weighted_family.minpoly_coeff_height_bound_height_bounds_transfer → ∀ G H G', good_function_structure_probabilistic_independence_bounds G → (∀ b, G b ≤ H b) →
  Lift H G' → rational_point_bound_property G H → minpoly_height_bound_property G → poly_height_lift H → main_height_conjecture G'
def lift_preserves_property_g_height_conjecture_bundle : Prop := finite_place_evaluation → ∀ G G', Lift G G' → poly_height_lift G → main_height_conjecture G → auxiliary_vector_height_bound G'
def log_bound_finite_support_2 : Prop := finite_place_evaluation → ∀ G G', Lift G G' → height_bound_from_witness G → auxiliary_vector_height_bound G → generalized_height_inequality G'
def single_object_property : Prop := finite_place_evaluation → finite_place_uniformizer → ∀ G, main_height_conjecture G → multilinear_height_inequality G
def lift_preserves_property_i_height_conjecture_bundle : Prop := ∀ G G', Lift G G' → auxiliary_vector_height_bound G → log_height_inequality_height_conjecture_bundle G'

structure valuation_subring_axioms : Prop where
  absolute : main_theorem_implication_chain_height_conjecture_bundle
  det_schur_complement : matrix_det_block_formula
  padic_approximation : approximation_by_ring_integers
  complex_product_construction : matrix_height_implication_height_conjecture_bundle_3
  finite_place_uniformizer_existence : finite_place_uniformizer
  lifts : lift_preserves_property_a_height_conjecture_bundle
  pole : lift_preserves_property_b_height_conjecture_bundle_3
  jacobian_derivative_form : lift_preserves_property_c_height_conjecture_bundle_3
  deep : lift_preserves_property_d_height_conjecture_bundle_3
  low : lift_preserves_property_e_height_conjecture_bundle
  aux_monotonicity : lift_preserves_property_f_height_conjecture_bundle
  tautological : lift_preserves_property_g_height_conjecture_bundle
  log_bound_finite_support_4 : log_bound_finite_support_2
  tensor : single_object_property

theorem iterate_four_yields_conditions {G : ℕ → ℕ} (s : valuation_subring_axioms) (k : verification_structure_A) (l : verification_structure_B) (g : verification_structure_C) (h₀ : good_function_structure_probabilistic_independence_bounds G)
    (iterate_satisfies_property : lift_chain_structure G full_growth_structure) : lift_chain_structure (iterated_99_composition^[4] G) fun H =>
      main_height_conjecture H ∧ auxiliary_vector_height_bound H ∧ generalized_height_inequality H ∧ multilinear_height_inequality H := by
  have t : lift_chain_structure G^[99 ^ 0] full_growth_structure := iterate_satisfies_property
  have h₁ := h₀.iterated_99_composition
  have h₃ := h₁.iterated_99_composition.iterated_99_composition
  have li := h₀.lift_induction_step 0 fun _ h => s.lifts s.det_schur_complement k.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (t.at h₀ 0).torsor_construction.1.1 (t.at h₀ 0).torsor_construction.2.1
    (t.at h₀ 0).torsor_construction.1.2.2.2.2.2.1
  have ta := h₀.lift_induction_step 0 fun _ h => s.jacobian_derivative_form k.pm_map_sigma_mul_G_identity k.ext _ _ h (t.at h₀ 0).torsor_construction.1.1 (t.at h₀ 0).torsor_construction.1.2.1
  have lo := h₀.lift_induction_step 0 fun _ h => s.low g.minpoly _ _ h (t.at h₀ 0).weak.sum_of_heights_height_bounds_special_sets
  have proj_omega_action := h₀.lift_induction_step 1 fun _ h => s.pole l.mono l.level s.padic_approximation _ _ h (t.at h₀ 1).torsor_construction.2.1 (li.at h₀ 1)
    (t.at h₀ 1).pole
  have de := h₀.lift_induction_step 2 fun _ h => s.deep l.mono (s.absolute k.dual k.ext k.expansion) (s.complex_product_construction k.above) _ _ h
    (t.at h₀ 2).torsor_construction.1.1 (t.at h₀ 2).torsor_construction.2.1 (t.at h₀ 2).torsor_construction.2.2.2.2.2.2.2.2.2.2.2.2.1
    (t.at h₀ 2).torsor_construction.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (proj_omega_action.at h₀ 2) (ta.at h₀ 2)
  replace lo := ((lo.next h₀).next h₁).next h₁.iterated_99_composition
  have t₃ := ((t.next h₀).next h₁).next h₁.iterated_99_composition
  have d := h₃.lift_induction_step 0 fun _ h => s.aux_monotonicity g.base g.minpoly _ _ _ h₁
    (fun b => (h₁.G_le_f_omega b).trans (h₁.iterated_99_composition.G_le_f_omega b)) h (((t.next h₀).at h₁ 0).adjoin h₁ _ fun _ => le_rfl)
    ((de.next h₀).at h₁ 0) (lo.at h₃ 0)
  have u := h₃.lift_induction_step 1 fun _ h => s.tautological k.above _ _ h (lo.at h₃ 1) (d.at h₃ 1)
  have c := h₃.lift_induction_step 2 fun _ h => s.log_bound_finite_support_4 k.above _ _ h (t₃.at h₃ 2).torsor_construction.1.2.2.1 (u.at h₃ 2)
  exact fun H le => ⟨(d.next h₃) H le, (u.next h₃) H le, (c.next h₃) H le,
    s.tensor k.above s.finite_place_uniformizer_existence _ ((d.next h₃) H le)⟩

theorem final_composite_result (s : valuation_subring_axioms) (k : verification_structure_A) (l : verification_structure_B) (g : verification_structure_C) (j : computability_preservation_algebraic_independence_bounding) (e : def_convergent_sequence_b) :
    equal_sums_powers_main :=
  have c : ∀ G : ℕ → ℕ, Computable G → Computable (iterated_99_composition^[4] G) := fun _ h => j _ (j _ (j _ (j _ h)))
  ⟨c _ e.2.1, iterate_four_yields_conditions s k l g e.1 e.2.2 const fun _ => Nat.le_refl _⟩

end bounded_height_framework.height_conjecture_bundle
