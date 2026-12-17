import Proofs.sieve_bilinear_intersection_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple flow_update good_element_structure_valuation_integral_closure_convergence)

structure sieve_structure_sieve_bilinear_intersection_axioms {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) : Prop where
  mono : ∀ {m m' q q'}, S.weight_exception_sum_bound m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.weight_exception_sum_bound m' q'
  and : ∀ {m m' q q'}, S.weight_exception_sum_bound m q → S.weight_exception_sum_bound m' q' → S.weight_exception_sum_bound (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.e7_structure → Prop), (∀ i ∈ s, S.weight_exception_sum_bound m (r i)) →
    S.weight_exception_sum_bound (s.card * m) fun P => ∀ i ∈ s, r i P
  sieve_bilinear_field : ∀ {m q}, S.weight_exception_sum_bound m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.weight_exception_sum_bound 0 q
  ae_bound : ∀ {f g} {X ε : ℝ}, A.morphism_structure f g → is_admissible_log_weight g X → 0 < ε → S.weight_exception_sum_bound (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, is_admissible_log_weight g X → 0 < ε → S.weight_exception_sum_bound (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (X : ℝ), u ≠ 0 → local_height_weight u ≤ X → S.weight_exception_sum_bound (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.weight_exception_sum_bound 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (X : ℝ), M ≠ 0 → local_height_weight M ≤ X → S.weight_exception_sum_bound (2 * X) fun P =>
    ∀ (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (G : ℕ), u ∣ M → local_height_weight (u ^ G) = G * local_height_weight u ∧ G * (local_height_weight u - S.linear_poly_t) ≤ adjusted_log_norm P.1 (u ^ G)
def is_sieve : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n), sieve_structure_sieve_bilinear_intersection_axioms S
def height_log_max_one_inequalities : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ local_height_weight x ∧ local_height_weight x ≤ log_house x ∧
  log_house (x * y) ≤ log_house x + log_house y ∧ log_house (x + y) ≤ log_house x + log_house y + 1 ∧ log_house (-x) = log_house x ∧ (y ≠ 0 → x ∣ y → local_height_weight x ≤ local_height_weight y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → log_house (N : 𝓞 F) ≤ X) ∧ 0 ≤ degree_dependent_constant F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, log_house (f i) ≤ X) →
    log_house (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ log_house (∏ i, f i) ≤ Fintype.card ι * X
def transcendence_height_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (y y' : A.M.F), S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.entropy_bound_m ∧ 0 ≤ S.sieve_constant ∧ S.weight_exception_sum_bound S.sieve_constant fun P => A.B.vec_single_of_vanishing P.1 y y' ≤ S.η ∧
    dist (A.field_map P (y ⊞₂ y')) (A.field_map P y ⊞₂ A.field_map P y') ≤ S.transpose_2 ∧
    dist y y' ≤ dist (A.field_map P y) (A.field_map P y') + S.transpose_2 ∧ fin_sum_inclusion (A.field_map P y) (A.field_map P y') ≤ fin_sum_inclusion y y' + S.transpose_2 ^ 2 / 2
def quadratic_form_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {σ : Type} [Fintype σ] [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  h_mu_property S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ h_mu_property S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) ∧ h_mu_property S a a = 0
structure embedding_structure_sieve_bilinear_intersection_axioms {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.e7_structure) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (E : zmod_equidistribution_main A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.scaled_y0 w a P E) (S.scaled_y0 w b P E) = h_mu_property S a b ∧ p_adic_norm_formula (S.scaled_y0 w a P E) = h_mu_property S a 0 ∧ (S.scaled_y0 w a P E).step_mean = 0 ∧
    fin_sum_inclusion (S.scaled_y0 w a P E) (S.scaled_y0 w b P E) = atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : exists_renaming_subgroup), (∀ α, loc_action h (E α) = E α) → h • S.scaled_y0 w a P E = S.scaled_y0 w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → cone_relation P (w ∘ f) ∧ S.scaled_y0 w a P E = S.scaled_y0 (w ∘ f) b P E
  apply_equiv_x : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.main_hypotheses_bundle_automorphic_transfer_framework_2), good_element_structure_valuation_integral_closure_convergence top bot → cone_relation P (modified_weights top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) →
      S.scaled_y0 (modified_weights top bot c w) a P E = S.scaled_y0 w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.scaled_y0 w a P E).is_rat_trunc x) (S.scaled_y0 w a P E) ≤ 2 * h_mu_property S a 0 ^ 2 / x
def embedding_exists : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.e7_structure) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (E : zmod_equidistribution_main A n P 𝒜), P ∈ S.W → cone_relation P w → proper_analytic_action_data (fun ω α => E α ω) → embedding_structure_sieve_bilinear_intersection_axioms S P w E
structure approximation_data_structure_sieve_bilinear_intersection_axioms {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.e7_structure) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) : Prop where
  Z_satisfies_relation : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.ratfunc_eval_and_deriv_pair P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.ratfunc_eval_and_deriv_pair P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.ratfunc_eval_and_deriv_pair P Z w b y' e' p → dist (A.field_map P (y ⊞₂ y')) (A.field_map P y ⊞₂ A.field_map P y') ≤ t →
    S.ratfunc_eval_and_deriv_pair P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → integer_valued_function) (φ : (𝒜' → ℤ) → 𝒜 → ℤ) (w' : σ → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (g : exists_renaming_subgroup)
    (p' : ℝ), (∀ α, Loc (Z α)) → bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple φ Z') p' → compatible_weight_transfer φ w w' → S.ratfunc_eval_and_deriv_pair P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → integer_valued_function) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w' : σ → 𝒜' → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (g : exists_renaming_subgroup)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p) → bounded_prime_predicate (transformed_process g (primrec_fst_of_tuple φ Z)) Z' p' →
    compatible_weight_transfer φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.ratfunc_eval_and_deriv_pair P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.mutual_info_fano_fintype (p + p' + p'')) p''
def approximation_data_implies_structure_sieve_bilinear_intersection_axioms_3 : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.e7_structure) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W → S.ratfunc_eval_and_deriv_pair P Z w a y e p →
  approximation_data_structure_sieve_bilinear_intersection_axioms S P Z w a y e p
def carry_property : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ) (x : ℝ), realizes_L Z z 0 →
  (∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n), (∀ α, x ≤ z α) → S.compatible_family_truncated_gauge_approximation Z (2 * Fintype.card 𝒜 * Real.exp (n * S.linear_poly_t - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) → (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def doubling_property : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → integer_valued_function) (z z₁ : 𝒜 → ℝ) (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → realizes_L Z (Sum.elim z₁ fun α => z α - Real.log u) 0 → (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  realizes_L (primrec_fst_of_tuple (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def density_prime_property_implications : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ), S.compatible_family_truncated_gauge_approximation Z p → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
  S.multiplicative_homomorphism_structure Z w a y e p m → S.multiplicative_homomorphism_structure Z w b y' e' p m' → m + m' + S.sieve_constant < S.card →
  |dist y y' - h_mu_property S a b| ≤ e + e' + S.transpose_2 ∧ |fin_sum_inclusion y.is_rat_of y'.is_rat_of - atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
    e * h_mu_property S b 0 + e' * (h_mu_property S a 0 + 2 * e) + S.transpose_2 ^ 2 / 2 ∧ |p_adic_norm_formula y.is_rat_of - h_mu_property S a 0| ≤ e ∧ |p_adic_norm_formula y - h_mu_property S a 0| ≤ e ∧ |y.step_mean| ≤ e
def base_case_nonnegativity : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ) (p m : ℝ),
  (∀ i, A.equivariant_module R (D i) (y i)) → Fintype.card ι * R ≤ S.cubic_rational_function_identity → ∑ i, (D i + S.entropy_bound_m) ≤ S.data_structure_height_bounds_and_theta_series_approximation →
  S.weight_exception_sum_bound m (fun P => cone_relation P w ∧ ∀ i, S.ratfunc_eval_and_deriv_pair P Z w (a i) (y i) (e i) p) →
  ∃ x, A.equivariant_module (Fintype.card ι * R) (∑ i, (D i + S.entropy_bound_m)) x ∧
    S.multiplicative_homomorphism_structure Z w (∑ i, a i) x (∑ i, (e i + S.transpose_2)) p (m + Fintype.card ι * S.sieve_constant)
def injective_reduction_existence : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z)
  (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms S.c₀ k R H ≤ X → log_house s + H + 1 ≤ T →
  S.weight_exception_sum_bound (4 * (k * R) * X / S.η + 2 * k * T) fun P => Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : witt_vector_over_Zp P.1))) ∧ dist (A.field_map P (C.box_sum_over_finite_set s))
      (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.field_map P (z v)) (constant_term_to_one_point (P.2 s))) ≤ √(4 * (k * R) * S.η)
def amalgamation_step : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, interleave_condition (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (lift_sum_formula n S.κ (fun j => a (top β, j)) - lift_sum_formula n S.κ fun j => a (bot β, j)) ≤ μ → (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms S.c₀ k R H ≤ X → log_house s + H + 1 ≤ T →
  S.weight_exception_sum_bound m (fun P => cone_relation P w ∧ ∀ v, S.ratfunc_eval_and_deriv_pair P Z (modified_weights top bot (fun _ => N v) w) a (z v) e p) →
  S.multiplicative_homomorphism_structure Z (modified_weights top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.box_sum_over_finite_set s) (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure representability_structure {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → integer_valued_function) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) a y e p m, S.multiplicative_homomorphism_structure F w a y e p m → S.algebraic_element_condition F y e p m
  mono : ∀ y e p m e' p' m', S.algebraic_element_condition F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.algebraic_element_condition F y e' p' m'
  box : ∀ y y' e e' p m m', S.algebraic_element_condition F y e p m → S.algebraic_element_condition F y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    S.algebraic_element_condition F (y ⊞₂ y') (e + e' + S.transpose_2) p (m + m' + S.sieve_constant)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ), LipschitzWith 1 φ → S.algebraic_element_condition F y e p m → S.algebraic_element_condition F (step_function_structure_entropy_decomposition_determinant.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : exists_renaming_subgroup) y e p p' m, (∀ α, Loc (F α)) → bounded_prime_predicate (transformed_process g F) (primrec_fst_of_tuple φ F) p' → surjective_pair_condition ψ →
    (∀ v, ψ (φ v) = v) → S.algebraic_element_condition F y e (p + p') m → S.algebraic_element_condition F (g⁻¹ • y) e p m
  sym : ∀ I (g : exists_renaming_subgroup) y e p m m', S.algebraic_element_condition F y e p m → S.independent_pair_structure I F g p m' → S.invariant_point_nearby I (g • y) (2 * (p_adic_norm_formula y.is_rat_of + e)) e (m + m')
def representability_holds : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → integer_valued_function), representability_structure S F
def orbit_distance_bound : Prop := ∀ {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ : Type} (E : saturation_set → Γ) (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : exists_renaming_subgroup, loc_action h E = E → h • x = x) → (∀ g : exists_renaming_subgroup, Indep (loc_action g E) E → dist x (g • x) ≤ δ) →
  (∀ h : exists_renaming_subgroup, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : exists_renaming_subgroup, Indep (loc_action g E) E →
    Indep (loc_action g' (probabilistic_independence_bounds.pair_height_add (loc_action g E) E)) (probabilistic_independence_bounds.pair_height_add (loc_action g E) E) → dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def symmetry_extension_2 : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (δ e m : ℝ), S.main_arithmetic_geometry_results y → S.invariant_point_nearby I y δ e m →
  (∃ g : exists_renaming_subgroup, E.ultraproduct_transfer_framework.renaming_disjoint_prop I g ∧ S.invariant_point_nearby I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.transpose_2) (m + S.sieve_constant)) ∧
  (m + S.sieve_constant < S.card → ∀ h : exists_renaming_subgroup, dist y (h • y) ≤ 2 * δ + 2 * e + S.transpose_2)
def iterative_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) {j₀ : ℕ} (h : Fin j₀ → exists_renaming_subgroup) (a₀ a₁ a' μ : ℝ),
  S.weighted_potential_structure I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.equivariant_module ρ D y →
  2 ^ j * ρ ≤ S.cubic_rational_function_identity → 2 ^ j * (D + S.entropy_bound_m) ≤ S.data_structure_height_bounds_and_theta_series_approximation → S.invariant_point_nearby I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.sieve_constant < S.card →
  Φ y ≤ (a₀ + j * a') * p_adic_norm_formula y.is_rat_of + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.transpose_2)) + μ
def distance_squared_lower_bounds : Prop := ∀ {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) (x x' T : step_function_structure_entropy_decomposition_determinant 𝔏) (c : ℝ),
  v.b x' (v.nonunit_iff_valuation_lt_one x) - fin_sum_inclusion x.is_rat_of x'.is_rat_of ≤ c → v.b x (v.nonunit_iff_valuation_lt_one x') - fin_sum_inclusion x'.is_rat_of x.is_rat_of ≤ c →
  (v.b T (v.nonunit_iff_valuation_lt_one x) + v.b T (v.nonunit_iff_valuation_lt_one x')) / 2 - p_adic_norm_formula T.is_rat_of * √(2 * c + p_adic_norm_formula x.is_rat_of * √c) ≤ v.b T (v.nonunit_iff_valuation_lt_one ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
