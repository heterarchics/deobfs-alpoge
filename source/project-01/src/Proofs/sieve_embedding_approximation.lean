import Proofs.sieve_bilinear_intersection_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function realizes_L exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple flow_update separates_points_by_algebra_maps)

structure sieve_structure_sieve_bilinear_intersection_axioms {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) : Prop where
  mono : ∀ {m m' q q'}, S.almost_every_def m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.almost_every_def m' q'
  and : ∀ {m m' q q'}, S.almost_every_def m q → S.almost_every_def m' q' → S.almost_every_def (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.homogeneous_prime_annihilator → Prop), (∀ i ∈ s, S.almost_every_def m (r i)) →
    S.almost_every_def (s.card * m) fun P => ∀ i ∈ s, r i P
  sieve_bilinear_field : ∀ {m q}, S.almost_every_def m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.almost_every_def 0 q
  ae_bound_2 : ∀ {f g} {X ε : ℝ}, A.equiv_structure f g → is_admissible_log_weight g X → 0 < ε → S.almost_every_def (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, is_admissible_log_weight g X → 0 < ε → S.almost_every_def (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.computable_with_exp_bound) (X : ℝ), u ≠ 0 → mean_log_abs_norm u ≤ X → S.almost_every_def (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.almost_every_def 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.computable_with_exp_bound) (X : ℝ), M ≠ 0 → mean_log_abs_norm M ≤ X → S.almost_every_def (2 * X) fun P =>
    ∀ (u : A.computable_with_exp_bound) (G : ℕ), u ∣ M → mean_log_abs_norm (u ^ G) = G * mean_log_abs_norm u ∧ G * (mean_log_abs_norm u - S.linear_poly_t) ≤ adjusted_log_norm P.1 (u ^ G)
def is_sieve : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n), sieve_structure_sieve_bilinear_intersection_axioms S
def height_log_max_one_inequalities : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ mean_log_abs_norm x ∧ mean_log_abs_norm x ≤ log_house x ∧
  log_house (x * y) ≤ log_house x + log_house y ∧ log_house (x + y) ≤ log_house x + log_house y + 1 ∧ log_house (-x) = log_house x ∧ (y ≠ 0 → x ∣ y → mean_log_abs_norm x ≤ mean_log_abs_norm y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → log_house (N : 𝓞 F) ≤ X) ∧ 0 ≤ degree_dependent_constant F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, log_house (f i) ≤ X) →
    log_house (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ log_house (∏ i, f i) ≤ Fintype.card ι * X
def transcendence_height_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (y y' : A.M.F), S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.entropy_bound_m ∧ 0 ≤ S.sieve_constant ∧ S.almost_every_def S.sieve_constant fun P => A.B.mod_index P.1 y y' ≤ S.η ∧
    dist (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') ≤ S.sqrt_eight_lambda_eta ∧
    dist y y' ≤ dist (A.fiber_map_x P y) (A.fiber_map_x P y') + S.sqrt_eight_lambda_eta ∧ inner_product_def (A.fiber_map_x P y) (A.fiber_map_x P y') ≤ inner_product_def y y' + S.sqrt_eight_lambda_eta ^ 2 / 2
def quadratic_form_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {σ : Type} [Fintype σ] [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  gt_implies_trivial_gt S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ gt_implies_trivial_gt S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) ∧ gt_implies_trivial_gt S a a = 0
structure embedding_structure_sieve_bilinear_intersection_axioms {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.homogeneous_prime_annihilator) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.computable_with_exp_bound) (E : zmod_equidistribution_main A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.scaled_y0 w a P E) (S.scaled_y0 w b P E) = gt_implies_trivial_gt S a b ∧ hermitian_norm (S.scaled_y0 w a P E) = gt_implies_trivial_gt S a 0 ∧ (S.scaled_y0 w a P E).step_mean = 0 ∧
    inner_product_def (S.scaled_y0 w a P E) (S.scaled_y0 w b P E) = atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : exists_renaming_subgroup), (∀ α, loc_rename h (E α) = E α) → h • S.scaled_y0 w a P E = S.scaled_y0 w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → matrix_nonsingularity_mod_p P (w ∘ f) ∧ S.scaled_y0 w a P E = S.scaled_y0 (w ∘ f) b P E
  shear_map : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.computable_with_exp_bound), separates_points_by_algebra_maps top bot → matrix_nonsingularity_mod_p P (modified_weights top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) →
      S.scaled_y0 (modified_weights top bot c w) a P E = S.scaled_y0 w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.scaled_y0 w a P E).is_unit_dilation x) (S.scaled_y0 w a P E) ≤ 2 * gt_implies_trivial_gt S a 0 ^ 2 / x
def embedding_exists : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.homogeneous_prime_annihilator) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.computable_with_exp_bound) (E : zmod_equidistribution_main A n P 𝒜), P ∈ S.W → matrix_nonsingularity_mod_p P w → proper_analytic_action_data (fun ω α => E α ω) → embedding_structure_sieve_bilinear_intersection_axioms S P w E
structure approximation_data_structure_sieve_bilinear_intersection_axioms {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.homogeneous_prime_annihilator) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) : Prop where
  of_target : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.ratfunc_eval_and_deriv_pair P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.ratfunc_eval_and_deriv_pair P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.ratfunc_eval_and_deriv_pair P Z w b y' e' p → dist (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') ≤ t →
    S.ratfunc_eval_and_deriv_pair P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → integer_valued_function) (φ : (𝒜' → ℤ) → 𝒜 → ℤ) (w' : σ → 𝒜' → A.computable_with_exp_bound) (g : exists_renaming_subgroup)
    (p' : ℝ), (∀ α, Loc (Z α)) → exists_nonvanishing_homogeneous (transformed_process g Z) (primrec_fst_of_tuple φ Z') p' → compatible_weight_transfer φ w w' → S.ratfunc_eval_and_deriv_pair P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → integer_valued_function) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w' : σ → 𝒜' → A.computable_with_exp_bound) (g : exists_renaming_subgroup)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p) → exists_nonvanishing_homogeneous (transformed_process g (primrec_fst_of_tuple φ Z)) Z' p' →
    compatible_weight_transfer φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.ratfunc_eval_and_deriv_pair P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.entropy_bound_expression (p + p' + p'')) p''
def approximation_data_implies_structure_sieve_bilinear_intersection_axioms_3 : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.homogeneous_prime_annihilator) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W → S.ratfunc_eval_and_deriv_pair P Z w a y e p →
  approximation_data_structure_sieve_bilinear_intersection_axioms S P Z w a y e p
def carry_property : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ) (x : ℝ), realizes_L Z z 0 →
  (∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n), (∀ α, x ≤ z α) → S.smooth_nonvanishing_theta_structure Z (2 * Fintype.card 𝒜 * Real.exp (n * S.linear_poly_t - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) → (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : exists_renaming_subgroup, exists_nonvanishing_homogeneous (transformed_process g Z) (primrec_fst_of_tuple (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def doubling_property : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → integer_valued_function) (z z₁ : 𝒜 → ℝ) (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → realizes_L Z (Sum.elim z₁ fun α => z α - Real.log u) 0 → (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  realizes_L (primrec_fst_of_tuple (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def density_prime_property_implications : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ), S.smooth_nonvanishing_theta_structure Z p → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
  S.multiplicative_homomorphism_structure Z w a y e p m → S.multiplicative_homomorphism_structure Z w b y' e' p m' → m + m' + S.sieve_constant < S.card →
  |dist y y' - gt_implies_trivial_gt S a b| ≤ e + e' + S.sqrt_eight_lambda_eta ∧ |inner_product_def y.shift_by_neg_mean y'.shift_by_neg_mean - atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
    e * gt_implies_trivial_gt S b 0 + e' * (gt_implies_trivial_gt S a 0 + 2 * e) + S.sqrt_eight_lambda_eta ^ 2 / 2 ∧ |hermitian_norm y.shift_by_neg_mean - gt_implies_trivial_gt S a 0| ≤ e ∧ |hermitian_norm y - gt_implies_trivial_gt S a 0| ≤ e ∧ |y.step_mean| ≤ e
def base_case_nonnegativity : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ) (p m : ℝ),
  (∀ i, A.equivariant_module R (D i) (y i)) → Fintype.card ι * R ≤ S.quadratic_fourier_condition → ∑ i, (D i + S.entropy_bound_m) ≤ S.data_structure_height_bounds_and_theta_series_approximation →
  S.almost_every_def m (fun P => matrix_nonsingularity_mod_p P w ∧ ∀ i, S.ratfunc_eval_and_deriv_pair P Z w (a i) (y i) (e i) p) →
  ∃ x, A.equivariant_module (Fintype.card ι * R) (∑ i, (D i + S.entropy_bound_m)) x ∧
    S.multiplicative_homomorphism_structure Z w (∑ i, a i) x (∑ i, (e i + S.sqrt_eight_lambda_eta)) p (m + Fintype.card ι * S.sieve_constant)
def injective_reduction_existence : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z)
  (s : A.computable_with_exp_bound) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms S.c₀ k R H ≤ X → log_house s + H + 1 ≤ T →
  S.almost_every_def (4 * (k * R) * X / S.η + 2 * k * T) fun P => Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : witt_vector_over_Zp P.1))) ∧ dist (A.fiber_map_x P (C.ef s))
      (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (z v)) (constant_term_to_one_point (P.2 s))) ≤ √(4 * (k * R) * S.η)
def amalgamation_step : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.computable_with_exp_bound) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, interleave_condition (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (top_val n S.κ (fun j => a (top β, j)) - top_val n S.κ fun j => a (bot β, j)) ≤ μ → (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms S.c₀ k R H ≤ X → log_house s + H + 1 ≤ T →
  S.almost_every_def m (fun P => matrix_nonsingularity_mod_p P w ∧ ∀ v, S.ratfunc_eval_and_deriv_pair P Z (modified_weights top bot (fun _ => N v) w) a (z v) e p) →
  S.multiplicative_homomorphism_structure Z (modified_weights top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.ef s) (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure representability_structure {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → integer_valued_function) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.computable_with_exp_bound) a y e p m, S.multiplicative_homomorphism_structure F w a y e p m → S.algebraic_element_condition F y e p m
  mono : ∀ y e p m e' p' m', S.algebraic_element_condition F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.algebraic_element_condition F y e' p' m'
  box : ∀ y y' e e' p m m', S.algebraic_element_condition F y e p m → S.algebraic_element_condition F y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    S.algebraic_element_condition F (y ⊞₂ y') (e + e' + S.sqrt_eight_lambda_eta) p (m + m' + S.sieve_constant)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ), LipschitzWith 1 φ → S.algebraic_element_condition F y e p m → S.algebraic_element_condition F (step_function_structure_entropy_decomposition_determinant.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : exists_renaming_subgroup) y e p p' m, (∀ α, Loc (F α)) → exists_nonvanishing_homogeneous (transformed_process g F) (primrec_fst_of_tuple φ F) p' → surjective_pair_condition ψ →
    (∀ v, ψ (φ v) = v) → S.algebraic_element_condition F y e (p + p') m → S.algebraic_element_condition F (g⁻¹ • y) e p m
  sym : ∀ I (g : exists_renaming_subgroup) y e p m m', S.algebraic_element_condition F y e p m → S.independent_pair_structure I F g p m' → S.invariant_point_nearby I (g • y) (2 * (hermitian_norm y.shift_by_neg_mean + e)) e (m + m')
def representability_holds : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → integer_valued_function), representability_structure S F
def orbit_distance_bound : Prop := ∀ {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ : Type} (E : product_finite_type → Γ) (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • x = x) → (∀ g : exists_renaming_subgroup, Indep (loc_rename g E) E → dist x (g • x) ≤ δ) →
  (∀ h : exists_renaming_subgroup, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : exists_renaming_subgroup, Indep (loc_rename g E) E →
    Indep (loc_rename g' (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (loc_rename g E) E)) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (loc_rename g E) E) → dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def symmetry_extension_2 : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F) (δ e m : ℝ), S.main_arithmetic_geometry_results y → S.invariant_point_nearby I y δ e m →
  (∃ g : exists_renaming_subgroup, E.ultraproduct_transfer_framework.renaming_disjoint_prop I g ∧ S.invariant_point_nearby I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.sqrt_eight_lambda_eta) (m + S.sieve_constant)) ∧
  (m + S.sieve_constant < S.card → ∀ h : exists_renaming_subgroup, dist y (h • y) ≤ 2 * δ + 2 * e + S.sqrt_eight_lambda_eta)
def iterative_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ) {j₀ : ℕ} (h : Fin j₀ → exists_renaming_subgroup) (a₀ a₁ a' μ : ℝ),
  S.weighted_potential_structure I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.equivariant_module ρ D y →
  2 ^ j * ρ ≤ S.quadratic_fourier_condition → 2 ^ j * (D + S.entropy_bound_m) ≤ S.data_structure_height_bounds_and_theta_series_approximation → S.invariant_point_nearby I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.sieve_constant < S.card →
  Φ y ≤ (a₀ + j * a') * hermitian_norm y.shift_by_neg_mean + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.sqrt_eight_lambda_eta)) + μ
def distance_squared_lower_bounds : Prop := ∀ {𝔏 : Type} [valued_complete_lattice 𝔏] (v : surjective_valuation_structure 𝔏) (x x' T : step_function_structure_entropy_decomposition_determinant 𝔏) (c : ℝ),
  v.b x' (v.nonunit_iff_has_zero x) - inner_product_def x.shift_by_neg_mean x'.shift_by_neg_mean ≤ c → v.b x (v.nonunit_iff_has_zero x') - inner_product_def x'.shift_by_neg_mean x.shift_by_neg_mean ≤ c →
  (v.b T (v.nonunit_iff_has_zero x) + v.b T (v.nonunit_iff_has_zero x')) / 2 - hermitian_norm T.shift_by_neg_mean * √(2 * c + hermitian_norm x.shift_by_neg_mean * √c) ≤ v.b T (v.nonunit_iff_has_zero ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
