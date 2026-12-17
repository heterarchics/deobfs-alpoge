import Proofs.sieve_weight_bilinear_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)

structure sieve_system_properties {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) : Prop where
  mono : ∀ {m m' q q'}, S.almost_every_def m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.almost_every_def m' q'
  and : ∀ {m m' q q'}, S.almost_every_def m q → S.almost_every_def m' q' → S.almost_every_def (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.pair_type_of_A_F → Prop), (∀ i ∈ s, S.almost_every_def m (r i)) →
    S.almost_every_def (s.card * m) fun P => ∀ i ∈ s, r i P
  sieve_bilinear_field : ∀ {m q}, S.almost_every_def m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.almost_every_def 0 q
  ae_bound_2 : ∀ {f g} {X ε : ℝ}, A.equiv_structure f g → is_admissible_log_weight g X → 0 < ε →
      S.almost_every_def (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, is_admissible_log_weight g X → 0 < ε → S.almost_every_def (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.computable_with_exp_bound) (X : ℝ), u ≠ 0 → normalized_norm u ≤ X → S.almost_every_def (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.almost_every_def 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.computable_with_exp_bound) (X : ℝ), M ≠ 0 → normalized_norm M ≤ X → S.almost_every_def (2 * X) fun P =>
    ∀ (u : A.computable_with_exp_bound) (G : ℕ), u ∣ M → normalized_norm (u ^ G) = G * normalized_norm u ∧ G * (normalized_norm u - S.linear_poly_t) ≤
        adjusted_log_norm P.1 (u ^ G)
def is_sieve : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n), sieve_system_properties S
def height_log_max_one_inequalities : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ normalized_norm x ∧
    normalized_norm x ≤ log_house x ∧
  log_house (x * y) ≤ log_house x + log_house y ∧ log_house (x + y) ≤ log_house x + log_house y + 1 ∧ log_house (-x) = log_house x ∧
             (y ≠ 0 → x ∣ y → normalized_norm x ≤ normalized_norm y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → log_house (N : 𝓞 F) ≤ X) ∧ 0 ≤ complexity_bound_constant F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, log_house (f i) ≤ X) →
    log_house (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ log_house (∏ i, f i) ≤ Fintype.card ι * X
def transcendence_height_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (y y' : A.M.F), S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.entropy_bound_m ∧ 0 ≤ S.sieve_constant ∧ S.almost_every_def S.sieve_constant fun P =>
      A.B.Sub_scaled P.1 y y' ≤ S.η ∧
    dist (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') ≤ S.sqrt_eight_lambda_eta ∧
    dist y y' ≤ dist (A.fiber_map_x P y) (A.fiber_map_x P y') + S.sqrt_eight_lambda_eta ∧ inner_product_form (A.fiber_map_x P y) (A.fiber_map_x P y') ≤
        inner_product_form y y' + S.sqrt_eight_lambda_eta ^ 2 / 2
def wasserstein_metric_inequalities : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  weighted_distance S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ weighted_distance S a 0 ≤
      √(n * S.κ) * ∑ x, (a x : ℝ) ∧ weighted_distance S a a = 0
structure embedding_construction_properties {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.computable_with_exp_bound) (E : zmod_equidistribution_main A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.scaled_y0 w a P E) (S.scaled_y0 w b P E) = weighted_distance S a b ∧ norm_from_origin (S.scaled_y0 w a P E) = weighted_distance S a 0 ∧
      (S.scaled_y0 w a P E).step_mean = 0 ∧
    inner_product_form (S.scaled_y0 w a P E) (S.scaled_y0 w b P E) = atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : exists_renaming_subgroup), (∀ α, loc_rename h (E α) = E α) → h • S.scaled_y0 w a P E = S.scaled_y0 w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f →
      (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → polynomial_vanishes_on_weight_matrix P (w ∘ f) ∧ S.scaled_y0 w a P E = S.scaled_y0 (w ∘ f) b P E
  shear_map : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.computable_with_exp_bound), separates_points_by_algebra_maps top bot →
      polynomial_vanishes_on_weight_matrix P (extend_weight_by_correction top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤
        tag_of (fun j => a (bot β, j)) l) →
      S.scaled_y0 (extend_weight_by_correction top bot c w) a P E = S.scaled_y0 w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.scaled_y0 w a P E).is_unit_dilation x) (S.scaled_y0 w a P E) ≤ 2 * weighted_distance S a 0 ^ 2 / x
def matrix_update_approximation : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.computable_with_exp_bound) (E : zmod_equidistribution_main A n P 𝒜), P ∈ S.W → polynomial_vanishes_on_weight_matrix P w → uniform_random_variable (fun ω α => E α ω) →
      embedding_construction_properties S P w E
structure reduction_step_properties {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) :
        Prop where
  of_target : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.approximation_property_sieve_approximation_properties_3 P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.approximation_property_sieve_approximation_properties_3 P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.approximation_property_sieve_approximation_properties_3 P Z w b y' e' p →
      dist (A.fiber_map_x P (y ⊞₂ y')) (A.fiber_map_x P y ⊞₂ A.fiber_map_x P y') ≤ t →
    S.approximation_property_sieve_approximation_properties_3 P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → integer_valued_function) (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
      (w' : σ → 𝒜' → A.computable_with_exp_bound) (g : exists_renaming_subgroup)
    (p' : ℝ), (∀ α, Loc (Z α)) → twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice φ Z') p' → compatible_weight_pair φ w w' →
        S.approximation_property_sieve_approximation_properties_3 P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → integer_valued_function) (φ : (𝒜 → ℤ) → 𝒜' → ℤ)
      (w' : σ → 𝒜' → A.computable_with_exp_bound) (g : exists_renaming_subgroup)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p) →
        twisted_all_steps_in_complement (transformed_process g (canonical_choice φ Z)) Z' p' →
    compatible_weight_pair φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.approximation_property_sieve_approximation_properties_3 P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.entropy_bound_expression (p + p' + p'')) p''
def reduction_implies_step_structure : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      S.approximation_property_sieve_approximation_properties_3 P Z w a y e p →
  reduction_step_properties S P Z w a y e p
def field_update_discrepancy : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → integer_valued_function) (z : 𝒜 → ℝ) (x : ℝ),
    realizes_L Z z 0 →
  (∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n), (∀ α, x ≤ z α) →
      S.good_tuple_structure_truncated_gauge_approximation Z (2 * Fintype.card 𝒜 * Real.exp (n * S.linear_poly_t - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) →
      (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def shifted_summation_bound : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → integer_valued_function) (z z₁ : 𝒜 → ℝ)
    (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → realizes_L Z (Sum.elim z₁ fun α => z α - Real.log u) 0 →
      (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  realizes_L (canonical_choice (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def density_prime_property_implications : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
      S.good_tuple_structure_truncated_gauge_approximation Z p → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
  S.multiplicative_homomorphism_structure Z w a y e p m → S.multiplicative_homomorphism_structure Z w b y' e' p m' → m + m' + S.sieve_constant < S.card →
  |dist y y' - weighted_distance S a b| ≤ e + e' + S.sqrt_eight_lambda_eta ∧ |inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean - atom_collection S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ)| ≤
    e * weighted_distance S b 0 + e' * (weighted_distance S a 0 + 2 * e) + S.sqrt_eight_lambda_eta ^ 2 / 2 ∧ |norm_from_origin y.shift_by_neg_mean - weighted_distance S a 0| ≤
        e ∧ |norm_from_origin y - weighted_distance S a 0| ≤ e ∧ |y.step_mean| ≤ e
def base_case_nonnegativity : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ)
  (p m : ℝ),
  (∀ i, A.equivariant_module R (D i) (y i)) → Fintype.card ι * R ≤ S.quadratic_fourier_condition → ∑ i, (D i + S.entropy_bound_m) ≤ S.hensel_lift_main →
  S.almost_every_def m (fun P => polynomial_vanishes_on_weight_matrix P w ∧ ∀ i, S.approximation_property_sieve_approximation_properties_3 P Z w (a i) (y i) (e i) p) →
  ∃ x, A.equivariant_module (Fintype.card ι * R) (∑ i, (D i + S.entropy_bound_m)) x ∧
    S.multiplicative_homomorphism_structure Z w (∑ i, a i) x (∑ i, (e i + S.sqrt_eight_lambda_eta)) p (m + Fintype.card ι * S.sieve_constant)
def modular_injectivity_and_distance : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {k R H : ℕ} {N : Fin k → ℤ}
    {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z)
  (s : A.computable_with_exp_bound) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms S.c₀ k R H ≤
      X → log_house s + H + 1 ≤ T →
  S.almost_every_def (4 * (k * R) * X / S.η + 2 * k * T) fun P =>
      Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : witt_vector_over_Zp P.1))) ∧ dist (A.fiber_map_x P (C.ef s))
      (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (z v)) (constant_term_to_one_point (P.2 s))) ≤
                                   √(4 * (k * R) * S.η)
def top_bot_combination_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ}
  {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (s : A.computable_with_exp_bound) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, interleave_condition (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (top_val n S.κ (fun j => a (top β, j)) - top_val n S.κ fun j => a (bot β, j)) ≤ μ →
      (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + error_term_bound_sieve_bilinear_intersection_axioms S.c₀ k R H ≤ X → log_house s + H + 1 ≤ T →
  S.almost_every_def m (fun P => polynomial_vanishes_on_weight_matrix P w ∧ ∀ v, S.approximation_property_sieve_approximation_properties_3 P Z (extend_weight_by_correction top bot (fun _ => N v) w) a (z v) e p) →
  S.multiplicative_homomorphism_structure Z (extend_weight_by_correction top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.ef s)
      (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure representative_structure {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → integer_valued_function) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.computable_with_exp_bound) a y e p m,
      S.multiplicative_homomorphism_structure F w a y e p m → S.symmetric_fixed_point_exists F y e p m
  mono : ∀ y e p m e' p' m', S.symmetric_fixed_point_exists F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.symmetric_fixed_point_exists F y e' p' m'
  box : ∀ y y' e e' p m m', S.symmetric_fixed_point_exists F y e p m → S.symmetric_fixed_point_exists F y' e' p m' → S.main_arithmetic_geometry_results y → S.main_arithmetic_geometry_results y' →
    S.symmetric_fixed_point_exists F (y ⊞₂ y') (e + e' + S.sqrt_eight_lambda_eta) p (m + m' + S.sieve_constant)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure φ), LipschitzWith 1 φ → S.symmetric_fixed_point_exists F y e p m →
      S.symmetric_fixed_point_exists F (step_function_structure_entropy_decomposition_determinant.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : exists_renaming_subgroup) y e p p' m, (∀ α, Loc (F α)) →
      twisted_all_steps_in_complement (transformed_process g F) (canonical_choice φ F) p' → surjective_pair_condition ψ →
    (∀ v, ψ (φ v) = v) → S.symmetric_fixed_point_exists F y e (p + p') m → S.symmetric_fixed_point_exists F (g⁻¹ • y) e p m
  sym : ∀ I (g : exists_renaming_subgroup) y e p m m', S.symmetric_fixed_point_exists F y e p m → S.independent_pair_structure I F g p m' →
      S.bounded_by_product_decomp I (g • y) (2 * (norm_from_origin y.shift_by_neg_mean + e)) e (m + m')
def has_representative_structure : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → integer_valued_function), representative_structure S F
def group_action_independence : Prop := ∀ {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ : Type} (E : product_finite_type → Γ)
    (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : exists_renaming_subgroup, loc_rename h E = E → h • x = x) → (∀ g : exists_renaming_subgroup, Indep (loc_rename g E) E → dist x (g • x) ≤ δ) →
  (∀ h : exists_renaming_subgroup, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : exists_renaming_subgroup, Indep (loc_rename g E) E →
    Indep (loc_rename g' (probabilistic_independence_bounds.shifted_pair (loc_rename g E) E)) (probabilistic_independence_bounds.shifted_pair (loc_rename g E) E) →
        dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def symmetric_set_action_bound : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (I : Finset pair_index_type_entropy_decomposition_determinant) (y : A.M.F)
    (δ e m : ℝ), S.main_arithmetic_geometry_results y → S.bounded_by_product_decomp I y δ e m →
  (∃ g : exists_renaming_subgroup, E.ultraproduct_transfer_framework.disjoint_renaming_exists I g ∧ S.bounded_by_product_decomp I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.sqrt_eight_lambda_eta) (m + S.sieve_constant)) ∧
  (m + S.sieve_constant < S.card → ∀ h : exists_renaming_subgroup, dist y (h • y) ≤ 2 * δ + 2 * e + S.sqrt_eight_lambda_eta)
def sup_norm_shift_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : A.M.F → ℝ)
    {j₀ : ℕ} (h : Fin j₀ → exists_renaming_subgroup) (a₀ a₁ a' μ : ℝ),
  S.box_convex_invariant_bound_structure I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ →
      ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.equivariant_module ρ D y →
  2 ^ j * ρ ≤ S.quadratic_fourier_condition → 2 ^ j * (D + S.entropy_bound_m) ≤ S.hensel_lift_main → S.bounded_by_product_decomp I y δ e m → 0 ≤ δ → 0 ≤ e →
      m + (j + 1) * S.sieve_constant < S.card →
  Φ y ≤ (a₀ + j * a') * norm_from_origin y.shift_by_neg_mean + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.sqrt_eight_lambda_eta)) + μ
def distance_squared_lower_bounds : Prop := ∀ {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) (x x' T : step_function_structure_entropy_decomposition_determinant 𝔏) (c : ℝ),
  v.b x' (v.scale_selection x) - inner_product_form x.shift_by_neg_mean x'.shift_by_neg_mean ≤ c → v.b x (v.scale_selection x') - inner_product_form x'.shift_by_neg_mean x.shift_by_neg_mean ≤ c →
  (v.b T (v.scale_selection x) + v.b T (v.scale_selection x')) / 2 - norm_from_origin T.shift_by_neg_mean * √(2 * c + norm_from_origin x.shift_by_neg_mean * √c) ≤
      v.b T (v.scale_selection ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
