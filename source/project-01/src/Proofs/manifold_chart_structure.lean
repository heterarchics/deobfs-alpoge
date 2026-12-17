import Proofs.smooth_chart_pullback

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

def complex_differentiability_characterization : Prop := universal_property_spectral_sl2_analytic_3 fun n V _ _ _ G => (∀ (g : E n → sq_matrix n) θ y₀, local_smooth_frame_condition g θ y₀ → ∀ᶠ y in 𝓝 y₀,
    (∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) ∧ ∀ f : E n → V, ContDiffAt ℝ ∞ f y →
      G.vec_val_eq_is_prop (fun z => G.e (∑ j, θ z j • eval_composed_with_w_is_zero j) (f z)) y + G.e (∑ j, θ y j • eval_composed_with_w_is_zero j) (G.vec_val_eq_is_prop f y) = I • G.L (g y) (f y) ∧
      G.vec_val_eq_is_prop (fun z => G.L (g z) (f z)) y = G.L (g y) (G.vec_val_eq_is_prop f y)) ∧
  (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E n → F) (y : E n), DifferentiableAt ℝ f y →
    (DifferentiableAt ℂ f y ↔ ∀ k, power_basis_from_adjoin k f y = 0)) ∧
  ∀ (W : E n → E n) (y : E n), DifferentiableAt ℝ W y → (DifferentiableAt ℂ W y ↔ P_monotone_decreasing (fderiv ℝ W y) = 0) ∧
    (DifferentiableAt ℂ W y ↔ commutes_with_I (fderiv ℝ W y)) ∧
      ∀ w, P_monotone_decreasing (fderiv ℝ W y) w = ∑ k, starRingEnd ℂ (w k) • power_basis_from_adjoin k W y

def smooth_and_lifting_property : Prop := ∀ (n : ℕ) (Z : compact_riemannian_manifold_data n),
  (∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → smooth_chart_with_positive_determinant c ∧ ∀ y ∈ c.target, commutes_with_I (toP c y) ∧ commutes_with_I (continuous_linear_map c y)) ∧
  (∀ x : Z.M, toP (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ ∧ continuous_linear_map (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _) ∧
  (∀ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, toP c y ∘L continuous_linear_map c y = .id ℝ _ ∧ continuous_linear_map c y ∘L toP c y = .id ℝ _ ∧
    0 < (toP c y).det) ∧
  (∀ c c' : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c → smooth_chart_with_positive_determinant c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℝ ∞ (c' ∘ c.symm) (c x) ∧
    0 < (sqrt_eight_lambda_eta c c' (c x)).det ∧ toP c (c x) = toP c' (c' x) ∘L sqrt_eight_lambda_eta c c' (c x) ∧ continuous_linear_map c' (c' x) = sqrt_eight_lambda_eta c c' (c x) ∘L continuous_linear_map c (c x) ∧
    sqrt_eight_lambda_eta c' c (c' x) ∘L sqrt_eight_lambda_eta c c' (c x) = .id ℝ _ ∧
    (complex_differentiable_chart c → complex_differentiable_chart c' → DifferentiableAt ℂ (c' ∘ c.symm) (c x) ∧ commutes_with_I (sqrt_eight_lambda_eta c c' (c x)))) ∧
  (∀ c : refined_local_solution_data n Z.M, (∀ x ∈ c.source, ∃ c', smooth_chart_with_positive_determinant c' ∧ x ∈ c'.source ∧ ContDiffAt ℝ ∞ (c ∘ c'.symm) (c' x) ∧
    0 < (sqrt_eight_lambda_eta c' c (c' x)).det) → smooth_chart_with_positive_determinant c) ∧
  ∀ c : refined_local_solution_data n Z.M, (∀ x ∈ c.source, ∃ c' : refined_local_solution_data n Z.M, complex_differentiable_chart c' ∧ x ∈ c'.source ∧
    DifferentiableAt ℂ (c ∘ c'.symm) (c' x) ∧
    DifferentiableAt ℂ (c' ∘ c.symm) (c x)) → complex_differentiable_chart c

def universal_quantification_over_structures_spectral_sl2_analytic (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : clifford_module_structure n V) (_Z : compact_riemannian_manifold_data n), Prop) : Prop := universal_property_spectral_sl2_analytic_3 fun n V _ _ _ G => ∀ Z : compact_riemannian_manifold_data n, p n V G Z

def rep_bundle_conditions : Prop := universal_quantification_over_structures_spectral_sl2_analytic fun n V _ _ _ G Z =>
  (∀ (u : Z.M → V) x, G.rep u (chartAt (E n) x) (chartAt (E n) x x) = u x ∧ ∀ c, smooth_chart_with_positive_determinant c → x ∈ c.source →
    u x = G.Γ (continuous_linear_map c (c x)) (G.rep u c (c x)) ∧
      ∀ c', smooth_chart_with_positive_determinant c' → x ∈ c'.source → G.rep u c (c x) = G.Γ (sqrt_eight_lambda_eta c c' (c x)) (G.rep u c' (c' x))) ∧
  (∀ u : Z.M → V, (∀ x, ∃ c, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → locally_smooth_on_charts (G.rep u)) ∧
  (∀ u : Z.M → V, locally_smooth_on_charts (G.rep u) → locally_smooth_on_charts (G.rep (G.matrix_fderiv u)) ∧ ∀ c, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target,
    ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.matrix_fderiv u) c y = G.vec_val_eq_is_prop (G.rep u c) y) ∧
  ∀ (c : refined_local_solution_data n Z.M) (K : Set (E n)) (f : E n → V), smooth_chart_with_positive_determinant c → K ⊆ c.target → compact_support_smooth K f → locally_smooth_on_charts (G.rep (G.ext c f)) ∧
    (∀ y ∈ c.target, G.rep (G.ext c f) c y = f y) ∧ G.matrix_fderiv (G.ext c f) = G.ext c (G.vec_val_eq_is_prop f)

def endomorphism_bundle_conditions : Prop := universal_quantification_over_structures_spectral_sl2_analytic fun n V _ _ _ G Z =>
  (∀ a : Z.M → V →L[ℂ] V, (∀ x, ∃ c, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.bundle_endomorphism_rep a c) (c x)) → locally_smooth_on_charts (G.bundle_endomorphism_rep a)) ∧
  (∀ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, (∀ a, (locally_smooth_on_charts (G.bundle_endomorphism_rep a) → ContDiffAt ℝ ∞ (G.bundle_endomorphism_rep a c) y) ∧
      (∀ u, G.rep (fun x => a x (u x)) c y = G.bundle_endomorphism_rep a c y (G.rep u c y)) ∧
      ∀ a', G.bundle_endomorphism_rep (a * a') c y = G.bundle_endomorphism_rep a c y * G.bundle_endomorphism_rep a' c y) ∧
    G.bundle_endomorphism_rep 1 c y = 1 ∧ G.bundle_endomorphism_rep (fun _ => G.h) c y = G.h ∧ ∀ η, G.bundle_endomorphism_rep (fun x => G.e (η x)) c y = G.e (pullback_linear_form η c y)) ∧
  (∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → ∀ y ∈ c.target, (pull_map Z.g c y).PosDef ∧
    (∀ j k, ContDiffAt ℝ ∞ (fun z => pull_map Z.g c z j k) y) ∧ G.bundle_endomorphism_rep (fun _ => G.N) c y = G.N ∧
    G.bundle_endomorphism_rep (fun x => G.L (Z.g x)) c y = G.L (pull_map Z.g c y) ∧ G.bundle_endomorphism_rep (fun x => G.Λ (Z.g x)) c y = G.Λ (pull_map Z.g c y) ∧
    G.bundle_endomorphism_rep (fun x => G.σ (Z.g x)) c y = G.σ (pull_map Z.g c y) ∧
    (∀ μ, G.bundle_endomorphism_rep (fun x => G.a_component (μ x)) c y = G.a_component (pullback_endomorphism μ c y) ∧ G.bundle_endomorphism_rep (fun x => G.b_component (μ x)) c y = G.b_component (pullback_endomorphism μ c y)) ∧
    (∀ w, G.bundle_endomorphism_rep (fun x => G.term_inv (w x)) c y = G.term_inv (pullback_vector_field w c y)) ∧
    ∀ Ω : Z.M → ℂ, G.rep (fun x => Ω x • G.top) c y = pullback_scalar_scaled Ω c y • G.top) ∧
  (∀ a ∈ [fun _ => G.N, fun _ => G.h, fun x => G.L (Z.g x), fun x => G.Λ (Z.g x), fun x : Z.M => G.σ (Z.g x)],
    locally_smooth_on_charts (G.bundle_endomorphism_rep a)) ∧ ContinuousOn G.σ {g | g.PosDef}

def chart_transition_consistency : Prop := ∀ (n : ℕ) (Z : compact_riemannian_manifold_data n) (c c' : refined_local_solution_data n Z.M) (x : Z.M), complex_differentiable_chart c → complex_differentiable_chart c' → x ∈ c.source →
  x ∈ c'.source → (∀ μ W, schanuel_constants μ c W x → schanuel_constants μ c' (fun y => sqrt_eight_lambda_eta c c' (c (c'.symm y)) (W (c (c'.symm y)))) x) ∧
    (∀ μ w, schanuel_constants μ c (pullback_vector_field w c) x → schanuel_constants μ c' (pullback_vector_field w c') x) ∧ (∀ Ω : Z.M → ℂ, good_configuration_coupling_entropy_bounds (n := n) Ω → eventually_differentiable (pullback_scalar_scaled Ω c) (c x)) ∧
    pull_map Z.g c (c x) = pull (sqrt_eight_lambda_eta c c' (c x)) (pull_map Z.g c' (c' x))

def exists_measure : Prop := ∀ (n : ℕ) (Z : compact_riemannian_manifold_data n), ∃ μ, Z.admissible_measure μ

structure partition_of_unity_structure {n m : ℕ} (Z : compact_riemannian_manifold_data n) (c : Fin m → refined_local_solution_data n Z.M) (K : Fin m → Set (E n)) (χ : Fin m → E n → ℝ) : Prop where
  c_prime_is_valid : ∀ l, complex_differentiable_chart (c l)
  sub : ∀ l, K l ⊆ (c l).target
  test : ∀ l, compact_support_smooth (K l) (χ l)
  sum : ∀ x, ∑ l, (c l).source.indicator (fun x => χ l (c l x) ^ 2) x = 1

def smooth_partition_and_extension : Prop := (∀ (n : ℕ) (Z : compact_riemannian_manifold_data n) (c : Z.M → refined_local_solution_data n Z.M) (U : Z.M → Set (E n)),
    (∀ x, complex_differentiable_chart (c x) ∧ x ∈ (c x).source ∧ U x ∈ 𝓝 (c x x)) →
      ∃ (m : ℕ) (x : Fin m → Z.M) (K : _) (χ : _), partition_of_unity_structure Z (fun l => c (x l)) K χ ∧ ∀ l, K l ⊆ U (x l)) ∧
  ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (K U : Set (E n)) (f : E n → F), IsCompact K → IsOpen U →
    K ⊆ U → ContDiffOn ℝ ∞ f U → (∃ K' f', compact_support_smooth K' f' ∧ ∀ y ∈ K, f' y = f y) ∧
      ∀ (F' F'' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
        (β : F' →L[ℝ] F →L[ℝ] F'') (χ : E n → F'), compact_support_smooth K χ → compact_support_smooth K fun y => β (χ y) (f y)

def hermitian_norm {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V) (Z : compact_riemannian_manifold_data n) (u : Z.M → V) (x : Z.M) : ℝ :=
  Real.sqrt (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re

def regularity_conditions : Prop := universal_quantification_over_structures_spectral_sl2_analytic fun n V _ _ _ G Z =>
  (∀ u v : Z.M → V, locally_smooth_on_charts (G.rep u) → locally_smooth_on_charts (G.rep v) → Continuous (fun x => G.q (u x) (v x) / (Z.g x).det) ∧
    ∀ μ, Z.admissible_measure μ → ∀ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c → ∀ A ⊆ c.source, MeasurableSet A →
      ∫ x in A, G.q (u x) (v x) / (Z.g x).det ∂μ = ∫ y in c '' A, G.q (G.rep u c y) (G.rep v c y)) ∧
  ∀ (c : refined_local_solution_data n Z.M) (K : Set (E n)), smooth_chart_with_positive_determinant c → IsCompact K → K ⊆ c.target → ∃ C > (0 : ℝ), ∀ y ∈ K,
    (∀ u : Z.M → V, ‖G.rep u c y‖ ≤ C * hermitian_norm G Z u (c.symm y) ∧ hermitian_norm G Z u (c.symm y) ≤ C * ‖G.rep u c y‖) ∧
      C⁻¹ ≤ (toP c y).det * (Z.g (c.symm y)).det.re ∧ (toP c y).det * (Z.g (c.symm y)).det.re ≤ C

def exists_presentation_x : Prop := universal_quantification_over_structures_spectral_sl2_analytic fun _ _ _ _ _ G Z => Nonempty (cone_data_transcendence_cone_existence G Z)

def isometry_and_asymptotics : Prop := forall_family_prop fun n V _ _ _ G Z K =>
  (∀ s, Continuous (hermitian_norm G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, hermitian_norm G Z (K.ι s) x ^ 2 ∂K.μ) ∧
  (∀ s s', ∀ ε ≥ (0 : ℝ), (∀ x, hermitian_norm G Z (K.ι s') x ≤ ε * hermitian_norm G Z (K.ι s) x) → ‖s'‖ ≤ ε * ‖s‖) ∧
  (∀ (c : refined_local_solution_data n Z.M) (A : Set (E n)), smooth_chart_with_positive_determinant c → IsCompact A → A ⊆ c.target → ∃ C ≥ (0 : ℝ), ∀ s,
    ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧ ∀ f : E n → V, compact_support_smooth A f → K.ι s = G.ext c f → ‖s‖ ≤ C * sum_type_cardinality_bound f) ∧
  (∀ (m : ℕ) (c : Fin m → refined_local_solution_data n Z.M) (A : Fin m → Set (E n)), (∀ l, smooth_chart_with_positive_determinant (c l) ∧ IsCompact (A l) ∧ A l ⊆ (c l).target) →
    (∀ x, ∃ l, x ∈ (c l).source ∧ c l x ∈ A l) → ∃ C, ∀ s, ‖s‖ ^ 2 ≤ C * ∑ l, ∫ y in A l, ‖G.rep (K.ι s) (c l) y‖ ^ 2) ∧
  ∀ (B : Type) (l : Filter B) (ρ : B → ℝ), (∀ t, 0 ≤ ρ t) →
    (∀ X : B → K.S →L[ℂ] K.S, (∀ x, ∃ c, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) → X =o[l] ρ) ∧
    ∀ s : B → K.S, (∀ x, ∃ c, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ l,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) → s =o[l] ρ

def kaelen_structure_axioms : Prop := forall_family_prop fun n V _ _ _ G Z K => (∀ a, locally_smooth_on_charts (G.bundle_endomorphism_rep a) → K.commutes_with_family (K.lift_operator a) a) ∧
  (∀ X a, K.commutes_with_family X a → K.lift_operator a = X) ∧ (∀ u, locally_smooth_on_charts (G.rep u) → K.ι (K.eval_2 u) = u) ∧
  (∀ y ∈ K.P.adjoin_algebraic_of_algebraically_independent, ∃ a, locally_smooth_on_charts (G.bundle_endomorphism_rep a) ∧ K.commutes_with_family y a) ∧ K.commutes_with_family K.P.σ (fun x => G.σ (Z.g x)) ∧
  K.commutes_with_family K.P.T (fun x => G.T (Z.g x)) ∧
  (∀ (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) (f : Polynomial ℂ), K.commutes_with_family X a →
    K.commutes_with_family (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f) ∧
  (∀ s s', K.P.Q s s' = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ) ∧
  ∀ (c : refined_local_solution_data n Z.M) s, complex_differentiable_chart c → ∀ y ∈ c.target, G.rep (K.ι (K.P.d_minus s)) c y = G.b_evaluation (G.rep (K.ι s) c) y ∧
    G.rep (K.ι (K.P.d_plus s)) c y = G.a_evaluation (G.rep (K.ι s) c) y

def d_antisymmetric : Prop := forall_family_prop fun _ _ _ _ _ _ _ K => ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v)

def kaelen_alg_pullback_holds : Prop := forall_family_prop fun _ _ _ _ _ _ _ K => K.P.hodge_structure_props

section h_section_50
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n}

def comp_linear_map_distrib (G : clifford_module_structure n V) (c : refined_local_solution_data n Z.M) (α : E n → V →L[ℂ] V) (F : (E n → V) → E n → V) (β : E n → V →L[ℂ] V)
    (u : Z.M → V) : Z.M → V := G.ext c fun y => α y (F (fun z => β z (G.rep u c z)) y)

def bounded_linear_operator (F : (E n → V) → E n → V) (M : ℝ) : Prop := ∀ A f, compact_support_smooth A f → (∃ A', compact_support_smooth A' (F f)) ∧ sum_type_cardinality_bound (F f) ≤ M * sum_type_cardinality_bound f ∧
  ∀ A' f' (a : ℂ), compact_support_smooth A' f' → F (a • f + f') = a • F f + F f'

def operator_J_decomposition (K : cone_data_transcendence_cone_existence G Z) {m : ℕ} (c : Fin m → refined_local_solution_data n Z.M) (χ : Fin m → E n → ℝ) (κ : E n → ℝ) (J : ℕ → K.S →L[ℂ] K.S) :
    Prop := ∀ k s, K.ι (J k s) =
      ∑ l, comp_linear_map_distrib G (c l) (fun y => χ l y • 1) (mollified_function_spectral_sl2_analytic κ (1 / ((k : ℝ) + 1))) (fun y => χ l y • 1) (K.ι s)

end h_section_50

def uniform_bounded_solvability_condition : Prop := forall_family_prop fun n V _ _ _ G Z K => ∀ (c : refined_local_solution_data n Z.M) (A : Set (E n)) (α β : E n → V →L[ℂ] V), smooth_chart_with_positive_determinant c →
  A ⊆ c.target → compact_support_smooth A α → compact_support_smooth A β → ∃ C ≥ (0 : ℝ), ∀ F, ∀ M ≥ (0 : ℝ), bounded_linear_operator F M →
    ∃ X : K.S →L[ℂ] K.S, ‖X‖ ≤ C * M ∧ ∀ s, K.ι (X s) = comp_linear_map_distrib G c α F β (K.ι s)

def family_property_quantifier (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : operator_data_spectral_sl2_analytic S) (_J : ℕ → S →L[ℂ] S), Prop) : Prop :=
  forall_family_prop fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → refined_local_solution_data n Z.M) A χ κ J, partition_of_unity_structure Z c A χ → mollifier_structure_spectral_sl2_analytic κ → operator_J_decomposition K c χ κ J →
    p K.S K.P J

def bounded_commuting_sequence_existence : Prop := forall_family_prop fun n _ _ _ _ _ Z K => ∀ (m : ℕ) (c : Fin m → refined_local_solution_data n Z.M) A χ κ, partition_of_unity_structure Z c A χ →
  mollifier_structure_spectral_sl2_analytic κ → ∃ J, operator_J_decomposition K c χ κ J ∧ (∃ C, ∀ k, ‖J k‖ ≤ C) ∧ ∀ k u v, K.P.Q (J k u) v = K.P.Q u (J k v)
def derivation_boundedness_property : Prop := family_property_quantifier fun _ _ _ P J => (∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖) ∧
  ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
def derivation_commutation_on_vectors_property : Prop := family_property_quantifier fun _ _ _ P J => ∀ b ∈ P.adjoin_algebraic_of_algebraically_independent, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
def asymptotic_levi_division_property : Prop := family_property_quantifier fun S _ _ P J => ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
  ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
def approximate_finite_rank_property : Prop := family_property_quantifier fun S _ _ _ J => ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u,
  ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def homeomorphism_preservation_conditions : Prop := ∀ (n : ℕ) (Z₀ Z : compact_riemannian_manifold_data n) (Φ : Z₀.M ≃ₜ Z.M),
  (all_charts_admissible Φ → all_charts_admissible Φ.symm ∧ ∀ c, smooth_chart_with_positive_determinant c → smooth_chart_with_positive_determinant (lift_2 Φ c)) ∧
  (all_charts_smooth Φ → all_charts_admissible Φ ∧ ∀ c, complex_differentiable_chart c → complex_differentiable_chart (lift_2 Φ c))

def homeomorphism_transfer_quantifier (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : clifford_module_structure n V) (Z₀ Z : compact_riemannian_manifold_data n) (transcendence_hypothesis : cone_data_transcendence_cone_existence G Z₀) (_K : cone_data_transcendence_cone_existence G Z) (homeomorphism : Z₀.M ≃ₜ Z.M), Prop) : Prop :=
  forall_family_prop fun n V _ _ _ G Z K => ∀ (Z₀ : compact_riemannian_manifold_data n) (K₀ : cone_data_transcendence_cone_existence G Z₀) (Φ : Z₀.M ≃ₜ Z.M), all_charts_admissible Φ → p n V G Z₀ Z K₀ K Φ

def quadratic_form_preservation_under_homeomorphism : Prop := homeomorphism_transfer_quantifier fun _ _ _ _ _ _ _ _ K₀ K Φ => ∃ e, representation_compatibility K₀ K Φ e ∧ ∀ u v, K₀.P.Q (e u) (e v) = K.P.Q u v
def representation_cocycle_condition_under_homeomorphism : Prop := homeomorphism_transfer_quantifier fun _ _ _ _ _ G _ _ K₀ K Φ => ∀ e e', representation_compatibility K₀ K Φ e → representation_compatibility K K₀ Φ.symm e' →
  K.P.isomorphism_props K₀.P e e' ∧ ∀ X a, K.commutes_with_family X a → ∀ c c₀, smooth_chart_with_positive_determinant c → smooth_chart_with_positive_determinant c₀ → ∀ x ∈ c₀.source, Φ x ∈ c.source → ∀ s,
    G.rep (K₀.ι (conjugate_operator e e' X s)) c₀ (c₀ x) = (G.Γ (sqrt_eight_lambda_eta c₀ (lift_2 Φ c) (c₀ x)) * G.bundle_endomorphism_rep a c (c (Φ x)) *
      G.Γ (sqrt_eight_lambda_eta (lift_2 Φ c) c₀ (c (Φ x)))) (G.rep (K₀.ι s) c₀ (c₀ x))
def derivation_difference_smoothness_under_homeomorphism : Prop := homeomorphism_transfer_quantifier fun _ _ _ _ _ _ _ _ K₀ K Φ => ∀ e e', representation_compatibility K₀ K Φ e → representation_compatibility K K₀ Φ.symm e' →
  congruent_mod_M_over_N Φ → operator_data_spectral_sl2_analytic.multivariate_ideal_membership K₀.d (conjugate_operator e e' K.P.L - K₀.P.L)

def moment_map_commutation_and_weight_conditions : Prop := forall_family_prop fun n _ _ _ _ G Z K => ∀ μ : Z.M → E n →L[ℝ] E n, connection_exists_locally μ →
  K.commutes_with_family (K.a_component μ) (fun x => G.a_component (μ x)) ∧ K.commutes_with_family (K.b_component μ) (fun x => G.b_component (μ x)) ∧ Commute (to_end (K.a_component μ)) K.P.d_minus ∧
  weight_data K.P.N (K.a_component μ) (-2) ∧ (∀ u v, K.P.Q (K.a_component μ u) v = K.P.Q u (K.b_component μ v)) ∧ (global_connection_exists μ → operator_data_spectral_sl2_analytic.multivariate_ideal_membership K.P.d_minus (K.a_component μ))

def mixed_partial_derivative_exchange : Prop := ∀ n : ℕ, holds_for_all_complex_spaces fun B _ _ _ => ∀ (D : Set (E n × B)) (φ : E n × B → E n), IsOpen D →
  ContDiffOn ℝ ∞ φ D → (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2) →
    ContDiffOn ℝ ∞ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) D ∧ ∀ q ∈ D,
      DifferentiableAt ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 ∧ ∀ v,
        fderiv ℂ (fun t => fderiv ℝ (fun y => φ (y, t)) q.1) q.2 v = fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1 ∧
        fderiv ℝ (fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q (0, v) =
          fderiv ℝ (fun y => fderiv ℝ φ (y, q.2) (0, v)) q.1

def family_moment_map_linearity_conditions : Prop := ∀ (n : ℕ) (Z₀ : compact_riemannian_manifold_data n), holds_for_all_complex_spaces fun B _ _ _ => ∀ (O : Set B) (Z : B → compact_riemannian_manifold_data n) Φ μ 𝓢,
  local_chart_family O Z Z₀ Φ μ 𝓢 → ∀ t : O, all_charts_admissible (Φ t) ∧ (∀ v, connection_exists_locally (μ t v)) ∧
    ∀ (a : ℂ) v w x, P_monotone_decreasing (μ t (a • v + w) x) = a • P_monotone_decreasing (μ t v x) + P_monotone_decreasing (μ t w x)

def parameterized_family_transfer_quantifier (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : clifford_module_structure n V) (Z₀ : compact_riemannian_manifold_data n) (K₀ : cone_data_transcendence_cone_existence G Z₀) (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (set_b : Set B) (Z : B → compact_riemannian_manifold_data n) (K : ∀ t, cone_data_transcendence_cone_existence G (Z t))
    (_μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (s_set : Set (∀ t, (Z t).M → ℂ)) (_e : ∀ t, (K t).S →L[ℂ] K₀.S)
    (f_inverse : ∀ t, K₀.S →L[ℂ] (K t).S), Prop) : Prop :=
  forall_family_prop fun n V _ _ _ G Z₀ K₀ => holds_for_all_complex_spaces fun B _ _ _ => ∀ (O : Set B) (Z : B → compact_riemannian_manifold_data n) (K : ∀ t, cone_data_transcendence_cone_existence G (Z t)) Φ μ 𝓢
    (e : ∀ t, (K t).S →L[ℂ] K₀.S) (e' : ∀ t, K₀.S →L[ℂ] (K t).S), local_chart_family O Z Z₀ Φ μ 𝓢 →
    (∀ t : O, representation_compatibility K₀ (K t) (Φ t) (e t) ∧ representation_compatibility (K t) K₀ (Φ t).symm (e' t)) → p n V G Z₀ K₀ B O Z K μ 𝓢 e e'

def continuous_on_sigma_section : Prop := parameterized_family_transfer_quantifier fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ _ e e' =>
  ContinuousOn (fun t => conjugate_operator (e t) (e' t) (K t).P.σ) O
def differentiability_linear_approximation : Prop := parameterized_family_transfer_quantifier fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K μ _ e e' => ∀ s ∈ O,
  coefficient_factorization_sieve_bilinear_intersection_axioms (fun t => conjugate_operator (e t) (e' t) (K t).P.N - conjugate_operator (e s) (e' s) (K s).P.N -
    (2 : ℂ) • conjugate_operator (e s) (e' s) ((K s).a_component (μ s (t - s)) + (K s).b_component (μ s (t - s)))) s
def differentiable_on_top_section : Prop := parameterized_family_transfer_quantifier fun _ _ _ _ _ _ _ _ _ _ _ _ O _ K _ 𝓢 e _ => ∀ Ω ∈ 𝓢,
  DifferentiableOn ℂ (fun t => e t ((K t).top (Ω t))) O

def analytic_extension_into_cone : Prop := forall_family_prop fun n V _ _ _ G Z K => ∀ (u : Completion K.S) (a : K.S), operator_data_spectral_sl2_analytic.structure_good_function K.P.d_minus u a →
  (probability_x n 0 (K.P.N - K.P.h)).completion u = u → probability_x n 1 (K.P.N - K.P.h) a = a →
  (∀ x, ∃ (c : refined_local_solution_data n Z.M) (f : E n → V), complex_differentiable_chart c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.b_evaluation f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) = u ∧ K.P.d_minus s = a

def orthogonal_complement_density : Prop := forall_family_prop fun n V _ _ _ G Z K => ∀ (k : ℕ) (a : K.S), (a : Completion K.S) ∈ K.P.joint_orthogonal_complementᗮ →
  (∀ x, probability_x n 1 (G.N - G.h) (K.ι a x) = K.ι a x ∧ probability_x n k (G.N + G.h) (K.ι a x) = K.ι a x) →
  (∀ x, ∃ (c : refined_local_solution_data n Z.M) (f : E n → V), complex_differentiable_chart c ∧ x ∈ c.source ∧
    ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.b_evaluation f y = G.rep (K.ι a) c y) →
    ∃ s : K.S, (s : Completion K.S) ∈ K.P.joint_orthogonal_complementᗮ ∧ K.P.d_minus s = a ∧
      ∀ x, (∀ j, G.b' j (K.ι s x) = 0) ∧ probability_x n k (G.N + G.h) (K.ι s x) = K.ι s x

structure base_hypotheses_spectral_sl2_analytic_3 : Prop where
  (e_two_arg_function : smooth_implies_analytic_spectral_sl2_analytic_3) (A1 : spectral_decomposition_axioms) (A2 : no_intermediate_weight) (holomorphic_approximation : eigenvector_bundle_existence)
  (symmetry_condition : structural_identities_prop) (uniform_bounded_choice : domain_invariance_prop) (galois_sum_bound_prop : finite_dim_approximation_prop) (completion_graph_closure : orthogonal_complement_solvability_prop) (polynomial_structure_invariance : basis_characterization_prop) (p_adic_quotient_completion : isomorphism_invariance_prop) (gl_valuation_lift : dual_height_comparison)
  (matrix_lift_to_mv_polynomial : connection_form_prop)
  (germ_at_zero : complex_structure_axioms) (ideal_dimension_formula : structure_exists) (G2 : Gamma_properties) (field_torsion_bound : clifford_module_axioms) (form_preservation_diophantine : positive_definite_compatibility_axioms) (dvr_uniformizer_order : sigma_operator_axioms) (polynomial_bound_lie_element : sigma_bounded_ratio_axiom)
  (derivation_commutator_bounds : eigenspace_decomposition_axioms)
  (weighted_finsupp_sum_def : derivative_identities_axioms) (E2 : equivariant_derivative_axiom) (lie_adjugation_intertwining : integration_by_parts_axiom) (valuation_integrality_spectral : extension_operator_existence) (E6 : commutator_and_derivative_bounds) (E7 : convergence_to_differentiable_limit) (E8 : complex_differentiability_characterization) (kernel_vanishes_on_range_complement : mixed_partial_derivative_exchange)
  (M0 : matrix_embedding_properties_fock_space_operator_algebra_3)

structure extended_hypotheses_spectral_sl2_analytic_3 : Prop extends base_hypotheses_spectral_sl2_analytic_3 where
  (D1 : smooth_and_lifting_property) (D2 : rep_bundle_conditions) (ring_hom_valuation_descend : endomorphism_bundle_conditions) (complex_smooth_fderiv_properties : chart_transition_consistency) (symmetric_maps_and_von_mangoldt_structure : smooth_partition_and_extension) (compact_form_uniform_bounds : regularity_conditions) (quadratic_form_bounds_and_norm_estimates : isometry_and_asymptotics)
  (operator_lift_algebra : kaelen_structure_axioms) (poly_q : homeomorphism_preservation_conditions) (eisenstein_lambert_series : uniform_bounded_solvability_condition)

structure full_hypotheses : Prop extends extended_hypotheses_spectral_sl2_analytic_3 where
  (ideal_witness_finite_set_property : existence_and_completion) (complex_real_smoothness_bridge : top_form_integral) (K1 : moment_map_commutation_and_weight_conditions) (lie_adjoint_and_bilinear_forms : quadratic_form_preservation_under_homeomorphism) (matrix_bound_from_data : representation_cocycle_condition_under_homeomorphism) (least_value_vanishing : derivation_difference_smoothness_under_homeomorphism) (eval_subst_valuation : family_moment_map_linearity_conditions)

structure parameterized_hypothesis_scheme : Prop where
  e_two_arg_function : smooth_implies_analytic_spectral_sl2_analytic_3
  A1 : spectral_decomposition_axioms
  A2 : no_intermediate_weight
  coeff_map_ideal_image : spectral_decomposition_axioms → differentiable_idempotent_approximation
  rational_or_closure_prop : existence_idempotent_extension
  etale_subring_valuation : smooth_implies_analytic_spectral_sl2_analytic_3 → spectral_decomposition_axioms → differentiable_idempotent_approximation → existence_idempotent_extension → unitary_correction_cstar
  height_bound_thue_siegel : smooth_implies_analytic_spectral_sl2_analytic_3 → spectral_decomposition_axioms → differentiable_idempotent_approximation → existence_idempotent_extension → commuting_connection_values
  holomorphic_approximation : spectral_decomposition_axioms → unitary_correction_cstar → commuting_connection_values → eigenvector_bundle_existence
  C0 : spectral_decomposition_axioms → matrix_embedding_properties_fock_space_operator_algebra_3 → matrix_orthogonal_commutator_bound
  C1 : matrix_embedding_properties_fock_space_operator_algebra_3 → continuous_inner_product_condition
  main_rank_bound : gramian_properties → analytic_log_concavity → gramian_vanishing_lower_bound
  ring_hom_commutes : matrix_embedding_properties_fock_space_operator_algebra_3 → gramian_properties → determinant_exp_inequality → analytic_log_concavity → matrix_orthogonal_commutator_bound → gramian_log_derivative_bound_analytic
  small_height_null_vector : subharmonic_global_bound → continuous_inner_product_condition → gramian_log_derivative_bound_analytic → gramian_log_derivative_ball_bound
  symmetry_condition : spectral_decomposition_axioms → no_intermediate_weight → structural_identities_prop
  etale_lifting : approximation_convergence_prop
  uniform_bounded_choice : structural_identities_prop → approximation_convergence_prop → domain_invariance_prop
  galois_sum_bound_prop : structural_identities_prop → domain_invariance_prop → finite_dim_approximation_prop
  completion_graph_closure : structural_identities_prop → domain_invariance_prop → finite_dim_approximation_prop → orthogonal_complement_solvability_prop
  polynomial_structure_invariance : spectral_decomposition_axioms → structural_identities_prop → domain_invariance_prop → orthogonal_complement_solvability_prop → basis_characterization_prop
  p_adic_quotient_completion : no_intermediate_weight → structural_identities_prop → domain_invariance_prop → orthogonal_complement_solvability_prop → basis_characterization_prop → isomorphism_invariance_prop
  gl_valuation_lift : spectral_decomposition_axioms → structural_identities_prop → domain_invariance_prop → orthogonal_complement_solvability_prop → basis_characterization_prop → isomorphism_invariance_prop → dual_height_comparison
  completion_lipschitz_norm_bounds : structural_identities_prop → isomorphism_invariance_prop → basis_transfer_continuity_prop
  matrix_lift_to_mv_polynomial : spectral_decomposition_axioms → structural_identities_prop → basis_characterization_prop → isomorphism_invariance_prop → basis_transfer_continuity_prop → connection_form_prop
  germ_at_zero : complex_structure_axioms
  ideal_dimension_formula : structure_exists
  G2 : complex_structure_axioms → Gamma_properties
  field_torsion_bound : complex_structure_axioms → Gamma_properties → clifford_module_axioms
  form_preservation_diophantine : spectral_decomposition_axioms → no_intermediate_weight → complex_structure_axioms → Gamma_properties → clifford_module_axioms → positive_definite_compatibility_axioms
  dvr_uniformizer_order : spectral_decomposition_axioms → complex_structure_axioms → Gamma_properties → clifford_module_axioms → positive_definite_compatibility_axioms → sigma_operator_axioms
  polynomial_bound_lie_element : spectral_decomposition_axioms → complex_structure_axioms → Gamma_properties → clifford_module_axioms → positive_definite_compatibility_axioms → sigma_operator_axioms → sigma_bounded_ratio_axiom
  derivation_commutator_bounds : spectral_decomposition_axioms → clifford_module_axioms → eigenspace_decomposition_axioms
  weighted_finsupp_sum_def : complex_structure_axioms → clifford_module_axioms → derivative_identities_axioms
  E2 : Gamma_properties → clifford_module_axioms → derivative_identities_axioms → equivariant_derivative_axiom
  lie_adjugation_intertwining : integration_by_parts_axiom
  weight_decomposition_proximity : mollification_axioms
  valuation_integrality_spectral : derivative_identities_axioms → mollification_axioms → extension_operator_existence
  E6 : mollification_axioms → commutator_and_derivative_bounds
  E7 : structure_exists → mollification_axioms → extension_operator_existence → complex_differentiability_characterization → convergence_to_differentiable_limit
  E8 : complex_structure_axioms → clifford_module_axioms → derivative_identities_axioms → complex_differentiability_characterization
  kernel_vanishes_on_range_complement : mixed_partial_derivative_exchange
  D1 : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property
  D2 : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → rep_bundle_conditions
  ring_hom_valuation_descend : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → chart_transition_consistency → endomorphism_bundle_conditions
  complex_smooth_fderiv_properties : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → chart_transition_consistency
  ultraproduct_germs_and_hyperfilter : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → endomorphism_bundle_conditions → exists_measure
  symmetric_maps_and_von_mangoldt_structure : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → smooth_partition_and_extension
  compact_form_uniform_bounds : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → rep_bundle_conditions → endomorphism_bundle_conditions → regularity_conditions
  gauge_derivative_and_inner_product : extended_hypotheses_spectral_sl2_analytic_3 → exists_measure → exists_presentation_x
  quadratic_form_bounds_and_norm_estimates : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → rep_bundle_conditions → endomorphism_bundle_conditions → regularity_conditions → isometry_and_asymptotics
  operator_lift_algebra : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → rep_bundle_conditions → endomorphism_bundle_conditions → smooth_partition_and_extension → regularity_conditions → isometry_and_asymptotics → kaelen_structure_axioms
  derivative_pairing_integral : extended_hypotheses_spectral_sl2_analytic_3 → d_antisymmetric
  approximation_relation_algebraic_closure : extended_hypotheses_spectral_sl2_analytic_3 → d_antisymmetric → kaelen_alg_pullback_holds
  poly_q : smooth_and_lifting_property → homeomorphism_preservation_conditions
  eisenstein_lambert_series : base_hypotheses_spectral_sl2_analytic_3 → rep_bundle_conditions → smooth_partition_and_extension → isometry_and_asymptotics → uniform_bounded_solvability_condition
  galois_sum_bound : extended_hypotheses_spectral_sl2_analytic_3 → bounded_commuting_sequence_existence
  s_unit_equation_bound : extended_hypotheses_spectral_sl2_analytic_3 → derivation_boundedness_property
  strip_domain_existence : extended_hypotheses_spectral_sl2_analytic_3 → derivation_commutation_on_vectors_property
  conjecture_main : extended_hypotheses_spectral_sl2_analytic_3 → asymptotic_levi_division_property
  j_extended_combined_conditions : extended_hypotheses_spectral_sl2_analytic_3 → approximate_finite_rank_property
  complex_real_smoothness_bridge : extended_hypotheses_spectral_sl2_analytic_3 → top_form_integral
  K1 : extended_hypotheses_spectral_sl2_analytic_3 → moment_map_commutation_and_weight_conditions
  lie_adjoint_and_bilinear_forms : extended_hypotheses_spectral_sl2_analytic_3 → quadratic_form_preservation_under_homeomorphism
  matrix_bound_from_data : extended_hypotheses_spectral_sl2_analytic_3 → quadratic_form_preservation_under_homeomorphism → representation_cocycle_condition_under_homeomorphism
  least_value_vanishing : extended_hypotheses_spectral_sl2_analytic_3 → representation_cocycle_condition_under_homeomorphism → derivation_difference_smoothness_under_homeomorphism
  eval_subst_valuation : extended_hypotheses_spectral_sl2_analytic_3 → family_moment_map_linearity_conditions
  gl_lift_valuation_cover : full_hypotheses → continuous_on_sigma_section
  fourier_series_properties : full_hypotheses → differentiability_linear_approximation
  zero_counting_strip : full_hypotheses → differentiable_on_top_section
  T1 : full_hypotheses → analytic_extension_into_cone
  iterated_tower_bounds : full_hypotheses → analytic_extension_into_cone → orthogonal_complement_density
  linear_map_algebraic_identities : full_hypotheses → linear_map_norm_bound_spectral_sl2_analytic
  operator_trace_invariance : full_hypotheses → homeomorphism_invariance
  holomorphic_family_and_linear_extension : full_hypotheses → continuous_on_sigma_section → differentiability_linear_approximation → differentiable_on_top_section → matrix_representation_spectral_sl2_analytic_3
  smooth_coefficients_and_intertwining : full_hypotheses → orthogonal_complement_density → vanishing_implies_expansion

structure auxiliary_data_spectral_sl2_analytic : Prop where
  (M0 : matrix_embedding_properties_fock_space_operator_algebra_3) (exp_half_product : gramian_properties) (valuation_integral_closure_convergence : determinant_exp_inequality) (transfer_structure_and_integral_closure : analytic_log_concavity) (S1 : subharmonic_global_bound)

structure conclusion_hypotheses : Prop extends full_hypotheses where
  (linear_map_algebraic_identities : linear_map_norm_bound_spectral_sl2_analytic) (operator_trace_invariance : homeomorphism_invariance) (holomorphic_family_and_linear_extension : matrix_representation_spectral_sl2_analytic_3) (smooth_coefficients_and_intertwining : vanishing_implies_expansion) (iterated_tower_bounds : orthogonal_complement_density)
  (C1 : continuous_inner_product_condition) (main_rank_bound : gramian_vanishing_lower_bound) (ring_hom_commutes : gramian_log_derivative_bound_analytic) (small_height_null_vector : gramian_log_derivative_ball_bound) (exp_half_product : gramian_properties)

theorem parameterized_hypothesis_scheme.lib (R : parameterized_hypothesis_scheme) (o : auxiliary_data_spectral_sl2_analytic) : base_hypotheses_spectral_sl2_analytic_3 :=
  have a3 := R.coeff_map_ideal_image R.A1
  have box_power := R.symmetry_condition R.A1 R.A2
  have card_le_two_pow_threshold := R.uniform_bounded_choice box_power R.etale_lifting
  have complex_expression_le_bound := R.galois_sum_bound_prop box_power card_le_two_pow_threshold
  have bound_le_two_pow_threshold := R.completion_graph_closure box_power card_le_two_pow_threshold complex_expression_le_bound
  have poly_struct_invariance := R.polynomial_structure_invariance R.A1 box_power card_le_two_pow_threshold bound_le_two_pow_threshold
  have p_adic_quotient_comp := R.p_adic_quotient_completion R.A2 box_power card_le_two_pow_threshold bound_le_two_pow_threshold poly_struct_invariance
  have g2 := R.G2 R.germ_at_zero
  have eta2_over_eta3_cubed := R.field_torsion_bound R.germ_at_zero g2
  have analytic_zeta_polynomial_dependence_result := R.form_preservation_diophantine R.A1 R.A2 R.germ_at_zero g2 eta2_over_eta3_cubed
  have integer_null_vector_existence_result := R.dvr_uniformizer_order R.A1 R.germ_at_zero g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result
  have e1 := R.weighted_finsupp_sum_def R.germ_at_zero eta2_over_eta3_cubed
  have bounded_height_and_index_main_implication := R.valuation_integrality_spectral e1 R.weight_decomposition_proximity
  have opaque_ten_hypothesis_implication_chain := R.E8 R.germ_at_zero eta2_over_eta3_cubed e1
  ⟨R.e_two_arg_function, R.A1, R.A2, R.holomorphic_approximation R.A1 (R.etale_subring_valuation R.e_two_arg_function R.A1 a3 R.rational_or_closure_prop) (R.height_bound_thue_siegel R.e_two_arg_function R.A1 a3 R.rational_or_closure_prop), box_power, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp,
    R.gl_valuation_lift R.A1 box_power card_le_two_pow_threshold bound_le_two_pow_threshold poly_struct_invariance p_adic_quotient_comp, R.matrix_lift_to_mv_polynomial R.A1 box_power poly_struct_invariance p_adic_quotient_comp (R.completion_lipschitz_norm_bounds box_power p_adic_quotient_comp), R.germ_at_zero, R.ideal_dimension_formula, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, R.polynomial_bound_lie_element R.A1 R.germ_at_zero g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result,
    R.derivation_commutator_bounds R.A1 eta2_over_eta3_cubed, e1, R.E2 g2 eta2_over_eta3_cubed e1, R.lie_adjugation_intertwining, bounded_height_and_index_main_implication, R.E6 R.weight_decomposition_proximity, R.E7 R.ideal_dimension_formula R.weight_decomposition_proximity bounded_height_and_index_main_implication opaque_ten_hypothesis_implication_chain, opaque_ten_hypothesis_implication_chain, R.kernel_vanishes_on_range_complement, o.M0⟩

theorem parameterized_hypothesis_scheme.calc (R : parameterized_hypothesis_scheme) (o : auxiliary_data_spectral_sl2_analytic) : extended_hypotheses_spectral_sl2_analytic_3 :=
  have l := R.lib o
  have d1 := R.D1 l
  have d2 := R.D2 l d1
  have d3 := R.ring_hom_valuation_descend l d1 (R.complex_smooth_fderiv_properties l d1)
  have complex_sum_le := R.symmetric_maps_and_von_mangoldt_structure l d1
  have derivation_six_is_zero := R.compact_form_uniform_bounds l d1 d2 d3
  have h_d8 := R.quadratic_form_bounds_and_norm_estimates l d1 d2 d3 derivation_six_is_zero
  ⟨l, d1, d2, d3, R.complex_smooth_fderiv_properties l d1, complex_sum_le, derivation_six_is_zero, h_d8, R.operator_lift_algebra l d1 d2 d3 complex_sum_le derivation_six_is_zero h_d8, R.poly_q d1, R.eisenstein_lambert_series l d2 complex_sum_le h_d8⟩

theorem parameterized_hypothesis_scheme.extract_x (R : parameterized_hypothesis_scheme) (o : auxiliary_data_spectral_sl2_analytic) : existence_and_completion := by
  have c := R.calc o
  intro n V _ _ _ G Z
  refine ⟨R.gauge_derivative_and_inner_product c (R.ultraproduct_germs_and_hyperfilter c.tobase_hypotheses_spectral_sl2_analytic_3 c.D1 c.ring_hom_valuation_descend) n V G Z, fun K => ?_⟩
  obtain ⟨m, x, A, χ, hp, -⟩ := c.symmetric_maps_and_von_mangoldt_structure.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ)
    fun x => ⟨Z.c_prime_is_valid x, mem_chart_source _ x, univ_mem⟩
  obtain ⟨κ, hκ⟩ := c.valuation_integrality_spectral.1 n
  obtain ⟨J, left_kernel_of_one_minus_eps, hb, hs⟩ := R.galois_sum_bound c n V G Z K m _ A χ κ hp hκ
  have h2 := R.s_unit_equation_bound c n V G Z K m _ A χ κ J hp hκ left_kernel_of_one_minus_eps
  have hP : K.P.main_hypothesis_hodge_spectral_operators_and_structures := ⟨R.approximation_relation_algebraic_closure c (R.derivative_pairing_integral c) n V G Z K, J, hs, hb, h2.1, R.strip_domain_existence c n V G Z K m _ A χ κ J hp hκ left_kernel_of_one_minus_eps, h2.2,
    R.conjecture_main c n V G Z K m _ A χ κ J hp hκ left_kernel_of_one_minus_eps, R.j_extended_combined_conditions c n V G Z K m _ A χ κ J hp hκ left_kernel_of_one_minus_eps⟩
  exact ⟨hP, (c.galois_sum_bound_prop K.S K.P hP).2.1⟩

theorem parameterized_hypothesis_scheme.preimage_2 (R : parameterized_hypothesis_scheme) (o : auxiliary_data_spectral_sl2_analytic) : conclusion_hypotheses :=
  have c := R.calc o
  have main_composite_result_height_bounds := R.matrix_bound_from_data c (R.lie_adjoint_and_bilinear_forms c)
  have h : full_hypotheses := ⟨c, R.extract_x o, R.complex_real_smoothness_bridge c, R.K1 c, R.lie_adjoint_and_bilinear_forms c, main_composite_result_height_bounds, R.least_value_vanishing c main_composite_result_height_bounds, R.eval_subst_valuation c⟩
  have t2 := R.iterated_tower_bounds h (R.T1 h)
  have matrix_divisibility_implies_subspace_preservation := R.ring_hom_commutes o.M0 o.exp_half_product o.valuation_integral_closure_convergence o.transfer_structure_and_integral_closure (R.C0 R.A1 o.M0)
  ⟨h, R.linear_map_algebraic_identities h, R.operator_trace_invariance h, R.holomorphic_family_and_linear_extension h (R.gl_lift_valuation_cover h) (R.fourier_series_properties h) (R.zero_counting_strip h), R.smooth_coefficients_and_intertwining h t2, t2, R.C1 o.M0, R.main_rank_bound o.exp_half_product o.transfer_structure_and_integral_closure, matrix_divisibility_implies_subspace_preservation,
    R.small_height_null_vector o.S1 (R.C1 o.M0) matrix_divisibility_implies_subspace_preservation, o.exp_half_product⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
