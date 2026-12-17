import Proofs.covering_structure_spectral
import Proofs.chart_compatibility_connection
import Proofs.ideal_saturation_main_2

noncomputable section

open MvPolynomial Topology derivation_frame_existence MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open derivation_frame_existence.spectral_sl2_analytic

variable {n m r N : ℕ}

def lift_concat (y : Fin r → E n) : E (r * n) := fun a => y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
def index_var (y : E (r * n)) (i : Fin r) : E n := fun j => y (finProdFinEquiv (i, j))

def product_chart_compatibility {X : compact_riemannian_manifold_data n} {Y : compact_riemannian_manifold_data (r * n)} (π : Y.M ≃ₜ (Fin r → X.M)) (c : Fin r → refined_local_solution_data n X.M) (c' : refined_local_solution_data (r * n) Y.M) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = lift_concat fun i => c i (π y i)

structure product_manifold_structure_spectral_sl2_analytic (X : compact_riemannian_manifold_data n) (Y : compact_riemannian_manifold_data (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)) : Prop where
  pair_chartAt : ∀ y, product_chart_compatibility π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)
  g : ∀ y w, quadratic_form_re (Y.g y) w = ∑ i, quadratic_form_re (X.g (π y i)) (index_var w i)

def local_map_composition_spectral_sl2_analytic {Z : compact_riemannian_manifold_data m} {X : compact_riemannian_manifold_data n} (ψ : Z.M → X.M) (c : refined_local_solution_data m Z.M) (c' : refined_local_solution_data n X.M) : E m → E n := c' ∘ ψ ∘ c.symm

def change_of_variables_formula_spectral_sl2_analytic {Z : compact_riemannian_manifold_data (r * n)} {X : compact_riemannian_manifold_data n} (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) : Prop := (∀ i, Continuous (ψ i)) ∧ ∀ z,
  ∃ (c : refined_local_solution_data (r * n) Z.M) (c' : Fin r → refined_local_solution_data n X.M) (f : E (r * n) → ℂ), complex_differentiable_chart c ∧ z ∈ c.source ∧ eventually_differentiable f (c z) ∧
    (∀ i, complex_differentiable_chart (c' i) ∧ ψ i z ∈ (c' i).source ∧ eventually_differentiable (local_map_composition_spectral_sl2_analytic (ψ i) c (c' i)) (c z)) ∧
    ∀ᶠ y in 𝓝 (c z), pullback_scalar_scaled Ω c y = f y * (to_matrix (fderiv ℝ (fun y => lift_concat fun i => local_map_composition_spectral_sl2_analytic (ψ i) c (c' i) y) y)).det

def multi_connection_compatibility {Z : compact_riemannian_manifold_data m} {X : compact_riemannian_manifold_data n} (ψ : Fin r → Z.M → X.M) (μ : Z.M → E m →L[ℝ] E m) (ν : X.M → E n →L[ℝ] E n) : Prop :=
  connection_exists_locally ν ∧ ∃ w : Fin r → Z.M → E n, ∀ z, ∃ c W, schanuel_constants μ c W z ∧ ∀ i, ∃ c' W', schanuel_constants ν c' W' (ψ i z) ∧
    eventually_differentiable (fun y => continuous_linear_map c' (local_map_composition_spectral_sl2_analytic (ψ i) c c' y) (w i (c.symm y)) - fderiv ℝ (local_map_composition_spectral_sl2_analytic (ψ i) c c') y (W y) +
      W' (local_map_composition_spectral_sl2_analytic (ψ i) c c' y)) (c z)

def is_positive_definite_metric (Z : compact_riemannian_manifold_data n) (g : Z.M → sq_matrix n) : Prop :=
  (∀ x, (g x).PosDef) ∧ ∀ x : Z.M, ∃ c θ, complex_differentiable_chart c ∧ x ∈ c.source ∧ local_smooth_frame_condition (pull_map g c) θ (c x)
abbrev compact_riemannian_manifold_data.replace_form (Z : compact_riemannian_manifold_data n) (g : Z.M → sq_matrix n) (h : is_positive_definite_metric Z g) : compact_riemannian_manifold_data n := { Z with g := g, pos := h.1, energy_functional := h.2 }

def metric_equivalence_under_homeomorphism {Z₀ Z : compact_riemannian_manifold_data n} (g₀ : Z₀.M → sq_matrix n) (g : Z.M → sq_matrix n) (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ,
  ∀ x (c₀ : refined_local_solution_data n Z₀.M) (c : refined_local_solution_data n Z.M), complex_differentiable_chart c₀ → complex_differentiable_chart c → x ∈ c₀.source → Φ x ∈ c.source →
    ∃ (lattice_height_bound θ : E n → Fin n → ℂ) (ψ : E n → ℂ), local_smooth_frame_condition (pull_map g₀ c₀) lattice_height_bound (c₀ x) ∧ local_smooth_frame_condition (pull_map g c) θ (c (Φ x)) ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ pullback_linear_form η c₀ y =
        ∑ j, θ (c (Φ (c₀.symm y))) j • (eval_composed_with_w_is_zero j ∘L sqrt_eight_lambda_eta c₀ (lift_2 Φ c) y) - ∑ j, lattice_height_bound y j • eval_composed_with_w_is_zero j + fderiv ℝ ψ y

def local_analytic_factorization_spectral_sl2_analytic {Z : compact_riemannian_manifold_data n} (e : Z.M → sq_matrix N) (c : refined_local_solution_data n Z.M) (q : E n → E N) (x : Z.M) : Prop := complex_differentiable_chart c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), AnalyticAt ℂ q y ∧ q y ≠ 0 ∧ proj_comp_distrib (q y) = e (c.symm y)
def is_semi_positive_with_factorization {Z : compact_riemannian_manifold_data n} (e : Z.M → sq_matrix N) (γ : Z.M → sq_matrix n) : Prop := (∀ x, (γ x).PosSemidef ∧
    ∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c → x ∈ c.source → ∃ q, local_analytic_factorization_spectral_sl2_analytic e c q x) ∧
  ∀ c q x, local_analytic_factorization_spectral_sl2_analytic e c q x → pull_map γ c =ᶠ[𝓝 (c x)] to_finsupp_monomial_lemmas q ∧ local_smooth_frame_condition (pull_map γ c) (energy_functional q) (c x)

def cone_data_transcendence_cone_existence.mk_word {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z)
    (b : Fin r → Completion K.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ) : Fin r → ℂ :=
  (l.map fun μ => self_matrix_representation b (K.a_component μ)).prod *ᵥ co b (K.top Ω)

def exists_product_cover : Prop := ∀ (n r : ℕ) (X : compact_riemannian_manifold_data n), ∃ (Y : compact_riemannian_manifold_data (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), product_manifold_structure_spectral_sl2_analytic X Y π
def product_cover_compatibility : Prop := ∀ (n r : ℕ) (X : compact_riemannian_manifold_data n) (Y : compact_riemannian_manifold_data (r * n)) (π : Y.M ≃ₜ (Fin r → X.M)), product_manifold_structure_spectral_sl2_analytic X Y π →
  (∀ c : Fin r → refined_local_solution_data n X.M, (∃ c', product_chart_compatibility π c c') ∧ ∀ c', product_chart_compatibility π c c' → (∀ i, complex_differentiable_chart (c i)) → complex_differentiable_chart c' ∧
    ∀ y ∈ c'.source, ∀ w, toP c' (c' y) w = lift_concat (fun i => toP (c i) (c i (π y i)) (index_var w i)) ∧
      continuous_linear_map c' (c' y) w = lift_concat fun i => continuous_linear_map (c i) (c i (π y i)) (index_var w i)) ∧
  ∀ ν : X.M → E n →L[ℝ] E n, ∃ ν' : Y.M → E (r * n) →L[ℝ] E (r * n),
    (∀ (c : Fin r → refined_local_solution_data n X.M) c' (W : Fin r → E n → E n) y, product_chart_compatibility π c c' → (∀ i, schanuel_constants ν (c i) (W i) (π y i)) →
      schanuel_constants ν' c' (fun z => lift_concat fun i => W i (index_var z i)) y) ∧
    ∀ a : ℝ, (∀ x w, quadratic_form_re (X.g x) (P_monotone_decreasing (ν x) w) ≤ a ^ 2 * quadratic_form_re (X.g x) w) →
      ∀ y w, quadratic_form_re (Y.g y) (P_monotone_decreasing (ν' y) w) ≤ a ^ 2 * quadratic_form_re (Y.g y) w

def jacobian_determinant_factorization_spectral_sl2_analytic : Prop := ∀ (n : ℕ) (Z X : compact_riemannian_manifold_data n) (ψ : Z.M → X.M) (Ω : Z.M → ℂ), Continuous ψ →
  (∀ z, ∃ c c', ∃ f : E n → ℂ, Pair ψ c c' z ∧ eventually_differentiable (implies_loc ψ c c') (c z) ∧ eventually_differentiable f (c z) ∧
    ∀ᶠ y in 𝓝 (c z), pullback_scalar_scaled Ω c y = f y * (to_matrix (fderiv ℝ (implies_loc ψ c c') y)).det) →
    ∃ F, homogeneous_system_with_derivations ψ F ∧ Ω = fun z => F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det

def pullback_metric_transformation : Prop := ∀ (n : ℕ) (g : E n → sq_matrix n) (θ : E n → Fin n → ℂ) (τ : E n → E n) (y₀ : E n), eventually_differentiable τ y₀ →
  local_smooth_frame_condition g θ (τ y₀) → local_smooth_frame_condition (fun y => pull (fderiv ℝ τ y) (g (τ y))) (fun y => θ (τ y) ᵥ* to_matrix (fderiv ℝ τ y)) y₀
def strict_positivity_under_perturbation : Prop := ∀ (n : ℕ) (Z X : compact_riemannian_manifold_data n) (ψ : Z.M → X.M) (F : Z.M → ℂ), homogeneous_system_with_derivations ψ F →
  (∀ ε > (0 : ℝ), is_positive_definite_metric Z fun z => pull (ring_hom_prod_det_eq ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) ∧
  Continuous fun q : ℝ × Z.M => (pull (ring_hom_prod_det_eq ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def metric_change_integral_bound : Prop := forall_family_prop fun n _ _ _ _ G Z K => ∀ (g : Z.M → sq_matrix n) (h : is_positive_definite_metric Z g) (K' : cone_data_transcendence_cone_existence G (Z.replace_form g h)),
  (∀ F : Z.M → ℝ, Continuous F → ∫ x : (Z.replace_form g h).M, F x ∂K'.μ = ∫ x, F x * ((g x).det.re / (Z.g x).det.re) ∂K.μ) ∧
  ∀ (r r' : ℕ) (b : Fin r → Completion K.S) (b' : Fin r' → Completion K'.S) (l : List (Z.M → E n →L[ℝ] E n)) (Ω : Z.M → ℂ),
    K.P.matrix_submodule_retraction b → K'.P.matrix_submodule_retraction b' → good_configuration_coupling_entropy_bounds (n := n) Ω → (∀ μ ∈ l, connection_exists_locally μ ∧ weight_data (self_matrix_representation b K.P.T) (self_matrix_representation b (K.a_component μ)) (-2)) →
      squared_norm_vector (K.mk_word b l Ω) ≤ squared_norm_vector (K'.mk_word b' l Ω)

def multi_section_norm_bound_under_map : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G => ∃ C ≥ (1 : ℝ), ∀ (Z X : compact_riemannian_manifold_data n) (K : cone_data_transcendence_cone_existence G Z) (ψ : Z.M → X.M)
  (F : Z.M → ℂ) (r : ℕ) (b : Fin r → Completion K.S) (l : List ((Z.M → E n →L[ℝ] E n) × (X.M → E n →L[ℝ] E n))) (a : ℝ),
    homogeneous_system_with_derivations ψ F → K.P.matrix_submodule_retraction b → (∀ q ∈ l, simultaneous_vanishing_simultaneous_vanishing_lift ψ q.1 q.2 ∧ weight_data (self_matrix_representation b K.P.T) (self_matrix_representation b (K.a_component q.1)) (-2) ∧
      ∀ x w, quadratic_form_re (X.g x) (P_monotone_decreasing (q.2 x) w) ≤ a ^ 2 * quadratic_form_re (X.g x) w) →
      squared_norm_vector (K.mk_word b (l.map Prod.fst) fun z => F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det) ≤
        C * ((n * a) ^ 2) ^ l.length * squared_norm_vector (K.mk_word b [] fun z => F z * (to_matrix (ring_hom_prod_det_eq ψ z)).det)
def iterated_connection_norm_bound : Prop := ∀ (n r m : ℕ) (G : clifford_module_structure (r * n) (Fin m → ℂ)), ∃ C ≥ (0 : ℝ), ∀ (Z : compact_riemannian_manifold_data (r * n)) (X : compact_riemannian_manifold_data n)
  (K : cone_data_transcendence_cone_existence G Z) (ψ : Fin r → Z.M → X.M) (Ω : Z.M → ℂ) (k : ℕ) (b : Fin k → Completion K.S) (j : ℕ)
  (μ : Fin j → Z.M → E (r * n) →L[ℝ] E (r * n)) (ν : Fin j → X.M → E n →L[ℝ] E n) (a : ℝ), change_of_variables_formula_spectral_sl2_analytic ψ Ω → K.P.matrix_submodule_retraction b →
    (∀ i, multi_connection_compatibility ψ (μ i) (ν i) ∧ weight_data (self_matrix_representation b K.P.T) (self_matrix_representation b (K.a_component (μ i))) (-2) ∧
      ∀ x w, quadratic_form_re (X.g x) (P_monotone_decreasing (ν i x) w) ≤ a ^ 2 * quadratic_form_re (X.g x) w) →
      squared_norm_vector (K.mk_word b (List.ofFn μ) Ω) ≤ ((C * a) ^ j) ^ 2 * squared_norm_vector (K.mk_word b [] Ω)

def integral_invariance_under_homeomorphism : Prop := homeomorphism_transfer_quantifier fun n _ _ _ _ _ Z₀ Z K₀ K Φ => congruent_mod_M_over_N Φ →
  ∀ (r : ℕ) (γ₀ : Fin r → Z₀.M → sq_matrix n) (γ : Fin r → Z.M → sq_matrix n),
  (∀ i, metric_equivalence_under_homeomorphism (γ₀ i) (γ i) Φ ∧ (∀ x, (γ₀ i x).PosSemidef) ∧ ∀ x, (γ i x).PosSemidef) →
    ∫ x, (∑ i, γ₀ i x).det.re / (Z₀.g x).det.re ∂K₀.μ = ∫ x, (∑ i, γ i x).det.re / (Z.g x).det.re ∂K.μ

def existence_of_section : Prop := ∀ (n N : ℕ) (Z : compact_riemannian_manifold_data n) (e : Z.M → sq_matrix N), (∀ x, ∃ c q, local_analytic_factorization_spectral_sl2_analytic e c q x) → ∃ γ, is_semi_positive_with_factorization e γ
def equivalence_of_sections : Prop := ∀ (n N : ℕ) (Z₀ Z : compact_riemannian_manifold_data n) (e₀ : Z₀.M → sq_matrix N) (e : Z.M → sq_matrix N) γ₀ γ (Φ : Z₀.M ≃ₜ Z.M),
  is_semi_positive_with_factorization e₀ γ₀ → is_semi_positive_with_factorization e γ → all_charts_admissible Φ → (∀ x, trace (e₀ x * e (Φ x)) ≠ 0) → metric_equivalence_under_homeomorphism γ₀ γ Φ

def local_boundedness_condition_spectral_sl2_analytic : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G => ∀ Z₀ : compact_riemannian_manifold_data n, holds_for_all_complex_spaces fun B _ _ _ => ∀ (O : Set B) (Z : B → compact_riemannian_manifold_data n) Φ μ 𝓢,
  local_chart_family O Z Z₀ Φ μ 𝓢 → ∀ t ∈ O, ∀ (K : cone_data_transcendence_cone_existence G (Z t)) (r : ℕ) (b : Fin r → Completion K.S), K.P.matrix_submodule_retraction b → ∀ v,
    weight_data (self_matrix_representation b K.P.T) (self_matrix_representation b (K.a_component (μ t v))) (-2)
def nonvanishing_derivative_condition_spectral_sl2_analytic : Prop := universal_quantifier_over_spectral_data fun _ _ _ _ _ _ O θ 𝓗 => ∀ s ∈ O, ∀ x ∈ 𝓗 s, x s ≠ 0 → ∀ w,
  local_lower_bound_via_analytic (fun t => squared_norm_vector (x (s + t • w))) 0 (-(squared_norm_vector (θ s w *ᵥ x s) / squared_norm_vector (x s)))

def continuous_determinant_ratio : Prop := ∀ (n : ℕ) (Z : compact_riemannian_manifold_data n) (γ : Z.M → sq_matrix n),
  (∀ x, ∃ c : refined_local_solution_data n Z.M, complex_differentiable_chart c ∧ x ∈ c.source ∧ ContinuousAt (pull_map γ c) (c x)) →
    Continuous fun q : ℝ × Z.M => (γ q.2 + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re

def analytic_factorization_spectral_sl2_analytic : Prop := ∀ (m n N : ℕ) (p : E n → E N) (τ : E m → E n) (q : E m → E N) (y : E m), nondegenerate_analytic_point p (τ y) →
  AnalyticAt ℂ q y → (ContinuousAt τ y → q y ≠ 0 → (∀ᶠ z in 𝓝 y, proj_comp_distrib (q z) = proj_comp_distrib (p (τ z))) → AnalyticAt ℂ τ y ∧
      ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z)) ∧
    (AnalyticAt ℂ τ y → (∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) →
      AnalyticAt ℂ (fun z => correction_direction p (fun _ => q z) (τ z)) y)

def measurable_partition_bound_spectral_sl2_analytic : Prop := forall_family_prop fun n _ _ _ _ _ Z K => ∀ Ω : Z.M → ℂ, good_configuration_coupling_entropy_bounds (n := n) Ω →
  Continuous (fun x => ‖Ω x‖ ^ 2 / (Z.g x).det.re) ∧ ∀ (A : ℕ → Set Z.M) (B : ℕ → Set (E n)) (f : ℕ → E n → ℂ),
    (∀ x, ∃ i, x ∈ A i) → (∀ i, MeasurableSet (B i) ∧ ((A i).Nonempty → ∃ c : refined_local_solution_data n Z.M, complex_differentiable_chart c ∧
      A i = c.source ∩ c ⁻¹' B i ∧ ∀ x ∈ A i, pullback_scalar_scaled Ω c (c x) = f i (c x))) →
    ENNReal.ofReal (∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ) ≤ ∑' i, ∫⁻ y in B i, ‖f i y‖ₑ ^ 2

def tangent_space_characterization_spectral_sl2_analytic : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → hermitian_complex_structure N),
  ideal_saturation_main_theorems.good_family_structure n d a b U G → ∀ y ∈ U, ∀ x ∈ span_set (G y), ∀ v ν, (∀ j, polynomial_evaluation_pairing (G y) x ν j + eval x (tuple_l_a_P_Q_R d G y v j) = 0) ↔
    ∃ γ : ℂ → E N, HasDerivAt γ ν 0 ∧ γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ span_set (G (y + t • v))

def homogeneous_fiber_properties : Prop := ∀ (N : ℕ) (J : Type) (G : J → hermitian_complex_structure N) (x : E N), (is_pull_family (gen G) (RingHom.id ℂ) x ↔ x ∈ span_set G) ∧
  (x ∈ span_set G → ∀ w, w ∈ ideal_saturation_main_theorems.base_to_add_hom (gen G) (RingHom.id ℂ) x ↔ polynomial_evaluation_pairing G x w = 0) ∧ (∀ a : ℂ, a ≠ 0 → proj_comp_distrib (a • x) = proj_comp_distrib x) ∧
  (x ≠ 0 → ContinuousAt proj_comp_distrib x ∧ inner_product_def x x ≠ 0 ∧ ∀ z, z ≠ 0 → (proj_comp_distrib x = proj_comp_distrib z → ∃ a : ℂ, a ≠ 0 ∧ z = a • x) ∧
    (trace (proj_comp_distrib x * proj_comp_distrib z) ≠ 0 ↔ inner_product_def x z ≠ 0)) ∧
  ∀ d, (∀ j, (G j).IsHomogeneous d) → x ∈ span_set G → polynomial_evaluation_pairing G x x = 0 ∧
    ∀ a : ℂ, a ≠ 0 → a • x ∈ span_set G ∧ ∀ w, polynomial_evaluation_pairing G (a • x) w = 0 ↔ polynomial_evaluation_pairing G x w = 0

def determinant_bound_inequality : Prop := ∀ (N n r : ℕ) (x : Fin r → E N) (T : Fin r → Submodule ℂ (E N)) (A : Fin r → Fin (r * n) → E N)
  (l : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (u : ℂ) (s : ℝ),
  (∀ i, Module.finrank ℂ (T i) = n + 1 ∧ x i ∈ T i ∧ x i (l i) = 1 ∧ ∀ a, A i a ∈ T i ∧ A i a (l i) = 0) →
  (∀ w : Fin r → Fin (n + 1) → E N, (∀ i, (∀ a, w i a ∈ T i) ∧
      ∀ S' : Fin (n + 1) → Fin N, ‖(Matrix.of fun a b => w i a (S' b)).det‖ ≤ ‖x i‖ ^ (n + 1)) →
    ‖u * ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (l i) (S i) : Fin (n + 1) → _) b)).det‖ ≤ s) →
  ‖u * (Matrix.of fun a b : Fin r × Fin n => A b.1 (finProdFinEquiv a) (S b.1 b.2)).det‖ ^ 2 ≤
    (N : ℝ) ^ ((n + 1) * r) * s ^ 2 * (∑ i, Matrix.of fun a b => fisher_metric_coefficient (x i) (A i a) (A i b)).det.re

def local_measure_construction : Prop := universal_quantifier_over_field_tower fun n _ k d _ _ _ _ U G Z ε => ∀ (s : E k) (O : Set (E k)) Φ, IsOpen O → s ∈ O → O ⊆ U →
  (∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, trivialization_compatibility_data G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D) →
    ∃ μ', (∀ D c₀ c φ P, trivialization_compatibility_data G O Z ε s Φ D c₀ c φ P → local_chart_data_spectral_sl2_analytic O Z (Z s) Φ μ' ∅ D c₀ c φ) ∧ (∀ t, congruent_mod_M_over_N (Φ t)) ∧
      ∀ t ∈ O, ∀ v μ, homogeneous_ideal_vanishing_condition (n := n) d (G t) (tuple_l_a_P_Q_R d G t v) (ε t) μ → global_connection_exists (μ' t v - μ)

structure full_hypothesis_bundle_spectral_sl2_analytic : Prop extends base_hypotheses_spectral_sl2_analytic_2 where
  (up_map_composition : iterated_connection_norm_bound) (analytic_transfer_linearity : integral_invariance_under_homeomorphism) (analytic_trivialization_and_metric : existence_of_section) (chart_composition_w_operator_smoothness : equivalence_of_sections) (local_boundedness : local_boundedness_condition_spectral_sl2_analytic) (gramian_implies_concavity : nonvanishing_derivative_condition_spectral_sl2_analytic) (pullback_linearity : continuous_determinant_ratio)
  (analytic_ratio_divisor : analytic_factorization_spectral_sl2_analytic) (chart_integral_determinant_bounds : measurable_partition_bound_spectral_sl2_analytic) (constrained_path_derivatives : tangent_space_characterization_spectral_sl2_analytic) (trace_product_vanishing_contraction : homogeneous_fiber_properties) (schur_complement_determinant_factorization : determinant_bound_inequality) (local_measure_construction_2 : local_measure_construction) (homogeneous_valuation_norm_bounds : local_chart_extension_property)

structure hypothesis_dependency_graph : Prop where
  product_manifold_block_decomposition : extended_hypotheses_spectral_sl2_analytic_3 → exists_product_cover
  matrix_auxiliary_linear_relation_existence : extended_hypotheses_spectral_sl2_analytic_3 → product_cover_compatibility
  bounded_rational_combination : extended_hypotheses_spectral_sl2_analytic_3 → meromorphic_implies_analytic_spectral_sl2_analytic_2 → jacobian_determinant_factorization_spectral_sl2_analytic
  wirtinger_coefficients : base_hypotheses_spectral_sl2_analytic_3 → pullback_metric_transformation
  pullback_positivity_and_local_frame_existence : extended_hypotheses_spectral_sl2_analytic_3 → transfer_property_spectral_sl2_analytic → pullback_metric_transformation → continuous_determinant_ratio → strict_positivity_under_perturbation
  polynomial_height_bounds_2 : full_hypotheses → continuous_determinant_ratio → metric_change_integral_bound
  quadratic_form_integral_limit : full_hypotheses → transfer_property_spectral_sl2_analytic → bounded_transfer_property_spectral_sl2_analytic → strict_positivity_under_perturbation → metric_change_integral_bound → multi_section_norm_bound_under_map
  up_map_composition : extended_hypotheses_spectral_sl2_analytic_3 → transfer_property_spectral_sl2_analytic → exists_product_cover → product_cover_compatibility → jacobian_determinant_factorization_spectral_sl2_analytic → multi_section_norm_bound_under_map → iterated_connection_norm_bound
  analytic_transfer_linearity : full_hypotheses → measure_normalization → metric_change_integral_bound → continuous_determinant_ratio → integral_invariance_under_homeomorphism
  analytic_trivialization_and_metric : base_hypotheses_spectral_sl2_analytic_2 → homogeneous_fiber_properties → existence_of_section
  chart_composition_w_operator_smoothness : base_hypotheses_spectral_sl2_analytic_2 → homogeneous_fiber_properties → equivalence_of_sections
  local_boundedness : full_hypotheses → continuous_on_sigma_section → differentiability_linear_approximation → matrix_representation_spectral_sl2_analytic_3 → local_boundedness_condition_spectral_sl2_analytic
  gramian_implies_concavity : gramian_properties → analytic_log_concavity → nonvanishing_derivative_condition_spectral_sl2_analytic
  pullback_linearity : extended_hypotheses_spectral_sl2_analytic_3 → continuous_determinant_ratio
  analytic_ratio_divisor : local_frame_properties → homogeneous_fiber_properties → analytic_factorization_spectral_sl2_analytic
  chart_integral_determinant_bounds : extended_hypotheses_spectral_sl2_analytic_3 → measurable_partition_bound_spectral_sl2_analytic
  constrained_path_derivatives : local_trivialization_existence_spectral_sl2_analytic_3 → homogeneous_fiber_properties → tangent_space_characterization_spectral_sl2_analytic
  trace_product_vanishing_contraction : homogeneous_fiber_properties
  schur_complement_determinant_factorization : gramian_properties → determinant_bound_inequality
  local_measure_construction_2 : base_hypotheses_spectral_sl2_analytic_2 → local_measure_construction

theorem hypothesis_dependency_graph.preimage_2 (R : hypothesis_dependency_graph) (o : base_hypotheses_spectral_sl2_analytic_2) (gamma_bound_to_self_bound : transfer_property_spectral_sl2_analytic) (ol : bounded_transfer_property_spectral_sl2_analytic) (fiber_over_set : measure_normalization) (relation_compose : continuous_on_sigma_section)
    (ex_mem_degree_sum : differentiability_linear_approximation) (snd_equivariant_maps_and_constructible_functions_2 : analytic_log_concavity) (mem_iterated_kernel_iff : local_chart_extension_property) : full_hypothesis_bundle_spectral_sl2_analytic :=
  have h : full_hypotheses := o.toconclusion_hypotheses.tofull_hypotheses
  have c : extended_hypotheses_spectral_sl2_analytic_3 := h.toextended_hypotheses_spectral_sl2_analytic_3
  have pullback_linear_x := R.pullback_linearity c
  have pointwise_has_witness := R.polynomial_height_bounds_2 h pullback_linear_x
  ⟨o, R.up_map_composition c gamma_bound_to_self_bound (R.product_manifold_block_decomposition c) (R.matrix_auxiliary_linear_relation_existence c) (R.bounded_rational_combination c o.torus_integral_analyticity) (R.quadratic_form_integral_limit h gamma_bound_to_self_bound ol (R.pullback_positivity_and_local_frame_existence c gamma_bound_to_self_bound (R.wirtinger_coefficients c.tobase_hypotheses_spectral_sl2_analytic_3) pullback_linear_x) pointwise_has_witness), R.analytic_transfer_linearity h fiber_over_set pointwise_has_witness pullback_linear_x,
    R.analytic_trivialization_and_metric o R.trace_product_vanishing_contraction, R.chart_composition_w_operator_smoothness o R.trace_product_vanishing_contraction, R.local_boundedness h relation_compose ex_mem_degree_sum o.holomorphic_family_and_linear_extension, R.gramian_implies_concavity o.exp_half_product snd_equivariant_maps_and_constructible_functions_2, pullback_linear_x, R.analytic_ratio_divisor o.zero_not_in_domain_I R.trace_product_vanishing_contraction, R.chart_integral_determinant_bounds c, R.constrained_path_derivatives o.valuation_shifted_count R.trace_product_vanishing_contraction,
    R.trace_product_vanishing_contraction, R.schur_complement_determinant_factorization o.exp_half_product, R.local_measure_construction_2 o, mem_iterated_kernel_iff⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
