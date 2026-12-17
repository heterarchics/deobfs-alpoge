import Proofs.smooth_chart_pullback
import Proofs.wronskian_analytic_ideal

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

variable {n N k : ℕ} {J : Type}

def inner_product_def (x y : E N) : ℂ := star x ⬝ᵥ y
def proj_comp_distrib (x : E N) : sq_matrix N := Matrix.of fun i j => x i * star (x j) / inner_product_def x x

def fisher_metric_coefficient (x u u' : E N) : ℂ := inner_product_def u' u / inner_product_def x x - inner_product_def x u * inner_product_def u' x / inner_product_def x x ^ 2

def primrec_encode_pair_iff (p : E n → E N) (y : E n) (j : Fin n) : E N := fderiv ℂ p y (Pi.single j 1)
def to_finsupp_monomial_lemmas (p : E n → E N) (y : E n) : sq_matrix n := Matrix.of fun j l => fisher_metric_coefficient (p y) (primrec_encode_pair_iff p y j) (primrec_encode_pair_iff p y l)
def energy_functional (p : E n → E N) (y : E n) (j : Fin n) : ℂ := inner_product_def (p y) (primrec_encode_pair_iff p y j) / inner_product_def (p y) (p y)
def correction_direction (p Y : E n → E N) (y : E n) : E n := (fun l => fisher_metric_coefficient (p y) (Y y) (primrec_encode_pair_iff p y l)) ᵥ* (to_finsupp_monomial_lemmas p y)⁻¹

def nondegenerate_analytic_point (p : E n → E N) (y : E n) : Prop :=
  AnalyticAt ℂ p y ∧ ∀ (a : ℂ) (w : E n), a • p y + fderiv ℂ p y w = 0 → a = 0 ∧ w = 0

def polynomial_evaluation_pairing (G : J → hermitian_complex_structure N) (x w : E N) (j : J) : ℂ := ∑ i, eval x (pderiv i (G j)) * w i

section
variable {M : Type} [TopologicalSpace M]

def sieve_parameter_conditions (G : J → hermitian_complex_structure N) (ε : M → sq_matrix N) (c : refined_local_solution_data n M) (p : E n → E N) (x : M) : Prop := x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), nondegenerate_analytic_point p y ∧ p y ∈ span_set G ∧ proj_comp_distrib (p y) = ε (c.symm y) ∧
    ∀ w, polynomial_evaluation_pairing G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u

def projection_condition_spectral_sl2_analytic (ε : M → sq_matrix N) (c : refined_local_solution_data n M) (p : E n → E N) (x : M) : Prop :=
  x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), nondegenerate_analytic_point p y ∧ proj_comp_distrib (p y) = ε (c.symm y)

def embedding_onto_variety (G : J → hermitian_complex_structure N) (ε : M → sq_matrix N) : Prop := IsEmbedding ε ∧ Set.range ε = proj_comp_distrib '' span_set G

variable [ChartedSpace (E n) M]

def Loc (G ξ : J → hermitian_complex_structure N) (ε : M → sq_matrix N) (c : refined_local_solution_data n M) (p Y : E n → E N) (x : M) : Prop := complex_differentiable_chart c ∧ sieve_parameter_conditions G ε c p x ∧
  AnalyticAt ℂ Y (c x) ∧ ∀ᶠ y in 𝓝 (c x), ∀ j, polynomial_evaluation_pairing G (p y) (Y y) j + eval (p y) (ξ j) = 0

def homogeneous_ideal_vanishing_condition (d : ℕ) (G ξ : J → hermitian_complex_structure N) (ε : M → sq_matrix N) (μ : M → E n →L[ℝ] E n) : Prop := (∀ j, (ξ j).IsHomogeneous d) ∧
  (∀ (c : refined_local_solution_data n M) p x, complex_differentiable_chart c → sieve_parameter_conditions G ε c p x → ∃ Y, Loc G ξ ε c p Y x) ∧
    ∀ (c : refined_local_solution_data n M) p Y x, Loc G ξ ε c p Y x → schanuel_constants μ c (-correction_direction p Y) x
end

structure projection_structure_step_filtration_projection (d : ℕ) (G : J → hermitian_complex_structure N) (Z : compact_riemannian_manifold_data n) (ε : Z.M → sq_matrix N) : Prop where
  form : ∀ j, (G j).IsHomogeneous d
  lines : embedding_onto_variety G ε
  c_prime_is_valid : ∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c ↔ ∀ x ∈ c.source, ∃ p, sieve_parameter_conditions G ε c p x
  metric : ∀ (c : refined_local_solution_data n Z.M) p x, complex_differentiable_chart c → sieve_parameter_conditions G ε c p x → pull_map Z.g c =ᶠ[𝓝 (c x)] to_finsupp_monomial_lemmas p

structure analytic_slice_structure (G : E k → J → hermitian_complex_structure N) (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N) (L : E N →L[ℂ] E n)
    (P : E n × E k → E N) : Prop where
  open_cover_sets : IsOpen Ω ∧ IsOpen D ∧ IsOpen O
  and_of_pred : AnalyticOnNhd ℂ P (D ×ˢ O)
  mem : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ∈ span_set (G t) ∩ Ω ∧ inner_product_def l (P (y, t)) = 1 ∧ L (P (y, t)) = y ∧
    ∀ w, polynomial_evaluation_pairing (G t) (P (y, t)) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • P (y, t) + fderiv ℂ (fun y' => P (y', t)) y u
  mvpoly_eq_sum_monomials_from_support : ∀ t ∈ O, ∀ z ∈ span_set (G t) ∩ Ω, inner_product_def l z = 1 → L z ∈ D ∧ P (L z, t) = z

def universal_quantifier_over_field_tower (q : ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (_U : Set (E k)) (_G : E k → J → hermitian_complex_structure N) (Z : E k → compact_riemannian_manifold_data n)
    (_ε : ∀ t, (Z t).M → sq_matrix N), Prop) : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k))
  (G : E k → J → hermitian_complex_structure N) (Z : E k → compact_riemannian_manifold_data n) (ε : ∀ t, (Z t).M → sq_matrix N), ideal_saturation_main_theorems.good_family_structure n d a b U G →
    (∀ t ∈ U, projection_structure_step_filtration_projection d (G t) (Z t) (ε t)) → q n N k d a b J U G Z ε

def local_frame_properties : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y : E n), nondegenerate_analytic_point p y → (∀ᶠ z in 𝓝 y, nondegenerate_analytic_point p z) ∧ (to_finsupp_monomial_lemmas p y).PosDef ∧
  local_smooth_frame_condition (to_finsupp_monomial_lemmas p) (energy_functional p) y ∧ (∀ w, quadratic_form_re (to_finsupp_monomial_lemmas p y) w = (fisher_metric_coefficient (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re) ∧
  (∀ w, correction_direction p Y y = w ↔ ∀ u, fisher_metric_coefficient (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0) ∧
  (ContDiffAt ℝ ∞ Y y → ContDiffAt ℝ ∞ (correction_direction p Y) y) ∧ (AnalyticAt ℂ Y y →
    (∀ l, power_basis_from_adjoin l (fun z => inner_product_def (p z) (Y z) / inner_product_def (p z) (p z)) y = ∑ j, correction_direction p Y y j * to_finsupp_monomial_lemmas p y j l) ∧
      ((∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) → AnalyticAt ℂ (correction_direction p Y) y)) ∧
  ∀ (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ), nondegenerate_analytic_point p' (τ y) → AnalyticAt ℂ τ y → AnalyticAt ℂ s y →
    (∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) → to_finsupp_monomial_lemmas p y = pull (fderiv ℝ τ y) (to_finsupp_monomial_lemmas p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → correction_direction p' Y' (τ y) = fderiv ℝ τ y (correction_direction p Y y))

def chart_transition_homogeneous : Prop := ∀ (n N d : ℕ) (J M : Type) [TopologicalSpace M] (G : J → hermitian_complex_structure N) (ε : M → sq_matrix N) (c c' : refined_local_solution_data n M)
  (p p' : E n → E N) (x : M), (sieve_parameter_conditions G ε c p x → projection_condition_spectral_sl2_analytic ε c p x ∧ ∀ᶠ y in 𝓝 (c x), sieve_parameter_conditions G ε c p (c.symm y)) ∧
    (projection_condition_spectral_sl2_analytic ε c p x → projection_condition_spectral_sl2_analytic ε c' p' x → ((∀ j, (G j).IsHomogeneous d) → sieve_parameter_conditions G ε c' p' x → sieve_parameter_conditions G ε c p x) ∧
      AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ s : E n → ℂ, AnalyticAt ℂ s (c x) ∧
        ∀ᶠ y in 𝓝 (c x), s y ≠ 0 ∧ p' (c' (c.symm y)) = s y • p y)

def meromorphic_implies_analytic_spectral_sl2_analytic_2 : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (f : E n → F) (y : E n), eventually_differentiable f y → AnalyticAt ℂ f y

def local_trivialization_existence_spectral_sl2_analytic_3 : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → hermitian_complex_structure N),
  ideal_saturation_main_theorems.good_family_structure n d a b U G → ∀ s ∈ U, ∀ x ∈ span_set (G s), ∃ (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N)
    (L : E N →L[ℂ] E n) (P : E n × E k → E N), analytic_slice_structure G Ω D O l L P ∧ x ∈ Ω ∧ s ∈ O ∧ O ⊆ U ∧ inner_product_def l x = 1

def chart_construction_from_trivialization_spectral_sl2_analytic_3 : Prop := ∀ (n N k d : ℕ) (J : Type) (G : E k → J → hermitian_complex_structure N) Ω (D : Set (E n)) O l L P, analytic_slice_structure G Ω D O l L P →
  D.Nonempty → ∃ A : Set (sq_matrix N), IsOpen A ∧ ∃ f : sq_matrix N → E n, ContinuousOn f A ∧ ∀ t ∈ O, (∀ j, (G t j).IsHomogeneous d) →
    ∀ (M : Type) [TopologicalSpace M] (ε : M → sq_matrix N), embedding_onto_variety (G t) ε → ∃ c : refined_local_solution_data n M, c.target = D ∧ c.source = ε ⁻¹' A ∧
      ∀ x ∈ c.source, c x = f (ε x) ∧ ε x = proj_comp_distrib (P (c x, t)) ∧ sieve_parameter_conditions (G t) ε c (fun y => P (y, t)) x

def fibered_manifold_structure : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → hermitian_complex_structure N),
  ideal_saturation_main_theorems.good_family_structure n d a b U G → ∀ s ∈ U, ∃ (Z : compact_riemannian_manifold_data n) (ε : Z.M → sq_matrix N), projection_structure_step_filtration_projection d (G s) Z ε

def cochain_uniqueness : Prop := ∀ (n : ℕ) (Z : compact_riemannian_manifold_data n) (𝓦 : refined_local_solution_data n Z.M → (E n → E n) → Z.M → Prop),
  (∀ c W x, 𝓦 c W x → complex_differentiable_chart c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ 𝓦 c W (c.symm y)) →
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → eventually_differentiable (fun y => W' (c' (c.symm y)) - sqrt_eight_lambda_eta c c' y (W y)) (c x)) →
    ∃ μ, ∀ c W x, 𝓦 c W x → schanuel_constants μ c W x) ∧
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → W' (c' x) = sqrt_eight_lambda_eta c c' (c x) (W (c x))) → ∀ μ μ',
    (∀ x, ∃ c W W', schanuel_constants μ c W x ∧ schanuel_constants μ' c W' x ∧ 𝓦 c (W - W') x) → global_connection_exists (μ - μ'))

def characteristic_class_existence : Prop := (∀ (n N d : ℕ) (J : Type) (G ξ : J → hermitian_complex_structure N) (Z : compact_riemannian_manifold_data n) (ε : Z.M → sq_matrix N), projection_structure_step_filtration_projection d G Z ε →
    ((∀ j, (ξ j).IsHomogeneous d) → (∀ x, ∃ (c : refined_local_solution_data n Z.M), ∃ p Y, Loc G ξ ε c p Y x) → ∃ μ, homogeneous_ideal_vanishing_condition (n := n) d G ξ ε μ) ∧
    homogeneous_ideal_vanishing_condition (n := n) d G 0 ε 0 ∧ ∀ μ, homogeneous_ideal_vanishing_condition (n := n) d G ξ ε μ → connection_exists_locally μ ∧ (∀ μ', homogeneous_ideal_vanishing_condition d G ξ ε μ' → global_connection_exists (μ - μ')) ∧
      ∀ (a : ℂ) index_map_x μ', homogeneous_ideal_vanishing_condition d G index_map_x ε μ' → homogeneous_ideal_vanishing_condition d G (a • ξ + index_map_x) ε (a • μ + μ')) ∧
  universal_quantifier_over_field_tower fun n N k d _ _ _ _ U G Z ε => ∀ t ∈ U, ∀ v, (∃ μ, homogeneous_ideal_vanishing_condition (n := n) d (G t) (tuple_l_a_P_Q_R d G t v) (ε t) μ) ∧
    ∀ (c : refined_local_solution_data n (Z t).M) (P : E n × E k → E N) x, complex_differentiable_chart c → sieve_parameter_conditions (G t) (ε t) c (fun y => P (y, t)) x →
      AnalyticAt ℂ P (c x, t) → (∀ᶠ q in 𝓝 (c x, t), P q ∈ span_set (G q.2)) →
        Loc (G t) (tuple_l_a_P_Q_R d G t v) (ε t) c (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) x

def implicit_function_local_solution : Prop := ∀ (n k : ℕ) (F : E n × E k × E n → E n) (y₀ : E n) (s : E k),
  (∀ᶠ q in 𝓝 (y₀, s, y₀), ContDiffAt ℝ ∞ F q ∧ DifferentiableAt ℂ (fun r => F (q.1, r)) q.2) → (∀ᶠ y in 𝓝 y₀, F (y, s, y) = 0) →
  Function.Injective (fderiv ℝ (fun y' => F (y₀, s, y')) y₀) → ∃ (D : Set (E n × E k)) (D' : Set (E n))
    (φ : E n × E k → E n), IsOpen D ∧ IsOpen D' ∧ (y₀, s) ∈ D ∧ φ (y₀, s) = y₀ ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧ 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D' ∧
        ∀ y' ∈ D', F (q.1, q.2, y') = 0 ↔ y' = φ q) ∧ Set.InjOn (fun q => (φ q, q.2)) D ∧
      𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))

def compact_correspondence_stability_spectral_sl2_analytic_2 : Prop := ∀ (X B : Type) [MetricSpace X] [TopologicalSpace B] (M : B → Set X) (R : X → X → Prop) (s : B),
  IsCompact (M s) → (∀ A, IsOpen A → M s ⊆ A → ∀ᶠ t in 𝓝 s, M t ⊆ A) →
  (∀ x₀ ∈ M s, (∃ A ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 x₀, ∃ A' ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z) →
  ∃ δ > (0 : ℝ), ∀ᶠ t in 𝓝 s, (∀ x ∈ M s, ∃! z, z ∈ M t ∧ dist x z < δ ∧ R x z) ∧
    ∀ z ∈ M t, ∃! x, x ∈ M s ∧ dist x z < δ ∧ R x z

structure trivialization_compatibility_data (G : E k → J → hermitian_complex_structure N) (O : Set (E k)) (Z : E k → compact_riemannian_manifold_data n) (ε : ∀ t, (Z t).M → sq_matrix N) (s : E k)
    (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (D : Set (E n × E k)) (c₀ : refined_local_solution_data n (Z s).M) (c : ∀ t : O, refined_local_solution_data n (Z t).M)
    (φ : E n × E k → E n) (P : E n × E k → E N) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  h_diff_chart : complex_differentiable_chart c₀
  c_prime_is_valid : ∀ t, complex_differentiable_chart (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → c t (Φ t (c₀.symm y)) = φ (y, t) ∧
    sieve_parameter_conditions (G t) (ε t) (c t) (fun y' => P (y', t)) (Φ t (c₀.symm y)) ∧ sieve_parameter_conditions (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
    AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t.1), P q ∈ span_set (G q.2)) ∧ inner_product_def (P (y, s)) (P (φ (y, t), t)) ≠ 0

def local_trivialization_cover : Prop := universal_quantifier_over_field_tower fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), IsOpen O ∧ s ∈ O ∧ O ⊆ U ∧
  ∃ Φ, ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, trivialization_compatibility_data G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D

def property_equivalence_existence : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → hermitian_complex_structure N) (Z₀ Z : compact_riemannian_manifold_data n) (ε₀ : Z₀.M → sq_matrix N) (ε : Z.M → sq_matrix N)
  (Φ : Z₀.M ≃ₜ Z.M) (g : sq_matrix N), projection_structure_step_filtration_projection d G₀ Z₀ ε₀ → projection_structure_step_filtration_projection d G Z ε → (∀ x, ∃ (c₀ : refined_local_solution_data n Z₀.M) (c : refined_local_solution_data n Z.M), ∃ p₀ p,
    complex_differentiable_chart c₀ ∧ complex_differentiable_chart c ∧ sieve_parameter_conditions G₀ ε₀ c₀ p₀ x ∧ sieve_parameter_conditions G ε c p (Φ x) ∧ inner_product_def (g *ᵥ p₀ (c₀ x)) (p (c (Φ x))) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) y) → congruent_mod_M_over_N Φ

def cocycle_difference_vanishes : Prop := universal_quantifier_over_field_tower fun n _ k d _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧
  ∃ Φ μ', local_chart_family O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, homogeneous_ideal_vanishing_condition (n := n) d (G t) (tuple_l_a_P_Q_R d G t v) (ε t) μ → global_connection_exists (μ' t v - μ)

def equivalence_under_linear_transform : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → hermitian_complex_structure N) (Z₀ Z : compact_riemannian_manifold_data n) (ε₀ : Z₀.M → sq_matrix N) (ε : Z.M → sq_matrix N)
  (g : sq_matrix N), projection_structure_step_filtration_projection d G₀ Z₀ ε₀ → projection_structure_step_filtration_projection d G Z ε → g.det ≠ 0 → (∀ x, x ∈ span_set G₀ ↔ g *ᵥ x ∈ span_set G) →
    ∃ Φ : Z₀.M ≃ₜ Z.M, all_charts_smooth Φ ∧ congruent_mod_M_over_N Φ ∧ ∀ (c : refined_local_solution_data n Z.M), (complex_differentiable_chart c ↔ complex_differentiable_chart (lift_2 Φ c)) ∧
      ∀ p x, sieve_parameter_conditions G₀ ε₀ (lift_2 Φ c) p x ↔ sieve_parameter_conditions G ε c (fun y => g *ᵥ p y) (Φ x)

def analytic_family_equivalence : Prop := universal_quantifier_over_field_tower fun n N k d a b J _ U G Z ε => ∀ (G' : E k → J → hermitian_complex_structure N) (g : E k → sq_matrix N) (t v : E k) (Z' : compact_riemannian_manifold_data n)
  (ε' : Z'.M → sq_matrix N) μ μ', ideal_saturation_main_theorems.good_family_structure n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
  (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ span_set (G' y) ↔ g y *ᵥ x ∈ span_set (G y)) → t ∈ U → projection_structure_step_filtration_projection d (G' t) Z' ε' →
  homogeneous_ideal_vanishing_condition d (G t) (tuple_l_a_P_Q_R d G t v) (ε t) μ → homogeneous_ideal_vanishing_condition d (G' t) (tuple_l_a_P_Q_R d G' t v) ε' μ' → ∃ (Φ : Z'.M ≃ₜ (Z t).M) (μ₀ : _),
    all_charts_smooth Φ ∧ congruent_mod_M_over_N Φ ∧ (∀ x, ∃ c W, schanuel_constants μ c W (Φ x) ∧ schanuel_constants μ₀ (lift_2 Φ c) W x) ∧ global_connection_exists (μ₀ - μ')

def second_order_chain_rule_identity : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y u u' : E n), nondegenerate_analytic_point p y → AnalyticAt ℂ Y y →
  fisher_metric_coefficient (p y) (fderiv ℂ p y (P_monotone_decreasing (fderiv ℝ (correction_direction p Y) y) u)) (fderiv ℂ p y u') =
    fisher_metric_coefficient (p y) (Y y - fderiv ℂ p y (correction_direction p Y y)) (fderiv ℂ (fun z => fderiv ℂ p z u') y u)

def bounded_coefficient_estimate_spectral_sl2_analytic : Prop := ∀ n N d : ℕ, ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ (J : Type) (G ξ : J → hermitian_complex_structure N) (Z : compact_riemannian_manifold_data n) (ε : Z.M → sq_matrix N) μ
  (R ρ : ℝ), projection_structure_step_filtration_projection d G Z ε → homogeneous_ideal_vanishing_condition d G ξ ε μ → 1 ≤ R → 0 < ρ → (∀ j α, ‖(G j).coeff α‖ ≤ R ∧ ‖(ξ j).coeff α‖ ≤ 1) →
  (∀ x ∈ span_set G, ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), ρ ≤ ‖eval x (det_update_col_def G ι κ)‖) →
    ∀ x w, quadratic_form_re (Z.g x) (P_monotone_decreasing (μ x) w) ≤ (B * R ^ e / ρ ^ 2) ^ 2 * quadratic_form_re (Z.g x) w

def nonvanishing_function_existence_spectral_sl2_analytic : Prop := ∀ (n N d e : ℕ) (J : Type) (G : J → hermitian_complex_structure N) (Z : compact_riemannian_manifold_data n) (ε : Z.M → sq_matrix N) γ, projection_structure_step_filtration_projection d G Z ε →
  exists_good_kahler_form n 1 0 e (Ideal.span (Set.range G)) γ → ∃ Ω : Z.M → ℂ, good_configuration_coupling_entropy_bounds (n := n) Ω ∧ ∀ x, Ω x ≠ 0

def fraction_ring_of_integral : Prop := universal_quantifier_over_field_tower fun n N _ d _ _ J _ U G Z ε => ∀ t ∈ U, ∀ (ξ : J → hermitian_complex_structure N) μ (w : (Z t).M → E n)
  (f : (Z t).M → ℂ), homogeneous_ideal_vanishing_condition d (G t) ξ (ε t) μ → (∀ c x, complex_differentiable_chart c → x ∈ c.source → schanuel_constants μ c (pullback_vector_field w c) x ∧
    ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, power_basis_from_adjoin l (f ∘ c.symm) (c x) = ∑ j, pullback_vector_field w c (c x) j * pull_map (Z t).g c (c x) j l) →
  ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, analytic_on_subset_ideal_saturation_main_theorems (span_set (G t)) (Y i)) ∧ ∀ x ∈ span_set (G t),
    (∀ i (a : ℂ), a ≠ 0 → Y i (a • x) = a * Y i x) ∧ ∀ j, ∑ i, eval x (pderiv i (G t j)) * Y i x = eval x (ξ j)

def is_theta_compatible (n d : ℕ) (θ : V_sum N J) : Prop := ∃ (m : ℕ) (Γ : clifford_module_structure n (Fin m → ℂ)) (Z : (J → hermitian_complex_structure N) → compact_riemannian_manifold_data n)
  (ε : ∀ G, (Z G).M → sq_matrix N) (K : ∀ G, cone_data_transcendence_cone_existence Γ (Z G)), ∀ G, (∃ (Z' : compact_riemannian_manifold_data n) (ε' : Z'.M → sq_matrix N), projection_structure_step_filtration_projection d G Z' ε') →
    projection_structure_step_filtration_projection d G (Z G) (ε G) ∧ ∀ r, (K G).rank_in_subset = r → ∃ (b : Fin r → Completion (K G).S)
      (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] lp_two_complex), (K G).P.matrix_submodule_retraction b ∧
        ∀ ξ μ, homogeneous_ideal_vanishing_condition d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (to_int_finsupp (self_matrix_representation b ((K G).a_component μ)))

def property_induction_scheme (q : ∀ (n N d : ℕ) (J : Type) [Fintype J] (h_embedding_2 : V_sum N J), Prop) : Prop :=
  ∀ (n N d : ℕ) (J : Type) [Fintype J] (θ : V_sum N J), is_theta_compatible n d θ → q n N d J θ

def isometry_factorization_existence : Prop := ∀ (n N d : ℕ) (J : Type), ∃ θ : V_sum N J, is_theta_compatible n d θ

def local_isometry_inner_product_property : Prop := property_induction_scheme fun n _ d _ _ θ => ∀ (k a b : ℕ) (U : Set (E k)) G, ideal_saturation_main_theorems.good_family_structure n d a b U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ gauge_frame_existence n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪coefficient_true_branch d θ G t v, coefficient_true_branch d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪to_int_finsupp (θ' t v), to_int_finsupp (θ' t w)⟫_ℂ

def closure_under_operation_property_spectral_sl2_analytic : Prop := property_induction_scheme fun n _ d _ _ θ => ∀ a b, ∃ c, ideal_saturation_main_theorems.admissible_form_structure n d a b c θ

def base_case_property_spectral_sl2_analytic : Prop := property_induction_scheme fun n _ d _ _ θ => syzygy_condition n d 1 0 θ

structure main_theorem_hypotheses_spectral_sl2_analytic : Prop where
  zero_not_in_domain_I : local_frame_properties
  torsion_bound_explicit : chart_transition_homogeneous
  valuation_shifted_count : local_trivialization_existence_spectral_sl2_analytic_3
  place_wise_height_bound : chart_construction_from_trivialization_spectral_sl2_analytic_3
  zeta_theta_valuation_subring : meromorphic_implies_analytic_spectral_sl2_analytic_2 → local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → fibered_manifold_structure
  final_height_dichotomy : meromorphic_implies_analytic_spectral_sl2_analytic_2 → cochain_uniqueness
  Box_g6_eval : local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → cochain_uniqueness → characteristic_class_existence
  growth_bounds_and_analytic_tools : implicit_function_local_solution
  affine_map_intertwining : compact_correspondence_stability_spectral_sl2_analytic_2
  growth_degree_bounds_2 : local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → implicit_function_local_solution → compact_correspondence_stability_spectral_sl2_analytic_2 → local_trivialization_cover
  derivation_integral_extension : local_frame_properties → chart_transition_homogeneous → property_equivalence_existence
  derivation_transfer_character_space : local_frame_properties → chart_transition_homogeneous → cochain_uniqueness → characteristic_class_existence → local_trivialization_cover → property_equivalence_existence → cocycle_difference_vanishes
  matrix_approximation_estimates : chart_transition_homogeneous → property_equivalence_existence → equivalence_under_linear_transform
  directional_deriv_poly_homogeneous : local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → cochain_uniqueness → characteristic_class_existence → equivalence_under_linear_transform → analytic_family_equivalence
  symplectic_intertwining : local_frame_properties → second_order_chain_rule_identity
  homogeneous_poly_estimates : local_frame_properties → second_order_chain_rule_identity → bounded_coefficient_estimate_spectral_sl2_analytic
  valuation_jacobian_determinant : chart_transition_homogeneous → nonvanishing_function_existence_spectral_sl2_analytic
  valuation_integrality_bounds : meromorphic_implies_analytic_spectral_sl2_analytic_2 → local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → fraction_ring_of_integral
  linear_embedding_extension : structure_exists → existence_and_completion → linear_map_norm_bound_spectral_sl2_analytic → characteristic_class_existence → isometry_factorization_existence
  norm_bound_10 : linear_map_norm_bound_spectral_sl2_analytic → matrix_representation_spectral_sl2_analytic_3 → fibered_manifold_structure → characteristic_class_existence → cocycle_difference_vanishes → local_isometry_inner_product_property
  gram_determinant_and_norm_scaling : linear_map_norm_bound_spectral_sl2_analytic → homeomorphism_invariance → continuous_inner_product_condition → gramian_log_derivative_bound_analytic → fibered_manifold_structure → characteristic_class_existence → analytic_family_equivalence → bounded_coefficient_estimate_spectral_sl2_analytic → local_isometry_inner_product_property → closure_under_operation_property_spectral_sl2_analytic
  matrix_group_action_vanishing : vanishing_implies_expansion → local_frame_properties → fibered_manifold_structure → characteristic_class_existence → nonvanishing_function_existence_spectral_sl2_analytic → fraction_ring_of_integral → base_case_property_spectral_sl2_analytic
  torus_integral_analyticity : meromorphic_implies_analytic_spectral_sl2_analytic_2

theorem main_theorem_hypotheses_spectral_sl2_analytic.cons_one_prefix (R : main_theorem_hypotheses_spectral_sl2_analytic) (ge : structure_exists) (hg : continuous_inner_product_condition) (coeff_map_sum : gramian_log_derivative_bound_analytic) (om : existence_and_completion)
    (of : linear_map_norm_bound_spectral_sl2_analytic) (search_elimination : homeomorphism_invariance) (perm_cond_hyp : matrix_representation_spectral_sl2_analytic_3) (main_composite_vanishing_transfer : vanishing_implies_expansion) : ideal_saturation_main_theorems.height_bounds_and_homogenization 1 0 := by
  intro N n d J _
  have valuation_scalar_bound_2 := R.torus_integral_analyticity
  have co := R.final_height_dichotomy valuation_scalar_bound_2
  have perm_cond_apply := R.zeta_theta_valuation_subring valuation_scalar_bound_2 R.zero_not_in_domain_I R.torsion_bound_explicit R.valuation_shifted_count R.place_wise_height_bound
  have family_restrict_to_inl := R.Box_g6_eval R.zero_not_in_domain_I R.torsion_bound_explicit R.valuation_shifted_count R.place_wise_height_bound co
  have cl := R.derivation_integral_extension R.zero_not_in_domain_I R.torsion_bound_explicit
  obtain ⟨θ, hθ⟩ := R.linear_embedding_extension ge om of family_restrict_to_inl n N d J
  obtain ⟨c, hc⟩ := R.gram_determinant_and_norm_scaling of search_elimination hg coeff_map_sum perm_cond_apply family_restrict_to_inl (R.directional_deriv_poly_homogeneous R.zero_not_in_domain_I R.torsion_bound_explicit R.valuation_shifted_count R.place_wise_height_bound co family_restrict_to_inl (R.matrix_approximation_estimates R.torsion_bound_explicit cl)) (R.homogeneous_poly_estimates R.zero_not_in_domain_I (R.symplectic_intertwining R.zero_not_in_domain_I))
    (R.norm_bound_10 of perm_cond_hyp perm_cond_apply family_restrict_to_inl (R.derivation_transfer_character_space R.zero_not_in_domain_I R.torsion_bound_explicit co family_restrict_to_inl (R.growth_degree_bounds_2 R.zero_not_in_domain_I R.torsion_bound_explicit R.valuation_shifted_count R.place_wise_height_bound R.growth_bounds_and_analytic_tools R.affine_map_intertwining) cl)) n N d J θ hθ 1 0
  exact ⟨c, θ, hc, R.matrix_group_action_vanishing main_composite_vanishing_transfer R.zero_not_in_domain_I perm_cond_apply family_restrict_to_inl (R.valuation_jacobian_determinant R.torsion_bound_explicit) (R.valuation_integrality_bounds valuation_scalar_bound_2 R.zero_not_in_domain_I R.torsion_bound_explicit R.valuation_shifted_count R.place_wise_height_bound) n N d J θ hθ⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
