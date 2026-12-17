import Proofs.spectral_sl2_analytic_2

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

variable {n : ℕ}

abbrev refined_local_solution_data (n : ℕ) (M : Type) [TopologicalSpace M] : Type := OpenPartialHomeomorph M (E n)

section affine_cover_data_matrix_quadratic_forms
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]

def sqrt_eight_lambda_eta (c c' : refined_local_solution_data n M) (y : E n) : E n →L[ℝ] E n := fderiv ℝ (c' ∘ c.symm) y

def toP (c : refined_local_solution_data n M) (y : E n) : E n →L[ℝ] E n := sqrt_eight_lambda_eta c (chartAt (E n) (c.symm y)) y
def continuous_linear_map (c : refined_local_solution_data n M) (y : E n) : E n →L[ℝ] E n := sqrt_eight_lambda_eta (chartAt (E n) (c.symm y)) c (chartAt (E n) (c.symm y) (c.symm y))

def smooth_chart_with_positive_determinant (c : refined_local_solution_data n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  ContDiffAt ℝ ∞ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧ ContDiffAt ℝ ∞ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x) ∧
    0 < (sqrt_eight_lambda_eta c (chartAt (E n) x₀) (c x)).det
def complex_differentiable_chart (c : refined_local_solution_data n M) : Prop := ∀ x₀ : M, ∀ x ∈ c.source ∩ (chartAt (E n) x₀).source,
  DifferentiableAt ℂ (chartAt (E n) x₀ ∘ c.symm) (c x) ∧
    DifferentiableAt ℂ (c ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x)

def pull_map (g : M → sq_matrix n) (c : refined_local_solution_data n M) (y : E n) : sq_matrix n := pull (toP c y) (g (c.symm y))
def pullback_vector_field (w : M → E n) (c : refined_local_solution_data n M) (y : E n) : E n := continuous_linear_map c y (w (c.symm y))
def pullback_endomorphism (μ : M → E n →L[ℝ] E n) (c : refined_local_solution_data n M) (y : E n) : E n →L[ℝ] E n := continuous_linear_map c y ∘L μ (c.symm y) ∘L toP c y
def pullback_linear_form (η : M → E n →L[ℝ] ℂ) (c : refined_local_solution_data n M) (y : E n) : E n →L[ℝ] ℂ := η (c.symm y) ∘L toP c y
def pullback_scalar_scaled (Ω : M → ℂ) (c : refined_local_solution_data n M) (y : E n) : ℂ := (to_matrix (toP c y)).det * Ω (c.symm y)

def locally_smooth_on_charts {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (R : refined_local_solution_data n M → E n → F) : Prop :=
  ∀ x : M, ∃ c, complex_differentiable_chart c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (R c) y

def local_smooth_frame_condition (g : E n → sq_matrix n) (θ : E n → Fin n → ℂ) (y₀ : E n) : Prop := ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ θ y ∧
  ∀ j k, power_basis_from_adjoin k (fun z => θ z j) y = g y j k ∧ primrec_list_int_get k (fun z => θ z j) y = primrec_list_int_get j (fun z => θ z k) y

def good_configuration_coupling_entropy_bounds (Ω : M → ℂ) : Prop := ∀ x : M, ∃ c : refined_local_solution_data n M, complex_differentiable_chart c ∧ x ∈ c.source ∧ eventually_differentiable (pullback_scalar_scaled Ω c) (c x)

def schanuel_constants (μ : M → E n →L[ℝ] E n) (c : refined_local_solution_data n M) (W : E n → E n) (x : M) : Prop := complex_differentiable_chart c ∧ x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ P_monotone_decreasing (pullback_endomorphism μ c y) = P_monotone_decreasing (fderiv ℝ W y)

def connection_exists_locally (μ : M → E n →L[ℝ] E n) : Prop := ∀ x, ∃ c W, schanuel_constants μ c W x
def global_connection_exists (μ : M → E n →L[ℝ] E n) : Prop := ∃ w : M → E n, ∀ x, ∃ c, schanuel_constants μ c (pullback_vector_field w c) x

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)

def clifford_module_structure.rep (u : M → V) (c : refined_local_solution_data n M) (y : E n) : V := G.Γ (toP c y) (u (c.symm y))
def clifford_module_structure.bundle_endomorphism_rep (a : M → V →L[ℂ] V) (c : refined_local_solution_data n M) (y : E n) : V →L[ℂ] V :=
  G.Γ (toP c y) * a (c.symm y) * G.Γ (continuous_linear_map c y)
def clifford_module_structure.matrix_fderiv (u : M → V) (x : M) : V := G.vec_val_eq_is_prop (G.rep u (chartAt (E n) x)) (chartAt (E n) x x)
def clifford_module_structure.ext (c : refined_local_solution_data n M) (f : E n → V) : M → V := c.source.indicator fun x => G.Γ (continuous_linear_map c (c x)) (f (c x))

end affine_cover_data_matrix_quadratic_forms

structure compact_riemannian_manifold_data (n : ℕ) where
  M : Type
  [top : TopologicalSpace M]
  [t2 : T2Space M]
  [compact_set_of_matrices : CompactSpace M]
  [ch : ChartedSpace (E n) M]
  c_prime_is_valid : ∀ x : M, complex_differentiable_chart (chartAt (E n) x)
  g : M → sq_matrix n
  pos : ∀ x, (g x).PosDef
  energy_functional : ∀ x : M, ∃ c θ, complex_differentiable_chart c ∧ x ∈ c.source ∧ local_smooth_frame_condition (pull_map g c) θ (c x)

attribute [instance] compact_riemannian_manifold_data.top compact_riemannian_manifold_data.t2 compact_riemannian_manifold_data.compact_set_of_matrices compact_riemannian_manifold_data.ch
instance (Z : compact_riemannian_manifold_data n) : MeasurableSpace Z.M := borel Z.M
instance (Z : compact_riemannian_manifold_data n) : BorelSpace Z.M := ⟨rfl⟩

def compact_riemannian_manifold_data.admissible_measure (Z : compact_riemannian_manifold_data n) (μ : Measure Z.M) : Prop := IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ ∀ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c →
  ∀ F : Z.M → ℂ, Continuous F → ∀ A ⊆ c.source, MeasurableSet A →
    ∫ x in A, F x ∂μ = ∫ y in c '' A, ((toP c y).det : ℝ) * (Z.g (c.symm y)).det * F (c.symm y)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure cone_data_transcendence_cone_existence (G : clifford_module_structure n V) (Z : compact_riemannian_manifold_data n) where
  μ : Measure Z.M
  atom_2 : Z.admissible_measure μ
  S : Type
  [grp : NormedAddCommGroup S]
  [zero_section_properties : InnerProductSpace ℂ S]
  ι : S →ₗ[ℂ] Z.M → V
  inj : Function.Injective ι
  range : ∀ u, (∃ s, ι s = u) ↔ locally_smooth_on_charts (G.rep u)
  inner : ∀ s s', ⟪s, s'⟫_ℂ = ∫ x, G.q (ι s x) (G.σ (Z.g x) (ι s' x)) / (Z.g x).det ∂μ
  d : Module.End ℂ S
  d_eq : ∀ s, ι (d s) = G.matrix_fderiv (ι s)

attribute [instance] cone_data_transcendence_cone_existence.grp cone_data_transcendence_cone_existence.zero_section_properties

namespace cone_data_transcendence_cone_existence
variable {G : clifford_module_structure n V} {Z Z₀ : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z)

def commutes_with_family (X : K.S →L[ℂ] K.S) (a : Z.M → V →L[ℂ] V) : Prop := ∀ s x, K.ι (X s) x = a x (K.ι s x)
open Classical in
def lift_operator (a : Z.M → V →L[ℂ] V) : K.S →L[ℂ] K.S := if h : ∃ X, K.commutes_with_family X a then h.choose else 0
open Classical in
def eval_2 (u : Z.M → V) : K.S := if h : ∃ s, K.ι s = u then h.choose else 0
def P : operator_data_spectral_sl2_analytic K.S := ⟨n, K.d, K.lift_operator fun _ => G.N, K.lift_operator fun x => G.L (Z.g x), K.lift_operator fun x => G.Λ (Z.g x), K.lift_operator fun _ => G.h⟩
def a_component (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.lift_operator fun x => G.a_component (μ x)
def b_component (μ : Z.M → E n →L[ℝ] E n) : K.S →L[ℂ] K.S := K.lift_operator fun x => G.b_component (μ x)
def top (Ω : Z.M → ℂ) : K.S := K.eval_2 fun x => Ω x • G.top
def rank_in_subset : ℕ := Module.finrank ℂ K.P.joint_orthogonal_complement
end cone_data_transcendence_cone_existence

def lift_2 {Z₀ Z : compact_riemannian_manifold_data n} (Φ : Z₀.M ≃ₜ Z.M) (c : refined_local_solution_data n Z.M) : refined_local_solution_data n Z₀.M := Φ.toOpenPartialHomeomorph.trans c

def all_charts_admissible {Z₀ Z : compact_riemannian_manifold_data n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, smooth_chart_with_positive_determinant (lift_2 Φ (chartAt (E n) z))
def all_charts_smooth {Z₀ Z : compact_riemannian_manifold_data n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∀ z : Z.M, complex_differentiable_chart (lift_2 Φ (chartAt (E n) z))

def representation_compatibility {G : clifford_module_structure n V} {Z₀ Z : compact_riemannian_manifold_data n} (K₀ : cone_data_transcendence_cone_existence G Z₀) (K : cone_data_transcendence_cone_existence G Z) (Φ : Z₀.M ≃ₜ Z.M) (e : K.S →L[ℂ] K₀.S) : Prop :=
  ∀ c, smooth_chart_with_positive_determinant c → ∀ s, ∀ y ∈ c.target, G.rep (K₀.ι (e s)) (lift_2 Φ c) y = G.rep (K.ι s) c y

def congruent_mod_M_over_N {Z₀ Z : compact_riemannian_manifold_data n} (Φ : Z₀.M ≃ₜ Z.M) : Prop := ∃ η : Z₀.M → E n →L[ℝ] ℂ, ∀ x, ∃ (c₀ : refined_local_solution_data n Z₀.M)
  (c : refined_local_solution_data n Z.M) (lattice_height_bound θ : E n → Fin n → ℂ) (ψ : E n → ℂ), complex_differentiable_chart c₀ ∧ complex_differentiable_chart c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    local_smooth_frame_condition (pull_map Z₀.g c₀) lattice_height_bound (c₀ x) ∧ local_smooth_frame_condition (pull_map Z.g c) θ (c (Φ x)) ∧ ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧
      pullback_linear_form η c₀ y = ∑ j, θ (c (Φ (c₀.symm y))) j • (eval_composed_with_w_is_zero j ∘L sqrt_eight_lambda_eta c₀ (lift_2 Φ c) y) - ∑ j, lattice_height_bound y j • eval_composed_with_w_is_zero j + fderiv ℝ ψ y

section galois_compatible_bounded_structure
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure local_chart_data_spectral_sl2_analytic (O : Set B) (Z : B → compact_riemannian_manifold_data n) (Z₀ : compact_riemannian_manifold_data n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) (D : Set (E n × B)) (c₀ : refined_local_solution_data n Z₀.M)
    (c : ∀ t : O, refined_local_solution_data n (Z t).M) (φ : E n × B → E n) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  h_diff_chart : complex_differentiable_chart c₀
  c_prime_is_valid : ∀ t, complex_differentiable_chart (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → Φ t (c₀.symm y) ∈ (c t).source ∧ c t (Φ t (c₀.symm y)) = φ (y, t)
  metric : ∃ γ : E n × B → sq_matrix n, ContinuousOn γ D ∧ ∀ (t : O) y, (y, t.1) ∈ D → pull_map (Z t).g (c t) (φ (y, t)) = γ (y, t)
  tuple_l_a_P_Q_R : ∀ (t : O) y v, (y, t.1) ∈ D → ∃ X, P_monotone_decreasing X = P_monotone_decreasing (pullback_endomorphism (μ t v) (c t) (φ (y, t))) ∧
    X ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y
  top : ∀ Ω ∈ 𝓢, ∃ F : E n × B → ℂ, ContDiffOn ℝ ∞ F D ∧ (∀ q ∈ D, DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
    ∀ (t : O) y, (y, t.1) ∈ D → pullback_scalar_scaled (Ω t) (c t) (φ (y, t)) = F (y, t)

structure local_chart_family (O : Set B) (Z : B → compact_riemannian_manifold_data n) (Z₀ : compact_riemannian_manifold_data n) (Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M)
    (μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n) (𝓢 : Set (∀ t, (Z t).M → ℂ)) : Prop where
  isOpen : IsOpen O
  loc : ∀ x : Z₀.M, ∀ s ∈ O, ∃ D c₀ c φ, local_chart_data_spectral_sl2_analytic O Z Z₀ Φ μ 𝓢 D c₀ c φ ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D
  cls : ∀ t, congruent_mod_M_over_N (Φ t)
  top : ∀ Ω ∈ 𝓢, ∀ t ∈ O, good_configuration_coupling_entropy_bounds (n := n) (Ω t)

end galois_compatible_bounded_structure

def forall_family_prop (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : clifford_module_structure n V) (Z : compact_riemannian_manifold_data n) (_K : cone_data_transcendence_cone_existence G Z), Prop) : Prop :=
  universal_property_spectral_sl2_analytic_3 fun n V _ _ _ G => ∀ (Z : compact_riemannian_manifold_data n) (K : cone_data_transcendence_cone_existence G Z), p n V G Z K

def existence_and_completion : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G => ∀ Z : compact_riemannian_manifold_data n, Nonempty (cone_data_transcendence_cone_existence G Z) ∧
  ∀ K : cone_data_transcendence_cone_existence G Z, K.P.main_hypothesis_hodge_spectral_operators_and_structures ∧ ∃ b : Fin K.rank_in_subset → Completion K.S, K.P.matrix_submodule_retraction b

def linear_map_norm_bound_spectral_sl2_analytic : Prop := forall_family_prop fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.matrix_submodule_retraction b →
  ∀ μ μ' : Z.M → E n →L[ℝ] E n, connection_exists_locally μ → connection_exists_locally μ' →
    (∀ a : ℂ, connection_exists_locally (a • μ + μ') ∧ K.a_component (a • μ + μ') = a • K.a_component μ + K.a_component μ') ∧
    (global_connection_exists (μ - μ') → self_matrix_representation b (K.a_component μ) = self_matrix_representation b (K.a_component μ')) ∧
    ∀ c ≥ (0 : ℝ), (∀ x w, quadratic_form_re (Z.g x) (P_monotone_decreasing (μ x) w) ≤ c ^ 2 * quadratic_form_re (Z.g x) w) → ‖to_int_finsupp (self_matrix_representation b (K.a_component μ))‖ ^ 2 ≤ r * (n * c) ^ 2

def homeomorphism_invariance : Prop := forall_family_prop fun n _ _ _ _ G Z K => ∀ (Z₀ : compact_riemannian_manifold_data n) (K₀ : cone_data_transcendence_cone_existence G Z₀) (Φ : Z₀.M ≃ₜ Z.M), all_charts_smooth Φ →
  congruent_mod_M_over_N Φ → K.rank_in_subset = K₀.rank_in_subset ∧ ∀ (r r₀ : ℕ) (b : Fin r → Completion K.S) (b₀ : Fin r₀ → Completion K₀.S), K.P.matrix_submodule_retraction b →
    K₀.P.matrix_submodule_retraction b₀ → ∀ μ μ₀, (∀ x, ∃ c W, schanuel_constants μ c W (Φ x) ∧ schanuel_constants μ₀ (lift_2 Φ c) W x) →
      ‖to_int_finsupp (self_matrix_representation b (K.a_component μ))‖ = ‖to_int_finsupp (self_matrix_representation b₀ (K₀.a_component μ₀))‖

def matrix_representation_spectral_sl2_analytic_3 : Prop := forall_family_prop fun n _ _ _ _ G Z₀ K₀ => holds_for_all_complex_spaces fun B _ _ _ => ∀ (O : Set B) (Z : B → compact_riemannian_manifold_data n)
  (K : ∀ t, cone_data_transcendence_cone_existence G (Z t)) Φ μ 𝓢, local_chart_family O Z Z₀ Φ μ 𝓢 → (∀ t ∈ O, (K t).rank_in_subset = K₀.rank_in_subset ∧ ∀ v, connection_exists_locally (μ t v)) ∧
    ∀ (r : ℕ) (b : ∀ t, Fin r → Completion (K t).S), (∀ t ∈ O, (K t).P.matrix_submodule_retraction (b t)) →
      ∃ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = self_matrix_representation (b t) ((K t).a_component (μ t v))) ∧
        gauge_frame_existence n r O θ fun _ => {x | ∃ Ω ∈ 𝓢, x = fun t => co (b t) ((K t).top (Ω t))}

def vanishing_implies_expansion : Prop := forall_family_prop fun n _ _ _ _ _ Z K => ∀ (r : ℕ) (b : Fin r → Completion K.S), K.P.matrix_submodule_retraction b →
  ∀ (μ : Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ), good_configuration_coupling_entropy_bounds (n := n) Ω → (∀ x, Ω x ≠ 0) → self_matrix_representation b (K.a_component μ) = 0 →
    (∀ x, ∃ c W θ, ∃ φ : E n → ℂ, schanuel_constants μ c W x ∧ local_smooth_frame_condition (pull_map Z.g c) θ (c x) ∧
      ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ φ y ∧ ∀ k, power_basis_from_adjoin k φ y = ∑ j, W y j * pull_map Z.g c y j k) →
    ∃ (w : Z.M → E n) (f : Z.M → ℂ), ∀ c x, complex_differentiable_chart c → x ∈ c.source → schanuel_constants μ c (pullback_vector_field w c) x ∧
      ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ k, power_basis_from_adjoin k (f ∘ c.symm) (c x) = ∑ j, pullback_vector_field w c (c x) j * pull_map Z.g c (c x) j k

def top_form_integral : Prop := forall_family_prop fun n _ _ _ _ G Z K => ∀ Ω : Z.M → ℂ, good_configuration_coupling_entropy_bounds (n := n) Ω →
  K.ι (K.top Ω) = (fun x => Ω x • G.top) ∧ K.d (K.top Ω) = 0 ∧ K.P.d_minus (K.top Ω) = 0 ∧ K.P.T (K.top Ω) = (n : ℂ) • K.top Ω ∧
    ‖K.top Ω‖ ^ 2 = ∫ x, ‖Ω x‖ ^ 2 / (Z.g x).det.re ∂K.μ

end ideal_saturation_main_theorems.spectral_sl2_analytic
