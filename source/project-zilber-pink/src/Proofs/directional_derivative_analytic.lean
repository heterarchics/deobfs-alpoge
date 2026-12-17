import Proofs.galois_descent_twist_analytic
import Proofs.analytic_chart_polynomial_data
import Proofs.automorphic_forms_approximation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : ι → E → E)
def dvd_map (x : ι) (F : E → ℂ) : E → ℂ := fun p => fderiv ℂ F p (V x p)
def cons_vector_def (w : List ι) (F : E → ℂ) : E → ℂ := w.foldr (dvd_map V) F
def analytic_equivariance (σ : ℂ ≃+* ℂ) (τ : ι → ι) (p p' : E) (F F' : E → ℂ) : Prop :=
  AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p' ∧ ∀ w, σ (cons_vector_def V w F p) = cons_vector_def V (w.map τ) F' p'
def polynomial_function_family (p : E) (F : E → ℂ) : Prop := ∃ (m : ℕ) (u : E → Fin m → ℂ) (i₀ : Fin m), F =ᶠ[𝓝 p] (u · i₀) ∧ ∀ i,
  AnalyticAt ℂ (u · i) p ∧ ∀ x, ∃ P : MvPolynomial (Fin m) ℂ, dvd_map V x (u · i) =ᶠ[𝓝 p] fun q => MvPolynomial.eval (u q) P
end
def universal_analytic_vector_field_property (P : ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E], (ι → E → E) → Prop) : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (V : ι → E → E),
    (∀ x p, AnalyticAt ℂ (V x) p) → P V
structure matrix_inverse_data (D : data_bundle_almost_complex_lattice_automorphic) extends group_action_analytic_solution.chart_data_structure D where
  A : Matrix (Fin N) (Fin D.n) ℂ
  ad_orthogonality : A * B = 1 ∧ B * A = D.pm D.y₀
section
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D)
def matrix_inverse_data.V (x : ℂ × vec_2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) :=
  (p.1 * (x.1 - (D.filter_add_step D.y₀ * ad D.L ℂ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)).trace), K.A *ᵥ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2))
def matrix_inverse_data.hat (k : ℕ) (f : function_fin_to_complex D) (p : ℂ × (Fin K.N → ℂ)) : ℂ := p.1 ^ k * f (K.pt p.2)
def matrix_inverse_data.seminorm_vanishes_on_j (k : ℕ) (x : vec_2 D.n ℂ) (f : function_fin_to_complex D) : function_fin_to_complex D := fun y => dvd_map K.V (0, x) (K.hat k f) (1, K.cd y)
def compatible_data.τ (c : compatible_data D) (x : ℂ × vec_2 D.n ℂ) : ℂ × vec_2 D.n ℂ := (c.σ x.1, c.h *ᵥ (c.σ ∘ x.2))
def matrix_inverse_data.G (c : compatible_data D) := analytic_equivariance K.V c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
def matrix_inverse_data.J (c : compatible_data D) (k : ℕ) (f f' : function_fin_to_complex D) : Prop := K.G c (K.hat k f) (K.hat k f')
def matrix_inverse_data.flat_up_to_order (c : compatible_data D) {κ : Type} (k : ℕ) (θ θ' : vec_2 D.n ℝ → κ → ℂ) : Prop := ∀ i, K.J c k (θ · i) (θ' · i)
def matrix_inverse_data.lam (c : compatible_data D) : ℂ := c.s * (K.A.map star * c.h * (D.e2 (D.co D.y₀ c.y) * K.B.map star).map c.σ).det
variable (D)
def map_submodule_by_linear (h : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : vec_2 D.n ℝ := Classical.epsilon (N.is_fixed_point_condition D h y)
def rescaled_function (h : sq_matrix D.n ℂ) (k : ℕ) (f : function_fin_to_complex D) : function_fin_to_complex D := fun y => f (map_submodule_by_linear D h y) / D.twisted_determinant h y ^ k
def rational_hat_eval {κ : Type} (g : sq_matrix D.n ℚ) (k : ℕ) (f : vec_2 D.n ℝ → κ → ℂ) (y : vec_2 D.n ℝ) (i : κ) : ℂ := fiber_set_bounded_dependence_structure D (map_to_real_x g) k (f · i) y
def le_pow_base_bound (g : sq_matrix D.n ℚ) : sq_matrix D.n ℂ := (map_to_real_x g).map ofReal
def embedding_data_multivariate_system_framework (k : ℕ) (G : vec_2 D.n ℝ → sq_matrix D.n ℂ) : Prop := (∀ i j, (G · i j) ∈ D.tempered_analytic_functions) ∧ ∀ y ∈ D.X,
  (1 - D.filter_add_step y) * G y * D.filter_add_step D.y₀ = 0 ∧ ∀ γ ∈ D.tag_of 3, G (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k • (integer_cast_bound_at_level D γ * G y)
def growth_bound_structure (S : Set (vec_2 D.n ℝ)) : Prop := ∀ x ∈ S, x ∈ D.X ∧ S ∈ 𝓝[D.X] x
def grid_pair (α : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) (x : vec_2 D.n ℚ) : Prop := degree_bound_transfer D α ∧ map_to_real_x α *ᵥ y = y ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}
end
def universal_property_at_level_3 (P : ∀ {D : data_bundle_almost_complex_lattice_automorphic} (_ : matrix_inverse_data D) (_ : ℕ) {r : ℕ}, (vec_2 D.n ℝ → Fin r → ℂ) → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) K k r θ, cartan_matrix_condition (D := D) 3 k θ → @P D K k r θ

def analytic_continuation_relation : Prop := universal_analytic_vector_field_property fun {E ι} _ _ V => ∀ σ τ p p', (∃ S : Subring ((E → ℂ) × (E → ℂ)), ∀ a, a ∈ S ↔ analytic_equivariance V σ τ p p' a.1 a.2) ∧
  (∀ a, analytic_equivariance V σ τ p p' (fun _ => a) fun _ => σ a) ∧ (∀ F F', analytic_equivariance V σ τ p p' F F' → (∀ x, analytic_equivariance V σ τ p p' (dvd_map V x F) (dvd_map V (τ x) F')) ∧
    (F p ≠ 0 → analytic_equivariance V σ τ p p' F⁻¹ F'⁻¹) ∧ (∀ G G', F =ᶠ[𝓝 p] G → F' =ᶠ[𝓝 p'] G' → analytic_equivariance V σ τ p p' G G') ∧
    ((Function.Surjective fun x => V (τ x) p') → F =ᶠ[𝓝 p] 0 → F' =ᶠ[𝓝 p'] 0)) ∧
  (∀ T : Set ((E → ℂ) × (E → ℂ)), (∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧ ∀ x,
    ∃ b ∈ Subring.closure T, dvd_map V x a.1 =ᶠ[𝓝 p] b.1 ∧ dvd_map V (τ x) a.2 =ᶠ[𝓝 p'] b.2) → ∀ a ∈ T, analytic_equivariance V σ τ p p' a.1 a.2) ∧
  ∀ Φ : E → E, AnalyticAt ℂ Φ p → Φ p = p' → (∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q)) →
    ∀ F, AnalyticAt ℂ F p' → analytic_equivariance V (.refl ℂ) τ p p' (F ∘ Φ) F
def uniform_positivity_on_compact : Prop := universal_analytic_vector_field_property fun {_ ι} _ _ V => ∀ p F, polynomial_function_family V p F → ∀ s : Finset ι, ∃ b : Finset ℂ,
  (∀ w, (∀ x ∈ w, x ∈ s) → cons_vector_def V w F p ∈ Subring.closure (b : Set ℂ)) ∧ ∀ R : ℝ, ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, ‖σ z‖ ≤ R) →
    ∀ w, (∀ x ∈ w, x ∈ s) → ‖σ (cons_vector_def V w F p)‖ ≤ C ^ (w.length + 1) * w.length.factorial
def structure_nonempty_galois_descent_framework : Prop := ∀ D, Nonempty (matrix_inverse_data D)
def structure_full_axioms : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D), (∀ x p, AnalyticAt ℂ (K.V x) p) ∧ (∀ p, IsLinearMap ℂ (K.V · p) ∧ ∀ v, K.V (0, K.B *ᵥ v) p = (0, v)) ∧
  (∀ x z p F, AnalyticAt ℂ F p → dvd_map K.V x (dvd_map K.V z F) p - dvd_map K.V z (dvd_map K.V x F) p = -dvd_map K.V (0, ad D.L ℂ x.2 *ᵥ z.2) F p) ∧
  (∀ k x, ∀ f ∈ D.tempered_analytic_functions, K.seminorm_vanishes_on_j k x f ∈ D.tempered_analytic_functions) ∧ ∀ y ∈ D.X, (∀ g, D.twisted_determinant g y = (K.A.map star * g * D.e2 (D.co D.y₀ y) * K.B.map star).det) ∧
    ∀ s, (∀ x, D.pm y *ᵥ x = 0 → K.V (0, x) (s, K.cd y) = K.V (-(D.filter_add_step y * ad D.L ℂ x).trace, 0) (s, K.cd y)) ∧
    ∀ k f, (s ≠ 0 → (analytic_at_point_galois_descent_framework D f y ↔ AnalyticAt ℂ (K.hat k f) (s, K.cd y))) ∧ (analytic_at_point_galois_descent_framework D f y → ∀ x,
      dvd_map K.V x (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * x.1) • f + K.seminorm_vanishes_on_j k x.2 f))
def trivial_spectrum : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D) h, N.is_good_transform D h → ∀ y ∈ D.X, ∀ y', N.is_fixed_point_condition D h y y' → map_submodule_by_linear D h y = y' ∧
  (∀ O ∈ 𝓝[D.X] y', ∀ᶠ a in 𝓝 h ×ˢ 𝓝[D.X] y, N.is_good_transform D a.1 → N.is_fixed_point_condition D a.1 a.2 (map_submodule_by_linear D a.1 a.2) ∧ map_submodule_by_linear D a.1 a.2 ∈ O) ∧
  Tendsto (fun a : sq_matrix D.n ℂ × vec_2 D.n ℝ => D.twisted_determinant a.1 a.2) (𝓝 h ×ˢ 𝓝[D.X] y) (𝓝 (D.twisted_determinant h y)) ∧
  ∀ k f, analytic_at_point_galois_descent_framework D f y' → analytic_at_point_galois_descent_framework D (rescaled_function D h k f) y ∧ ∀ x, K.seminorm_vanishes_on_j k x (rescaled_function D h k f) y = rescaled_function D h k (K.seminorm_vanishes_on_j k (h *ᵥ x) f) y
def jet_bundle_axioms : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D) (c : compatible_data D), K.lam c ≠ 0 ∧ Function.Bijective c.τ ∧
  (∀ x, (D.pm c.y *ᵥ x = 0 ↔ D.pm c.y' *ᵥ (c.τ (0, x)).2 = 0) ∧ (D.pm c.y *ᵥ x = 0 →
    c.σ (D.filter_add_step c.y * ad D.L ℂ x).trace = (D.filter_add_step c.y' * ad D.L ℂ (c.τ (0, x)).2).trace)) ∧
  (∀ k f f', K.J c k f f' → analytic_at_point_galois_descent_framework D f c.y ∧ analytic_at_point_galois_descent_framework D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    (∀ f'', K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'') ∧ ∀ l g g' a, K.J c l g g' → K.J c (k + l) (f * g) (f' * g') ∧
      (k = l → K.J c k (a • f + g) (c.σ a • f' + g'))) ∧
  (∀ (κ : Type) k j (θ θ' : vec_2 D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), K.flat_up_to_order c k θ θ' → P.IsHomogeneous j →
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ))) ∧
  (∀ t ≠ 0, ∃ d : compatible_data D, d.σ = c.σ ∧ d.y = c.y ∧ d.y' = c.y' ∧ d.h = c.h ∧ d.s = c.s * t ∧ ∀ k f f', K.J d k f f' ↔ K.J c k f (t ^ k • f')) ∧
  (∃ d : compatible_data D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧ c.σ (K.lam d) * K.lam c = 1 ∧
    ∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧
  (∀ d : compatible_data D, d.y = c.y' → ∃ e : compatible_data D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧ ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'') ∧
  (c.σ = .refl ℂ → N.is_fixed_point_condition D c.h c.y c.y' ∧ ∀ k f f', K.J c k f f' ↔
    analytic_at_point_galois_descent_framework D f' c.y' ∧ f =ᶠ[𝓝[D.X] c.y] K.lam c ^ k • rescaled_function D c.h k f') ∧
  ∀ h, N.is_good_transform D h → ∀ y ∈ D.X, ∀ y', N.is_fixed_point_condition D h y y' → ∃ d : compatible_data D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = 1
def central_idempotent_axioms : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) e, idempotent_projection D e → e * e = e ∧ (∀ x, e.map ofReal * ad D.L ℂ x = ad D.L ℂ (e.map ofReal *ᵥ x) ∧
    ad D.L ℂ x * e.map ofReal = ad D.L ℂ (e.map ofReal *ᵥ x)) ∧
  (∀ c : compatible_data D, (∀ i j, c.σ (e i j) = e i j) → c.h * e.map ofReal = e.map ofReal * c.h) ∧ ∀ y ∈ D.X,
    (∀ h h', h * e.map ofReal = h' * e.map ofReal → map_submodule_by_linear D h y = map_submodule_by_linear D h' y ∧ D.twisted_determinant h y = D.twisted_determinant h' y) ∧
    ∀ h, N.is_good_transform D h → (∀ᶠ x in 𝓝[D.X] y, N.is_fixed_point_condition D h x x) → h * e.map ofReal = e.map ofReal
def analytic_function_axioms : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) f, (D.smooth_decay_condition f ↔ ∀ y ∈ D.X, analytic_at_point_galois_descent_framework D f y) ∧ (∀ y ∈ D.X, analytic_at_point_galois_descent_framework D f y → ContinuousWithinAt f D.X y ∧
    (∀ᶠ x in 𝓝[D.X] y, analytic_at_point_galois_descent_framework D f x) ∧ ∀ g, analytic_at_point_galois_descent_framework D g y → f * g =ᶠ[𝓝[D.X] y] 0 → f =ᶠ[𝓝[D.X] y] 0 ∨ g =ᶠ[𝓝[D.X] y] 0) ∧
  ∀ g S, growth_bound_structure D S → IsPreconnected S → (∀ y ∈ S, analytic_at_point_galois_descent_framework D f y ∧ analytic_at_point_galois_descent_framework D g y) → ∀ y ∈ S, f =ᶠ[𝓝[D.X] y] g → Set.EqOn f g S

def jet_polynomial_factorization : Prop := universal_property_at_level_3 fun {D} _ k {r} θ => (∀ j f, (finite_generation_bound D (k * j) f → ∀ g, degree_bound_transfer D g → finite_generation_bound D (k * j) (fiber_set_bounded_dependence_structure D (map_to_real_x g) (k * j) f)) ∧
    ∀ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic → D.smooth_decay_condition f →
      (∀ s, ∀ x ∈ D.X, (P.map (MvPolynomial.eval (s • θ x))).eval (s ^ j * f x) = 0) → finite_generation_bound D (k * j) f) ∧
  ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → function_fin_to_complex D), (∀ i, finite_generation_bound D (k * j i) (f i)) → ∀ y ∈ D.X, ∃ (j₁ : ℕ) (f₁ : function_fin_to_complex D)
    (𝒪 : Finset (gl_int D.n)) (P : Polynomial (MvPolynomial (Fin r) ℂ)) (Q R : ι → Polynomial (MvPolynomial (Fin r) ℂ)),
    finite_generation_bound D (k * j₁) f₁ ∧ 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ D.tag_of 3) ∧ Set.InjOn (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D · (k * j₁) f₁ y) 𝒪 ∧
    (∀ γ ∈ D.tag_of 3, ∃ β ∈ 𝒪, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j₁) f₁ x = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j₁) f₁ x ∧
      ∀ i, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j i) (f i) x = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j i) (f i) x) ∧ (∀ i, (R i).Monic) ∧ ∀ s, ∀ x ∈ D.X,
    P.map (MvPolynomial.eval (s • θ x)) = ∏ β ∈ 𝒪, (Polynomial.X - Polynomial.C (s ^ j₁ * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j₁) f₁ x)) ∧ ∀ i,
      ((R i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j i * f i x) = 0 ∧
      s ^ j i * f i x * (P.derivative.map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x) =
        ((Q i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x)
def uniform_growth_bound : Prop := universal_property_at_level_3 fun {D} K k {r} θ => (∃ 𝒢 : Set (ℕ × (vec_2 D.n ℝ → sq_matrix D.n ℂ)), 𝒢.Finite ∧ (∀ a ∈ 𝒢, embedding_data_multivariate_system_framework D (k * a.1) a.2) ∧
    ∀ y ∈ D.X, ∃ a ∈ 𝒢, (a.2 y).det ≠ 0) ∧ ∀ m G, embedding_data_multivariate_system_framework D (k * m) G →
  let H := fun j (f : function_fin_to_complex D) => ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
  H (m * D.n) (fun y => (G y).det) ∧ H (k * m * K.N + 1) (fun y => (K.A.map star * G y * K.B.map star).det ^ k) ∧ ∀ a,
    (∀ i, H (m + 1) fun y => ∑ l, G y l a * K.seminorm_vanishes_on_j k (Pi.single l 1) (θ · i) y) ∧ ∀ i j,
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * of fun i j => ∑ l, G y l a * K.seminorm_vanishes_on_j (k * m) (Pi.single l 1) (G · i j) y) i j) ∧
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * ad D.L ℂ (fun l => G y l a) * G y) i j) ∧
    ∀ m' G', embedding_data_multivariate_system_framework D (k * m') G' → H (m * (D.n - 1) + m') fun y => ((G y).adjugate * G' y) i j
def is_bounded_degree_poly_eval : Prop := universal_property_at_level_3 fun {D} K k {_} _ => ∀ y ∈ D.X, ∀ j, (∀ f, finite_generation_bound D (k * j) f → polynomial_function_family K.V (1, K.cd y) (K.hat (k * j) f)) ∧
  ∀ G, embedding_data_multivariate_system_framework D (k * j) G → ∀ a b, polynomial_function_family K.V (1, K.cd y) (K.hat (k * j) (G · a b))
def uniform_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D) k f, ∀ y ∈ D.X, polynomial_function_family K.V (1, K.cd y) (K.hat k f) → (∀ c : compatible_data D, c.y = y → ∃ f', K.J c k f f') ∧
  (∃ b : Finset ℂ, ∀ c : compatible_data D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f) ∧
  ∀ c : (ℂ ≃+* ℂ) → compatible_data D, (∀ᶠ σ in fiber_norm_scaling, (c σ).σ = σ ∧ (c σ).y = y ∧ (c σ).y' = y ∧ (c σ).s = 1) → Tendsto (fun σ => (c σ).h) fiber_norm_scaling (𝓝 1) →
    ∃ O ∈ 𝓝[D.X] y, ∃ f', (∀ᶠ σ in fiber_norm_scaling, K.J (c σ) k f (f' σ) ∧ ∀ x ∈ O, analytic_at_point_galois_descent_framework D (f' σ) x) ∧ TendstoUniformlyOn f' f fiber_norm_scaling O
def matrix_inverse_data.special_theta_set {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (p : ℂ × (Fin K.N → ℂ)) := D.e2 (K.B *ᵥ p.2) * K.B.map star
def frobenius_lift_theta_axioms_bundle : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D) (c : compatible_data D), let n := fun p => (K.A.map star).map c.σ * c.h⁻¹ * K.special_theta_set p
  (n (c.s, K.cd c.y')).det ≠ 0 ∧ (∀ i a, K.G c (K.special_theta_set · i a) fun p => (c.h⁻¹ * K.special_theta_set p * (n p)⁻¹) i a) ∧
    K.G c Prod.fst fun p => p.1 / ((n p).det * K.lam c)
def universal_equivalence_and_implication_subgroup_valuation_equivalence : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ (c : compatible_data D) θ' m G (G' : vec_2 D.n ℝ → sq_matrix D.n ℂ) S, embedding_data_multivariate_system_framework D (k * m) G → K.flat_up_to_order c k θ θ' →
  (∀ a b, K.J c (k * m) (G · a b) (G' · a b)) → growth_bound_structure D S → IsPreconnected S → c.y' ∈ S →
  (∀ x ∈ S, (∀ i, analytic_at_point_galois_descent_framework D (θ' · i) x) ∧ ∀ a b, analytic_at_point_galois_descent_framework D (G' · a b) x) → ∀ x ∈ S,
    (∀ 𝒯, D.Base 3 θ 𝒯 → (∃ T ∈ 𝒯, ∏ i ∈ T, θ' x i ≠ 0) → θ' x ≠ 0 → ∃ y ∈ D.X, valid_params_probabilistic_independence_bounds (θ' x) (c.σ ∘ θ y)) ∧
    ∀ y ∈ D.X, (G' x).det ≠ 0 → valid_params_probabilistic_independence_bounds (θ' x) (c.σ ∘ θ y) → ∃ d : compatible_data D, d.σ = c.σ ∧ d.y = y ∧ d.y' = x ∧ K.flat_up_to_order d k θ θ' ∧
      d.h * (G y).map c.σ = d.s ^ (k * m) • (c.h * G' x) ∧ K.lam d ^ k = K.lam c ^ k
def rank_bound_property : Prop := universal_property_at_level_3 fun {D} K _ {r} θ => ∀ y ∈ D.X, ∃ I : Fin (K.N + 1) → Fin r,
  Function.Injective (fderiv ℂ (fun p a => K.hat 1 (θ · (I a)) p) (1, K.cd y)) ∧ ∀ i, ∃ (j : ℕ) (P : MvPolynomial (Option (Fin (K.N + 1))) ℂ),
    P.IsHomogeneous j ∧ (∀ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) P = 0) ∧
      ∃ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) (MvPolynomial.pderiv none P) ≠ 0
def nilpotent_matrix_statement : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ e (c d : compatible_data D) θ', idempotent_projection D e → K.flat_up_to_order c k θ θ' → d.σ = c.σ → d.y' = c.y' → K.flat_up_to_order d k θ θ' →
  K.lam d ^ k = K.lam c ^ k ∧ ∃ β ∈ D.tag_of 3, d.y = multiplicative_action_instance β c.y ∧ c.h * (e.map ofReal).map c.σ = d.h * integer_cast_bound_at_level D β * (e.map ofReal).map c.σ ∧
    ∀ j f f', K.J d (k * j) f f' ↔ K.J c (k * j) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j) f) f'
def shift_le_x {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (k : ℕ) {r : ℕ} (θ θ' : vec_2 D.n ℝ → Fin r → ℂ) (σ : ℂ ≃+* ℂ) (x : vec_2 D.n ℝ) (d : compatible_data D) : Prop :=
  d.σ = σ ∧ d.y' = x ∧ K.flat_up_to_order d k θ θ'
def local_jet_extension_axioms : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ (c : compatible_data D) θ' S (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → function_fin_to_complex D), growth_bound_structure D S →
  ContractibleSpace S → (∀ x ∈ S, ∃ d, shift_le_x K k θ θ' c.σ x d) → c.y' ∈ S → K.flat_up_to_order c k θ θ' → (∀ i, finite_generation_bound D (k * j i) (f i)) →
  ∃ f' : ι → function_fin_to_complex D, (∀ i, K.J c (k * j i) (f i) (f' i)) ∧ ∀ x ∈ S, ∃ d, shift_le_x K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * j i) (f i) (f' i)
def lam_power_invariance_axioms : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ σ θ', (∀ x ∈ D.X, ∃ d, shift_le_x K k θ θ' σ x d) → ∀ x d x' d',
  shift_le_x K k θ θ' σ x d → shift_le_x K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k

end almost_complex_lattice_automorphic.galois_descent_framework
