import Proofs.finite_cover_iteration
import Proofs.plurisubharmonic_hessian
import Proofs.local_uniformization_conjecture

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.Z
open MeasureTheory Filter Topology Metric Set MvPolynomial analytic_box_measure_dynamics.K reduction_valuation_roth
open scoped NNReal ENNReal
open Function (Injective update)
open analytic_growth_bounds_2.bounded_by_m (zero_set_of_ideal finite_cover_structure height_growth_analytic)
open analytic_galois_covering.approx_def (E graded_submodule_family span_set)

section feasible_set_def
variable {ι : Type} [Fintype ι] {k : ℕ}
def tree_node_tree_pullback_submodule (k : ℕ) (Z : Set (ι → ℂ)) : Prop := ∃ (p : Ideal (MvPolynomial ι ℂ)) (σ : MvPolynomial ι ℂ), p.IsPrime ∧ σ ∉ p ∧
  Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = k ∧ Z = {x ∈ zero_set_of_ideal p | eval x σ ≠ 0}
def degree_embedding (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Prop := ∃ x ∈ Z, eval x P ≠ 0
def sqrt_2 (Z : Set (ι → ℂ)) (P : MvPolynomial ι ℂ) : Set (ι → ℂ) := {x ∈ Z | eval x P ≠ 0}
def ev {μ : Type} (q : μ → MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := fun j => eval x (q j)
def auxiliary_sequence_data (Z : Set (ι → ℂ)) (D : Set (E k)) (γ : E k → ι → ℂ) : Prop := analytic_map_into_set D γ Z ∧ IsPreconnected D ∧ InjOn γ D ∧
  (∀ z ∈ D, Injective (fderiv ℂ γ z)) ∧ ∀ P, degree_embedding Z P → degree_embedding (γ '' D) P
def delta_integrality_condition (Z : Set (ι → ℂ)) (u : (ι → ℂ) → ℝ) : Prop := ContinuousOn u Z ∧ (∃ C : ℝ, ∀ x ∈ Z, u x ≤ C * to_finsupp_monomial_lemmas x + C) ∧
  ∃ w : ℕ → (ι → ℂ) → ℝ, holds_free_lattice_evaluation fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, analytic_map_into_set D γ Z → ring_hom_approx D (u ∘ γ) (w · ∘ γ)
def measure_satisfies_change_of_vars (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) (m : Measure (ι → ℂ)) : Prop := m Zᶜ = 0 ∧ (∀ P, degree_embedding Z P → m {x | eval x P = 0} = 0) ∧
  ∀ D γ, auxiliary_sequence_data Z D γ → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) = upper_half_digit D (u · ∘ γ) A
def poly_size_bound (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Measure (ι → ℂ) := Classical.epsilon (measure_satisfies_change_of_vars Z u)
def quadratic_fourier_condition {μ : Type} [Fintype μ] (Z : Set (ι → ℂ)) (π : (ι → ℂ) → μ → ℂ) (Z' : Set (μ → ℂ)) : Prop := MapsTo π Z Z' ∧ (∀ P, degree_embedding Z' P → degree_embedding (π '' Z) P) ∧
  ∃ (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ), ∀ x ∈ Z, eval x b ≠ 0 ∧ π x = (eval x b)⁻¹ • ev q x
def galois_topology_filter (o : ι) (x : ι → ℂ) : ι → ℂ := (x o)⁻¹ • x
def fin_prod_equiv_pair (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Set (ι → ℂ) := {x ∈ zero_set_of_ideal p | x o = 1}
def generator_map_coefficient_valuation_bounds (r : ℕ) (p : Ideal (MvPolynomial ι ℂ)) (o : ι) : Prop := p.IsPrime ∧ Hom p ∧ X o ∉ p ∧ Algebra.trdeg ℂ (MvPolynomial ι ℂ ⧸ p) = (r + 1 : ℕ)
end feasible_set_def
def inductive_property_on_zero_sets (P : ∀ {ι : Type} [Fintype ι] (k : ℕ), Set (ι → ℂ) → Prop) : Prop := ∀ (ι : Type) [Fintype ι] k (Z : Set (ι → ℂ)), tree_node_tree_pullback_submodule k Z → P k Z

def main_inductive_statement_measure_on_varieties : Prop := (inductive_property_on_zero_sets fun {ι _} k Z => (∀ P, degree_embedding Z P → tree_node_tree_pullback_submodule k (sqrt_2 Z P)) ∧ ∃ p y N w, ∃ C : ℝ, 0 < N ∧ Z ⊆ zero_set_of_ideal p ∧ finite_cover_structure p ⊥ (ev (μ := Fin k) y) N w ∧
    degree_embedding Z (bind₁ y w) ∧ sqrt_2 (zero_set_of_ideal p) (bind₁ y w) ⊆ Z ∧ (∀ P, degree_embedding Z P ↔ P ∉ p) ∧ ∀ x ∈ zero_set_of_ideal p, to_finsupp_monomial_lemmas x ≤ C * to_finsupp_monomial_lemmas (ev y x) + C) ∧
  ∀ (ι : Type) [Fintype ι] r p (o : ι), generator_map_coefficient_valuation_bounds r p o → tree_node_tree_pullback_submodule r (fin_prod_equiv_pair p o) ∧ ∀ m P, P.IsHomogeneous m → (degree_embedding (fin_prod_equiv_pair p o) P ↔ P ∉ p)
def local_chart_construction : Prop := inductive_property_on_zero_sets fun _ Z => ∀ P, degree_embedding Z P → Z ⊆ closure (sqrt_2 Z P) ∧ ∃ w, degree_embedding Z w ∧ P ∣ w ∧ IsPreconnected (sqrt_2 Z w)
def good_function_class : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ u v (c : ℝ≥0) (a : ℝ), delta_integrality_condition Z u → delta_integrality_condition Z v → delta_integrality_condition Z (fun x => u x + c * v x + a) ∧ delta_integrality_condition Z (u ⊔ v)) ∧
  (∀ (μ : Type) [Fintype μ] (q : μ → MvPolynomial ι ℂ), (∀ x ∈ Z, ev q x ≠ 0) → delta_integrality_condition Z (linear_form_shift ∘ ev q)) ∧
  ∀ (u : ℕ → (ι → ℂ) → ℝ) v, (∀ l, delta_integrality_condition Z (u l) ∧ holds_free_lattice_evaluation fun κ _ _ => ∀ (D : Set (κ → ℂ)) γ, analytic_map_into_set D γ Z → sublevel_set D (u l ∘ γ)) → TendstoUniformlyOn u v atTop Z → delta_integrality_condition Z v
def Loc {ι : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (u : Fin k → (ι → ℂ) → ℝ) : Prop := ∀ (D : Set (E k)) γ, analytic_map_into_set D γ Z → density_condition_good_points_density D (u · ∘ γ)
def measure_comparison_property : Prop := inductive_property_on_zero_sets fun {ι _} k Z => (∀ u : Fin k → _, Loc Z u → measure_satisfies_change_of_vars Z u (poly_size_bound Z u)) ∧ ∀ (m m' : Measure (ι → ℂ)) (O : Set (ι → ℂ)) Q, IsOpen O → degree_embedding Z Q → m Zᶜ = 0 →
  (∀ P, degree_embedding Z P → m {x | eval x P = 0} = 0) → (∀ (D : Set (E k)) γ, auxiliary_sequence_data Z D γ → MapsTo γ D (sqrt_2 O Q) → ∀ A ⊆ D, MeasurableSet A → m (γ '' A) ≤ m' (γ '' A)) →
    m.restrict O ≤ m'
def integral_localization_well_defined : Prop := inductive_property_on_zero_sets fun {ι _} k Z => ∀ p y N w, p.IsPrime → finite_cover_structure p ⊥ (ev (μ := Fin k) y) N w → Z = sqrt_2 (zero_set_of_ideal p) (bind₁ y w) → ∀ (K : Set (ι → ℂ)) (u u' : Fin k → _),
  IsCompact K → K ⊆ Z → (∀ i, delta_integrality_condition Z (u i) ∧ delta_integrality_condition Z (u' i) ∧ EqOn (u i) (u' i) (Z \ K)) → poly_size_bound Z u K = poly_size_bound Z u' K
def integral_monotonicity_measure_on_varieties : Prop := inductive_property_on_zero_sets fun k Z => ∀ u u' : Fin k → _, (∀ i, delta_integrality_condition Z (u i) ∧ delta_integrality_condition Z (u' i) ∧ ∃ C : ℝ, ∀ x ∈ Z, u i x ≤ u' i x + C) →
  poly_size_bound Z u univ ≤ poly_size_bound Z u' univ ∧ poly_size_bound Z u' univ ≠ ⊤
def lie_algebra_padic_definitions : Prop := inductive_property_on_zero_sets fun k Z => ∀ u u' a b (g C : ℝ) (ε : ℝ≥0), delta_integrality_condition Z u → delta_integrality_condition Z u' → delta_integrality_condition Z a → delta_integrality_condition Z b →
  (∀ x ∈ Z, |u x - u' x| ≤ g ∧ a x ≤ ε * u' x + C ∧ b x ≤ ε * u' x + C) → (poly_size_bound Z fun _ : Fin k => u).real {x | g < a x - b x} ≤
    (poly_size_bound Z fun _ : Fin k => u').real {x | -g ≤ a x - b x} + ((1 + ε) ^ k - 1) * (poly_size_bound Z fun _ : Fin k => u').real univ
def projection_finite_fiber_property : Prop := inductive_property_on_zero_sets fun k Z => inductive_property_on_zero_sets fun j Z' => ∀ π, quadratic_fourier_condition Z π Z' → (∀ (D : Set (E k)) γ, auxiliary_sequence_data Z D γ → (∀ z ∈ D, rank_in_subset (π ∘ γ) z ≤ j) ∧ ∃ z ∈ D, rank_in_subset (π ∘ γ) z = j) ∧
  (j = k → (∀ P, degree_embedding Z P → ∃ Q, degree_embedding Z' Q ∧ ∀ x ∈ Z, eval x P = 0 → eval (π x) Q = 0) ∧
    ∃ (N : ℕ) (Q : _), 0 < N ∧ degree_embedding Z' Q ∧ ∀ y ∈ sqrt_2 Z' Q, {x ∈ Z | π x = y}.encard = N)
def integral_change_of_variables_measure_on_varieties : Prop := inductive_property_on_zero_sets fun k Z => ∀ (μ : Type) [Fintype μ] (Z' : Set (μ → ℂ)) π (u : Fin k → _), tree_node_tree_pullback_submodule k Z' → quadratic_fourier_condition Z π Z' → Loc Z' u → ∀ g, Measurable g →
  ∫⁻ x, g x ∂poly_size_bound Z (u · ∘ π) = ∫⁻ y, ∑' x : {x ∈ Z | π x = y}, g x ∂poly_size_bound Z' u
def antitone_cone_extension : Prop := inductive_property_on_zero_sets fun k Z => inductive_property_on_zero_sets fun j Z' => ∀ (μ : Type) [Fintype μ] (Z₀ : Set (μ → ℂ)) π π₀ (s : Finset (Fin k)), tree_node_tree_pullback_submodule k Z₀ → quadratic_fourier_condition Z π Z' → quadratic_fourier_condition Z π₀ Z₀ →
  (poly_size_bound Z (fun i => if i ∈ s then to_finsupp_monomial_lemmas ∘ π else to_finsupp_monomial_lemmas ∘ π₀) = 0 ↔ j < s.card)
def good_function_composition : Prop := ∀ (T : graded_system ℂ) G, graded_submodule_family T G → ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)) q, MapsTo (ev q) Z (span_set T) → delta_integrality_condition Z (G ∘ ev q)

variable (S : graded_system ℂ) (G : (S.ι → ℂ) → ℝ) (o : S.ι)
def sigma_fst_U (r : ℕ) (p : Ideal S.R) : Measure (S.ι → ℂ) := (poly_size_bound (fin_prod_equiv_pair p o) (fun _ : Fin r => G) univ)⁻¹ • poly_size_bound (fin_prod_equiv_pair p o) fun _ : Fin r => G
def fin_succ_is_type_fn (n : ℕ) (x : S.ι → ℂ) : S.ι → ℂ := galois_topology_filter o (S.primrec_fst_of_tuple^[n] x)
def convergence_of_scaled_sums (r : ℕ) (p : Ideal S.R) : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧
  weak_convergence_of_measures_matrix_cocycle_lyapunov univ atTop (fun M => (φ M : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.range (φ M), (sigma_fst_U S G o r p).map (fin_succ_is_type_fn S o n)) (sigma_fst_U S G o (S.n - 1) S.I)
def poly_degree_bound_structure {r : ℕ} (p : Ideal S.R) (n : ℕ) (l : (S.ι → ℂ) →L[ℂ] E r) (c : E r) (e C : ℝ) (s : E r → S.ι → ℂ) : Prop := height_growth_analytic s c e ∧
  ∀ w ∈ ball c e, s w ∈ fin_prod_equiv_pair p o ∧ fin_succ_is_type_fn S o n (s w) o = 1 ∧ l (fin_succ_is_type_fn S o n (s w)) = w ∧ ‖fin_succ_is_type_fn S o n (s w)‖ ≤ C
def triple_interaction_limit : Prop := ∀ (S : graded_system ℂ) G o r p, graded_submodule_family S G → S.I ≤ p → generator_map_coefficient_valuation_bounds r p o → ∃ L : Finset ((S.ι → ℂ) →L[ℂ] E r),
  (∃ C : ℕ, ∀ n, ∀ l ∈ L, ∀ᵐ w, {x ∈ fin_prod_equiv_pair p o | fin_succ_is_type_fn S o n x o = 1 ∧ l (fin_succ_is_type_fn S o n x) = w}.encard ≤ (C * S.d ^ (n * r) : ℕ)) ∧
  ∀ R ε : ℝ, 0 < ε → ∃ e > (0 : ℝ), ∃ C : ℝ, ∀ n, (sigma_fst_U S G o r p).real {x | fin_succ_is_type_fn S o n x o = 1 ∧ ‖fin_succ_is_type_fn S o n x‖ ≤ R ∧
    ¬ ∃ l ∈ L, ∃ s, poly_degree_bound_structure S o p n l (l (fin_succ_is_type_fn S o n x)) e C s ∧ s (l (fin_succ_is_type_fn S o n x)) = x} ≤ ε
def linear_equivalence_existence : Prop := ∀ (S : graded_system ℂ) o r p, S.I ≤ p → generator_map_coefficient_valuation_bounds r p o → ∃ g : (S.ι → ℂ) ≃L[ℂ] S.ι → ℂ, ∀ n (φ : Fin r ↪ S.ι), X o ∉ S.push^[n] p →
  ∃ N w, 0 < N ∧ finite_cover_structure p ⊥ (fun x => (Fin.cons (S.primrec_fst_of_tuple^[n] x o) (g (S.primrec_fst_of_tuple^[n] x) ∘ φ) : E (r + 1))) N w ∧
    ∀ x ∈ zero_set_of_ideal p, S.primrec_fst_of_tuple^[n] x o = 0 → g (S.primrec_fst_of_tuple^[n] x) ∘ φ = 0 → x = 0
def analytic_divisor_factorization : Prop := inductive_property_on_zero_sets fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (q : Fin k → _) b, 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m → degree_embedding Z b →
  quadratic_fourier_condition (sqrt_2 Z b) (fun x => (eval x b)⁻¹ • ev q x) univ → ∃ δ, degree_embedding Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ ∃ derivation_structure_standard_etale_charts : E k → MvPolynomial ι ℂ → MvPolynomial ι ℂ,
    (∀ v P, (derivation_structure_standard_etale_charts v P).totalDegree ≤ P.totalDegree + c * m) ∧ ∀ x ∈ sqrt_2 Z δ, ∃ s : E k → ι → ℂ, ∃ z, AnalyticAt ℂ s z ∧ s z = x ∧ map s (𝓝 z) = 𝓝[Z] x ∧
      (∀ᶠ w in 𝓝 z, (eval (s w) b)⁻¹ • ev q (s w) = w) ∧ ∀ v P, eval x δ * fderiv ℂ (fun w => eval (s w) P) z v = eval x (derivation_structure_standard_etale_charts v P)
def bounded_analytic_avoidance : Prop := ∃ Γ : Finset ℂ, ∀ R : ℝ, ∃ A ≥ (1 : ℝ), ∀ (e : ℝ) (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (ball 0 e) → (∀ τ ∈ ball (0 : ℂ) e, φ τ ∉ Γ) → ‖φ 0‖ ≤ R →
  ∀ τ ∈ ball (0 : ℂ) (e / A), ‖φ τ‖ ≤ A
def poly_map {k : ℕ} (φ : E k → ℂ) (c v : E k) (j : ℕ) : ℂ := iteratedDeriv j (fun τ : ℂ => φ (c + τ • v)) 0 / j.factorial
def field_extension_lift_root_data : Prop := ∀ k, ∃ A ≥ (1 : ℝ), ∀ (φ : E k → ℂ) c (t : ℝ), 0 < t → AnalyticAt ℂ φ c → (∀ j, Continuous (poly_map φ c · j)) ∧
  (volume (ball (0 : E k) 1) ≤ 2 * volume {v ∈ ball (0 : E k) 1 | ∀ j ≥ 1, ‖poly_map φ c v j‖ ≤ t ^ j} → ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖poly_map φ c v j‖ ≤ (A * t) ^ j) ∧
  ((∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖poly_map φ c v j‖ ≤ t ^ j) → ∃ ψ, height_growth_analytic ψ c (1 / (2 * t)) ∧ ψ =ᶠ[𝓝 c] φ ∧ ∀ w ∈ ball c (1 / (2 * t)), ‖ψ w - φ c‖ ≤ 1)
def poly_bound_inductive {ι μ : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ)) (π : (ι → ℂ) → E k) (ψ : (ι → ℂ) → μ → ℂ) (t : ℝ) (x : ι → ℂ) : Prop := ∃ s, AnalyticAt ℂ s (π x) ∧ s (π x) = x ∧
  (∀ᶠ w in 𝓝 (π x), s w ∈ Z ∧ π (s w) = w) ∧ ∀ i, ∀ v ∈ ball (0 : E k) 1, ∀ j ≥ 1, ‖poly_map (fun w => ψ (s w) i) (π x) v j‖ ≤ t ^ j
def vanishing_of_t_entries {ι μ : Type} [Fintype ι] (q : μ → MvPolynomial ι ℂ) (b : MvPolynomial ι ℂ) (x : ι → ℂ) : μ → ℂ := (eval x b)⁻¹ • ev q x
def degree_bound_with_logarithmic_growth : Prop := inductive_property_on_zero_sets fun {ι _} k Z => ∃ c : ℕ, ∀ (m : ℕ) (μ : Type) [Fintype μ] (q : μ → _) b (φ : Fin k → μ), 1 ≤ m → (∀ i, (q i).totalDegree ≤ m) → b.totalDegree ≤ m →
  degree_embedding Z b → quadratic_fourier_condition (sqrt_2 Z b) (vanishing_of_t_entries (q ∘ φ) b) univ → ∃ (δ : _) (A : ℕ → (ι → ℂ) → ℝ), degree_embedding Z δ ∧ b ∣ δ ∧ δ.totalDegree ≤ c * m ∧ Monotone A ∧
    (∀ J, delta_integrality_condition (sqrt_2 Z δ) (A J) ∧ ∃ C : ℝ, ∀ x ∈ sqrt_2 Z δ, A J x ≤ c * m * to_finsupp_monomial_lemmas x + C) ∧ ∀ x ∈ sqrt_2 Z δ, ∀ t ≥ (1 : ℝ),
      (poly_bound_inductive Z (vanishing_of_t_entries (q ∘ φ) b) (fun x => Sum.elim x (vanishing_of_t_entries q b x)) t x → ∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t + 1) ∧
      ((∀ J, A J x ≤ 2 * Real.log ‖eval x δ‖ + Real.log t) → poly_bound_inductive Z (vanishing_of_t_entries (q ∘ φ) b) (fun x => Sum.elim x (vanishing_of_t_entries q b x)) t x)
def conjecture_derivation_axioms : Prop := inductive_property_on_zero_sets fun k Z => ∀ (μ : Type) [Fintype μ] [DecidableEq μ] (q : μ → _) b, (∀ x ∈ Z, eval x b ≠ 0) →
  (poly_size_bound Z fun _ : Fin k => to_finsupp_monomial_lemmas ∘ vanishing_of_t_entries q b) ≤ ∑ φ : Fin k ↪ μ, poly_size_bound Z fun i x => ‖vanishing_of_t_entries q b x (φ i)‖ ^ 2
def fiber_cardinality_measure_bound : Prop := ∀ (ι μ : Type) [Fintype ι] [Fintype μ] r p (o : ι), generator_map_coefficient_valuation_bounds r p o → ∀ (R : ℝ) (ε : ℝ≥0), 0 < ε → ∃ t ≥ (1 : ℝ), ∀ (m : ℕ) (q : μ → _) b (φ : Fin r → μ) N w,
  1 ≤ m → (∀ i, (q i).IsHomogeneous m) → b.IsHomogeneous m → finite_cover_structure p ⊥ (ev (Fin.cons b (q ∘ φ) : Fin (r + 1) → _)) N w → 0 < N →
  (∀ x ∈ zero_set_of_ideal p, eval x b = 0 → ev (q ∘ φ) x = 0 → x = 0) → quadratic_fourier_condition (sqrt_2 (fin_prod_equiv_pair p o) b) (vanishing_of_t_entries (q ∘ φ) b) univ ∧
    (∀ᵐ c, m * {x ∈ sqrt_2 (fin_prod_equiv_pair p o) b | vanishing_of_t_entries (q ∘ φ) b x = c}.encard = N) ∧ m * ∫⁻ c, ({x ∈ sqrt_2 (fin_prod_equiv_pair p o) b | vanishing_of_t_entries (q ∘ φ) b x = c ∧ ‖x‖ ≤ R ∧ ‖vanishing_of_t_entries q b x‖ ≤ R ∧
      ¬ poly_bound_inductive (fin_prod_equiv_pair p o) (vanishing_of_t_entries (q ∘ φ) b) (fun x => Sum.elim x (vanishing_of_t_entries q b x)) t x}.encard : ℝ≥0∞) ≤ ε * N
def main_implication_chain_measure_on_varieties : Prop := gaussian_kernel_properties → canonical_measure_existence_and_properties → function_properties_suite → main_inductive_statement_measure_on_varieties → good_function_class → measure_comparison_property → integral_monotonicity_measure_on_varieties → lie_algebra_padic_definitions → integral_change_of_variables_measure_on_varieties → antitone_cone_extension → good_function_composition → linear_equivalence_existence → field_extension_lift_root_data → degree_bound_with_logarithmic_growth → conjecture_derivation_axioms → fiber_cardinality_measure_bound → triple_interaction_limit

def is_good_uniformization : Prop := ∀ (S : graded_system ℂ) G o, graded_submodule_family S G → X o ∉ S.I → MeasurePreserving (fin_succ_is_type_fn S o 1) (sigma_fst_U S G o (S.n - 1) S.I) (sigma_fst_U S G o (S.n - 1) S.I) ∧
  IsProbabilityMeasure (sigma_fst_U S G o (S.n - 1) S.I) ∧ ∀ N e, analytic_growth_bounds_2.bounded_by_m.iteration_data S N e → N = S.d ^ S.n
def polynomial_approximation_with_nonvanishing : Prop := analytic_growth_bounds_2.bounded_by_m.induction_on_iteration_data fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, analytic_growth_bounds_2.bounded_by_m.auxiliary_sequence_data S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∃ b, ∀ i,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), N ^ i ≤ 2 * m ∧ analytic_growth_bounds_2.bounded_by_m.local_section_family S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32), S.primrec_fst_of_tuple^[i] (σ j z) = s z ∧
    ∀ k ≤ i, eval (S.primrec_fst_of_tuple^[k] (σ j z)) P ≠ 0 ∧ (k + b ≤ i → ‖S.primrec_fst_of_tuple^[k] (σ j z) - S.primrec_fst_of_tuple^[k] (σ j a)‖ ≤ ε)

end analytic_box_measure_dynamics.Z
