import Proofs.height_growth_bounded
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds (sieve_parameter_conditions)

section
variable (D : flatness_data)
abbrev universal_polynomial := vec_2 D.n ℝ → ℂ
def fin_prod_equiv_pair (g : sq_matrix D.n ℝ) (k : ℕ) (f : universal_polynomial D) : universal_polynomial D := fun y => f (g *ᵥ y) / D.twisted_determinant (g.map ofReal) y ^ k
def section_inr_sum_embedding (k : ℕ) (x : vec_2 D.n ℝ) (f : universal_polynomial D) : universal_polynomial D := fun y =>
  deriv (fun t : ℝ => fin_prod_equiv_pair D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def cons_derivations (k : ℕ) (w : List (vec_2 D.n ℂ)) (f : universal_polynomial D) : universal_polynomial D :=
  w.foldr (fun x f y => section_inr_sum_embedding D k (re ∘ x) f y + I * section_inr_sum_embedding D k (im ∘ x) f y) f
def eventually_differentiable (f : universal_polynomial D) (y : vec_2 D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure galois_descent_data_galois_descent_framework where
  σ : ℂ ≃+* ℂ
  y : vec_2 D.n ℝ
  y' : vec_2 D.n ℝ
  h : sq_matrix D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.is_good_transform D h ∧ s ≠ 0 ∧ D.prime_subgroup y' * h * (D.prime_subgroup y).map σ = h * (D.prime_subgroup y).map σ
def degree_bound_transfer (g : sq_matrix D.n ℚ) : Prop := D.structure_sigma_decomposition_and_lattice D g ∧ ∀ x, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0) → g *ᵥ x = x
def finite_gen_and_algebraic_trivial (k : ℕ) (f : universal_polynomial D) : Prop := f ∈ D.tempered_analytic_functions ∧ ((fun γ (y : D.X) => height_growth_analytic.fin_prod_equiv_pair D γ k f y) '' D.tag_of 3).Finite
def idempotent_projection (e : sq_matrix D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
def analytic_chart_data_structure (α : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) (x : vec_2 D.n ℚ) : Prop := degree_bound_transfer D α ∧ D.trivial_ad_span_condition y ∧ rational_to_real_matrix α *ᵥ y = y ∧ x ∈ D.minimal_sub_object y ∧
  Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x}
def ideal_dimension_formula : Submonoid (sq_matrix D.n ℚ) := Submonoid.closure {α | ∃ y x, analytic_chart_data_structure D α y x}
variable {D}
def galois_descent_data_galois_descent_framework.J (c : galois_descent_data_galois_descent_framework D) (k : ℕ) (f f' : universal_polynomial D) : Prop := eventually_differentiable D f c.y ∧ eventually_differentiable D f' c.y' ∧ ∀ w : List (vec_2 D.n ℚ),
  c.σ (cons_derivations D k (w.map fun x => aeval_comp_C_eq_algebraMap (int_to_rat_coe x)) f c.y) = c.s ^ k * cons_derivations D k (w.map fun x => c.h *ᵥ aeval_comp_C_eq_algebraMap (int_to_rat_coe x)) f' c.y'
def galois_descent_data_galois_descent_framework.pointwise_equivariance (c : galois_descent_data_galois_descent_framework D) {κ : Type} (k : ℕ) (θ θ' : vec_2 D.n ℝ → κ → ℂ) : Prop := ∀ i, c.J k (θ · i) (θ' · i)
def indexing_structure (M k : ℕ) {r : ℕ} (θ : vec_2 D.n ℝ → Fin r → ℂ) : Prop := (∃ 𝒯, D.Base M θ 𝒯 ∧ ∀ T ∈ 𝒯, T.card = 1) ∧
   0 < k ∧ (∀ i, D.tangent_space_structure M k (θ · i)) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∀ j f, D.tangent_space_structure M (k * j) f →
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
end
def galois_topology_filter : Filter (ℂ ≃+* ℂ) := 𝓟 {σ | ∀ z, IsAlgebraic ℚ z → σ z = z} ⊓ ⨅ z, comap (fun σ => σ z) (𝓝 z)
def is_pull_family (P : ∀ {D : flatness_data} (_ : ℕ) {r : ℕ}, (vec_2 D.n ℝ → Fin r → ℂ) → Prop) : Prop := ∀ (D : flatness_data) k r θ, indexing_structure (D := D) 3 k θ → @P D k r θ

def chart_data_axioms : Prop := ∀ (D : flatness_data) (c : galois_descent_data_galois_descent_framework D), (∀ k f f' f'', c.J k f f' → (c.J k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'')) ∧
  (∀ k l f f' g g' a, c.J k f f' → c.J l g g' → c.J (k + l) (f * g) (f' * g') ∧ (k = l → c.J k (a • f + g) (c.σ a • f' + g'))) ∧
  c.J 0 1 1 ∧ (∃ d : galois_descent_data_galois_descent_framework D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ ∀ k f f', c.J k f f' ↔ d.J k f' f) ∧
  (∀ d : galois_descent_data_galois_descent_framework D, d.y = c.y' → ∃ e : galois_descent_data_galois_descent_framework D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    ∀ k f f' f'', c.J k f f' → d.J k f' f'' → e.J k f f'') ∧ ∀ g, height_growth_analytic.uniformly_expressible_family D g → ∃ d : galois_descent_data_galois_descent_framework D, d.σ = .refl ℂ ∧ d.y = c.y ∧
    d.y' = g *ᵥ c.y ∧ d.h = g.map ofReal ∧ ∀ k f, eventually_differentiable D f d.y' → d.J k (fin_prod_equiv_pair D g k f) f
def existence_of_special_jets : Prop := ∀ (D : flatness_data) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, indexing_structure (D := D) M (k * j) (r := r) θ
def eventually_periodic_derivation_conductor_valuation : Prop := ∀ D : flatness_data, ∃ e, idempotent_projection D e ∧ (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ g, height_growth_analytic.uniformly_expressible_family D g → g * e = e * g) ∧
  ∀ U, D.stewart_theorem_identity U D.y₀ → D.shifted_set U D.y₀ = D.X → (∀ x ∈ U, e *ᵥ int_to_rat_coe x = 0 → x = 0) ∧
    ∀ a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) → e * a = 0
def preconnected_orbit_closure : Prop := ∀ (D : flatness_data) y, D.trivial_ad_span_condition y → (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ T ≤ ideal_dimension_formula D, (∀ g ∈ T, g⁻¹ ∈ T ∧ rational_to_real_matrix g *ᵥ y = y) ∧
  IsPreconnected (closure (rational_to_real_matrix '' (T : Set (sq_matrix D.n ℚ)))) ∧
  (∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (rational_to_real_matrix '' (T : Set (sq_matrix D.n ℚ)))) ∧
  ∀ V < D.minimal_sub_object y, ∀ O ∈ 𝓝 (1 : sq_matrix D.n ℝ), ∃ α ∈ T, ∃ x ∉ V, analytic_chart_data_structure D α y x ∧ rational_to_real_matrix α ∈ O
def normal_subgroup_with_representation_property : Prop := ∀ D : flatness_data, ∃ H ≤ ideal_dimension_formula D, (∀ g ∈ H, g⁻¹ ∈ H ∧ ∀ a, degree_bound_transfer D a → a * g * a⁻¹ ∈ H) ∧
  (∀ y ∈ D.X, ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (rational_to_real_matrix '' H)) ∧
  (∀ y, D.trivial_ad_span_condition y → ∀ V < D.minimal_sub_object y, ∀ O ∈ 𝓝 (1 : sq_matrix D.n ℝ), ∃ α ∈ H, ∃ x ∉ V, analytic_chart_data_structure D α y x ∧ rational_to_real_matrix α ∈ O) ∧
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (f : H →* A), ∀ O ∈ 𝓝 (1 : sq_matrix D.n ℝ),
    Set.range f ⊆ Submodule.span K (f '' {g | rational_to_real_matrix g.1 ∈ O})
def unique_fixed_point_nearby : Prop := ∀ (D : flatness_data), ∀ c ∈ D.X, ∀ t : ℝ, exp (t * I) ≠ 1 → ∃ O ∈ 𝓝[D.X] c, ∀ O' ∈ 𝓝[D.X] c,
  ∀ᶠ g in 𝓝 (NormedSpace.exp (ad D.L ℝ (t • c))), N.is_good_transform D g → ∃ p ∈ O', g *ᵥ p = p ∧ ∀ q ∈ O, g *ᵥ q = q → q = p
def graded_finite_generation : Prop := ∀ (D : flatness_data) M, 0 < M → (D.tag_of M).FG
def steinberg_definition : Prop := ∀ n (γ : gl_int n) d, 0 < d → analytic_group_data 3 γ.1 1 → int_vec_to_rat γ ∈ Algebra.adjoin ℚ {int_vec_to_rat γ ^ d}
def commutant_extension_with_group_action : Prop := ∀ (D : flatness_data) e (c : galois_descent_data_galois_descent_framework D) (Γ : Subgroup (gl_int D.n)), idempotent_projection D e → c.σ = .refl ℂ →
  c.h * e.map ofReal = e.map ofReal * c.h → Γ.relIndex (D.tag_of 3) ≠ 0 →
  (∀ γ ∈ Γ ⊓ D.tag_of 3, ∃ β ∈ D.tag_of 3, e.map ofReal * height_growth_analytic.integer_matrix_cocycle D γ * c.h = e.map ofReal * c.h * height_growth_analytic.integer_matrix_cocycle D β) →
  ∃ a, degree_bound_transfer D a ∧ (e * rational_to_real_matrix a).map ofReal = e.map ofReal * c.h ∧ rational_to_real_matrix a *ᵥ c.y = c.y'
def transcendence_rank_axioms : Prop := is_pull_family fun {D} k {r} θ => ∀ j f, (finite_gen_and_algebraic_trivial D (k * j) f → ∀ g, degree_bound_transfer D g → finite_gen_and_algebraic_trivial D (k * j) (fin_prod_equiv_pair D (rational_to_real_matrix g) (k * j) f)) ∧
  (finite_gen_and_algebraic_trivial D (k * j) f ↔ (∀ y ∈ D.X, eventually_differentiable D f y) ∧ ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin r) ℂ),
    (∀ i, (P i).IsHomogeneous (j * (d - i))) ∧ ∀ y ∈ D.X, f y ^ d + ∑ i, MvPolynomial.eval (θ y) (P i) * f y ^ (i : ℕ) = 0) ∧
  ∀ Γ ≤ D.tag_of 3, Γ.relIndex (D.tag_of 3) ≠ 0 → ∀ y ∈ D.X, ∃ j f, f ∈ D.tempered_analytic_functions ∧ ∀ γ ∈ D.tag_of 3,
    (γ ∈ Γ → ∀ x ∈ D.X, height_growth_analytic.fin_prod_equiv_pair D γ (k * j) f x = f x) ∧ (height_growth_analytic.fin_prod_equiv_pair D γ (k * j) f y = f y → γ ∈ Γ)
def hypothesis_b_height_bound_dynamical_systems : Prop := is_pull_family fun {D} k {_} θ => ∀ c : galois_descent_data_galois_descent_framework D, (∀ j f, finite_gen_and_algebraic_trivial D (k * j) f → ∃ f', c.J (k * j) f f') ∧
  ∀ θ', c.pointwise_equivariance k θ θ' → ∀ᶠ x in 𝓝[D.X] c.y', ∃ d : galois_descent_data_galois_descent_framework D, d.σ = c.σ ∧ d.y' = x ∧ (c.σ = .refl ℂ → d.h = c.h) ∧ d.pointwise_equivariance k θ θ'
def jet_uniqueness_up_to_twist : Prop := is_pull_family fun {D} k {_} θ => ∀ e (c d : galois_descent_data_galois_descent_framework D) θ', idempotent_projection D e → (∀ i j, c.σ (e i j) = e i j) → c.pointwise_equivariance k θ θ' →
  c.h * e.map ofReal = e.map ofReal * c.h ∧ (d.σ = c.σ → d.y' = c.y' → d.pointwise_equivariance k θ θ' → ∃ β ∈ D.tag_of 3, d.y = H_det_one β c.y ∧
    c.h * e.map ofReal = d.h * height_growth_analytic.integer_matrix_cocycle D β * e.map ofReal ∧ ∀ j f f', d.J (k * j) f f' ↔ c.J (k * j) (height_growth_analytic.fin_prod_equiv_pair D β (k * j) f) f')
def jet_patch_extension : Prop := is_pull_family fun {D} k {_} θ => ∀ (c : galois_descent_data_galois_descent_framework D) θ' (S : Set (vec_2 D.n ℝ)) (ι : Type) [Fintype ι] j (f : vec_2 D.n ℝ → ι → ℂ),
  (∀ x ∈ S, S ∈ 𝓝[D.X] x ∧ ∃ d : galois_descent_data_galois_descent_framework D, d.σ = c.σ ∧ d.y' = x ∧ d.pointwise_equivariance k θ θ') → ContractibleSpace S → c.y' ∈ S → c.pointwise_equivariance k θ θ' →
  (∀ i, finite_gen_and_algebraic_trivial D (k * j) (f · i)) → ∃ f', c.pointwise_equivariance (k * j) f f' ∧ ∀ x ∈ S, ∃ d : galois_descent_data_galois_descent_framework D, d.σ = c.σ ∧ d.y' = x ∧ d.pointwise_equivariance k θ θ' ∧ d.pointwise_equivariance (k * j) f f'
def derivative_integral_vanishing : Prop := is_pull_family fun {D} k {_} θ => ∀ p, D.trivial_ad_span_condition p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] j (f : vec_2 D.n ℝ → ι → ℂ)
  (𝒢 : Set (sq_matrix D.n ℚ)), (∀ i, finite_gen_and_algebraic_trivial D (k * j) (f · i)) → 𝒢.Finite → (∀ g ∈ 𝒢, degree_bound_transfer D g ∧ rational_to_real_matrix g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite → (∀ q ∈ Q, D.trivial_ad_span_condition q) →
  ∀ᶠ σ in galois_topology_filter, ∃ (c : galois_descent_data_galois_descent_framework D) (θ' : _) (f' : _), c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.pointwise_equivariance k θ θ' ∧ c.pointwise_equivariance (k * j) f f' ∧
    (∀ x ∈ U, ∃ d : galois_descent_data_galois_descent_framework D, d.σ = σ ∧ d.y' = x ∧ (x ∈ Q → d.y = x) ∧ d.pointwise_equivariance k θ θ' ∧ d.pointwise_equivariance (k * j) f f') ∧
    ∀ g ∈ 𝒢, ∀ i, c.J (k * j) (fin_prod_equiv_pair D (rational_to_real_matrix g) (k * j) (f · i)) (fin_prod_equiv_pair D (rational_to_real_matrix g) (k * j) (f' · i))
def trace_ball (D : flatness_data) (c : vec_2 D.n ℝ) (r : ℝ) : Set (vec_2 D.n ℝ) := {y ∈ D.X | ((D.real_quadratic_operator c)⁻¹ * D.real_quadratic_operator y).trace < r}
def contractible_trace_balls_covering : Prop := ∀ (D : flatness_data), ∀ c ∈ D.X, (∀ r, D.n < r → ContractibleSpace (trace_ball D c r)) ∧ ContractibleSpace D.X ∧
  (∀ c' ∈ D.X, ∀ r, IsPreconnected (trace_ball D c r ∩ trace_ball D c' r)) ∧ ∀ U ∈ 𝓝[D.X] c, ∃ r₀ l : ℝ, D.n < r₀ ∧ 1 < l ∧ trace_ball D c r₀ ⊆ U ∧
    ∃ 𝒜 : Set (sq_matrix D.n ℚ), 𝒜.Finite ∧ 1 ∈ 𝒜 ∧ (∀ a ∈ 𝒜, degree_bound_transfer D a ∧ rational_to_real_matrix a *ᵥ c ∈ trace_ball D c r₀) ∧
      ∀ r ≥ r₀, trace_ball D c (l * r) ⊆ ⋃ a ∈ 𝒜, (rational_to_real_matrix a).mulVec '' trace_ball D c r
def field_extension_lift_root_data : Prop := is_pull_family fun {D} k {_} _ => ∀ M j r η, 0 < M → 3 ∣ M → indexing_structure (D := D) M (k * j) (r := r) η →
  ∀ Q : Set (vec_2 D.n ℝ), Q.Finite → (∀ q ∈ Q, D.trivial_ad_span_condition q) → ∀ᶠ σ in galois_topology_filter, ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x ∈ D.X, ∃ c : galois_descent_data_galois_descent_framework D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ c.pointwise_equivariance (k * j) η fun y => A *ᵥ η y
def fixed_field_is_algebraic : Prop := ∀ z : ℂ, (∀ᶠ σ in galois_topology_filter, σ z = z) → IsAlgebraic ℚ z
def polynomial_data_structure {D : flatness_data} {r : ℕ} (θ : vec_2 D.n ℝ → Fin r → ℂ) : Prop := ∀ y, D.trivial_ad_span_condition y → ∀ i j, IsAlgebraic ℚ (θ y i / θ y j)
def bounded_set_by_valuation : Prop := ∀ (D : flatness_data) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, indexing_structure (D := D) M (k * j) (r := r) θ ∧ polynomial_data_structure θ
def isogeny_relation_ideal : Prop := is_pull_family fun {D} k {_} θ => polynomial_data_structure θ → ∀ N j r' η, 0 < N → 3 ∣ N → indexing_structure (D := D) N (k * j) (r := r') η → polynomial_data_structure η →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ y ∈ D.X, ∃ (c : galois_descent_data_galois_descent_framework D) (t : ℂ), c.σ = σ ∧ c.y = y ∧ c.pointwise_equivariance k θ θ ∧
    ∀ γ ∈ D.tag_of 3, ∀ i, c.J (k * j) (height_growth_analytic.fin_prod_equiv_pair D γ (k * j) (η · i)) (t • height_growth_analytic.fin_prod_equiv_pair D γ (k * j) (η · i))
structure compatible_norm_map_structure (D : flatness_data) (e : sq_matrix D.n ℝ) (ν : ℕ → sq_matrix D.n ℚ → sq_matrix D.n ℚ) : Prop where
  mem : ∀ N g, degree_bound_transfer D g → degree_bound_transfer D (ν N g) ∧ ∀ N', 0 < N' → 3 ∣ N → N ∣ N' → ∃ β ∈ D.tag_of N, ν N' g = int_vec_to_rat β * ν N g
  mul : ∀ N g g', 0 < N → 3 ∣ N → degree_bound_transfer D g → degree_bound_transfer D g' → ∃ N', 0 < N' ∧ N ∣ N' ∧ ∀ N'', 0 < N'' → N' ∣ N'' →
    ∃ β ∈ D.tag_of N, ν N (g * g') = int_vec_to_rat β * ν N g * ν N'' g'
  int : ∀ N, 0 < N → 3 ∣ N → ∀ γ ∈ D.tag_of 3, (∃ β ∈ D.tag_of 3, ν N (int_vec_to_rat γ) = int_vec_to_rat β) ∧
    ∃ β ∈ D.tag_of 3, ∃ β' ∈ D.tag_of N, ν N (int_vec_to_rat β) = int_vec_to_rat (β' * γ)
  cross_rel : ∀ δ, ∀ p ∈ D.X, degree_bound_transfer D δ → rational_to_real_matrix δ *ᵥ p = p → ∃ δ' h, degree_bound_transfer D δ' ∧ N.is_good_transform D h ∧ h * e.map ofReal = e.map ofReal * h ∧
    (e * rational_to_real_matrix δ').map ofReal * h = h * (e * rational_to_real_matrix δ).map ofReal ∧ ∀ N, 0 < N → 3 ∣ N → ∃ κ ∈ D.tag_of 3, ∃ β ∈ D.tag_of N,
      ν N δ = int_vec_to_rat (β * κ) * δ' * int_vec_to_rat κ⁻¹
def tensor_extension_with_matrix_compatibility : Prop := is_pull_family fun {D} k {_} θ => ∀ e (c : galois_descent_data_galois_descent_framework D), idempotent_projection D e → (∀ i j, c.σ (e i j) = e i j) → c.pointwise_equivariance k θ θ →
  (∀ y ∈ D.X, (∃ d : galois_descent_data_galois_descent_framework D, d.σ = c.σ ∧ d.y = y ∧ d.pointwise_equivariance k θ θ) ∧ ∃ d : galois_descent_data_galois_descent_framework D, d.σ = c.σ ∧ d.y' = y ∧ d.pointwise_equivariance k θ θ) →
  ∃ ν, compatible_norm_map_structure D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → degree_bound_transfer D g → finite_gen_and_algebraic_trivial D (k * j) f → D.tangent_space_structure N (k * j) f' → c.J (k * j) f f' →
    c.J (k * j) (fin_prod_equiv_pair D (rational_to_real_matrix g) (k * j) f) (fin_prod_equiv_pair D (rational_to_real_matrix (ν N g)) (k * j) f')
def integral_extension_automorphism : Prop := ∀ (D : flatness_data) e, idempotent_projection D e → ∃ N₀, 0 < N₀ ∧ ∀ M ν, 0 < M → 3 ∣ M → compatible_norm_map_structure D e ν →
  (∀ γ ∈ D.tag_of 3, ∃ β ∈ D.tag_of (N₀ * M), ν (N₀ * M) (int_vec_to_rat γ) = int_vec_to_rat (β * γ)) → ∃ u : ℕ → sq_matrix D.n ℤ, analytic_group_data M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → analytic_group_data N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, analytic_group_data N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (mv_poly_zero_coeff a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : sq_matrix D.n ℤ, analytic_group_data N (v * u N) 1) ∧
      ∀ γ ∈ D.tag_of 3, ∀ β : gl_int D.n, 3 ∣ N → ν N (int_vec_to_rat γ) = int_vec_to_rat β → analytic_group_data N (u N * γ.1) (β.1 * u N)
def main_theorem_hypotheses_galois_descent_framework : Prop := F.theta_abelian_variety_heights → F.main_rank_bound → proper_valuation_subring → chart_data_axioms → eventually_periodic_derivation_conductor_valuation → transcendence_rank_axioms → jet_uniqueness_up_to_twist → jet_patch_extension → contractible_trace_balls_covering → bounded_set_by_valuation → isogeny_relation_ideal → tensor_extension_with_matrix_compatibility → integral_extension_automorphism →
  ∀ D : flatness_data, Nonempty D.galois_descent_data_approximation_admissibility

end almost_complex_lattice_automorphic.galois_descent_framework
