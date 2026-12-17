import Proofs.height_growth_bounded
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

section
variable (D : data_bundle_almost_complex_lattice_automorphic)
abbrev function_fin_to_complex := vec_2 D.n ℝ → ℂ
def fiber_set_bounded_dependence_structure (g : sq_matrix D.n ℝ) (k : ℕ) (f : function_fin_to_complex D) : function_fin_to_complex D := fun y => f (g *ᵥ y) / D.twisted_determinant (g.map ofReal) y ^ k
def lifted_derivation_apply (k : ℕ) (x : vec_2 D.n ℝ) (f : function_fin_to_complex D) : function_fin_to_complex D := fun y =>
  deriv (fun t : ℝ => fiber_set_bounded_dependence_structure D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def cons_vector (k : ℕ) (w : List (vec_2 D.n ℂ)) (f : function_fin_to_complex D) : function_fin_to_complex D :=
  w.foldr (fun x f y => lifted_derivation_apply D k (re ∘ x) f y + I * lifted_derivation_apply D k (im ∘ x) f y) f
def analytic_at_point_galois_descent_framework (f : function_fin_to_complex D) (y : vec_2 D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure compatible_data where
  σ : ℂ ≃+* ℂ
  y : vec_2 D.n ℝ
  y' : vec_2 D.n ℝ
  h : sq_matrix D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.is_good_transform D h ∧ s ≠ 0 ∧ D.filter_add_step y' * h * (D.filter_add_step y).map σ = h * (D.filter_add_step y).map σ
def degree_bound_transfer (g : sq_matrix D.n ℚ) : Prop := D.matroid_isomorphism D g ∧ ∀ x, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0) → g *ᵥ x = x
def finite_generation_bound (k : ℕ) (f : function_fin_to_complex D) : Prop := f ∈ D.tempered_analytic_functions ∧ ((fun γ (y : D.X) => matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f y) '' D.tag_of 3).Finite
def idempotent_projection (e : sq_matrix D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
def bounded_by_iterated (α : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) (x : vec_2 D.n ℚ) : Prop := degree_bound_transfer D α ∧ D.matrix_entrywise_bounded_analytic y ∧ map_to_real_x α *ᵥ y = y ∧ x ∈ D.minimal_sub_object y ∧
  Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x}
def h_main_conjunction : Submonoid (sq_matrix D.n ℚ) := Submonoid.closure {α | ∃ y x, bounded_by_iterated D α y x}
variable {D}
def compatible_data.J (c : compatible_data D) (k : ℕ) (f f' : function_fin_to_complex D) : Prop := analytic_at_point_galois_descent_framework D f c.y ∧ analytic_at_point_galois_descent_framework D f' c.y' ∧ ∀ w : List (vec_2 D.n ℚ),
  c.σ (cons_vector D k (w.map fun x => unit_conjugate (int_to_rat_coe x)) f c.y) = c.s ^ k * cons_vector D k (w.map fun x => c.h *ᵥ unit_conjugate (int_to_rat_coe x)) f' c.y'
def compatible_data.flat_up_to_order (c : compatible_data D) {κ : Type} (k : ℕ) (θ θ' : vec_2 D.n ℝ → κ → ℂ) : Prop := ∀ i, c.J k (θ · i) (θ' · i)
def cartan_matrix_condition (M k : ℕ) {r : ℕ} (θ : vec_2 D.n ℝ → Fin r → ℂ) : Prop := (∃ 𝒯, D.Base M θ 𝒯 ∧ ∀ T ∈ 𝒯, T.card = 1) ∧
   0 < k ∧ (∀ i, D.symplectic_change_of_basis M k (θ · i)) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∀ j f, D.symplectic_change_of_basis M (k * j) f →
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
end
def fiber_norm_scaling : Filter (ℂ ≃+* ℂ) := 𝓟 {σ | ∀ z, IsAlgebraic ℚ z → σ z = z} ⊓ ⨅ z, comap (fun σ => σ z) (𝓝 z)
def is_pull_family (P : ∀ {D : data_bundle_almost_complex_lattice_automorphic} (_ : ℕ) {r : ℕ}, (vec_2 D.n ℝ → Fin r → ℂ) → Prop) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) k r θ, cartan_matrix_condition (D := D) 3 k θ → @P D k r θ

def chart_data_axioms : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : compatible_data D), (∀ k f f' f'', c.J k f f' → (c.J k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'')) ∧
  (∀ k l f f' g g' a, c.J k f f' → c.J l g g' → c.J (k + l) (f * g) (f' * g') ∧ (k = l → c.J k (a • f + g) (c.σ a • f' + g'))) ∧
  c.J 0 1 1 ∧ (∃ d : compatible_data D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ ∀ k f f', c.J k f f' ↔ d.J k f' f) ∧
  (∀ d : compatible_data D, d.y = c.y' → ∃ e : compatible_data D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    ∀ k f f' f'', c.J k f f' → d.J k f' f'' → e.J k f f'') ∧ ∀ g, matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D g → ∃ d : compatible_data D, d.σ = .refl ℂ ∧ d.y = c.y ∧
    d.y' = g *ᵥ c.y ∧ d.h = g.map ofReal ∧ ∀ k f, analytic_at_point_galois_descent_framework D f d.y' → d.J k (fiber_set_bounded_dependence_structure D g k f) f
def existence_of_special_jets : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, cartan_matrix_condition (D := D) M (k * j) (r := r) θ
def schwarz_vanishing_approximation : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ e, idempotent_projection D e ∧ (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ g, matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D g → g * e = e * g) ∧
  ∀ U, D.stewart_theorem_identity U D.y₀ → D.shifted_set U D.y₀ = D.X → (∀ x ∈ U, e *ᵥ int_to_rat_coe x = 0 → x = 0) ∧
    ∀ a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) → e * a = 0
def preconnected_orbit_closure : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y, D.matrix_entrywise_bounded_analytic y → (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ T ≤ h_main_conjunction D, (∀ g ∈ T, g⁻¹ ∈ T ∧ map_to_real_x g *ᵥ y = y) ∧
  IsPreconnected (closure (map_to_real_x '' (T : Set (sq_matrix D.n ℚ)))) ∧
  (∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (map_to_real_x '' (T : Set (sq_matrix D.n ℚ)))) ∧
  ∀ V < D.minimal_sub_object y, ∀ O ∈ 𝓝 (1 : sq_matrix D.n ℝ), ∃ α ∈ T, ∃ x ∉ V, bounded_by_iterated D α y x ∧ map_to_real_x α ∈ O
def hypothesis_pairwise : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ H ≤ h_main_conjunction D, (∀ g ∈ H, g⁻¹ ∈ H ∧ ∀ a, degree_bound_transfer D a → a * g * a⁻¹ ∈ H) ∧
  (∀ y ∈ D.X, ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (map_to_real_x '' H)) ∧
  (∀ y, D.matrix_entrywise_bounded_analytic y → ∀ V < D.minimal_sub_object y, ∀ O ∈ 𝓝 (1 : sq_matrix D.n ℝ), ∃ α ∈ H, ∃ x ∉ V, bounded_by_iterated D α y x ∧ map_to_real_x α ∈ O) ∧
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (f : H →* A), ∀ O ∈ 𝓝 (1 : sq_matrix D.n ℝ),
    Set.range f ⊆ Submodule.span K (f '' {g | map_to_real_x g.1 ∈ O})
def unique_fixed_point_nearby : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ c ∈ D.X, ∀ t : ℝ, exp (t * I) ≠ 1 → ∃ O ∈ 𝓝[D.X] c, ∀ O' ∈ 𝓝[D.X] c,
  ∀ᶠ g in 𝓝 (NormedSpace.exp (ad D.L ℝ (t • c))), N.is_good_transform D g → ∃ p ∈ O', g *ᵥ p = p ∧ ∀ q ∈ O, g *ᵥ q = q → q = p
def graded_finite_generation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M, 0 < M → (D.tag_of M).FG
def adjoin_power_membership : Prop := ∀ n (γ : gl_int n) d, 0 < d → congruent_mod_n 3 γ.1 1 → int_vec_to_rat γ ∈ Algebra.adjoin ℚ {int_vec_to_rat γ ^ d}
def commutant_extension_with_group_action : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) e (c : compatible_data D) (Γ : Subgroup (gl_int D.n)), idempotent_projection D e → c.σ = .refl ℂ →
  c.h * e.map ofReal = e.map ofReal * c.h → Γ.relIndex (D.tag_of 3) ≠ 0 →
  (∀ γ ∈ Γ ⊓ D.tag_of 3, ∃ β ∈ D.tag_of 3, e.map ofReal * matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ * c.h = e.map ofReal * c.h * matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D β) →
  ∃ a, degree_bound_transfer D a ∧ (e * map_to_real_x a).map ofReal = e.map ofReal * c.h ∧ map_to_real_x a *ᵥ c.y = c.y'
def vanishing_limit_property : Prop := is_pull_family fun {D} k {r} θ => ∀ j f, (finite_generation_bound D (k * j) f → ∀ g, degree_bound_transfer D g → finite_generation_bound D (k * j) (fiber_set_bounded_dependence_structure D (map_to_real_x g) (k * j) f)) ∧
  (finite_generation_bound D (k * j) f ↔ (∀ y ∈ D.X, analytic_at_point_galois_descent_framework D f y) ∧ ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin r) ℂ),
    (∀ i, (P i).IsHomogeneous (j * (d - i))) ∧ ∀ y ∈ D.X, f y ^ d + ∑ i, MvPolynomial.eval (θ y) (P i) * f y ^ (i : ℕ) = 0) ∧
  ∀ Γ ≤ D.tag_of 3, Γ.relIndex (D.tag_of 3) ≠ 0 → ∀ y ∈ D.X, ∃ j f, f ∈ D.tempered_analytic_functions ∧ ∀ γ ∈ D.tag_of 3,
    (γ ∈ Γ → ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) f x = f x) ∧ (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) f y = f y → γ ∈ Γ)
def jet_extension_local : Prop := is_pull_family fun {D} k {_} θ => ∀ c : compatible_data D, (∀ j f, finite_generation_bound D (k * j) f → ∃ f', c.J (k * j) f f') ∧
  ∀ θ', c.flat_up_to_order k θ θ' → ∀ᶠ x in 𝓝[D.X] c.y', ∃ d : compatible_data D, d.σ = c.σ ∧ d.y' = x ∧ (c.σ = .refl ℂ → d.h = c.h) ∧ d.flat_up_to_order k θ θ'
def jet_uniqueness_up_to_twist : Prop := is_pull_family fun {D} k {_} θ => ∀ e (c d : compatible_data D) θ', idempotent_projection D e → (∀ i j, c.σ (e i j) = e i j) → c.flat_up_to_order k θ θ' →
  c.h * e.map ofReal = e.map ofReal * c.h ∧ (d.σ = c.σ → d.y' = c.y' → d.flat_up_to_order k θ θ' → ∃ β ∈ D.tag_of 3, d.y = multiplicative_action_instance β c.y ∧
    c.h * e.map ofReal = d.h * matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D β * e.map ofReal ∧ ∀ j f f', d.J (k * j) f f' ↔ c.J (k * j) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (k * j) f) f')
def jet_patch_extension : Prop := is_pull_family fun {D} k {_} θ => ∀ (c : compatible_data D) θ' (S : Set (vec_2 D.n ℝ)) (ι : Type) [Fintype ι] j (f : vec_2 D.n ℝ → ι → ℂ),
  (∀ x ∈ S, S ∈ 𝓝[D.X] x ∧ ∃ d : compatible_data D, d.σ = c.σ ∧ d.y' = x ∧ d.flat_up_to_order k θ θ') → ContractibleSpace S → c.y' ∈ S → c.flat_up_to_order k θ θ' →
  (∀ i, finite_generation_bound D (k * j) (f · i)) → ∃ f', c.flat_up_to_order (k * j) f f' ∧ ∀ x ∈ S, ∃ d : compatible_data D, d.σ = c.σ ∧ d.y' = x ∧ d.flat_up_to_order k θ θ' ∧ d.flat_up_to_order (k * j) f f'
def idempotent_existence_proposition : Prop := is_pull_family fun {D} k {_} θ => ∀ p, D.matrix_entrywise_bounded_analytic p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] j (f : vec_2 D.n ℝ → ι → ℂ)
  (𝒢 : Set (sq_matrix D.n ℚ)), (∀ i, finite_generation_bound D (k * j) (f · i)) → 𝒢.Finite → (∀ g ∈ 𝒢, degree_bound_transfer D g ∧ map_to_real_x g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite → (∀ q ∈ Q, D.matrix_entrywise_bounded_analytic q) →
  ∀ᶠ σ in fiber_norm_scaling, ∃ (c : compatible_data D) (θ' : _) (f' : _), c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.flat_up_to_order k θ θ' ∧ c.flat_up_to_order (k * j) f f' ∧
    (∀ x ∈ U, ∃ d : compatible_data D, d.σ = σ ∧ d.y' = x ∧ (x ∈ Q → d.y = x) ∧ d.flat_up_to_order k θ θ' ∧ d.flat_up_to_order (k * j) f f') ∧
    ∀ g ∈ 𝒢, ∀ i, c.J (k * j) (fiber_set_bounded_dependence_structure D (map_to_real_x g) (k * j) (f · i)) (fiber_set_bounded_dependence_structure D (map_to_real_x g) (k * j) (f' · i))
def reindex_family_via_equiv_structure_transfer_via_reindexing (D : data_bundle_almost_complex_lattice_automorphic) (c : vec_2 D.n ℝ) (r : ℝ) : Set (vec_2 D.n ℝ) := {y ∈ D.X | ((D.real_quadratic_operator c)⁻¹ * D.real_quadratic_operator y).trace < r}
def contractible_trace_balls_covering : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ c ∈ D.X, (∀ r, D.n < r → ContractibleSpace (reindex_family_via_equiv_structure_transfer_via_reindexing D c r)) ∧ ContractibleSpace D.X ∧
  (∀ c' ∈ D.X, ∀ r, IsPreconnected (reindex_family_via_equiv_structure_transfer_via_reindexing D c r ∩ reindex_family_via_equiv_structure_transfer_via_reindexing D c' r)) ∧ ∀ U ∈ 𝓝[D.X] c, ∃ r₀ l : ℝ, D.n < r₀ ∧ 1 < l ∧ reindex_family_via_equiv_structure_transfer_via_reindexing D c r₀ ⊆ U ∧
    ∃ 𝒜 : Set (sq_matrix D.n ℚ), 𝒜.Finite ∧ 1 ∈ 𝒜 ∧ (∀ a ∈ 𝒜, degree_bound_transfer D a ∧ map_to_real_x a *ᵥ c ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c r₀) ∧
      ∀ r ≥ r₀, reindex_family_via_equiv_structure_transfer_via_reindexing D c (l * r) ⊆ ⋃ a ∈ 𝒜, (map_to_real_x a).mulVec '' reindex_family_via_equiv_structure_transfer_via_reindexing D c r
def algebra_extension_step : Prop := is_pull_family fun {D} k {_} _ => ∀ M j r η, 0 < M → 3 ∣ M → cartan_matrix_condition (D := D) M (k * j) (r := r) η →
  ∀ Q : Set (vec_2 D.n ℝ), Q.Finite → (∀ q ∈ Q, D.matrix_entrywise_bounded_analytic q) → ∀ᶠ σ in fiber_norm_scaling, ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x ∈ D.X, ∃ c : compatible_data D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ c.flat_up_to_order (k * j) η fun y => A *ᵥ η y
def fixed_field_is_algebraic : Prop := ∀ z : ℂ, (∀ᶠ σ in fiber_norm_scaling, σ z = z) → IsAlgebraic ℚ z
def polynomial_data_structure {D : data_bundle_almost_complex_lattice_automorphic} {r : ℕ} (θ : vec_2 D.n ℝ → Fin r → ℂ) : Prop := ∀ y, D.matrix_entrywise_bounded_analytic y → ∀ i j, IsAlgebraic ℚ (θ y i / θ y j)
def polynomial_ideal_evaluation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, cartan_matrix_condition (D := D) M (k * j) (r := r) θ ∧ polynomial_data_structure θ
def isogeny_relation_ideal : Prop := is_pull_family fun {D} k {_} θ => polynomial_data_structure θ → ∀ N j r' η, 0 < N → 3 ∣ N → cartan_matrix_condition (D := D) N (k * j) (r := r') η → polynomial_data_structure η →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ y ∈ D.X, ∃ (c : compatible_data D) (t : ℂ), c.σ = σ ∧ c.y = y ∧ c.flat_up_to_order k θ θ ∧
    ∀ γ ∈ D.tag_of 3, ∀ i, c.J (k * j) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) (η · i)) (t • matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) (η · i))
structure structure_equiv_lift (D : data_bundle_almost_complex_lattice_automorphic) (e : sq_matrix D.n ℝ) (ν : ℕ → sq_matrix D.n ℚ → sq_matrix D.n ℚ) : Prop where
  mem : ∀ N g, degree_bound_transfer D g → degree_bound_transfer D (ν N g) ∧ ∀ N', 0 < N' → 3 ∣ N → N ∣ N' → ∃ β ∈ D.tag_of N, ν N' g = int_vec_to_rat β * ν N g
  mul : ∀ N g g', 0 < N → 3 ∣ N → degree_bound_transfer D g → degree_bound_transfer D g' → ∃ N', 0 < N' ∧ N ∣ N' ∧ ∀ N'', 0 < N'' → N' ∣ N'' →
    ∃ β ∈ D.tag_of N, ν N (g * g') = int_vec_to_rat β * ν N g * ν N'' g'
  int : ∀ N, 0 < N → 3 ∣ N → ∀ γ ∈ D.tag_of 3, (∃ β ∈ D.tag_of 3, ν N (int_vec_to_rat γ) = int_vec_to_rat β) ∧
    ∃ β ∈ D.tag_of 3, ∃ β' ∈ D.tag_of N, ν N (int_vec_to_rat β) = int_vec_to_rat (β' * γ)
  cross_rel : ∀ δ, ∀ p ∈ D.X, degree_bound_transfer D δ → map_to_real_x δ *ᵥ p = p → ∃ δ' h, degree_bound_transfer D δ' ∧ N.is_good_transform D h ∧ h * e.map ofReal = e.map ofReal * h ∧
    (e * map_to_real_x δ').map ofReal * h = h * (e * map_to_real_x δ).map ofReal ∧ ∀ N, 0 < N → 3 ∣ N → ∃ κ ∈ D.tag_of 3, ∃ β ∈ D.tag_of N,
      ν N δ = int_vec_to_rat (β * κ) * δ' * int_vec_to_rat κ⁻¹
def tensor_extension_with_matrix_compatibility : Prop := is_pull_family fun {D} k {_} θ => ∀ e (c : compatible_data D), idempotent_projection D e → (∀ i j, c.σ (e i j) = e i j) → c.flat_up_to_order k θ θ →
  (∀ y ∈ D.X, (∃ d : compatible_data D, d.σ = c.σ ∧ d.y = y ∧ d.flat_up_to_order k θ θ) ∧ ∃ d : compatible_data D, d.σ = c.σ ∧ d.y' = y ∧ d.flat_up_to_order k θ θ) →
  ∃ ν, structure_equiv_lift D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → degree_bound_transfer D g → finite_generation_bound D (k * j) f → D.symplectic_change_of_basis N (k * j) f' → c.J (k * j) f f' →
    c.J (k * j) (fiber_set_bounded_dependence_structure D (map_to_real_x g) (k * j) f) (fiber_set_bounded_dependence_structure D (map_to_real_x (ν N g)) (k * j) f')
def integral_extension_automorphism : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) e, idempotent_projection D e → ∃ N₀, 0 < N₀ ∧ ∀ M ν, 0 < M → 3 ∣ M → structure_equiv_lift D e ν →
  (∀ γ ∈ D.tag_of 3, ∃ β ∈ D.tag_of (N₀ * M), ν (N₀ * M) (int_vec_to_rat γ) = int_vec_to_rat (β * γ)) → ∃ u : ℕ → sq_matrix D.n ℤ, congruent_mod_n M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, congruent_mod_n N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : sq_matrix D.n ℤ, congruent_mod_n N (v * u N) 1) ∧
      ∀ γ ∈ D.tag_of 3, ∀ β : gl_int D.n, 3 ∣ N → ν N (int_vec_to_rat γ) = int_vec_to_rat β → congruent_mod_n N (u N * γ.1) (β.1 * u N)
def main_theorem_hypotheses_galois_descent_framework : Prop := F.theta_abelian_variety_heights → F.main_rank_bound → bounded_lattice_approximation → chart_data_axioms → schwarz_vanishing_approximation → vanishing_limit_property → jet_uniqueness_up_to_twist → jet_patch_extension → contractible_trace_balls_covering → polynomial_ideal_evaluation → isogeny_relation_ideal → tensor_extension_with_matrix_compatibility → integral_extension_automorphism →
  ∀ D : data_bundle_almost_complex_lattice_automorphic, Nonempty D.galois_descent_data_approximation_admissibility

end almost_complex_lattice_automorphic.galois_descent_framework
