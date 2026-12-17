import Proofs.galois_valuation_descent_2
import Proofs.analytic_box_measure_dynamics

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.W
open MvPolynomial IntermediateField reduction_valuation_roth Filter Topology Matrix MeasureTheory

structure dual_basis_structure_galois_valuation_descent (W : galois_setting) (K : W.F) (R : ℕ) where
  t : Fin R → W.Ω
  D : Fin R → Derivation ℂ W.Ω W.Ω
  kill : ∀ i, ∀ a ∈ K, D i a = 0
  dual : ∀ i j, D i (t j) = if i = j then 1 else 0
  gen : equivariant_projection K ∧ epsilon_closure (K ∪ Set.range t) = ⊤ ∧ ∃ m : noetherian_condition W.s W.d ⊤, ∀ i, t i ∈ adjoin ℂ (ratio_in_field m.y)
abbrev index_type_full_coefficient_valuation_bounds (k R : ℕ) := Fin k × (Fin R →₀ ℕ)
def growth_parameters {k R : ℕ} {A : Type} [CommRing A] (c : ℕ) (P : MvPolynomial (index_type_full_coefficient_valuation_bounds k R) A) : Prop := ∀ v ∈ P.vars, 0 < v.2.degree ∧ v.2.degree ≤ c
def eval_option_pl_u {R : ℕ} {A : Type} (D : Fin R → A → A) (α : Fin R →₀ ℕ) (a : A) : A := α.toMultiset.toList.foldr D a
def factorization_into_roots {R : ℕ} (α : Fin R →₀ ℕ) : ℕ := ∏ i, (α i).factorial
section
variable {W : galois_setting} {K : W.F} {R k : ℕ} (f : dual_basis_structure_galois_valuation_descent W K R) (c : ℕ)
abbrev poly_ring_galois_valuation_descent (W : galois_setting) (R : ℕ) := MvPolynomial (Fin R) W.Ω
def eval_tuple (z : Fin k → poly_ring_galois_valuation_descent W R) : index_type_full_coefficient_valuation_bounds k R → W.Ω := fun v => (z v.1).coeff v.2
def dual_basis_structure_galois_valuation_descent.poly_map (a : W.Ω) : poly_ring_galois_valuation_descent W R :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => c)).erase 0, monomial α (eval_option_pl_u (fun i x => f.D i x) α a / (factorization_into_roots α : W.Ω))
def dual_basis_structure_galois_valuation_descent.poly_aeval (σ : W.Ω ≃ₐ[ℂ] W.Ω) (z : poly_ring_galois_valuation_descent W R) : poly_ring_galois_valuation_descent W R := aeval (fun i => f.poly_map c (σ (f.t i))) (MvPolynomial.map (σ : W.Ω →+* W.Ω) z)
def local_data_structure_local_embedding_approximation_2 (Z : Set (Fin k → poly_ring_galois_valuation_descent W R)) : Prop := ∃ T : Set (MvPolynomial (index_type_full_coefficient_valuation_bounds k R) W.Ω), (∀ P ∈ T, growth_parameters c P) ∧ Z = {z | ∀ P ∈ T, eval (eval_tuple z) P = 0}
def dual_basis_structure_galois_valuation_descent.type_class (Z : Set (Fin k → poly_ring_galois_valuation_descent W R)) : Prop := local_data_structure_local_embedding_approximation_2 c Z ∧ ∃ b, 0 < b ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ ∀ z, f.poly_aeval c (W.s ^ b) ∘ z ∈ Z ↔ z ∈ Z
def good_matrix_predicate (X : Fin R → poly_ring_galois_valuation_descent W R) (Z : Set (Fin k → poly_ring_galois_valuation_descent W R)) : Prop := ∀ P : MvPolynomial (index_type_full_coefficient_valuation_bounds k R) W.Ω, growth_parameters c P → (∀ z ∈ Z, eval (eval_tuple z) P = 0) → ∀ z ∈ Z,
  ∑ v ∈ P.vars, eval (eval_tuple z) (pderiv v P) * (∑ j, X j * pderiv j (z v.1)).coeff v.2 = 0
def dual_basis_structure_galois_valuation_descent.place_product_bound : Set (Fin R → poly_ring_galois_valuation_descent W R) := {X | (∀ j, (X j).coeff 0 = 0) ∧ ∀ k (Z : Set (Fin k → poly_ring_galois_valuation_descent W R)), f.type_class c Z → good_matrix_predicate c X Z}
def dual_basis_structure_galois_valuation_descent.is_real_vector (φ v : Fin R → W.Ω) : Prop := φ ⬝ᵥ v = 1 ∧ ∀ e, 0 < e → e ≤ c → ∃ Y ∈ f.place_product_bound c, ∀ j (α : Fin R →₀ ℕ), α.degree ≤ e →
  (Y j).coeff α = ((∑ i, φ i • X i : poly_ring_galois_valuation_descent W R) ^ e).coeff α * v j
def dual_basis_structure_galois_valuation_descent.is_universal_admissible : Prop := ∀ c (Y : Fin R → poly_ring_galois_valuation_descent W R), (∀ j, (Y j).coeff 0 = 0) → Y ∈ f.place_product_bound c
def dual_basis_structure_galois_valuation_descent.term_app (u : Fin R → W.Ω) (a : W.Ω) : W.Ω := ∑ i, u i * f.D i a
def dual_basis_structure_galois_valuation_descent.is_frobenius_stable (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := ∃ b, 0 < b ∧ ∀ u ∈ U, ∃ u' ∈ U, ∀ a, (W.s ^ b) (f.term_app u a) = f.term_app u' ((W.s ^ b) a)
def dual_basis_structure_galois_valuation_descent.is_frobenius_integrable (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := f.is_frobenius_stable U ∧ ∀ u ∈ U, ∀ u' ∈ U, (fun i => f.term_app u (u' i) - f.term_app u' (u i)) ∈ U
def dual_basis_structure_galois_valuation_descent.generator_map_coefficient_valuation_bounds (g : Fin R → poly_ring_galois_valuation_descent W R) : Prop := (∀ j, (g j).coeff 0 = 0) ∧ (of fun i j => (g i).coeff (.single j 1)).det ≠ 0 ∧
  ∀ k (Z : Set (Fin k → poly_ring_galois_valuation_descent W R)), f.type_class c Z ↔ (∀ Y ∈ f.place_product_bound c, good_matrix_predicate c Y Z) ∧ ∃ T : Set (MvPolynomial (index_type_full_coefficient_valuation_bounds k R) ℂ), (∀ P ∈ T, growth_parameters c P) ∧ local_data_structure_local_embedding_approximation_2 c Z ∧
    ∀ z : Fin k → poly_ring_galois_valuation_descent W R, aeval g ∘ z ∈ Z ↔ ∀ P ∈ T, aeval (eval_tuple z) P = 0
def n_fibering_set (K : W.F) (P : W.V → W.Ω → W.F → Prop) : Prop := ∀ (m : noetherian_condition W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z → ∃ (V : W.V) (D : Ideal m.S.R) (u : W.Ω) (n : ℕ),
  (∀ a ∈ K, a ∈ V) ∧ has_nonvanishing_ratio V m.y D ∧ Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1) ∧ u ∈ adjoin ℂ (ratio_in_field m.y) ∧ V.valuation u < 1 ∧
    (∀ a ∈ adjoin ℂ (ratio_in_field m.y), V.valuation a < 1 → V.valuation a ≤ V.valuation u) ∧ P V u (adjoin ℂ (ratio_in_field ((W.s ^ (m.b * n)) ∘ m.y)))
def dual_basis_structure_galois_valuation_descent.mu_bound_def (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := n_fibering_set K fun V u F => ∃ v ∈ U, (∀ i, v i ∈ V) ∧ f.term_app v u = 1 ∧ ∀ a ∈ F, a ∈ V → V.valuation (f.term_app v a) < 1
def dual_basis_structure_galois_valuation_descent.extend_clm (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := n_fibering_set K fun V u _ => ∀ v ∈ U, (∀ i, v i ∈ V) → V.valuation (f.term_app v u) < 1
def dual_basis_structure_galois_valuation_descent.natural_params_struct (U : Submodule W.Ω (Fin R → W.Ω)) (K₁ : W.F) : Prop := ∀ a, a ∈ K₁ ↔ ∀ u ∈ U, f.term_app u a = 0
end
def for_all_tuples_derivations (P : ∀ {W : galois_setting} {K : W.F} {R : ℕ}, dual_basis_structure_galois_valuation_descent W K R → Prop) : Prop := ∀ W K R (f : dual_basis_structure_galois_valuation_descent W K R), P f
def exists_g_for_all_c : Prop := for_all_tuples_derivations fun f => ∀ c, ∃ g, f.generator_map_coefficient_valuation_bounds c g
def non_annihilator_condition : Prop := for_all_tuples_derivations fun {_ K _} f => ∀ U, f.is_frobenius_integrable U → f.extend_clm U → ¬ f.natural_params_struct U K
def dimension_or_approximation_property : Prop := for_all_tuples_derivations fun {W K _} f => ∀ U K₁, f.is_frobenius_integrable U → f.natural_params_struct U K₁ → specialized_dimension K₁ + Module.finrank W.Ω U = specialized_dimension (⊤ : W.F) ∨
  ∃ U' < U, f.is_frobenius_stable U' ∧ ∃ (m : noetherian_condition W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z ∧ ∀ (V : W.V) D (n : ℕ), has_nonvanishing_ratio V m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n →
    (∀ a ∈ K, a ∈ V) → (∀ a ∈ Z, V.valuation a = 1) → ∀ v ∈ U, (∀ i, v i ∈ V) →
      (∀ a ∈ adjoin ℂ (ratio_in_field ((W.s ^ (m.b * n)) ∘ m.y)), a ∈ V → V.valuation (f.term_app v a) < 1) → ∃ v' ∈ U', ∀ i, V.valuation (v i - v' i) < 1
def field_extension_existence_galois_valuation_descent : Prop := for_all_tuples_derivations fun {W K _} f => all_splitting_conditions K ⊤ → ∀ c, (∃ φ v, f.is_real_vector c φ v) ∧ ∀ U U', f.is_frobenius_stable U → f.is_frobenius_stable U' →
  (∀ φ v, f.is_real_vector c φ v → v ∈ U ∨ ∀ u ∈ U', φ ⬝ᵥ u = 0) → ∃ K₁ : W.F, equivariant_projection K₁ ∧
    (K ≤ K₁ ∧ K₁ < ⊤ ∧ (∀ u, (∀ a ∈ K₁, f.term_app u a = 0) → u ∈ U) ∨ K < K₁ ∧ ∀ u ∈ U', ∀ a ∈ K₁, f.term_app u a = 0)
def derivative_integral_vanishing : Prop := for_all_tuples_derivations fun {_ K _} f => immediate_successor K ⊤ → all_splitting_conditions K ⊤ → f.is_universal_admissible

section
variable {W : galois_setting} {N s κ : ℕ}
structure analytic_subalgebra_data (W : galois_setting) (N : ℕ) where
  A : Subalgebra ℂ W.Ω
  U : Set (E N)
  ι : A →ₐ[ℂ] E N → ℂ
  op : IsOpen U ∧ IsConnected U
  and_of_pred : ∀ a, AnalyticOnNhd ℂ (ι a) U ∧ (a ≠ 0 → ∃ x ∈ U, ι a x ≠ 0)
def analytic_subalgebra_data.Le (b b' : analytic_subalgebra_data W N) : Prop := b'.U ⊆ b.U ∧ ∀ a : b.A, ∃ a' : b'.A, a'.1 = a.1 ∧ Set.EqOn (b'.ι a') (b.ι a) b'.U
structure specialization_structure_main (W : galois_setting) (X : Box N s κ) extends analytic_subalgebra_data W N where
  m : noetherian_condition W.s W.d ⊤
  j : m.S.ι
  t : Fin N → A
  dom : U = B N ∧ X.d = (m.S.d : NNReal) ∧ m.S.n = N + 1 ∧ m.y j ≠ 0 ∧ (∀ i, m.y i / m.y j ∈ A) ∧ ∀ a ∈ A, a ∈ adjoin ℂ (ratio_in_field m.y)
  co : ∀ i, ∀ x ∈ B N, ι (t i) x = x i
  single_element : ∀ i (a a' a'' : A), (W.s ^ (m.b * X.n i)) a * a'' = a' → ∀ x ∈ B N, ι a x * ι a'' (X.β i x) = ι a' (X.β i x)
def eval_multivariate_polynomial_galois_valuation_descent {R k : ℕ} (e : Fin R → Fin N) (p : E N × (Fin k → E N → ℂ)) (P : MvPolynomial (index_type_full_coefficient_valuation_bounds k R) (E N → ℂ)) : ℂ :=
  eval (fun (v : index_type_full_coefficient_valuation_bounds k R) (x : E N) => eval_option_pl_u (fun i (u : E N → ℂ) y => fderiv ℂ u y (Pi.single (e i) 1)) v.2 (p.2 v.1) x / (factorization_into_roots v.2 : ℂ)) P p.1
section
variable (X : Box N s κ) {R k : ℕ} (e : Fin R → Fin N) (c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ)))
def filter_limit_condition : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∃ z, (X.β i p.1, z) ∈ S ∧ ∀ l, z l ∘ X.β i =ᶠ[𝓝 p.1] p.2 l
def filter_limit_condition_alt : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∀ x ∈ X.V, X.β i x = p.1 → ∃ z, (x, z) ∈ S ∧ ∀ l, p.2 l ∘ X.β i =ᶠ[𝓝 x] z l
def clifford_algebra_relations (U : Set (E N)) (P : MvPolynomial (index_type_full_coefficient_valuation_bounds k R) (E N → ℂ)) : Prop := growth_parameters c P ∧ (∀ α, AnalyticOnNhd ℂ (P.coeff α) U) ∧ (∃ α, ∃ x ∈ U, P.coeff α x ≠ 0) ∧
  ∀ᶠ p in 𝓕, p.1 ∈ U → eval_multivariate_polynomial_galois_valuation_descent e p P = 0
def continuity_law_structure : Prop := ∀ U ⊆ B N, IsOpen U → IsConnected U → X.μ U ≠ 0 → ∀ P, clifford_algebra_relations e c 𝓕 U P → ∃ P', P'.support ⊆ P.support ∧ clifford_algebra_relations e c 𝓕 (B N) P'
end
variable {X : Box N s κ} (L : specialization_structure_main W X)
def nonvanishing_coordinate_selector (W : galois_setting) := ∀ K : W.F, equivariant_projection K → Σ m : noetherian_condition W.s W.d K, {j : m.S.ι // m.y j ≠ 0}
def finite_gen_and_algebraic_trivial (O : W.V) (μ : nonvanishing_coordinate_selector W) {r : ℕ} (ψ : E r → E N) : Prop := ∀ (K : W.F) (k : equivariant_projection K) (b : analytic_subalgebra_data W N) (q : (μ K k).1.S.ι → b.A), L.toanalytic_subalgebra_data.Le b →
  (∀ i, (q i).1 = (μ K k).1.y i / (μ K k).1.y (μ K k).2) → ∃ (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ), equivariant_projection (W := W) (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) ∧ data_structure_height_bounds_and_theta_series_approximation O (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) n ∧
    ∀ᵐ t ∂X.X.T (B r) ψ, ψ t ∈ b.U → n ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (fun u i => b.ι (q i) (ψ u)) t).toLinearMap)
end
def master_axioms : Prop := ∀ (W : galois_setting) (N s κ : ℕ) (X : Box N s κ) (L : specialization_structure_main W X) (K : W.F) (R : ℕ) (f : dual_basis_structure_galois_valuation_descent W K R) (e : Fin R → Fin N) (k c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ))),
  (∀ i, f.t i = L.t (e i)) → (∀ j ∉ Set.range e, (L.t j).1 ∈ K) → (∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K) →
  Tendsto Prod.fst 𝓕 (MeasureTheory.ae X.μ) → (∀ᶠ p in 𝓕, ∀ i, AnalyticAt ℂ (p.2 i) p.1) →
  filter_limit_condition X 𝓕 ∨ filter_limit_condition_alt X 𝓕 ∧ continuity_law_structure X e c 𝓕 →
  ∃ Z : Set (Fin k → poly_ring_galois_valuation_descent W R), f.type_class c Z ∧ ∀ Y : Finset W.Ω, ∃ b : analytic_subalgebra_data W N, L.toanalytic_subalgebra_data.Le b ∧ ↑Y ⊆ (b.A : Set W.Ω) ∧ X.μ b.U ≠ 0 ∧
    (∀ P : MvPolynomial (index_type_full_coefficient_valuation_bounds k R) b.A, growth_parameters c P → ((∀ z ∈ Z, aeval (eval_tuple z) P = 0) ↔ ∀ᶠ p in 𝓕, p.1 ∈ b.U → eval_multivariate_polynomial_galois_valuation_descent e p (MvPolynomial.map b.ι.toRingHom P) = 0)) ∧
    ∀ n (Q : Fin n → MvPolynomial (index_type_full_coefficient_valuation_bounds k R) b.A) (g : Fin n → E N → ℂ), (∀ i, growth_parameters c (Q i) ∧ AnalyticOnNhd ℂ (g i) b.U) →
      (∀ᶠ p in 𝓕, p.1 ∈ b.U → ∑ i, g i p.1 * eval_multivariate_polynomial_galois_valuation_descent e p (MvPolynomial.map b.ι.toRingHom (Q i)) = 0) →
      LinearIndependent W.Ω (fun i (z : Z) => aeval (eval_tuple z.1) (Q i)) → ∀ i, Set.EqOn (g i) 0 b.U
def eigenvalue_symmetry_condition (H : equivariant_matrix) : Prop := for_all_tuples_derivations fun {W K R} f => ∀ K₀, H W K₀ → ¬ K₀ ≤ K → ∃ (ω : Fin R → W.Ω) (b : ℕ) (c : ℂ), ω ≠ 0 ∧ 0 < b ∧ (∀ i j, f.D i (ω j) = f.D j (ω i)) ∧
  ∀ i, ∑ j, (W.s ^ b) (ω j) * f.D i ((W.s ^ b) (f.t j)) = c • ω i

structure enriched_data where
  W : galois_setting
  O : W.V
  K : W.F
  R : ℕ
  s : ℕ
  κ : ℕ
  r : ℕ
  j : ℕ
  X : Box (R + s) s κ
  L : specialization_structure_main W X
  f : dual_basis_structure_galois_valuation_descent W K R
  μ : nonvanishing_coordinate_selector W
  S : symbolic_dynamics_data X (r + j) fun ψ => quasi_norm_structure X r j (B _) ψ ∧ finite_gen_and_algebraic_trivial L O μ ψ
  fr : (∀ i, f.t i = L.t (Fin.castAdd s i)) ∧ (∀ i, (L.t (Fin.natAdd R i)).1 ∈ K ∧ ∀ x ∈ B _, X.q x i = x (Fin.natAdd R i)) ∧
    ∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K
  hyp : strong_nondegeneracy O ∧ immediate_successor K ⊤ ∧ all_splitting_conditions K ⊤ ∧ no_balanced_extension_below_T O ⊤ ∧ data_structure_height_bounds_and_theta_series_approximation O ⊤ (r + j) ∧ ∀ T, equivariant_projection T → data_structure_height_bounds_and_theta_series_approximation O T 0 → specialized_dimension T = 0
def conjecture_implies_counterexample (H : equivariant_matrix) (h : height_axiom_structure) : Prop := ¬ one_step_reduction H h → Nonempty enriched_data
def no_vanishing_on_zero_set : Prop := ∀ (D : enriched_data) (Z : box_coordinate_data D.X), D.f.is_universal_admissible → ¬ is_infinitesimal_good Z
def no_special_filter : Prop := ∀ D : enriched_data, ¬ independent_pair_structure D.S
theorem hensel_derivative_val_one_factorization {H h} (a : conjecture_implies_counterexample H h) (reduction_map_nonvanishing_coefficient : number_field_data) (e : main_dichotomy_analytic_box_measure_dynamics) (jet_galois_equivariance_local : derivative_integral_vanishing) (base_case_implies_step : no_vanishing_on_zero_set) (intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz : no_special_filter) : one_step_reduction H h := by
  by_contra n
  obtain ⟨D⟩ := a n
  obtain ⟨Z⟩ := reduction_map_nonvanishing_coefficient _ _ _ D.X
  exact (e _ _ _ _ _ _ _ D.S Z fun _ p => p.1).elim (intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz D) (base_case_implies_step D Z (jet_galois_equivariance_local _ _ _ D.f D.hyp.2.1 D.hyp.2.2.1))

end analytic_box_measure_dynamics.W
