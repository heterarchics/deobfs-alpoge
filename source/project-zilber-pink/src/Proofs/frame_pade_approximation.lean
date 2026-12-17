import Proofs.pade_approx_presentation
import Proofs.approximation_lifting
import Proofs.equivariant_scaling_property

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 data_bundle_almost_complex_lattice_automorphic
open Lie (is_good_transform)
open matrix_degree_bounded (refined_local_solution_data multiplier_structure transpose_2 le_pow_base_bound Over renaming_disjoint_prop)

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D 𝒞 p)
abbrev p_ring := presentation_data_pade_approximation_main p e.W e.s.m
abbrev partition_data (L : ℕ) := refined_local_solution_data e.w 𝒞 e.s L
abbrev arithmetic_galois_representation_data := sq_matrix e.s.N e.W
def matroid_structure_entropy_decomposition_determinant_4 (D : data_bundle_almost_complex_lattice_automorphic) (p : ℕ) (β : sq_matrix D.n ℚ) : Prop := ∃ d, Nat.Coprime d p ∧ multiplier_structure D D d β
def matrix_to_complex {a b : Type} (g : Matrix a b e.W) : Matrix a b ℂ := g.map fun w => (e.ι w : ℂ)
def fixed_torus_set : Set (sq_matrix e.s.N e.W) := {t | t ∈ algebraic_group_decomposition.T e.H ⊤ ∧ t.map e.sigma_on_W = t}
def type_one_condition (N : ℕ) (τ : sq_matrix D.n ℚ) : Prop := ∃ h, matrix_degree_bounded.toroidal_decomposition_data e.w e.𝔱 3 h τ ∧ multiplier_structure D D (p ^ N) τ ∧
  h ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie e.𝔱 : Set (vec_2 D.n ℝ))) ∧ ∀ x, (∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0
structure frame_structure_pade_approximation_main (F : Matrix (Fin e.s.N) (Fin D.n) e.W) : Prop where
  fr : matrix_degree_bounded.Frame e.s D.y₀ (matrix_to_complex e F) ∧ F.map e.sigma_on_W = F ∧ ∀ a ∈ e.𝔱, algebraic_group_decomposition.cartan_involution_structure e.H (matrix_to_complex e F *ᵥ unit_conjugate (int_to_rat_coe a))
  sec : ∃ S : Matrix (Fin D.n) (Fin e.s.N) e.W, F * S = 1 ∧ ∀ d α, multiplier_structure D D d α → Commute (le_pow_base_bound α) (matrix_to_complex e (S * F))
  property_downward : ∀ L, ∀ a ∈ e.𝒜 L, ∀ x y E, a.is_pull_family x y E → ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), E = g * matrix_to_complex e F
  del : multiplier_structure D D p e.δ ∧ renaming_disjoint_prop e.w D e.δ
  ty1 : ∀ N τ, type_one_condition e N τ → renaming_disjoint_prop e.w D τ ∧ ∃ ν, ∃ t ∈ fixed_torus_set e, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) ∧
    (p : ℂ) ^ (2 * N) • (matrix_to_complex e F * le_pow_base_bound (τ * e.δ ^ N)) = matrix_to_complex e (t * diagonal_twist p e.H e.μ N ν e.W * F)
  ty2 : ∀ (N : ℕ) ν, (∀ i, |e.H.wt i ⬝ᵥ ν| ≤ N) → ∃ τ, ∃ t ∈ fixed_torus_set e, type_one_condition e N τ ∧
    (p : ℂ) ^ (2 * N) • (matrix_to_complex e F * le_pow_base_bound (τ * e.δ ^ N)) = matrix_to_complex e (t * diagonal_twist p e.H e.μ N ν e.W * F)
def triangular_group_structure (E₀ : symplectic_change_of_basis e) : Prop := (∃ F, ∃ t ∈ algebraic_group_decomposition.T e.H (⊤ : Subring ℂ), frame_structure_pade_approximation_main e F ∧ E₀ = t * matrix_to_complex e F) ∧ ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M),
  ∀ β ξ E, matroid_structure_entropy_decomposition_determinant_4 D p β → a.is_pull_family ξ (transpose_2 β D.y₀) E → ∃ x, ∃ ε : arithmetic_galois_representation_data e, ξ = e.ι.comp x ∧ is_good_transform e.H.L ε ∧ strict_weight_vanishing e.H e.μ ε ∧ matrix_to_complex e ε * E * le_pow_base_bound β = E₀ ∧
    ∀ G, lift_compatibility_condition e a e.sigma_on_W x G → commutes_with_all_tovs e.sigma_on_W G (weight_condition_commute_frobenius p e.H e.μ e.W) ε
def diophantine_approximation_data_diophantine_homogeneous_fraction_bounds (θ : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) (E : symplectic_change_of_basis e) (l : Fin e.s.N → e.W) : Prop := matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ transpose_2 θ y = y ∧ matrix_degree_bounded.Frame e.s y E ∧
  E * le_pow_base_bound θ = matrix_to_complex e (diagonal l) * E ∧ (∀ i j, e.H.wt i ≠ e.H.wt j → IsUnit (l i - l j)) ∧ (∀ i, e.H.wt i = 0 → l i = 1) ∧
  ∀ i, ∃ j, e.sigma_on_W (l i) = l j ∧ e.s.w i = e.s.w j
variable {e} {L L' : ℕ} (a : partition_data e L) (N : ℕ) (a' : partition_data e L) (κ : sq_matrix D.n (contraction_like_map p)) (U : p_ring e)
def sc_reaches_class (x : a.R →+* U.S) : Prop := (∀ i, x (a.t i) = U.t i) ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E, a.is_pull_family (z.comp x) y E
def filtration_structure_filtration_weight_decomposition {A : Type} [CommRing A] (b : partition_data e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : sq_matrix e.s.N A) : Prop :=
  ∀ φ φ' d, derivation_compatibility_condition_p_adic_valuation_galois_2 e.H (e.prod_pow_units a φ) (e.prod_pow_units b φ') d x x' Γ
def main_structure_valuation_subgroup_factorization {A : Type} [CommRing A] (b : partition_data e L') (x : a.R →+* A) (x' : b.R →+* A) (Γ : sq_matrix e.s.N A) : Prop :=
  ∀ (B : Type) [CommRing B] φ (z : A →+* B) G G', p_adic_complete_regular p B → Lift p φ → lift_compatibility_condition e a φ (z.comp x) G → lift_compatibility_condition e b φ (z.comp x') G' →
    commutes_with_all_tovs φ G G' (Γ.map z)
structure pair_nb_condition (x : a.R →+* U.S) (x' : a'.R →+* U.S) (Γ : sq_matrix e.s.N U.S) : Prop where
  nb : sc_reaches_class a U x ∧ ∀ φ, matrix_degree_bounded.Lift a φ → IsUnit (restricted_submatrix_determinant e.H e.μ ((e.Φ a φ).map x))
  bounded_of_succ : U.is_clearable_by_scaling {z | ∃ α y, weight_lattice_closure e N α y ∧ principal_element_conditions e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}
  fl : filtration_structure_filtration_weight_decomposition a a' x x' Γ
def divisibility_data (b : partition_data e L') (β : sq_matrix D.n ℚ) (x : a.R →+* U.S) (x' : b.R →+* U.S) (c : sq_matrix e.s.N U.S) : Prop := is_good_transform e.H.L c ∧ strict_weight_vanishing e.H e.μ c ∧
  filtration_structure_filtration_weight_decomposition a b x x' c ∧ main_structure_valuation_subgroup_factorization a b x x' c ∧ ∀ z : U.S →+* e.w.V, z.comp U.j = e.ι → ∃ y E E', a.is_pull_family (z.comp x) y E ∧
    b.is_pull_family (z.comp x') (transpose_2 β y) E' ∧ E' * le_pow_base_bound β = (c.map fun f => (z f : ℂ)) * E
variable (e) in
def hypothesis_structure_nonzero_weights (α : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) : Prop := matrix_degree_bounded.Eqv p 3 α 1 ∧ ∃ M, M.Coprime p ∧ ∃ a ∈ e.𝒜 (3 * M), ∃ a' ∈ e.𝒜 (3 * M), ∃ U x x' Γ,
  pair_nb_condition a N a' (semiconj_map p α) U x x' Γ ∧ ∃ z ∈ U.poly_degree_bound_structure, principal_element_conditions e N a a' (semiconj_map p α) α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))
abbrev iterated_lift_data (φ : a.R →+* a.R) (k : ℕ) := lifting_data_pade_approximation_main p e.H e.μ e.sigma_on_W k (e.prod_pow_units a φ) U
variable {a U} {φ : a.R →+* a.R} {k : ℕ} (I : iterated_lift_data a U φ k)
def specialization_set_with_period (E₀ : symplectic_change_of_basis e) (g : sq_matrix e.s.N e.W) : Set (U.S →+* e.W) := {z | z ∈ U.poly_degree_bound_structure ∧ ∃ β E, ∃ ε : arithmetic_galois_representation_data e, matroid_structure_entropy_decomposition_determinant_4 D p β ∧
  a.is_pull_family ((e.ι.comp z).comp I.x) (transpose_2 β D.y₀) E ∧ matrix_to_complex e ε * E * le_pow_base_bound β = E₀ ∧ has_relatively_compact_range p k (I.e.map z) (g * ε)}
def saturation_set (E₀ : symplectic_change_of_basis e) : Set (U.S →+* e.W) := {z | z ∈ U.poly_degree_bound_structure ∧ ∀ f, (∀ z' ∈ specialization_set_with_period I E₀ 1, (p : e.W) ∣ z' f) → (p : e.W) ∣ z f}
def approx_condition_A (n : sq_matrix e.s.N e.W) (V : p_ring e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (g : sq_matrix e.s.N V.S) : Prop := a' ∈ e.𝒜 L ∧ κ ∈ unit_approximation_set D p 3 ∧
  parabolic_automorphism_structure U V π ∧ is_good_transform e.H.L g ∧ pair_nb_condition a N a' κ V (π.comp I.x) x' (g * n.map V.j * I.e.map π)
variable (e)
def uniform_over_coprime (Q : ∀ {L : ℕ}, partition_data e L → Prop) : Prop := ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), Q a
def uniform_lift_property (k : ℕ) (Q : ∀ {L : ℕ} {a : partition_data e L} {U : p_ring e} {φ : a.R →+* a.R}, iterated_lift_data a U φ k → Prop) : Prop :=
  uniform_over_coprime e fun a => ∀ U φ (I : iterated_lift_data a U φ k), matrix_degree_bounded.Lift a φ → sc_reaches_class a U I.x → Q I
def lattice_reindexing_linear_maps (k : ℕ) (E₀ : symplectic_change_of_basis e) : Set (sq_matrix e.s.N e.W) := {g | g ∈ galois_fixed_set e.H e.μ e.sigma_on_W ∧ uniform_lift_property e k fun I => specialization_set_with_period I E₀ g ⊆ saturation_set I E₀}

def hypothesis_r3 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ _ _} e _ => matrix_degree_bounded.unit_sum_preservation e.𝒜 e.r 3 D.y₀ e.𝔱
def base_axioms : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => matrix_degree_bounded.over_composition_property e.𝒜
def m_def_7 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => uniform_over_coprime e fun a => (∀ c, (∀ i, a.d i c = 0) → (∀ x : a.R →+* e.w.V, x c ∈ e.ι.range) ∧
    ∀ (A : Type) [CommRing A] (j : e.W →+* A) (x : a.R →+* A), p_adic_complete_regular p A → (project_onto_lie_g p A).IsPrime → x c ∈ j.range) ∧
  (∃ U x, sc_reaches_class a U x ∧ ∀ (A : Type) [CommRing A] j ξ, IsAdicComplete (project_onto_lie_g p A) A → e7_structure e a j ξ → ∃! y : U.S →+* A, y.comp x = ξ ∧ y.comp U.j = j) ∧
  ∀ U x, sc_reaches_class a U x → (∀ (A : Type) [CommRing A] (y : U.S →+* A), IsHausdorff (project_onto_lie_g p A) A → (project_onto_lie_g p A).IsPrime →
      e7_structure e a (y.comp U.j) (y.comp x)) ∧
    (∀ T, T = ⊤ ∨ matrix_degree_bounded.good_submodule_condition D.y₀ e.𝔱 T → ∀ z ∈ U.poly_degree_bound_structure, ∀ y ∈ D.shifted_set T D.y₀, ∀ E f, a.is_pull_family ((e.ι.comp z).comp x) y E → IsUnit (z f) →
      ∃ α E', ∃ z' : U.S →+* e.w.V, matrix_degree_bounded.structure_equivalence_section_bundle_quotient D e.r 3 T α ∧ z'.comp U.j = e.ι ∧ a.is_pull_family (z'.comp x) (transpose_2 α D.y₀) E' ∧ IsUnit (z' f)) ∧
    ∀ φ k, matrix_degree_bounded.Lift a φ → IsUnit (restricted_submatrix_determinant e.H e.μ ((e.Φ a φ).map x)) → ∃ (J : p_ring e) (I : iterated_lift_data a J φ k), ∃ π, universal_lifting_property I π x
def hypothesis_pairwise : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => uniform_over_coprime e fun a => uniform_over_coprime e fun b => (∀ η g β U x, matroid_structure_entropy_decomposition_determinant_4 D p β → Over a b η g β → sc_reaches_class a U x →
    induces_etale_map_mod_p p η ∧ divisibility_data a U b β x (x.comp η) (g.1.map x)) ∧ ∀ β (U V : p_ring e) x x' y E E', ∀ z ∈ U.poly_degree_bound_structure, ∀ z' ∈ V.poly_degree_bound_structure, matroid_structure_entropy_decomposition_determinant_4 D p β → sc_reaches_class a U x → sc_reaches_class b V x' →
  a.is_pull_family ((e.ι.comp z).comp x) y E → b.is_pull_family ((e.ι.comp z').comp x') (transpose_2 β y) E' → ∀ M₀, Nat.Coprime M₀ p →
    ∃ M, M.Coprime p ∧ M₀ ∣ M ∧ ∃ c ∈ e.𝒜 (3 * M), ∃ η g η' g' E₁, ∃ (T : p_ring e) (π : U.S →+* T.S) (ρ : V.S →+* T.S) (x₁ : c.R →+* T.S), ∃ w ∈ T.poly_degree_bound_structure, Over c a η g 1 ∧ Over c b η' g' β ∧ parabolic_automorphism_structure U T π ∧
      T.data_structure_height_bounds_and_theta_series_approximation ∧ ρ.comp V.j = T.j ∧ induces_etale_map_mod_p p (MvPolynomial.eval₂Hom T.j (ρ ∘ V.t)) ∧ induces_etale_map_mod_p p (MvPolynomial.eval₂Hom T.j (x₁ ∘ c.t)) ∧
      RingHom.comp x₁ η = π.comp x ∧ RingHom.comp x₁ η' = ρ.comp x' ∧ w.comp π = z ∧ w.comp ρ = z' ∧ c.is_pull_family ((e.ι.comp w).comp x₁) y E₁
def hypothesis_valuation_algebraicity : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D 𝒞 _ _} e _ => uniform_over_coprime e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ,
  (∀ ξ index_map_2 Γ, (bounded_coefficient_condition_bounded_growth_radical e N a a' κ e.ι ξ index_map_2 Γ → ∃ α y, principal_element_conditions e N a a' κ α y ξ index_map_2 Γ) ∧ ((∀ f, (∀ α y ζ ζ' Γ', renaming_disjoint_prop e.w D α →
    principal_element_conditions e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ index_map_2 Γ f = 0) →
      ∃ α y, renaming_disjoint_prop e.w D α ∧ principal_element_conditions e N a a' κ α y ξ index_map_2 Γ)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (j : e.W →+* K) x x' Γ, bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ → (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧
    (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), matrix_degree_bounded.total_variable_type a' i f → (∀ r, x r ∈ O) →
      ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O
def orbit_covered_by_translates : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => uniform_over_coprime e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ, ∃ P : Polynomial a.R, P ≠ 0 ∧ ∀ α y
  (x : a.R →+* filtration_structure_module_map_teichmuller_2.diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e.s.m e.W) x' Γ, (∀ i, ∃ c, x (a.t i) = .C c + .X i) → strict_weight_vanishing e.H e.μ Γ → filtration_structure_filtration_weight_decomposition a a' x x' Γ →
  let z := e.ι.comp MvPowerSeries.constantCoeff
  principal_element_conditions e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z) → (∀ i, P.eval₂ x (x' (a'.t i)) = 0) ∧ ∀ i j, P.eval₂ x (Γ i j) = 0

def existence_of_special_element_F : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∃ F, frame_structure_pade_approximation_main e F
def F_divisibility_and_fixed_point_condition : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ F, frame_structure_pade_approximation_main e F → (∀ k, ∀ t ∈ fixed_torus_set e, ∃ θ, ∃ t' ∈ fixed_torus_set e, matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ transpose_2 θ D.y₀ = D.y₀ ∧
  matrix_to_complex e F * le_pow_base_bound θ = matrix_to_complex e (t' * F) ∧ has_relatively_compact_range p k t' t) ∧ ∃ θ l, diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e θ D.y₀ (matrix_to_complex e F) l ∧ ∀ i, e.sigma_on_W (l i) = l i
def global_element_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ F, frame_structure_pade_approximation_main e F → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ T θ' l, ∃ π : arithmetic_galois_representation_data e, ∃ y ∈ D.shifted_set T D.y₀,
  ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), matrix_degree_bounded.good_submodule_condition D.y₀ e.𝔱 T ∧ idempotent_projection_properties e.H π i ∧ diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e θ' y (g * matrix_to_complex e F) l ∧
    (∃ j, idempotent_projection_properties e.H π j ∧ IsUnit (l j ^ (2 * (p - 1)) - 1)) ∧ ∀ ν (u : e.Wˣ), bounded_kernel_set e.H π i ν → e.sigma_on_W u = u → ∃ θ, ∃ t ∈ fixed_torus_set e, matroid_structure_entropy_decomposition_determinant_4 D p θ ∧
      matrix_to_complex e F * le_pow_base_bound θ = matrix_to_complex e (t * F) ∧ has_relatively_compact_range p 1 t (e.H.nat_poly_bound_growth_bound_predicates ν u) ∧ Commute θ θ' ∧ (∀ x ∈ D.shifted_set T D.y₀, transpose_2 θ x = x) ∧
      ∀ α, matrix_degree_bounded.structure_equivalence_section_bundle_quotient D e.r 3 T α → Commute α θ
def factorization_and_diagonal_condition_pade_approximation_main : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => uniform_over_coprime e fun a => ∀ θ y (E : symplectic_change_of_basis e) l ξ, ∀ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), a.is_pull_family ξ y E → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds e θ y (g * E) l →
  ∃ x, ∃ ε : arithmetic_galois_representation_data e, ∃ t ∈ algebraic_group_decomposition.T e.H (⊤ : Subring ℂ), ξ = e.ι.comp x ∧ henselian_generic_fiber_condition e.H ε ∧ strict_weight_vanishing e.H e.μ ε ∧ matrix_to_complex e ε = t * g ∧ ∀ G, lift_compatibility_condition e a e.sigma_on_W x G →
    ∃ u : arithmetic_galois_representation_data e, weight_condition_and_lattice_diff e.H (algebraic_group_decomposition.weight_ker_subgroup ⊤ e.μ) u ∧ commutes_with_all_tovs e.sigma_on_W G (weight_condition_commute_frobenius p e.H e.μ e.W * u) ε ∧ diagonal (e.sigma_on_W ∘ l) * u = u * diagonal l
def group_assignment_family : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∃ E₀, triangular_group_structure e E₀
def E0_closure_and_membership_condition : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ k E₀, triangular_group_structure e E₀ → (∀ g ∈ lattice_reindexing_linear_maps e k E₀, ∀ g' ∈ lattice_reindexing_linear_maps e k E₀, g * g' ∈ lattice_reindexing_linear_maps e k E₀) ∧
  (∀ g ∈ galois_fixed_set e.H e.μ e.sigma_on_W, has_relatively_compact_range p k g 1 ∨ g ∈ algebraic_group_decomposition.T e.H ⊤ → g ∈ lattice_reindexing_linear_maps e k E₀) ∧ uniform_lift_property e k fun {_ a _ _} I => ∀ z ∈ saturation_set I E₀, ∀ θ y E (c : arithmetic_galois_representation_data e),
    ∀ g ∈ galois_fixed_set e.H e.μ e.sigma_on_W, matroid_structure_entropy_decomposition_determinant_4 D p θ → transpose_2 θ y = y → a.is_pull_family ((e.ι.comp z).comp I.x) y E → E * le_pow_base_bound θ = matrix_to_complex e c * E →
      has_relatively_compact_range p k (g * I.e.map z * c) (I.e.map z) → g ∈ lattice_reindexing_linear_maps e k E₀
def eigenvector_and_unit_condition : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => ∀ k E₀, 0 < k → triangular_group_structure e E₀ → ∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ lattice_reindexing_linear_maps e k E₀, ∃ π : arithmetic_galois_representation_data e,
  idempotent_projection_properties e.H π i ∧ (∀ ν (u : e.Wˣ), bounded_kernel_set e.H π i ν → e.sigma_on_W u = u → has_relatively_compact_range p 1 (h * e.H.nat_poly_bound_growth_bound_predicates ν u) (e.H.nat_poly_bound_growth_bound_predicates ν u * h)) ∧ ∃ (x : e.W) (v : vec_2 e.s.N e.W),
    IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j
def surjectivity_condition_on_U : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∀ k E₀, triangular_group_structure e E₀ → uniform_lift_property e k fun {_ _ U _} I => ∀ g ∈ galois_fixed_set e.H e.μ e.sigma_on_W, U.is_clearable_by_scaling (specialization_set_with_period I E₀ g)

def adic_lifting_and_extension_condition : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => uniform_over_coprime e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, pair_nb_condition a N a' κ U x x' Γ →
  pairing_with_nu_definition e N a a' κ U.j x x' Γ ∧ strict_weight_vanishing e.H e.μ Γ ∧ main_structure_valuation_subgroup_factorization a a' x x' Γ ∧
  (∀ φ, matrix_degree_bounded.Lift a' φ → IsUnit (restricted_submatrix_determinant e.H e.μ ((e.Φ a' φ).map x'))) ∧ (∀ z : U.S →+* e.w.V, z.comp U.j = e.ι →
    ∃ α y, renaming_disjoint_prop e.w D α ∧ principal_element_conditions e N a a' κ α y (z.comp x) (z.comp x') (Γ.map z)) ∧
  (∀ V π, parabolic_automorphism_structure U V π → pair_nb_condition a N a' κ V (π.comp x) (π.comp x') (Γ.map π)) ∧
  ∀ b ∈ e.𝒜 L, ∀ c ∈ e.𝒜 L, ∀ γ ∈ D.tag_of 3, ∀ η g η' g', Over c a' η g 1 → Over c b η' g' (matrix_degree_bounded.map_int_to_rat γ.1) → ∀ (A : Type) [CommRing A]
    (z : U.S →+* A) (ζ : c.R →+* A), IsAdicComplete (project_onto_lie_g p A) A → ζ.comp η = z.comp x' → ∃ (V : p_ring e) (π : _) (ζ' : c.R →+* V.S) (z' : V.S →+* A),
      parabolic_automorphism_structure U V π ∧ z'.comp π = z ∧ z'.comp ζ' = ζ ∧ RingHom.comp ζ' η = π.comp x' ∧ pair_nb_condition a N b (semiconj_map p (matrix_degree_bounded.map_int_to_rat γ.1) * κ) V (π.comp x)
        (RingHom.comp ζ' η') ((g' * g⁻¹).1.map ζ' * Γ.map π)
def adjoin_closure_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => ∀ N, uniform_lift_property e (4 * N + 1) fun {_ _ U _} I => U.data_structure_height_bounds_and_theta_series_approximation → ∀ n ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N,
  ∃ a' κ V π x' g, approx_condition_A N a' κ I n V π x' g ∧ V.data_structure_height_bounds_and_theta_series_approximation
def step_two_vanishing_transfer : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ N α y β β' α', hypothesis_structure_nonzero_weights e N α y → matroid_structure_entropy_decomposition_determinant_4 D p β → matroid_structure_entropy_decomposition_determinant_4 D p β' → α' * β = β' * α →
  multiplier_structure D D (p ^ (2 * N)) α' → uniform_over_coprime e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ ξ index_map_2 E E', a.is_pull_family ξ (transpose_2 β y) E → a'.is_pull_family index_map_2 (transpose_2 α' (transpose_2 β y)) E' →
    ∃ U x x' Γ, pair_nb_condition a N a' (semiconj_map p α') U x x' Γ ∧ ∃ z ∈ U.poly_degree_bound_structure, ξ = (e.ι.comp z).comp x ∧ index_map_2 = (e.ι.comp z).comp x' ∧
      principal_element_conditions e N a a' (semiconj_map p α') α' (transpose_2 β y) ξ index_map_2 (Γ.map (e.ι.comp z))
def axiom_set_for_main_theorem : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ N α, hypothesis_structure_nonzero_weights e N α D.y₀ → renaming_disjoint_prop e.w D α ∧ multiplier_structure D D (p ^ N) (α * (e.δ ^ N)⁻¹) ∧
  (∃ j, 0 < j ∧ multiplier_structure D D (p ^ j) (α * e.δ ^ j * α⁻¹))
def column_operation_step : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ N β, matroid_structure_entropy_decomposition_determinant_4 D p β → (∀ α, weight_lattice_closure e N α (transpose_2 β D.y₀) → multiplier_structure D D (p ^ (2 * N)) α → matrix_degree_bounded.Eqv p 3 α 1 →
    hypothesis_structure_nonzero_weights e N α (transpose_2 β D.y₀)) ∧ ∀ α α', hypothesis_structure_nonzero_weights e N α (transpose_2 β D.y₀) → hypothesis_structure_nonzero_weights e N α' (transpose_2 β D.y₀) → uniform_over_coprime e fun b => uniform_over_coprime e fun b' => ∀ ξ index_map_2 (E E' : symplectic_change_of_basis e)
      (g : sq_matrix e.s.N e.w.V), b.is_pull_family ξ (transpose_2 α (transpose_2 β D.y₀)) E → b'.is_pull_family index_map_2 (transpose_2 α' (transpose_2 β D.y₀)) E' → IsUnit g →
      E' * le_pow_base_bound α' = g.map e.w.V.subtype * E * le_pow_base_bound α → ∃ γ ∈ D.tag_of 3, α' = matrix_degree_bounded.map_int_to_rat γ.1 * α
def growth_bounds_and_global_properties : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => uniform_over_coprime e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ unit_approximation_set D p 3, ∀ κ₂ ∈ unit_approximation_set D p 3,
  ∀ (U : p_ring e) x x₁ x₂ (Γ g : sq_matrix e.s.N U.S), IsUnit g → pair_nb_condition a N a₁ κ₁ U x x₁ Γ → pair_nb_condition a N a₂ κ₂ U x x₂ (g * Γ) →
    pairing_with_nu_definition e 0 a₁ a₂ (κ₂ * κ₁⁻¹) U.j x₁ x₂ g
def uniqueness_via_bilinear_form : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => uniform_over_coprime e fun {L} a => ∀ (A : Type) [CommRing A] (j : e.W →+* A), p_adic_complete_regular p A →
  ∀ κ ∈ unit_approximation_set D p 3, (∀ b ∈ e.𝒜 L, ∀ x x' g i f i' f', pairing_with_nu_definition e 0 a b κ j x x' g → matrix_degree_bounded.total_variable_type a i f → matrix_degree_bounded.total_variable_type b i' f' →
    ∀ l l', x (f l) * x' (f' l') = x (f l') * x' (f' l)) ∧ ∃ (n : ℕ) (u u' : Fin n → a.R), (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧
    ∀ (x x' : a.R →+* A) g, pairing_with_nu_definition e 0 a a κ j x x' g → IsUnit (∑ l, x (u l) * x' (u' l)) → Nontrivial A → x = x' ∧ g = 1 ∧ p_adic_approximation_p_adic_valuation_galois_2 L κ 1
def def_pade_approximation_main_2 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => ∀ N k, uniform_lift_property e k fun I => ∀ n a' κ V π x' g, approx_condition_A N a' κ I n V π x' g →
  ∀ (O K : Type) [CommRing O] [Field K] [IsAlgClosed K] (ρ : O →+* LaurentSeries K) (z : V.S →+* O), p_adic_complete_regular p O → Function.Surjective ρ →
    RingHom.ker ρ = project_onto_lie_g p O → fixes_low_vectors ρ (z.comp (π.comp I.x)) → ∃ (V' : p_ring e) (z' : V'.S →+* O), ∃ b π' y g', parabolic_automorphism_structure V V' π' ∧
      approx_condition_A N b κ I n V' (π'.comp π) y g' ∧ z'.comp π' = z ∧ fixes_low_vectors ρ (z'.comp y)
def ring_closure_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => ∀ N, uniform_lift_property e (4 * N + 1) fun {_ _ U _} I => ∀ n ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N,
  ∀ P : Ideal U.S, P.IsPrime → (p : U.S) ∈ P → ∃ a' κ V π x' g, approx_condition_A N a' κ I n V π x' g ∧ ∃ Q : Ideal V.S, Q.IsPrime ∧ Q.comap π = P
def def_pade_approximation_main_4 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ N, uniform_lift_property e (4 * N + 1) fun {L a U _} I => ∀ a' ∈ e.𝒜 L, ∀ κ ∈ unit_approximation_set D p 3,
  ∀ (O : Type) [CommRing O] φ (z : U.S →+* O) x' Γ, compatible_lift_data p φ φ (RingHom.id O) → pairing_with_nu_definition e N a a' κ (z.comp U.j) (z.comp I.x) x' Γ →
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T), ∃ n ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N, ∃ (V : p_ring e) (w : V.S →+* T), ∃ π y g, compatible_lift_data p φ ψ i ∧
      approx_condition_A N a' κ I n V π y g ∧ w.comp π = i.comp z ∧ w.comp y = i.comp x' ∧ (g * n.map V.j * I.e.map π).map w = Γ.map i
def def_pade_approximation_main_5 : Prop := loc_global_hypotheses → lift_uniqueness_condition → power_series_ring_properties → base_change_and_descent_property → pair_induction_condition → frobenius_lift_theta_axioms_bundle → p_adic_solution_uniqueness → formal_etale_algebraic_uniqueness → theta_functoriality → p_henselian_ring_conditions → p_henselian_dual_basis → valuation_power_of_prime → alg_closed_laurent_series_integral_property → existence_of_factorization_and_lifting → diagonal_matrix_factorization → idempotent_existence_proposition → congruence_compatibility → m_def_7 → hypothesis_valuation_algebraicity →
  adic_lifting_and_extension_condition → growth_bounds_and_global_properties → uniqueness_via_bilinear_form → def_pade_approximation_main_2 → ring_closure_property → def_pade_approximation_main_4 → extension_step_statement
def def_pade_approximation_main_6 : Prop := loc_global_hypotheses → etale_standard_property → p_henselian_dual_basis → auxiliary_condition_c → m_def_7 → hypothesis_pairwise → group_assignment_family → congruence_transfer_property

end almost_complex_lattice_automorphic.pade_approximation_main
