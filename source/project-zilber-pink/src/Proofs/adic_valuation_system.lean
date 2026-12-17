import Proofs.unit_ball_adic_congruence
import Proofs.adic_lifting_condition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : transcendental_witness p} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {M : ℕ} (a : refined_local_solution_data v C s M)
def bool_eq {M' : ℕ} (a' : refined_local_solution_data v C s M') (η : a'.R →+* a.R) : Prop := (∀ i, η (a'.t i) = a.t i ∧ ∀ c, η (a'.A i c) = a.A i c) ∧ Over a a' η 1 1
def good_point_structure_analytic_rigidity_jet_transfer (a' : refined_local_solution_data v C s M) (h : a.R) (η : a.R →+* a'.R) : Prop := bool_eq a' a η ∧ IsUnit (η h) ∧
  (∀ r, ∃ r₀ k, (p : a'.R) ∣ η h ^ k * r - η r₀) ∧ (∀ r, (p : a'.R) ∣ η r → (p : a.R) ∣ r) ∧
  (∀ x y E, a.is_pull_family (RingHom.comp x η) y E → a'.is_pull_family x y E) ∧ ∀ (T : Type) [CommRing T] (f : a.R →+* T),
    IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! f' : a'.R →+* T, f'.comp η = f
variable (v C s) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l) (𝒜 : ∀ M, Set (refined_local_solution_data v C s M))
structure good_family_conditions_adic_valuation_splitting {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (tale_data_structure C s K N)) (r m : ℕ) (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.is_pull_family x y E
  cover : ∀ M y, M.Coprime p → has_good_index v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.is_pull_family x y E
  image_set_under_morphism : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → multiplier_structure D D d α → y ∈ D.X → b.is_pull_family x' (transpose_2 α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.is_pull_family x y E) ∧ x.comp η = x' ∧ Over a b η c α
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, total_variable_type a i f ∧ analytic_at_zero_subalgebra a i f ∧ ∀ g, shift_le_out v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.is_pull_family x y E → g y = (∑ l, c l * x (h l) : v.V)
  perturbed_matrix : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, total_variable_type a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' index_map_2, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp index_map_2 η = ξ ∧ RingHom.comp index_map_2 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, has_good_index v C y → ∃ a ∈ 𝓕, ∃ x E, a.is_pull_family x y E
  valuation_condition : ∀ (e : ℕ) i y, 0 < e → matrix_inverse_data v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.is_pull_family x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, total_variable_type a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  property_downward : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.is_pull_family x y E → b.is_pull_family x' y' E' →
    ∃ g ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.is_pull_family x y E → b.is_pull_family x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.is_pull_family x'' y E''
  neighborhood_property_conclusion : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.is_pull_family (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.is_pull_family ξ y' E' ↔ g.is_pull_family (v.V.subtype.comp (ξ.comp j)) y' E'
  cocycle_ray_open : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', total_variable_type a i f → total_variable_type b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (index_map_2 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = index_map_2 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = index_map_2
  sg : pure_shimura_bounds_composite_structure v C s 𝒜
  tg : approximation_germ_main 𝒜
  W_property_under_hypotheses : over_ring_existence 𝒜
  dom : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ ∃ x y E, a.is_pull_family x y E
  loc : ∀ M, ∀ a ∈ 𝒜 M, ∀ h, ¬ (p : a.R) ∣ h → ∃ a' ∈ 𝒜 M, ∃ η, good_point_structure_analytic_rigidity_jet_transfer a a' h η
  tag_of : ∀ M, ∀ a ∈ 𝒜 M, (∃ M', M = 3 * M' ∧ M'.Coprime p) ∧ ∃ b ∈ 𝒜 3, ∃ j : b.R ≃+* a.R, bool_eq a b j.toRingHom
  conjugation_by_automorphism_trivial_weight : ∀ σ (σ' : v.V →+* v.V) M y₀ a_unit_element u₀, v.near_frobenius_condition σ ∨ v.valuation_ring_contraction σ → (∀ x, (σ' x : ℂ) = σ x) → C.is_Galois_equivariant_pair σ y₀ a_unit_element u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∃ c ∈ 𝒜 3, ∃ j : c.R ≃+* b.R, bool_eq b c j.toRingHom ∧ bool_eq a c (j.trans ι).toRingHom) ∧
      ∀ x y E y' u, a.is_pull_family x y E → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) (u₀ M) → ∃ E', b.is_pull_family ((σ'.comp x).comp ι.toRingHom) y' E'
  unit_sum : unit_sum_preservation 𝒜 r m c 𝔱
  up : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒜
  over_composition_property_2 : over_composition_property 𝒜
variable (Φ : ∀ {M} (a : refined_local_solution_data v C s M), (a.R →+* a.R) → sq_matrix s.N a.R)
structure lift_compatibility_conditions (c : vec_2 D.n ℝ) (δ : sq_matrix D.n ℚ) : Prop where
  epsilon_lift_property : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ, Lift a φ → epsilon_lift a φ (Φ a φ)
  iso : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ c ∈ 𝒜 3, ∀ (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R), bool_eq b c j.toRingHom →
    bool_eq a c (j.trans ι).toRingHom → ∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → multiplier_structure D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → strict_weight_vanishing (Φ a φ) → ∀ x y E, a.is_pull_family x y E →
    ∃ γ ∈ D.tag_of 3, period_domain_seminorm_axiom_bundle v C (δ * map_int_to_rat γ.1) y ∧ shift_le_x a a p φ (Φ a φ) (δ * map_int_to_rat γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.is_pull_family x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.is_pull_family x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ strict_weight_vanishing (Φ b φ')
  epsilon_difference_divisibility : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : sq_matrix s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (cons_vector a (product_eval I)).map φ) * Φ a φ =
        p ^ k • Q
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → multiplier_structure D D d α → a.is_pull_family x (transpose_2 α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  exists_gamma_beta_factorization : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → strict_weight_vanishing (Φ a φ) → Nat.Coprime d p → multiplier_structure D D d β → a.is_pull_family x (transpose_2 β c) E →
    ∃ γ ∈ D.tag_of 3, ∃ β', multiplier_structure D D d β' ∧ δ * map_int_to_rat γ.1 * β = β' * δ ∧ shift_le_x a a p φ (Φ a φ) (δ * map_int_to_rat γ.1) x (transpose_2 β c)
  inr : is_invariant_element v C s H 𝒜 Φ
structure full_system_conditions {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (tale_data_structure C s K N)) (r m : ℕ) (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) (δ : sq_matrix D.n ℚ) :
    Prop extends good_family_conditions_adic_valuation_splitting v C s H 𝒜 𝒢 r m c 𝔱, lift_compatibility_conditions v C s H 𝒜 Φ c δ where
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.is_pull_family x y E) ∧ ∀ φ, Lift a φ → epsilon_lift a φ (Φ a φ)
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ a_unit_element u₀, v.near_frobenius_condition σ ∨ v.valuation_ring_contraction σ → (∀ x, (σ' x : ℂ) = σ x) → C.is_Galois_equivariant_pair σ y₀ a_unit_element u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.is_pull_family x y E → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) (u₀ M) → ∃ E', b.is_pull_family ((σ'.comp x).comp ι.toRingHom) y' E'
  uniform_stability_bound : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, total_variable_type a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ is_pull_family e g, weight_pair_condition a ι is_pull_family g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', total_variable_type b i' f' → comparison_condition a b ι is_pull_family g i' f'
def norm_bounded_by_p_adic_valuation_galois_2 {p : ℕ} (v : transcendental_witness p) : Prop := IsAdicComplete (Ideal.span {(p : v.V)}) v.V ∧ unit_ball_characterization v
def global_system_existence (S : zeta_measure_structure) : Prop := ∀ D c 𝔱, growth_param_conditions D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (tale_data_structure (S.C D) s K N₀)), s.L = H.L ∧ algebraic_group_decomposition.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ good_cover_properties (S.C D) s 𝒢 ∧
  ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ → ∀ v : transcendental_witness p, (∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m) c 𝔱 δ ∧
      (norm_bounded_by_p_adic_valuation_galois_2 v → ∃ 𝒜 Φ, full_system_conditions v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end almost_complex_lattice_automorphic.matrix_degree_bounded
