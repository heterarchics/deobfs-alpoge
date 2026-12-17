import Proofs.valuation_splitting_etale

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.arithmetic_galois_representation_data
open Matrix MvPolynomial
open scoped Classical

abbrev algebraic_closure_Q_in_C := algebraicClosure ℚ ℂ
def parabolic_automorphism_structure {X : Type} [MulAction ℂˣ X] (j : ℕ) (f : X → ℂ) : Prop := ∀ (s : ℂˣ) x, f (s • x) = s.1 ^ j * f x
structure structure_equiv_lift where
  X : Type
  [sc : MulAction ℂˣ X]
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [alg : Algebra algebraic_closure_Q_in_C R]
  [p_adic_norm_formula : IsIntegrallyClosed R]
  ev : X → R →ₐ[algebraic_closure_Q_in_C] ℂ
  to_onnf_abbrev : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, parabolic_automorphism_structure j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  ind : ∀ s : Set R, LinearIndepOn algebraic_closure_Q_in_C id s → LinearIndepOn ℂ (fun f x => ev x f) s
  Ω : Type
  [pair_action_identity : Field Ω]
  [h_alg_3 : Algebra R Ω]
  [uniform_ratio_holds : IsFractionRing R Ω]
  F : Type
  [main_upper_bound_expression : Field F]
  φ : F →+* Ω
  range_characterization_of_embedding : ∀ a, a ∈ φ.range ↔ ∃ (j : ℕ) (f g : R), parabolic_automorphism_structure j (ev · f) ∧ parabolic_automorphism_structure j (ev · g) ∧ a = algebraMap R Ω f / algebraMap R Ω g
  G : Type
  [grp : Group G]
  [act : MulAction G X]
  mapped_G_satisfies_condition : ∀ (g : G) (s : ℂˣ) (x : X), g • s • x = s • g • x
  ρ : G →* (R ≃ₐ[algebraic_closure_Q_in_C] R)
  evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action : ∀ g f x, ev (g • x) (ρ g f) = ev x f
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
  cocycle_ray_open : ∀ f, ∃ A ∈ Op, ∀ g ∈ A, ρ g f = f
  n : ℕ
  k : ℕ
  kpos : 0 < k
  d : Module.Basis (Fin n) F (Derivation ℤ F F)
  ν : R
  nu_nonzero_parabolic : ν ≠ 0 ∧ parabolic_automorphism_structure 1 (ev · ν)
  h : Fˣ
attribute [instance] structure_equiv_lift.sc structure_equiv_lift.ring structure_equiv_lift.dom structure_equiv_lift.alg structure_equiv_lift.p_adic_norm_formula structure_equiv_lift.pair_action_identity structure_equiv_lift.h_alg_3 structure_equiv_lift.uniform_ratio_holds structure_equiv_lift.main_upper_bound_expression structure_equiv_lift.grp structure_equiv_lift.act
namespace structure_equiv_lift
variable (T : structure_equiv_lift)
abbrev ι : T.R →+* T.Ω := algebraMap _ _
abbrev cyclic_vector_property_cartan_subalgebra_spectral (j : ℕ) (f : T.R) : Prop := parabolic_automorphism_structure j (T.ev · f)
def atom_2 (t : Fin T.n → T.F) : T.Ω := T.ι T.ν * T.φ (T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k)
def ext (Φ : T.R ≃+* T.R) : T.Ω ≃+* T.Ω := IsFractionRing.ringEquivOfRingEquiv Φ
def approximation_property_teichmuller_lift_congruence (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) : Prop := (∀ (a : algebraic_closure_Q_in_C) x, T.ev x (Φ (algebraMap algebraic_closure_Q_in_C _ a)) = σ a) ∧
  (∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.cyclic_vector_property_cartan_subalgebra_spectral j (Φ f)) ∧ ∀ t t' : Fin T.n → T.F, (∀ b, T.φ (t' b) = T.ext Φ (T.φ (t b))) → T.atom_2 t' = T.ext Φ (T.atom_2 t)
def galois_invariance_graded_algebra_evaluation_complex : Prop := ∀ g, T.approximation_property_teichmuller_lift_congruence (.refl ℂ) (T.ρ g).toRingEquiv
def span_implies (A : Subgroup T.G) : Set T.R := {f | ∀ g ∈ A, T.ρ g f = f}
def projector_pair_structure (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) (A : Subgroup T.G) (x x' : T.X) : Prop := ∀ f ∈ T.span_implies A, T.ev x' (Φ f) = σ (T.ev x f)
def power_series_expansion_field_extension_approximation (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (τ : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries (Fin T.n) ℂ) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev x f) ∧ τ t₀ = .C (T.ev x t₀) ∧ ∀ b, τ (t b) = .C (T.ev x (t b)) + .X b
structure main_structure_graded_algebra_evaluation_complex where
  κ : Type
  [fin : Fintype κ]
  z : κ → T.R
  integer_matrix_one : ∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral 1 (z i)
  Γ : Subgroup T.G
  op : Γ ∈ T.Op ∧ ∀ A ∈ T.Op, A.relIndex Γ ≠ 0
  full : ∀ f, f ∈ T.span_implies Γ ↔ f ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range z)
  free : ∀ g ∈ Γ, ∀ (x : T.X) (s : ℂˣ), g • x = s • x → g = 1
  sep : ∀ A ∈ T.Op, A ≤ Γ → ∀ x x', T.projector_pair_structure (.refl ℂ) (.refl _) A x x' → ∃ g ∈ A, x' = g • x
  e : ℕ
  χ : Finset (κ →₀ ℕ)
  degree_eq_e : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  special_mu_set : ∀ w : κ → ℂ, (∃ x, w = fun i => T.ev x (z i)) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ algebraic_closure_Q_in_C, aeval z P = 0 → aeval w P = 0
  J : (Fin (T.n + 1) → κ) → T.R
  jac : ∀ I (t : Fin T.n → T.F), (∀ b, T.φ (t b) = T.ι (z (I b.succ)) / T.ι (z (I 0))) →
    T.ι (J I) = T.ι (z (I 0)) ^ (T.k * (T.n + 1)) * T.atom_2 t
  congruence_vanishing_with_moment_data : ∀ I, J I ∈ T.span_implies Γ
  derivative_injectivity : ∀ x, ∃ I, T.ev x (z (I 0) * J I) ≠ 0 ∧ ∃! τ, T.power_series_expansion_field_extension_approximation x (z (I 0)) (fun b => z (I b.succ)) τ
attribute [instance] main_structure_graded_algebra_evaluation_complex.fin
variable {T} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ)
def main_structure_graded_algebra_evaluation_complex.monomial_two_var (c : m.κ →₀ ℕ) : T.R := c.prod fun i j => m.z i ^ j
def ring_hom_agreement_on_vanishing_elements (T : structure_equiv_lift) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring T.R :=
  ((V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap algebraic_closure_Q_in_C ℂ)).map (algebraMap algebraic_closure_Q_in_C T.R)
def main_structure_graded_algebra_evaluation_complex.A : Subring T.R := .closure ((T.ring_hom_agreement_on_vanishing_elements V K : Set T.R) ∪ Set.range m.z)
def main_structure_graded_algebra_evaluation_complex.integrality_expansion : Prop := ∀ i, ∃ (N : ℕ) (a : (m.κ →₀ ℕ) → m.A V ⊤), m.z i ^ N = ∑ c ∈ m.χ, (a c).1 * m.monomial_two_var c
def main_structure_graded_algebra_evaluation_complex.closure_transfer_across_spans : Ideal (m.A V K) := .span {a | ∃ b : algebraic_closure_Q_in_C, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap algebraic_closure_Q_in_C T.R b}
def main_structure_graded_algebra_evaluation_complex.B (A : Subgroup T.G) : Subring T.R := .closure {f | f ∈ T.span_implies A ∧ IsIntegral (m.A V ⊤) f}
def main_structure_graded_algebra_evaluation_complex.triplet_structure (x : T.X) : Prop := (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, V.valuation (T.ev x (m.monomial_two_var c)) = 1
def main_structure_graded_algebra_evaluation_complex.congruent_mod_n (A : Subgroup T.G) (x x' : T.X) : Prop := m.triplet_structure V x ∧ m.triplet_structure V x' ∧ ∀ f ∈ m.B V A, V.valuation (T.ev x f - T.ev x' f) < 1
def main_structure_graded_algebra_evaluation_complex.frame_structure_pade_approximation_main (A : Subgroup T.G) : Prop := ∃ l : m.A V ⊤ ≤ m.B V A, ∀ c ∈ m.χ, ∀ a : m.A V ⊤, a.1 = m.monomial_two_var c →
  (Localization.awayMap (Subring.inclusion l) a).Etale ∧ (Localization.awayMap (Subring.inclusion l) a).Finite
def main_structure_graded_algebra_evaluation_complex.height_bound_system (w : ValuationSubring T.Ω) : Prop := ∀ a : m.A V ⊤, T.ι a.1 ∈ w ∧ (w.valuation (T.ι a.1) < 1 ↔ a ∈ m.closure_transfer_across_spans V ⊤)
def main_structure_graded_algebra_evaluation_complex.filtration_submodule_set : Prop := FiniteDimensional ℚ K ∧ ∀ s : Set T.R, s ⊆ m.A ⊤ K → LinearIndepOn (T.ring_hom_agreement_on_vanishing_elements ⊤ K) id s → LinearIndepOn algebraic_closure_Q_in_C id s
def main_structure_graded_algebra_evaluation_complex.rational_point_def (x : T.X) : Prop := ∀ i, T.ev x (m.z i) ∈ K
structure main_structure_graded_algebra_evaluation_complex.good_function_structure_probabilistic_independence_bounds (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ) (p : ℕ) : Prop where
  div_p_in_V : V.valuation p < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V
  p_prime_in_ring : (m.closure_transfer_across_spans V ⊤).IsPrime
  submatrix_2 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.ring_hom_agreement_on_vanishing_elements V K' ≤ m.A V K'), a.1 = m.monomial_two_var c →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth
  gen : (∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K), m.monomial_two_var c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)
  Z_F_family : ∃ x, m.triplet_structure V x
  etale_and_subring : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.ring_hom_agreement_on_vanishing_elements V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
    a.1 = m.monomial_two_var c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale
  fderiv_re_eq_mul_re : ∃ S, LinearIndepOn algebraic_closure_Q_in_C id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.ring_hom_agreement_on_vanishing_elements V K') S
  partial_in_weierstrass : let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    let A₀ := Subring.closure ((T.ring_hom_agreement_on_vanishing_elements V K : Set T.R) ∪ Set.range x)
    AlgebraicIndependent algebraic_closure_Q_in_C x ∧ (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤,
      D.1 = Polynomial.aeval (∑ i, s i • m.z i) (minpoly A₀ (∑ i, s i • m.z i)).derivative →
        D ∉ m.closure_transfer_across_spans V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {∑ i, s i • m.z i}
def holds_for_all_large_primes_def (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def main_structure_graded_algebra_evaluation_complex.matroid_isomorphism (m' : T.main_structure_graded_algebra_evaluation_complex) (g : T.G) : Prop := (∀ f, T.ρ g f ∈ m'.B V ⊥ ↔ f ∈ m.B V ⊥) ∧ ∀ x, m'.triplet_structure V (g • x) ↔ m.triplet_structure V x
def main_structure_graded_algebra_evaluation_complex.weighted_potential_structure (m' : T.main_structure_graded_algebra_evaluation_complex) (p : ℕ) (g : T.G) (x : T.X) (w : ℤ) : Prop :=
  m.triplet_structure V x ∧ ∃ s : ℂˣ, V.valuation s.1 = V.valuation p ^ (-w) ∧ m'.triplet_structure V (s • g • x)
end structure_equiv_lift

structure arithmetic_data_structure_arithmetic_galois_representation_data (T : structure_equiv_lift) (D : data_bundle_almost_complex_lattice_automorphic) where
  pr : T.X → vec_2 D.n ℝ
  mat : T.G →* sq_matrix D.n ℚ
  im : Set.range pr = D.X ∧ ∀ x x', pr x = pr x' ↔ ∃ s : ℂˣ, x' = s • x
  inj : Function.Injective mat ∧ ∀ α, α ∈ Set.range mat ↔ ∃ d, matrix_degree_bounded.multiplier_structure D D d α
  eqv : ∀ g x, pr (g • x) = matrix_degree_bounded.transpose_2 (mat g) (pr x)
  op : ∀ A, A ∈ T.Op ↔ ∃ M, 0 < M ∧ ∀ g, ∀ γ ∈ D.tag_of M, mat g = matrix_degree_bounded.map_int_to_rat γ.1 → g ∈ A
  can : T.galois_invariance_graded_algebra_evaluation_complex ∧ T.n = good_dim D.L D.y₀
  sec : vec_2 D.n ℝ → T.X
  sc : ∀ y ∈ D.X, pr (sec y) = y ∧ ∀ g, ∃ s : ℂˣ, sec (matrix_degree_bounded.transpose_2 (mat g) y) = s • g • sec y ∧ s.1 = D.twisted_determinant (matrix_degree_bounded.le_pow_base_bound (mat g)) y ^ T.k
  theta_specialization : ∀ M j (f : vec_2 D.n ℝ → ℂ), 0 < M → (D.symplectic_change_of_basis M (T.k * j) f ↔ ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R), (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral j (g i) ∧
    ∀ a, ∀ γ ∈ D.tag_of M, mat a = matrix_degree_bounded.map_int_to_rat γ.1 → T.ρ a (g i) = g i) ∧ ∀ y ∈ D.X, f y = ∑ i, c i * T.ev (sec y) (g i))
structure Is {T : structure_equiv_lift} {D D' : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.galois_descent_data_approximation_admissibility) (M : ℕ) (m : T.main_structure_graded_algebra_evaluation_complex) : Prop where
  tag_of : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D'.tag_of M, α * o.mat g = matrix_degree_bounded.map_int_to_rat γ.1 * α
  deriv_coefficient_vanishing : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → Fin (C.r M))), (∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ M (matrix_degree_bounded.transpose_2 α (o.pr x)) (e i j)) ∧
    (∀ A ∈ C.𝒯 M, A.card ≤ m.e) ∧ ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, e i j = l
  property_under_scaling : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u, σ ζ = ζ → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) 1 → ∃ Φ, T.approximation_property_teichmuller_lift_congruence σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.tag_of N, α * o.mat g = matrix_degree_bounded.map_int_to_rat γ.1 * α → g ∈ A) → ∀ x x' v,
      C.is_Galois_equivariant_pair σ (matrix_degree_bounded.transpose_2 α (o.pr x)) (matrix_degree_bounded.transpose_2 α (o.pr x')) v → congruent_mod_n (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.projector_pair_structure σ Φ A x (s • x')
def germ_bijection_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) (D' : Fin l → data_bundle_almost_complex_lattice_automorphic) (C : ∀ i, (D' i).galois_descent_data_approximation_admissibility) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ),
  0 < l → (∀ i, (∃ d, matrix_degree_bounded.multiplier_structure D (D' i) d (α i)) ∧ 0 < M i ∧ 3 ∣ M i) → ∃ (T : structure_equiv_lift) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D), ∀ i, ∃ m, Is o (α i) (C i) (M i) m

open structure_equiv_lift
def uniform_good_prime_statement : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex), ∃ K₀ π s, m.filtration_submodule_set K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
  m.filtration_submodule_set K ∧ holds_for_all_large_primes_def fun p V => m.good_function_structure_probabilistic_independence_bounds V K π s p
def normal_subgroup_transfer_statement : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) V K π s (p : ℕ), p.Prime → m.filtration_submodule_set K → m.good_function_structure_probabilistic_independence_bounds V K π s p → ∀ A ∈ T.Op, A ≤ m.Γ →
  (A.subgroupOf m.Γ).Normal → (¬ p ∣ A.relIndex m.Γ ∨ ∃ x I τ, m.triplet_structure V x ∧ m.rational_point_def algebraic_closure_Q_in_C x ∧ V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧
    T.power_series_expansion_field_extension_approximation x (m.z (I 0)) (fun b => m.z (I b.succ)) τ ∧ ∀ f ∈ m.B V A, ∀ a, MvPowerSeries.coeff a (τ f) ∈ V) → m.frame_structure_pade_approximation_main V A
def equivariant_transfer_statement : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex) V K π s π' s' (p : ℕ) g, T.galois_invariance_graded_algebra_evaluation_complex → p.Prime → m.filtration_submodule_set K → m'.filtration_submodule_set K → m.good_function_structure_probabilistic_independence_bounds V K π s p →
  m'.good_function_structure_probabilistic_independence_bounds V K π' s' p → ∀ A ∈ T.Op, A ≤ m.Γ → A.map (MulAut.conj g).toMonoidHom ≤ m'.Γ → m.frame_structure_pade_approximation_main V A →
    m'.frame_structure_pade_approximation_main V (A.map (MulAut.conj g).toMonoidHom) → (∀ x, (∃ s : ℂˣ, m.triplet_structure V (s • x)) ↔ ∃ s : ℂˣ, m'.triplet_structure V (s • g • x)) → m.matroid_isomorphism V m' g
def jacobian_criterion_2 : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) V K π s (p : ℕ), p.Prime → m.filtration_submodule_set K → m.good_function_structure_probabilistic_independence_bounds V K π s p → m.integrality_expansion V → ∀ A ∈ T.Op, A ≤ m.Γ →
  m.frame_structure_pade_approximation_main V A → ∀ w w', m.height_bound_system V w → m.height_bound_system V w' → ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → w'.valuation (T.ι f) < 1

end almost_complex_lattice_automorphic.arithmetic_galois_representation_data
