import Proofs.valuation_subring_frobenius

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework
open Matrix MvPolynomial almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_degree_bounded (multiplier_structure transpose_2 map_int_to_rat le_pow_base_bound)

structure galois_representation_data where
  Y : Type
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [p_adic_norm_formula : IsIntegrallyClosed H]
  ev : Y → H →ₐ[ℂ] ℂ
  cm : Set Y
  den : ∀ f, (∀ y ∈ cm, ev y f = 0) → f = 0
  n : ℕ
  d : Fin n → Derivation ℂ H H
  G : Type
  [grp : Group G]
  [act : MulAction G Y]
  π : G →* (H ≃ₐ[ℂ] H)
  h_eval_equivariant : ∀ g f y, ev (g • y) (π g f) = ev y f
  galois_stability : ∀ g : G, ∀ y ∈ cm, g • y ∈ cm
  j : G → H
  ch : ∀ g, ∃ A : Matrix (Fin n) (Fin n) H, A.det = j g ∧ ∀ f p, d p (π g f) = ∑ q, A p q * π g (d q f)
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
attribute [instance] galois_representation_data.ring galois_representation_data.dom galois_representation_data.alg galois_representation_data.p_adic_norm_formula galois_representation_data.grp galois_representation_data.act
namespace galois_representation_data
variable (a : galois_representation_data)
def symplectic_change_of_basis (A : Subgroup a.G) (w : ℕ) (f : a.H) : Prop := ∀ g ∈ A, a.j g ^ w * a.π g f = f
def taylor_determinant (f : Fin (a.n + 1) → a.H) : a.H :=
  (Matrix.of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H).det
structure cartan_matrix_condition (Γ : Subgroup a.G) (w : ℕ) {κ : Type} (θ : κ → a.H) : Prop where
  op : Γ ∈ a.Op ∧ 0 < w
  full : ∀ i f, a.symplectic_change_of_basis Γ (w * i) f ↔ ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous i ∧ f = aeval θ P
  alg : ∀ y ∈ a.cm, ∀ i l, a.ev y (θ i) / a.ev y (θ l) ∈ algebraic_closure_Q_in_C
  theta_power_homogeneous_poly : ∀ I, ∃ Q : MvPolynomial κ algebraic_closure_Q_in_C, Q.IsHomogeneous ((a.n + 1) * w + 1) ∧ a.taylor_determinant (θ ∘ I) ^ w = aeval θ (map (algebraMap algebraic_closure_Q_in_C ℂ) Q)
  wz : ∀ y, ∃ I, a.ev y (θ (I 0) * a.taylor_determinant (θ ∘ I)) ≠ 0
def admissible_subgroup_condition (k : ℕ) : Prop := (∃ (Γ : _) (w r e : ℕ) (θ : Fin r → a.H), a.cartan_matrix_condition Γ w θ ∧ k = w * (e + 1)) ∧ ∀ A ∈ a.Op,
  (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → a.H), a.cartan_matrix_condition Γ w θ) ∧ ∀ w (f : Option (Fin (a.n + 1)) → a.H), (∀ o, a.symplectic_change_of_basis A w (f o)) →
    ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0
structure strong_group_action_data (Γ : Subgroup a.G) (w : ℕ) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) : Prop
    extends a.cartan_matrix_condition Γ w θ where
  idx : ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  embed_to_r_vector : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.symplectic_change_of_basis A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  model : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting Set.univ (fun y i => a.ev y (θ i)) 𝒯
structure structure_special_element_closure_congruence (σ : ℂ ≃+* ℂ) (Γ : ℕ → Subgroup a.G) (ℛ : ℕ → a.Y → a.Y → Prop) : Prop where
  cof : ∀ A ∈ a.Op, ∃ N, 0 < N ∧ Γ N ≤ A
  tot : ∀ N, 0 < N → (∀ y, ∃ y', ℛ N y y') ∧ (∀ y', ∃ y, ℛ N y y') ∧
    ∀ y y', ℛ N y y' → (y ∈ a.cm ↔ y' ∈ a.cm) ∧ ∀ L, L ∣ N → ℛ L y y'
  lin : ∀ N, 0 < N → ∃ (w r : ℕ) (θ : Fin r → a.H) (B : Matrix (Fin r) (Fin r) ℂ), a.cartan_matrix_condition (Γ N) w θ ∧ B.det ≠ 0 ∧
    ∀ y y', ℛ N y y' → valid_params_probabilistic_independence_bounds (fun i => σ (a.ev y (θ i))) (B *ᵥ fun i => a.ev y' (θ i))
structure germ_data_structure (T : structure_equiv_lift) where
  pt : ℂˣ × a.Y ≃ T.X
  g : a.G ≃* T.G
  sc : ∀ (s t : ℂˣ) y, s • pt (t, y) = pt (s * t, y)
  act : ∀ γ y, ∃ s : ℂˣ, pt (1, γ • y) = s • g γ • pt (1, y) ∧ s.1 = a.ev (γ • y) (a.j γ) ^ T.k
  op : ∀ A, A ∈ T.Op ↔ A.comap g.toMonoidHom ∈ a.Op
  can : T.galois_invariance_graded_algebra_evaluation_complex ∧ T.n = a.n
  jet_implies : ∀ b, ∃ f, ∀ y, a.ev y f = T.ev (pt (1, y)) b
  theta_specialization : ∀ A ∈ a.Op, ∀ i f, a.symplectic_change_of_basis A (T.k * i) f → ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R),
    (∀ e, T.cyclic_vector_property_cartan_subalgebra_spectral i (b e) ∧ ∀ γ ∈ A, T.ρ (g γ) (b e) = b e) ∧ ∀ y, a.ev y f = ∑ e, c e * T.ev (pt (1, y)) (b e)
  product_height : ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e, a.strong_group_action_data Γ w θ 𝒯 → T.k = w * (e + 1) →
    ∃ (m : T.main_structure_graded_algebra_evaluation_complex) (ε : m.κ ≃ (Fin (e + 1) → κ)), (∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ) ∧
      (∀ y i, T.ev (pt (1, y)) (m.z i) = ∏ l, a.ev y (θ (ε i l))) ∧ (∀ A ∈ 𝒯, A.card ≤ m.e) ∧
      (∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l) ∧
      ∃ E : Finset algebraic_closure_Q_in_C, ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.structure_special_element_closure_congruence σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
        (∀ y y', ℛ 1 y y' → valid_params_probabilistic_independence_bounds (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.approximation_property_teichmuller_lift_congruence σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
          ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
            ∃ s : ℂˣ, T.projector_pair_structure σ Φ A (pt (t, y)) (s • pt (t', y'))
end galois_representation_data
def main_existence_statement_galois_analytic_division_framework : Prop := ∀ (a : galois_representation_data) (k : ℕ), a.admissible_subgroup_condition k → ∃ T : structure_equiv_lift, T.k = k ∧ Nonempty (a.germ_data_structure T)
def analytic_division_lemma : Prop := ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (f b : (Fin n → ℂ) → ℂ), IsOpen Ω → IsPreconnected Ω → AnalyticOnNhd ℂ f Ω →
  AnalyticOnNhd ℂ b Ω → (∃ v ∈ Ω, b v ≠ 0) → (∀ v ∈ Ω, ∃ C : ℝ, ∀ᶠ u in nhds v, ‖f u‖ ≤ C * ‖b u‖) →
    ∃ h, AnalyticOnNhd ℂ h Ω ∧ ∀ v ∈ Ω, f v = b v * h v
def transfer_bounded_covering : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) d α, multiplier_structure D D' d α → ∃ j ∈ D.tempered_analytic_functions, j⁻¹ ∈ D.tempered_analytic_functions ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ (D = D' → α ≍ (1 : sq_matrix D.n ℚ) → j = 1) ∧
  (∀ f ∈ D'.tempered_analytic_functions, (fun y => f (transpose_2 α y)) ∈ D.tempered_analytic_functions) ∧ (∀ g g', D.matroid_isomorphism D g → D'.matroid_isomorphism D' g' → α * g = g' * α → ∀ y ∈ D.X,
    D'.twisted_determinant (le_pow_base_bound g') (transpose_2 α y) * j y = j (transpose_2 g y) * D.twisted_determinant (le_pow_base_bound g) y) ∧ ∀ (c : group_action_analytic_solution.chart_data_structure D) (c' : group_action_analytic_solution.chart_data_structure D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ),
      s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.tempered_analytic_functions) → ∀ y ∈ D.X, transfer_structure_congruence.taylor_determinant c (fun i x => f i (transpose_2 α x)) y * j y = s * transfer_structure_congruence.taylor_determinant c' (f ∘ Fin.cast e) (transpose_2 α y)
def existence_claim_2 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M, 0 < M → 3 ∣ M → ∃ (T : structure_equiv_lift) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex), Is o 1 C M m ∧
  good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin (C.r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * C.θ M y (ε i)
def main_conjunction_galois_analytic_division_framework : Prop := main_existence_statement_galois_analytic_division_framework → analytic_division_lemma → transfer_bounded_covering → germ_bijection_existence ∧ existence_claim_2

def valuation_integral_condition : Prop := derivations_valuations_frobenius.minimal_model_quantifier fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.frame_structure_pade_approximation_main V A → ∀ h ∈ m.A V ⊤, (∃ x, m.triplet_structure V x ∧ V.valuation (T.ev x h) = 1) →
  ∀ (l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.span_implies A) →
    (∀ x, m.triplet_structure V x → m.rational_point_def algebraic_closure_Q_in_C x → V.valuation (T.ev x h) = 1 → ∑ i, a i * T.ev x (f i) ∈ V) → ∀ c ∈ m.χ,
      ∃ (N r : ℕ) (a' : Fin r → V) (b : Fin r → m.B V A), ∀ x,
        T.ev x (m.monomial_two_var c) ^ N * ∑ i, a i * T.ev x (f i) = ∑ i, (a' i).1 * T.ev x (b i).1
def morphism_transfer_property : Prop := ∀ (T : structure_equiv_lift) (D D' : data_bundle_almost_complex_lattice_automorphic) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) α (C : D'.galois_descent_data_approximation_admissibility) M₀ m M w, (∃ d, multiplier_structure D D' d α) → 0 < M₀ → 3 ∣ M₀ → Is o α C M₀ m →
  0 < M → 3 ∣ M → good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D' M (C.θ M) w → ∀ A : Subgroup T.G, (∀ g, g ∈ A ↔ ∃ γ ∈ D'.tag_of M, α * o.mat g = map_int_to_rat γ.1 * α) →
    ∃ (b : (Fin T.k → Fin (C.r M)) → T.R) (s : T.X → ℂ),
    (∀ I, T.cyclic_vector_property_cartan_subalgebra_spectral w (b I) ∧ b I ∈ T.span_implies A ∧ ∀ x, s x ≠ 0 ∧ T.ev x (b I) = s x * ∏ l, C.θ M (transpose_2 α (o.pr x)) (I l)) ∧
    ∀ j, ∀ f ∈ T.span_implies A, T.cyclic_vector_property_cartan_subalgebra_spectral (w * j) f → ∃ P : MvPolynomial _ algebraic_closure_Q_in_C, P.IsHomogeneous j ∧ f = aeval b P

end almost_complex_lattice_automorphic.galois_analytic_division_framework
