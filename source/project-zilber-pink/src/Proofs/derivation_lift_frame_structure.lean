import Proofs.lie_algebra_derivation_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix MvPolynomial Filter Topology Complex
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is algebraic_closure_Q_in_C)
open matrix_degree_bounded (CoefficientData Frame le_pow_base_bound)
open galois_descent_framework (matrix_inverse_data analytic_at_point_galois_descent_framework)

structure main_structure_frame_derivation_lift {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) where
  M : Type
  [pair_action_identity : Field M]
  [alg : Algebra ℂ M]
  O : vec_2 D.n ℝ → Subalgebra ℂ M
  val : vec_2 D.n ℝ → M → ℂ
  ξ : vec_2 D.n ℂ →ₗ[ℂ] Derivation ℂ M M
  v : Fin K.N → M
  commutator_x : ∀ x z a, ξ x (ξ z a) - ξ z (ξ x a) = -ξ (ad D.L ℂ x *ᵥ z) a
  ch : ∀ x a, ξ x a = ∑ p, ξ x (v p) * ξ (K.Bᵀ p) a
  a2_2 : ∀ x, let Z := ad D.L M (K.B.map (algebraMap ℂ M) *ᵥ v)
    (fun p => ξ x (v p)) = K.A.map (algebraMap ℂ M) *ᵥ ((1 - Z + (2 : M)⁻¹ • Z ^ 2) *ᵥ (algebraMap ℂ M ∘ x))
  hom : ∀ y ∈ D.X, (∃ ε : O y →ₐ[ℂ] ℂ, ∀ a, ε a = val y a) ∧ (∀ p, v p ∈ O y ∧ val y (v p) = K.cd y p) ∧
    (∀ a, ∃ b ∈ O y, b ≠ 0 ∧ b * a ∈ O y) ∧ ∀ a ∈ O y, (val y a ≠ 0 → a⁻¹ ∈ O y) ∧ (∀ x, ξ x a ∈ O y) ∧
      (∀ᶠ x in 𝓝[D.X] y, a ∈ O x) ∧ analytic_at_point_galois_descent_framework D (val · a) y ∧ ((val · a) =ᶠ[𝓝[D.X] y] 0 → a = 0) ∧
      ∀ w, fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (ξ (K.B *ᵥ w) a)
  pull : ∀ g, matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D g → ∃ π : M ≃ₐ[ℂ] M, ∀ a, (∀ x, ξ x (π a) = π (ξ (g.map ofReal *ᵥ x) a)) ∧
    ∀ y ∈ D.X, (π a ∈ O y ↔ a ∈ O (g *ᵥ y)) ∧ (π a ∈ O y → val y (π a) = val (g *ᵥ y) a)
  coeff_is_integral : ∀ f ∈ D.tempered_analytic_functions, ∀ g ∈ D.tempered_analytic_functions, ∃ a, ∀ y ∈ D.X, g y ≠ 0 → a ∈ O y ∧ val y a * g y = f y
  lifted_char_poly_eval : ∀ N k, 0 < N → 3 ∣ N → 0 < k → ∀ y ∈ D.X, ∀ a ∈ O y,
    (∀ γ ∈ D.tag_of N, ∀ x ∈ D.X, a ∈ O x → a ∈ O (multiplicative_action_instance γ x) → val (multiplicative_action_instance γ x) a = val x a) → ∃ j f g, D.symplectic_change_of_basis N (k * j) f ∧
      D.symplectic_change_of_basis N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ O x → val x a * g x = f x
attribute [instance] main_structure_frame_derivation_lift.pair_action_identity main_structure_frame_derivation_lift.alg
def power_bound_property (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℂ) : Prop := ∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K) {n N : ℕ}
def main_structure_frame_derivation_lift.coprime_polynomial_existence (g : sq_matrix D.n ℚ) (π : μ.M ≃ₐ[ℂ] μ.M) : Prop := ∀ a, (∀ x, μ.ξ x (π a) = π (μ.ξ (le_pow_base_bound g *ᵥ x) a)) ∧
  ∀ y ∈ D.X, (π a ∈ μ.O y ↔ a ∈ μ.O (map_to_real_x g *ᵥ y)) ∧ (π a ∈ μ.O y → μ.val y (π a) = μ.val (map_to_real_x g *ᵥ y) a)
variable (n) in
structure derivation_basis_structure where
  t : Fin n → μ.M
  δ : Fin n → Derivation ℂ μ.M μ.M
  dt : ∀ i j, δ i (t j) = if i = j then 1 else 0
  ch : ∀ x a, μ.ξ x a = ∑ b, μ.ξ x (t b) * δ b a
  sp : ∀ b a, δ b a = ∑ p, δ b (μ.v p) * μ.ξ (K.Bᵀ p) a
variable {μ} (c : derivation_basis_structure μ n)
def derivation_basis_structure.structure_morphism (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ b, c.t b ∈ μ.O y ∧ ∀ a ∈ μ.O y, c.δ b a ∈ μ.O y
def derivation_basis_structure.row (w : List (Fin n)) (b : Fin n) : vec_2 D.n μ.M := fun k => w.foldr (c.δ · ·) (μ.ξ (Pi.single k 1) (c.t b))
def derivation_basis_structure.vanishing_up_to_order_k (y : vec_2 D.n ℝ) (k : ℕ) (x : vec_2 D.n ℂ) : Prop := ∀ w b, w.length ≤ k → (μ.val y ∘ c.row w b) ⬝ᵥ x = 0
structure Real {A : Type} [CommRing A] (P : subspace_data_structure A N n) (φ : A →+* μ.M) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  co : ∀ b, φ (P.t b) = c.t b ∧ (∀ a, φ (P.d b a) = c.δ b (φ a)) ∧ (φ ∘ P.l b) ᵥ* 𝓔 = c.row [] b ∧
    𝓔.map (c.δ b) = (P.Γ b).map φ * 𝓔
  lie : 𝓔.rank = N ∧ ∀ x, 𝓔 * ad D.L μ.M x = P.ad φ (𝓔 *ᵥ x) * 𝓔
def eigenvalue_scaling_condition_p_adic_valuation_galois_2 {A : Type} [CommRing A] (τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A) (φ : A →+* μ.M)
    (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (E₀ : Matrix (Fin N) (Fin D.n) ℂ) : Prop :=
  ∀ Q ∈ 𝒬, block_extract_lower_right φ 𝓔 (τ Q) = block_extract_lower_right (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M)) Q
variable (μ) {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex)
structure frame_ring_homomorphism_structure (ψ : T.F →+* μ.M) : Prop where
  val : ∀ x a z, Val ⊥ x a z ↔ ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z
  leading_coeff_det : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F), LinearIndependent algebraic_closure_Q_in_C z → ∑ i, z i • ψ (a i) = 0 → a = 0
  pull : ∀ g π, rho_structure g π → ∃ π', μ.coprime_polynomial_existence (o.mat g) π' ∧ ∀ a, ψ (π a) = π' (ψ a)
  inv : ∀ x, ∀ a ∈ μ.O (o.pr x), (∀ γ ∈ m.Γ, ∀ π, μ.coprime_polynomial_existence (o.mat γ) π → π a = a) →
    let S := Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}); ∃ g ∈ S, μ.val (o.pr x) g ≠ 0 ∧ a * g ∈ S
  co : ∀ n (a : local_chart_structure_nonvanishing_interpolation m n), ∃ c : derivation_basis_structure μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.monotone_predicate_le x → c.structure_morphism (o.pr x)
  cm : ∀ x, D.matrix_entrywise_bounded_analytic (o.pr x) → polynomial_data_structure x
  tag_of : ∀ γ ∈ m.Γ, ∃ β ∈ D.tag_of 3, o.mat γ = int_vec_to_rat β
end
def class_preserves_equivalence (D : data_bundle_almost_complex_lattice_automorphic) (s : CoefficientData) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop :=
  s.m = good_dim D.L D.y₀ ∧ Frame s D.y₀ E₀ ∧ E₀ * (-I • D.embed_right_real D.y₀) = diag_weight_shift s ℂ * E₀
def conclusion_holds (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K) {n : ℕ}, derivation_basis_structure μ n → Prop) : Prop := ∀ D K μ n c, @Q D K μ n c
def parametric_scheme (Q : ∀ {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (_ : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) {K : matrix_inverse_data D} (μ : main_structure_frame_derivation_lift K) (_ : T.F →+* μ.M) {n : ℕ} (_ : local_chart_structure_nonvanishing_interpolation m n),
    derivation_basis_structure μ n → T.X → Subring T.F → Prop) : Prop := ∀ T D o m K μ ψ n (a : local_chart_structure_nonvanishing_interpolation m n) (c : derivation_basis_structure μ n) x L, frame_ring_homomorphism_structure μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) → (∀ x, a.monotone_predicate_le x → c.structure_morphism (o.pr x)) → a.monotone_predicate_le x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → @Q T D o m K μ ψ n a c x L

def nonempty_field_extension : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D), Nonempty (main_structure_frame_derivation_lift K)
def good_matrix_product_closure : Prop := induction_on_is_predicate fun {_ D} o m => ∀ (K : matrix_inverse_data D) (μ : main_structure_frame_derivation_lift K), ∃ ψ, frame_ring_homomorphism_structure μ o m ψ
def subvariety_rank_equivalence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) ∨ (∀ y ∈ D.X, D.filter_add_step y *ᵥ x = 0) → power_bound_property D x
def bounded_conjugate_existence : Prop := conclusion_holds fun {_ _} μ {n} c => (∀ i j a, c.δ i (c.δ j a) = c.δ j (c.δ i a)) ∧ ∀ n' (c' : derivation_basis_structure μ n') (B : Subring μ.M),
  (∀ i, (∀ a ∈ B, c.δ i a ∈ B) ∧ ∀ j, c.δ i (c'.t j) ∈ B ∧ c'.δ j (c.t i) ∈ B) → ∀ k (w : Fin k → Fin n') b,
    c'.row (List.ofFn w) b - ∑ u : Fin k → Fin n, ∑ a, ((∏ j, c'.δ (w j) (c.t (u j))) * c.δ a (c'.t b)) • c.row (List.ofFn u) a ∈
      Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a}
def frame_orthogonality_property : Prop := conclusion_holds fun {D _} μ {_} c => (∀ x, power_bound_property D x → ∀ w b, c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) ∧ ∀ y, c.structure_morphism y →
  (∀ x, (c.vanishing_up_to_order_k y 0 x ↔ D.pm y *ᵥ x = 0) ∧ (c.vanishing_up_to_order_k y 1 x ↔ power_bound_property D (x - D.filter_add_step y *ᵥ x)) ∧ (c.vanishing_up_to_order_k y 2 x ↔ power_bound_property D x)) ∧
    ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ unit_conjugate y = if i = b then -I else 0
def algebraic_independence_property_frame_derivation_lift : Prop := conclusion_holds fun {D _} μ {n} c => ∀ y (B : Subring μ.M), D.matrix_entrywise_bounded_analytic y → c.structure_morphism y →
  (∀ a ∈ B, a ∈ μ.O y ∧ IsAlgebraic ℚ (μ.val y a) ∧ (μ.val y a ≠ 0 → a⁻¹ ∈ B) ∧ ∀ i, c.δ i a ∈ B) →
  (∀ α, D.matroid_isomorphism D α → map_to_real_x α *ᵥ y = y → ∃ π, μ.coprime_polynomial_existence α π ∧ ∀ b, π (c.t b) ∈ B) → ∃ (Ξ : Matrix (Fin D.n) (Fin n) ℂ)
    (G : Matrix (Fin n) (Fin D.n) ℂ), Ξ * G = D.pm y ∧ ∀ w b a, IsAlgebraic ℚ (((μ.val y ∘ c.row w b) ᵥ* Ξ) a)
def vector_vanishing_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D) (μ : main_structure_frame_derivation_lift K) (r : vec_2 D.n μ.M), (∀ x, power_bound_property D x → r ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) →
  ∀ y ∈ D.X, (∀ k, r k ∈ μ.O y) → (∀ᶠ x in 𝓝[D.X] y, D.matrix_entrywise_bounded_analytic x → (μ.val x ∘ r) ᵥ* D.pm x = 0) → r = 0
def cross_domain_galois_bound : Prop := parametric_scheme fun {_ _} _ _ {_} _ ψ {n} _ c _ L => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → ℂ) (f : ι → κ → L)
  (w : κ → List (Fin n)) (b : κ → Fin n), LinearIndependent algebraic_closure_Q_in_C z → ∑ i, z i • ∑ j, ψ (f i j) • c.row (w j) (b j) = 0 →
    ∀ i, ∑ j, ψ (f i j) • c.row (w j) (b j) = 0
def frame_rank_factorization : Prop := parametric_scheme fun {_ D} o _ {_} μ ψ {n} _ c x L => ∀ s E₀, class_preserves_equivalence D s E₀ → ∃ (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n)
  (r : List (Fin n) → Fin n → vec_2 s.N L), ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧ ∀ u a,
    c.row u a = (fun i => ψ (r u a i)) ᵥ* (of fun i => c.row (w i) (b i)) ∧ ∀ i, u.length < (w i).length → r u a i = 0
def adjoin_closure_property : Prop := parametric_scheme fun {_ D} _ _ {_} _ ψ {n} a c _ L => ∀ s E₀, class_preserves_equivalence D s E₀ → ∃ (P : subspace_data_structure L s.N n), ∃ 𝓔,
  P.base_change_data ∧ a.compatibility_condition_extension_data_boundedness P ∧ Real c P (ψ.comp L.subtype) 𝓔
def frame_existence_statement_frame_derivation_lift : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l), ∃ ν 𝒬 E₀, approx_condition_A s H ν 𝒬 ∧ class_preserves_equivalence D s E₀
def uniform_existence (Q : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (s : CoefficientData) {l : ℕ}, frobenius_lift_framework.graded_structure s.N l → Finset (MvPolynomial (Fin s.N) ℤ) → Matrix (Fin s.N) (Fin D.n) ℂ → Prop) :
    Prop := ∀ D s l H ν 𝒬 E₀, approx_condition_A s H ν 𝒬 → class_preserves_equivalence D s E₀ → @Q D s l H 𝒬 E₀
def joint_property_prop : Prop := uniform_existence fun D _ {_} _ 𝒬 E₀ => ∀ γ ∈ D.tag_of 3, ∀ Q ∈ 𝒬,
  block_extract_lower_right (Int.castRingHom ℂ) (E₀ * matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) Q = block_extract_lower_right (Int.castRingHom ℂ) E₀ Q
def realization_and_frame_condition : Prop := uniform_existence fun D s {_} H 𝒬 E₀ => ∀ (K : matrix_inverse_data D) (μ : main_structure_frame_derivation_lift K) (c : derivation_basis_structure μ s.m) (A : Type) [CommRing A] (P : subspace_data_structure A s.N s.m) φ 𝓔 y
  (ε : A →+* ℂ), P.base_change_data → Real c P φ 𝓔 → c.structure_morphism y → (∀ a, φ a ∈ μ.O y ∧ μ.val y (φ a) = ε a) → (∀ i k, 𝓔 i k ∈ μ.O y) ∧
    (∃ g, ∃ k ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), lie_subalgebra_carrier_condition P ε g ∧ g * 𝓔.map (μ.val y) = k * E₀) ∧ ∀ g, lie_subalgebra_carrier_condition P ε g →
      Frame s y (g * 𝓔.map (μ.val y)) ∧ (eigenvalue_scaling_condition_p_adic_valuation_galois_2 P.τ φ 𝓔 𝒬 E₀ →
        (matroid_isomorphism P 𝒬 ε g ↔ ∃ k ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), g * 𝓔.map (μ.val y) = k * E₀))
def separable_minpoly_factorization : Prop := uniform_existence fun D s {_} _ 𝒬 E₀ => ∀ T (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) m (K : matrix_inverse_data D) (μ : main_structure_frame_derivation_lift K) ψ (a : local_chart_structure_nonvanishing_interpolation m s.m) (c : derivation_basis_structure μ s.m) x
  (L : Subring T.F) (P : subspace_data_structure L s.N s.m) 𝓔, frame_ring_homomorphism_structure μ o m ψ → (∀ x, a.monotone_predicate_le x → c.structure_morphism (o.pr x)) → a.monotone_predicate_le x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → P.base_change_data → Real c P (ψ.comp L.subtype) 𝓔 → ∃ τ, eigenvalue_scaling_condition_p_adic_valuation_galois_2 τ (ψ.comp L.subtype) 𝓔 𝒬 E₀
def compatibility_transfer_condition_frame_derivation_lift : Prop := ∀ T D (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) m (K : matrix_inverse_data D) (μ : main_structure_frame_derivation_lift K) ψ N n (a a' : local_chart_structure_nonvanishing_interpolation m n) (c c' : derivation_basis_structure μ n) (A A' : Subring T.F)
  (P : subspace_data_structure A N n) (P' : subspace_data_structure A' N n) 𝓔 term_eqemvi g π π', frame_ring_homomorphism_structure μ o m ψ → P.base_change_data → P'.base_change_data → a.compatibility_condition_extension_data_boundedness P → a'.compatibility_condition_extension_data_boundedness P' →
    (∀ b f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → Real c P (ψ.comp A.subtype) 𝓔 →
    Real c' P' (ψ.comp A'.subtype) term_eqemvi → rho_structure g π → μ.coprime_polynomial_existence (o.mat g) π' → (∀ f, ψ (π f) = π' (ψ f)) → ∃ e,
      P.equivalence_conditions A.subtype P' (π.comp A'.subtype) a.d e ∧ term_eqemvi.map π' * (le_pow_base_bound (o.mat g)).map (algebraMap ℂ μ.M) = e.map ψ * 𝓔
def main_conjunction_of_hypotheses_frame_derivation_lift : Prop := galois_descent_framework.structure_nonempty_galois_descent_framework → transfer_structure_congruence.algebraic_integer_fixed_vector → zilber_pink_proof → hypotheses_implies_contradiction → smooth_implies_smooth_alt → main_axiom_system → evaluation_nonvanishing_frame_property_frame_derivation_lift_3 → hodge_locus_property → nonempty_field_extension → good_matrix_product_closure → adjoin_closure_property → frame_existence_statement_frame_derivation_lift → realization_and_frame_condition → separable_minpoly_factorization → compatibility_transfer_condition_frame_derivation_lift → lift_to_module_element

end almost_complex_lattice_automorphic.evaluation_subspace
