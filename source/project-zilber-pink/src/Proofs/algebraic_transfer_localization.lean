import Proofs.bounded_monic_evaluation
import Proofs.integral_extn_automorphism
import Proofs.derivation_lift_frame_structure

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.C
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is algebraic_closure_Q_in_C)
open matrix_degree_bounded (CoefficientData tale_data_structure good_cover_properties le_pow_base_bound)
open galois_descent_framework (matrix_inverse_data)
open integral_extension_automorphism (arithmetic_data_bundle_integral_extension_automorphism filtration_structure_filtration_weight_decomposition auxiliary_data_weight_decomposition_proximity weight_decomposition_data good_homomorphism_data)
open M (adjoin_set_from_b variable_radius_two multiplicative_submultiplicative galois_analytic_division_framework bounded_integral_matrix is_bounded_element_bounded_integer_matrix_constructions quadratic_form_bound_span field_data)

section
variable (R : ℕ) {σ B : Type} [Fintype σ] [CommRing B] (ρ : σ → B)
def bounded_by_iterated (a : B) : Prop := ∃ P, spectral_gap_data R P ∧ a = aeval ρ P
def valuation_subring_compatibility_p_adic_valuation_galois_3 : Prop := Fintype.card σ ≤ R ∧ Subring.closure (Set.range ρ) = ⊤ ∧ complex_invariance R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ
def polynomial_system_rationality {N n : ℕ} (P : subspace_data_structure B N n) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := valuation_subring_compatibility_p_adic_valuation_galois_3 R ρ ∧
  (∀ b, bounded_by_iterated R ρ (P.t b) ∧ (∀ i, bounded_by_iterated R ρ (P.d b (ρ i))) ∧ ∀ i, bounded_by_iterated R ρ (P.l b i) ∧ ∀ j, bounded_by_iterated R ρ (P.Γ b i j)) ∧
  (∀ i, bounded_by_iterated R ρ (P.h i) ∧ ∀ j k, bounded_by_iterated R ρ (P.c i j k)) ∧ ∀ Q ∈ 𝒬, (P.τ Q).totalDegree ≤ R ∧ ∀ e, bounded_by_iterated R ρ ((P.τ Q).coeff e)
end
def tale_local_solution_existence (N R : ℕ) {s : CoefficientData} {σ B : Type} [CommRing B] (ρ : σ → B) (P : subspace_data_structure B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → (N : B) ∉ 𝔪 → ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : sq_matrix s.N U) (n : ℕ)
    (υ : Fin n → U) (q : Ideal U), IsUnit (N : U) ∧ ι.Etale ∧ matroid_isomorphism P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ valuation_subring_compatibility_p_adic_valuation_galois_3 R υ ∧ (∀ i, bounded_by_iterated R υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → differential_matrix_data P ι g d a → (∀ i, bounded_by_iterated R υ (d (υ i))) ∧ ∀ i, bounded_by_iterated R υ (a i)
def mod_p_lifting_condition (N₀ : ℕ) {s : CoefficientData} {B : Type} [CommRing B] (P : subspace_data_structure B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : B →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : sq_matrix s.N U) (y : U →+* k), ι.Etale ∧ matroid_isomorphism P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
structure good_data_structure_localization_algebraic_transfer (R : ℕ) (s : CoefficientData) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop
    extends approx_condition_A s H μ 𝒬 where
  sz : choice_admissibility s.L R ∧ l ≤ R ∧ (∀ i a, |H.wt i a| ≤ R) ∧ (∀ a, |μ a| ≤ R) ∧ ∀ Q ∈ 𝒬, spectral_gap_data R Q
  out : ∃ S : Finset (sq_matrix s.N ℚ), (∀ δ ∈ S, ∀ i j, vanishing_ideal_cone_geometry R (δ i j)) ∧ ∀ g, Lie.is_good_transform H.L g → ∃ δ ∈ S, ∃ k ∈ algebraic_group_decomposition.G H ⊤ ⊤, g = k * le_pow_base_bound δ
  lang : ∀ (p e : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → R < p → 0 < e → ∀ g : sq_matrix s.N k, Lie.is_good_transform H.L g →
    Commute g (diag_weight_shift s k) → (∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : sq_matrix s.N k, Lie.is_good_transform H.L u ∧
      Commute u (diag_weight_shift s k) ∧ (∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u
variable (F : ℕ → ℕ)
def uniform_in_R (Q : ∀ (_ : ℕ) {σ B : Type} [Fintype σ] [CommRing B], (σ → B) → Prop) : Prop :=
  ∀ R (σ B : Type) [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] (ρ : σ → B), growth_param_conditions R → valuation_subring_compatibility_p_adic_valuation_galois_3 R ρ → Q R ρ
def bounded_denominator_property : Prop := uniform_in_R fun R _ B _ _ ρ => ∀ (ι : Type) [Fintype ι] (a : ι → B) b, Fintype.card ι ≤ R → (∀ i, bounded_by_iterated R ρ (a i)) → bounded_by_iterated R ρ b →
  (∀ x : B →+* ℂ, (∀ i, x (a i) = 0) → x b = 0) → ∃ N e : ℕ, 0 < N ∧ N ≤ F R ∧ e ≤ F R ∧ ∃ c : ι → B, (∀ i, bounded_by_iterated (F R) ρ (c i)) ∧
    N * b ^ e = ∑ i, c i * a i
def localization_transfer : Prop := uniform_in_R fun R _ B _ _ ρ => ∀ n (t : Fin n → B) (N : ℕ), (∀ b, bounded_by_iterated R ρ (t b)) → 0 < N →
  good_homomorphism_data (algebraMap B (Localization.Away (N : B)) ∘ t) → good_homomorphism_data (algebraMap B (Localization.Away ((F R).factorial : B)) ∘ t)
def finite_irreducible_components_conjecture : Prop := uniform_in_R fun R _ B _ _ ρ => ∀ (s : CoefficientData) l (H : frobenius_lift_framework.graded_structure s.N l) μ 𝒬 (P : subspace_data_structure B s.N s.m), good_data_structure_localization_algebraic_transfer R s H μ 𝒬 → P.base_change_data → polynomial_system_rationality R ρ P 𝒬 →
  (∀ ε : B →+* ℂ, ∃ g, matroid_isomorphism P 𝒬 ε g) → good_homomorphism_data (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t) →
    ∀ N, 0 < N → (F R).factorial ∣ N → mod_p_lifting_condition N P 𝒬 ∧ tale_local_solution_existence N (F N) ρ P 𝒬
def localization_stability : Prop := ∀ R N (s : CoefficientData) (σ B B' : Type) [CommRing B] [CommRing B'] [Algebra B B'] [IsLocalization.Away (N : B) B'] (ρ : σ → B)
  (P : subspace_data_structure B s.N s.m) P' 𝒬, P.p_adic_field_data (algebraMap B B') 𝒬 P' → tale_local_solution_existence N R ρ P 𝒬 →
    tale_local_solution_existence 1 R (algebraMap B B' ∘ ρ) P' 𝒬
def TransferData (R : ℕ) {K : filtration_structure_filtration_weight_decomposition} (ζ : 𝓞 K) : Prop := vanishing_ideal_cone_geometry R ζ ∧ K = .adjoin ℚ {((ζ : K) : ℂ)}
def existence_of_generator : Prop := ∀ R, growth_param_conditions R → ∃ (ζ : 𝓞 (adjoin_set_from_b R)) (N : ℕ), 0 < N ∧ N ≤ F R ∧ TransferData (F R) ζ ∧
  (∀ z, vanishing_ideal_cone_geometry R z → bounded_by_iterated (F R) ![((ζ : adjoin_set_from_b R) : ℂ), (N : ℂ)⁻¹] z) ∧ (∀ a : 𝓞 (adjoin_set_from_b R), ((a : adjoin_set_from_b R) : ℂ) ∈ Subring.closure {((ζ : adjoin_set_from_b R) : ℂ), (N : ℂ)⁻¹}) ∧
    Ab (F R) fun p V => ∀ a ∈ adjoin_set_from_b R, V.valuation a < 1 → a / p ∈ V

def approx_pair_polynomial_approximation_bounds_2 (D : data_bundle_almost_complex_lattice_automorphic) (α : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) : Prop := map_to_real_x α *ᵥ y = y ∧ ∃ (V : ValuationSubring ℂ) (e : ℂ), e ≠ 0 ∧ V.valuation e < 1 ∧
  LinearMap.range (D.pm y).mulVecLin ≤ ⨆ l, ⨆ _ : V.valuation l = V.valuation e, Module.End.eigenspace (le_pow_base_bound α).mulVecLin l
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n : ℕ} (c : evaluation_subspace.derivation_basis_structure μ n)
def inner_product_of_Z_up (w : List (Fin n)) (b : Fin n) (w' : List (Fin n)) (b' : Fin n) : μ.M := c.row w b ⬝ᵥ (transpose_relation D.L μ.M)⁻¹ *ᵥ c.row w' b'
def invariant_under_symmetry (a : μ.M) : Prop := ∀ γ ∈ D.tag_of 3, ∀ π, μ.coprime_polynomial_existence (int_vec_to_rat γ) π → π a = a
end
def submodule_ad_invariance : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (W : Submodule ℂ (vec_2 D.n ℂ)), (∀ x, power_bound_property D x → x ∈ W) → (∀ γ ∈ D.tag_of 3, ∀ x ∈ W, le_pow_base_bound (int_vec_to_rat γ) *ᵥ x ∈ W) →
  ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W
def lie_bound_existence : Prop := conclusion_holds fun {D _} μ {n} c => ∀ N α π y (P : subspace_data_structure μ.M N n) (e Z : sq_matrix N μ.M) (w : Fin N → List (Fin n)) (b : Fin N → Fin n),
  D.matroid_isomorphism D α → approx_pair_polynomial_approximation_bounds_2 D α y → μ.coprime_polynomial_existence α π → c.structure_morphism y → (∀ i, P.t i = c.t i ∧ invariant_under_symmetry (c.t i) ∧ ∀ a, P.d i a = c.δ i a) →
  (∀ i j, (P.l i j ∈ μ.O y ∧ invariant_under_symmetry (P.l i j)) ∧ ∀ k, P.Γ i j k ∈ μ.O y ∧ invariant_under_symmetry (P.Γ i j k) ∧ e j k ∈ μ.O y ∧ Z j k ∈ μ.O y ∧ invariant_under_symmetry (Z j k)) →
  Z * (of fun i => P.cons_vector (w i) (b i)) = 1 → (P.l.map (μ.val y)).rank = n →
  (∀ i, e.map (P.d i) + e * P.Γ i = P.derivation_image π.toRingHom (P.d i) * e) → P.l.map π * e = (of fun b i => P.d i (π (P.t b))) * P.l →
    ∀ u a, c.row u a = (P.cons_vector u a ᵥ* Z) ᵥ* of fun i => c.row (w i) (b i)
def existence_of_special_p : Prop := parametric_scheme fun {_ D} o _ {_} μ ψ {n} a c x L => ∀ s E₀, class_preserves_equivalence D s E₀ → ∃ (P : subspace_data_structure L s.N n) (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n),
  P.base_change_data ∧ a.compatibility_condition_extension_data_boundedness P ∧ Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i)) ∧ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧
    ∀ i, (w i).length ≤ 2 ∧ P.cons_vector (w i) (b i) = Pi.single i 1 ∧ (P.h i = 0 ∨ P.h i = -1)
def morphism_scalar_multiple : Prop := conclusion_holds fun {D _} μ {n} c => ∀ N (A : Type) [CommRing A] (P : subspace_data_structure A N n) (φ : A →+* μ.M) 𝓔, Real c P φ 𝓔 →
  𝓔 * (transpose_relation D.L μ.M)⁻¹ * 𝓔ᵀ * (of fun i j => φ (P.c i * P.c j).trace) = 1 ∧
    ∀ b j k, φ ((P.l b ᵥ* P.c j) k) = φ (∑ i, (P.l i k * P.cons_vector [i] b j - P.l i j * P.cons_vector [i] b k))
def eigenvalue_proportionality_localization_algebraic_transfer : Prop := induction_on_is_predicate fun {T D} o m => ∀ (K : matrix_inverse_data D) (h : K.N = T.n), ∃ t : ℂ, t ≠ 0 ∧ ∀ I, ∀ y ∈ D.X, T.ev (o.sec y) (m.J I) =
  t * transfer_structure_congruence.taylor_determinant K.tochart_data_structure (fun i x => T.ev (o.sec x) (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k
abbrev boolean_formula (n : ℕ) := (Fin 3 → Option (Fin n)) × Fin n
def log_ratio_expr {n : ℕ} (u : boolean_formula n) : List (Fin n) := (List.ofFn u.1).reduceOption
section
variable (R : ℕ) {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex)
def theta_function_properties_trace_identities_and_valuation_bounds : Prop := D.n ≤ R ∧ bounded_integral_matrix m R ∧ ∃ x g, approx_pair_polynomial_approximation_bounds_2 D (o.mat g) (o.pr x) ∧ is_bounded_element_bounded_integer_matrix_constructions m R x ∧ quadratic_form_bound_span m R m g
def height_growth_structure (ξ : T.X) (ε : T.F →+* ℂ) : Prop := field_data ξ ∧ ∀ f, Val ⊥ ξ f (ε f)
def morphism_compatibility_structure {n : ℕ} (a : local_chart_structure_nonvanishing_interpolation m n) (S : T.R → Prop) (f : T.F) : Prop := ∃ e ≤ R, ∃ Φ ∈ T.span_implies m.Γ, S Φ ∧
  T.cyclic_vector_property_cartan_subalgebra_spectral (e * (T.k * (T.n + 1) + 2)) Φ ∧ T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ
end
def minimal_model_quantifier (Q : ∀ {T : structure_equiv_lift} (_ : T.main_structure_graded_algebra_evaluation_complex) (_ : ℕ), T.X → (T.F →+* ℂ) → Prop) : Prop := M.universal_under_hypothesis fun _ m R => ∀ ξ ε, height_growth_structure ξ ε → Q m R ξ ε
def property_preservation : Prop := minimal_model_quantifier fun {_} m R ξ ε => ∀ n (a : local_chart_structure_nonvanishing_interpolation m n) i f, a.monotone_predicate_le ξ → triangular_group_structure ℂ R (variable_radius_two m ξ) (ε f) → triangular_group_structure ℂ (F R) (variable_radius_two m ξ) (ε (a.d i f))
def finite_set_extension_localization_algebraic_transfer : Prop := minimal_model_quantifier fun {T} m R ξ ε => ∀ (ι : Type) [Fintype ι] (f : ι → T.F), Fintype.card ι ≤ R → triangular_group_structure ℂ R (variable_radius_two m ξ) (ε ∘ f) →
  ∃ S : (ι → ℂ) → Prop, complex_invariance (F R) S ∧ S (ε ∘ f) ∧ ∀ v, S v → ∃ x, ∀ i, Val ⊥ x (f i) (v i)
def bilinear_evaluation_property : Prop := minimal_model_quantifier fun {T} m R ξ ε => ∀ D (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (K : matrix_inverse_data D) (μ : main_structure_frame_derivation_lift K) ψ n (a a' : local_chart_structure_nonvanishing_interpolation m n) (c c' : evaluation_subspace.derivation_basis_structure μ n) g π, frame_ring_homomorphism_structure μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ψ (a'.t b) = c'.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → μ.coprime_polynomial_existence (o.mat g) π →
  quadratic_form_bound_span m R m g → a.monotone_predicate_le ξ → a'.monotone_predicate_le ξ → ∃ κ : boolean_formula n → boolean_formula n → T.F, triangular_group_structure ℂ (F R) (variable_radius_two m ξ) (fun u v => ε (κ u v)) ∧
    (∀ x, a.monotone_predicate_le x → a'.monotone_predicate_le (g • x) → ∀ u v, ∃ z, Val ⊥ x (κ u v) z) ∧ ∀ u, (π ∘ c'.row (log_ratio_expr u) u.2) ᵥ* (le_pow_base_bound (o.mat g)).map (algebraMap ℂ μ.M) =
      ∑ v, ψ (κ u v) • c.row (log_ratio_expr v) v.2
def minimal_model_scheme (Q : ∀ {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (_ : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (_ : ℕ) (s : CoefficientData) (_ : Matrix (Fin s.N) (Fin D.n) ℂ) {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K}
    (_ : T.F →+* μ.M), local_chart_structure_nonvanishing_interpolation m s.m → evaluation_subspace.derivation_basis_structure μ s.m → Prop) : Prop := induction_on_is_predicate fun {_ D} o m => ∀ R s E₀ (K : matrix_inverse_data D) (μ : main_structure_frame_derivation_lift K) ψ (a : local_chart_structure_nonvanishing_interpolation m s.m)
  (c : evaluation_subspace.derivation_basis_structure μ s.m), theta_function_properties_trace_identities_and_valuation_bounds R o m → class_preserves_equivalence D s E₀ → frame_ring_homomorphism_structure μ o m ψ → (∃ x, a.monotone_predicate_le x) → (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) →
    (∀ x, a.monotone_predicate_le x → c.structure_morphism (o.pr x)) → Q o m R s E₀ ψ a c
def h_main_conjunction (S : ∀ {T : structure_equiv_lift}, T.main_structure_graded_algebra_evaluation_complex → ℕ → T.R → Prop) : Prop := minimal_model_scheme fun {_ _} _ m R _ _ _ _ ψ a c => ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 →
  ∃ f, ψ f = inner_product_of_Z_up c w b w' b' ∧ morphism_compatibility_structure (F R) m a (S m (F R)) f
def scaled_convexity_bound (S : ∀ {T : structure_equiv_lift}, T.main_structure_graded_algebra_evaluation_complex → ℕ → T.R → Prop) : Prop := minimal_model_scheme fun {_ D} _ m R s E₀ _ μ ψ a c => ∀ l (H : frobenius_lift_framework.graded_structure s.N l) ν 𝒬, good_data_structure_localization_algebraic_transfer R s H ν 𝒬 →
  ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), (∀ i, (w i).length ≤ 2) → ∀ Q ∈ 𝒬, ∀ e, ∃ f, morphism_compatibility_structure (F R) m a (S m (F R)) f ∧
    ψ f = (block_extract_lower_right (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M) * (transpose_relation D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) Q).coeff e
def trivial_set_property : Prop := h_main_conjunction F (fun _ _ _ => True) ∧ scaled_convexity_bound F fun _ _ _ => True
def short_word_property_target : Prop := h_main_conjunction F multiplicative_submultiplicative
def matrix_coefficient_property_target : Prop := scaled_convexity_bound F multiplicative_submultiplicative
def complex_minimal_model_property : Prop := induction_on_is_predicate fun {T D} o m => ∀ R s l (H : frobenius_lift_framework.graded_structure s.N l) ν 𝒬 E₀ R' (q : Fin 2 → algebraic_closure_Q_in_C), theta_function_properties_trace_identities_and_valuation_bounds R o m → good_data_structure_localization_algebraic_transfer R s H ν 𝒬 → class_preserves_equivalence D s E₀ →
  F R ≤ R' → (∀ i, vanishing_ideal_cone_geometry R' (q i)) → (∀ z, vanishing_ideal_cone_geometry (F R) z → bounded_by_iterated R' q z) → ∃ (r : ℕ) (a : Fin r → main_hypothesis_bundle_derivation_property_equivalence o m H 𝒬 E₀), (∀ x, D.matrix_entrywise_bounded_analytic (o.pr x) → polynomial_data_structure x) ∧
    (∀ i j, multiplier_structure (a i) (a j)) ∧ (∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, multiplicative_submultiplicative m (F R) (b j)) ∧ m.monomial_two_var c ^ k = ∑ j, b j * (a j).u) ∧
    ∀ j, ↑(a j).cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → (a j).A, polynomial_system_rationality (F R') ρ (a j).P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap algebraic_closure_Q_in_C T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z ((a j).I 0))

section
variable (R : ℕ) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition}
def valuation_matrix_data {N : ℕ} (g : tale_data_structure C s K N) : Prop := ∃ (n : ℕ) (υ : Fin n → g.R) (ζ : 𝓞 K), valuation_subring_compatibility_p_adic_valuation_galois_3 R υ ∧ TransferData R ζ ∧ bounded_by_iterated R υ (g.o ζ) ∧ (∀ l, bounded_by_iterated R υ (g.f l)) ∧
  ∀ b, g.t b ∈ Set.range g.f ∧ (∀ i, bounded_by_iterated R υ (g.d b (υ i))) ∧ ∀ i, bounded_by_iterated R υ (g.A b i)
def valid_witness_condition (W : arithmetic_data_bundle_integral_extension_automorphism D C s K) : Prop := W.k ≤ R ∧ ∃ ζ, TransferData R ζ ∧ ∀ j, (∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) ∧
  ∃ ρ : Option (Fin (C.r 3)) → W.S j, (∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) ∧ tale_local_solution_existence 1 R ρ (W.P j) W.𝒬
end
def main_existence_statement_localization_algebraic_transfer : Prop := induction_on_is_predicate fun {T D} o m => ∀ (C : D.galois_descent_data_approximation_admissibility) ε R s l (H : frobenius_lift_framework.graded_structure s.N l) ν 𝒬 E₀, Is o 1 C 3 m → valuation_lifting.linear_constraints C o m ε →
  theta_function_properties_trace_identities_and_valuation_bounds R o m → good_data_structure_localization_algebraic_transfer R s H ν 𝒬 → class_preserves_equivalence D s E₀ → vanishing_ideal_cone_geometry R (C.ζ 3) → ∃ R' ≤ F R, ∃ N₀ ≤ F R, R ≤ R' ∧ 0 < N₀ ∧ R.factorial ∣ N₀ ∧
    ∃ (W : arithmetic_data_bundle_integral_extension_automorphism D C s (adjoin_set_from_b R')) (ψ : W.F ≃+* T.F), valid_witness_condition (F R) W ∧ auxiliary_data_weight_decomposition_proximity o m ε W ψ ∧
    (∀ p (v : matrix_degree_bounded.transcendental_witness p), p.Prime → ¬ p ∣ N₀ → ∀ a ∈ adjoin_set_from_b R', v.V.valuation a < 1 → a / p ∈ v.V) ∧
    ∀ G : W.main_axioms_valuation_subring_equivalence H N₀ → W.main_axioms_valuation_subring_equivalence H N₀, weight_decomposition_data (G · |>.fin) ∧ weight_decomposition_data (G · |>.gen) ∧ weight_decomposition_data (G · |>.block_to_move_alt) ∧ weight_decomposition_data (G · |>.etale_and_subring) ∧
      weight_decomposition_data (G · |>.main_matrix_factorization_conclusion) ∧ weight_decomposition_data (G · |>.fr) ∧ weight_decomposition_data (G · |>.perturbed_matrix) ∧ weight_decomposition_data (G · |>.hk)
def group_decomposition_property_localization_algebraic_transfer : Prop := integral_extension_automorphism.main_conclusion_scheme fun {_ C s _} W _ _ N => ∀ R, valid_witness_condition R W → W.global_condition N → ∃ 𝒢, W.is_complete_family N 𝒢 ∧ good_cover_properties C s 𝒢 ∧ ∀ g ∈ 𝒢, valuation_matrix_data R g

end fast_growing_bounds_algebraic.C
