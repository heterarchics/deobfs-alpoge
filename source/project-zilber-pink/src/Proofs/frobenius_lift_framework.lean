import Proofs.adelic_cover_integral_basis

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.frobenius_lift_framework
open Matrix Complex data_bundle_almost_complex_lattice_automorphic

structure rule_entry (p : ℕ) where
  ν : AbsoluteValue ℂ ℝ
  σ : ℂ ≃+* ℂ
  le_add_dup : IsNonarchimedean ν
  hp : p.Prime ∧ ν p = (p : ℝ)⁻¹
  fr : ∀ a, ν (σ a) = ν a ∧ (ν a ≤ 1 → ν (σ a - a ^ p) < 1)
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {p n : ℕ} (v : rule_entry p)
def map_to_real_x (α : sq_matrix n ℚ) : sq_matrix n ℝ := α.map Rat.cast
def map_int_to_rat (A : sq_matrix n ℤ) : sq_matrix n ℚ := A.map Int.cast
def is_clearable_by_scaling (N : ℕ) (α : sq_matrix n ℚ) : Prop := 0 < N ∧ α.det ≠ 0 ∧ ∃ A B, map_int_to_rat A = (N : ℚ) • α ∧ map_int_to_rat B = (N : ℚ) • α⁻¹
def Eqv (p M : ℕ) (α β : sq_matrix n ℚ) : Prop := ∃ (j : ℕ) (A : sq_matrix n ℤ), (p : ℚ) ^ j • (α - β) = (M : ℚ) • map_int_to_rat A
def OpSubgroupStructure (p M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M.Coprime p
def trace_JAJA (y : vec_2 D.n ℝ) : ℝ := ⨆ i, v.ν (C.θ 3 y i)
def good_function_structure_probabilistic_independence_bounds (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = trace_JAJA C v y ^ T.card) ∧
  ∀ τ : ℂ ≃+* ℂ, (∀ a, v.ν (τ a) = v.ν a) → ∀ i j, τ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j
def complex_structure_matrix (M κ : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := f ∈ D.tempered_analytic_functions ∧ (∀ y ∈ D.X, v.ν (f y) ≤ trace_JAJA C v y ^ κ) ∧
  ∀ γ ∈ D.tag_of M, ∀ y ∈ D.X, ∀ s : ℂ, C.θ 3 (multiplicative_action_instance γ y) = s • C.θ 3 y → f (multiplicative_action_instance γ y) = s ^ κ * f y
def integrated (D : data_bundle_almost_complex_lattice_automorphic) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) (m : ℕ) : Prop :=
  Asymptotics.IsBigO (nhdsWithin y D.X) f fun x => ‖x - y‖ ^ m
def matrix_reduction_relation (E M : ℕ) (y₀ y₁ : vec_2 D.n ℝ) : Prop := ∀ κ m f, complex_structure_matrix C v M κ f → integrated D f y₀ m → ∃ (α : sq_matrix D.n ℚ) (j : ℕ),
  D.Hom D α ∧ p ^ j ≤ E ∧ is_clearable_by_scaling (p ^ j) α ∧ Eqv p M α 1 ∧
    v.ν (f (map_to_real_x α *ᵥ y₁)) ≤ trace_JAJA C v (map_to_real_x α *ᵥ y₁) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E)
structure germ_data_structure (y : vec_2 D.n ℝ) (γ : ℕ → sq_matrix D.n ℤ) (c E e : ℕ) (x : vec_2 D.n ℝ) (w : ℕ → gl_int D.n) (𝔱 : nat_le_mul_class D.n)
    (δ₀ δ : sq_matrix D.n ℚ) : Prop where
  tor : D.good_sequence_properties 𝔱 x ∧ (∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, is_clearable_by_scaling N δ₀
  galois_equivariant_pair_implies_approx_sequence : ∀ M, OpSubgroupStructure p M → w M ∈ D.tag_of 3 ∧ ∀ M', OpSubgroupStructure p M' → M ∣ M' → congruent_mod_n M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, is_clearable_by_scaling N δ) ∧ is_clearable_by_scaling (p ^ E) (δ ^ e) ∧
    ∀ M, OpSubgroupStructure p M → Eqv p M (map_int_to_rat (w M).1 * δ ^ e) (map_int_to_rat (γ M ^ (c * e) * (w M).1))
  step : ∀ M, OpSubgroupStructure p M → matrix_reduction_relation C v E M y (multiplicative_action_instance (w M) x) ∧ matrix_reduction_relation C v E M (multiplicative_action_instance (w M) x) y
  fix : ∀ M, OpSubgroupStructure p M → ∀ a, cast_vec_int_to_rat a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
def Sub (p E : ℕ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (y x : vec_2 D.n ℝ) (γ : ℕ → sq_matrix D.n ℤ) (w : ℕ → gl_int D.n) (𝔱 : nat_le_mul_class D.n) : Prop :=
  x ∈ D.shifted_set U y ∧ 𝔱 ≤ U ∧ (∀ M, OpSubgroupStructure p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, map_int_to_rat (w M).1 *ᵥ a ∈ U) ∧
  ∀ (N : ℕ) (g : sq_matrix D.n ℚ), OpSubgroupStructure p N → D.Hom D g → g *ᵥ cast_vec_int_to_rat t = cast_vec_int_to_rat t → is_clearable_by_scaling N g → (∃ A, map_int_to_rat (γ (N ^ 2)) * g = g * map_int_to_rat A) →
    Set.encard {Λ : Set (sq_matrix D.n ℚ) | ∃ (s : sq_matrix D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ is_clearable_by_scaling d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * map_int_to_rat (w (N ^ 2))⁻¹.1 * g * map_int_to_rat A}} ≤ E
def structure_morphism (γ : ℕ → sq_matrix D.n ℤ) (t : vec_2 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : vec_2 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ a - a) i ∧ (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ b - b) i) →
    ∀ i, (3 : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def commutant_of_lie_element (p E : ℕ) (γ : ℕ → sq_matrix D.n ℤ) (w : ℕ → gl_int D.n) (δ : sq_matrix D.n ℚ) : Prop :=
  (dedekind_zeta_nonvanishing → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, is_clearable_by_scaling (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧
  ∀ (N : ℕ) (g : sq_matrix D.n ℚ), OpSubgroupStructure p N → D.Hom D g → is_clearable_by_scaling N g → (∃ A, map_int_to_rat (γ (N ^ 2)) * g = g * map_int_to_rat A) →
    Set.encard {Λ : Set (sq_matrix D.n ℚ) | ∃ s ∈ Algebra.adjoin ℚ {δ}, ∃ d : ℕ, D.Hom D s ∧ d.Coprime N ∧ is_clearable_by_scaling d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : sq_matrix D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * map_int_to_rat (w (N ^ 2))⁻¹.1 * g * map_int_to_rat A}} ≤ E
def dvd_map (c p : ℕ) : ℕ := c * p ^ c * ∏ i ∈ Finset.Icc 1 c, (p ^ i - 1) ^ c
def existence_with_prime_r0 (P : data_bundle_almost_complex_lattice_automorphic → Prop) (S : zeta_measure_structure) : Prop := ∀ D, P D → ∃ (c : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : rule_entry p) y γ, c < p → v.σ ζ = ζ → good_function_structure_probabilistic_independence_bounds (S.C D) v y → (S.C D).is_Galois_equivariant_pair v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ commutant_of_lie_element p (p ^ c) γ w δ
def existence_with_lie_condition (P : data_bundle_almost_complex_lattice_automorphic → Prop) (S : zeta_measure_structure) : Prop := dedekind_zeta_nonvanishing → ∀ D, P D → ∃ c : ℕ, 0 < c ∧ ∀ y k η U (t : vec_2 D.n ℤ) (B : ℕ), (S.C D).monotone_predicate_le k y →
  (S.C D).bounded_growth_embeddings k y η → D.good_sequence_properties U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → (∀ i, |t i| ≤ B) → cast_vec_int_to_rat t ∈ U → (∀ a ∈ U, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c ∧ Module.finrank ℚ k₁ ≤ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : rule_entry p) γ, ¬ p ∣ r → (∀ a ∈ k ⊔ k₁, v.σ a = a) → (S.C D).is_Galois_equivariant_pair v.σ y y γ → structure_morphism γ t →
      ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ (E : ℝ) ≤ (X + p) ^ c ∧ Sub p E U t y x γ w 𝔱
def unipotent_approximation_property (S : zeta_measure_structure) : Prop := ∀ D y k, (S.C D).monotone_predicate_le k y → ∀ l (v : rule_entry l), ∃ (s : ℕ) (Z : Fin s → vec_2 D.n ℂ) (g : sq_matrix D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie (D.minimal_sub_object y) : Set (vec_2 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ,
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).is_Galois_equivariant_pair σ y y u → Filter.Tendsto
      (fun j => v.ν (MvPolynomial.eval (fun i => (u (l ^ j) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval
      (fun i => (g * (1 + (z - 1) • D.filter_add_step y + (z⁻¹ - 1) • D.pm y) * g⁻¹) i.1 i.2) Q = 0

structure graded_structure (n l : ℕ) where
  L : structure_alt_jac n
  wt : Fin n → Fin l → ℤ
  to_onnf_abbrev : ∀ i j k, L.c i k j ≠ 0 → wt k = wt i + wt j
  one : ∀ i j, wt i = wt j → wt i ≠ 0 → i = j
  torus_is_cartan_subalgebra : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)}
variable {l : ℕ} (H : graded_structure n l) {R : Type} [CommRing R]
def graded_structure.nat_poly_bound_growth_bound_predicates (lam : Fin l → ℤ) (ϖ : Rˣ) : sq_matrix n R := diagonal fun i => ((ϖ ^ (H.wt i ⬝ᵥ lam) : Rˣ) : R)
def graded_structure.K (A : Subring R) : Submonoid (sq_matrix n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧
  g = H.nat_poly_bound_growth_bound_predicates lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def graded_structure.parameter_conditions (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : sq_matrix n R) : Prop :=
  ∃ k ∈ H.K A, ∃ k' ∈ H.K A, b = k * H.nat_poly_bound_growth_bound_predicates μ ϖ * k'
def subgroup_lift_for_polynomials : Prop := ∀ n l (H : graded_structure n l) (μ : Fin l → ℤ), (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨
    H.wt i = 0) → (transpose_relation H.L ℚ).det ≠ 0 → ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
  IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
  ∀ lam b, H.parameter_conditions O.toSubring μ ϖ b → H.parameter_conditions O.toSubring μ ϖ (H.nat_poly_bound_growth_bound_predicates (-lam) ϖ * b * H.nat_poly_bound_growth_bound_predicates lam ϖ) →
    ∃ B : sq_matrix n (Polynomial F), (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = b ∧
      (B.map (Polynomial.eval 1)).IsDiag ∧ let A := (Polynomial.mapRingHom O.subtype).range
      let π := Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ
      H.parameter_conditions A μ π B ∧ H.parameter_conditions A μ π (H.nat_poly_bound_growth_bound_predicates (-lam) π * B * H.nat_poly_bound_growth_bound_predicates lam π)

end almost_complex_lattice_automorphic.frobenius_lift_framework
