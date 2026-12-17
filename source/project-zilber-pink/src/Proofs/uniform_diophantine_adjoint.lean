import Proofs.frobenius_lift_framework
import Proofs.spectral_diophantine_framework

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.uniform_diophantine_structural_data
open Matrix Complex data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling Eqv OpSubgroupStructure trace_JAJA matrix_reduction_relation commutant_of_lie_element dvd_map graded_structure)

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {p n : ℕ} (v : rule_entry p)
def good_function_structure_probabilistic_independence_bounds (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = trace_JAJA C v y ^ T.card) ∧
  ∀ i j (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (C.θ 3 y i / C.θ 3 y j - q) < ε
structure germ_data_structure (r₀ : ℕ) (y : vec_2 D.n ℝ) (γ : ℕ → sq_matrix D.n ℤ) (c E e : ℕ) (x : vec_2 D.n ℝ) (w : ℕ → gl_int D.n) (𝔱 : nat_le_mul_class D.n)
    (δ₀ δ : sq_matrix D.n ℚ) : Prop where
  tor : D.good_sequence_properties 𝔱 x ∧ (∀ b, b ∈ 𝔱 ↔ ∀ a ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, is_clearable_by_scaling N δ₀
  sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
  galois_equivariant_pair_implies_approx_sequence : ∀ M, OpSubgroupStructure p M → w M ∈ D.tag_of 3 ∧ ∀ M', OpSubgroupStructure p M' → M ∣ M' → congruent_mod_n M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, is_clearable_by_scaling N δ) ∧ is_clearable_by_scaling (p ^ E) (δ ^ e) ∧
    IsIntegral ℤ ((p : ℚ) ^ c • δ) ∧ ∀ M, OpSubgroupStructure p M → Eqv p M (map_int_to_rat (w M).1 * δ ^ e) (map_int_to_rat (γ M ^ (c * e) * (w M).1))
  one : ∀ j : ℕ, ∃ (d : ℕ) (A : sq_matrix D.n ℤ), d.Coprime (3 * r₀) ∧ let M := (3 * r₀) ^ (j + 1)
    (d : ℚ) • (map_int_to_rat (w M).1 * δ - map_int_to_rat (γ M ^ c * (w M).1)) = (M : ℚ) • map_int_to_rat A
  step : ∀ M, OpSubgroupStructure p M → matrix_reduction_relation C v E M y (multiplicative_action_instance (w M) x) ∧ matrix_reduction_relation C v E M (multiplicative_action_instance (w M) x) y
  fix : ∀ M, OpSubgroupStructure p M → ∀ a, cast_vec_int_to_rat a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
section
variable (D : data_bundle_almost_complex_lattice_automorphic) (r₀ : ℕ) [Fact r₀.Prime]
def bounded_representation_data (h : vec_2 D.n ℚ_[r₀]) : Prop :=
  ∃ s : Finset ℤ, Polynomial.aeval (ad D.L ℚ_[r₀] h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def growth_param_conditions (U₀ : nat_le_mul_class D.n) : Prop := ∀ a : vec_2 D.n ℚ_[r₀], (minpoly ℚ_[r₀] (ad D.L ℚ_[r₀] a)).Separable →
  (∀ x ∈ U₀, ad D.L ℚ_[r₀] a *ᵥ (fun i => (x i : ℚ_[r₀])) ∈
    Submodule.span ℚ_[r₀] ((fun (x : vec_2 D.n ℚ) i => (x i : ℚ_[r₀])) '' (U₀ : Set (vec_2 D.n ℚ)))) →
  ∃ h h', bounded_representation_data D r₀ h ∧ bounded_representation_data D r₀ h' ∧ ad D.L ℚ_[r₀] h *ᵥ a = 0 ∧
    (∀ b b', ad D.L ℚ_[r₀] h *ᵥ b = 0 → ad D.L ℚ_[r₀] h *ᵥ b' = 0 → ad D.L ℚ_[r₀] b *ᵥ b' = 0) ∧
    ∀ b, ad D.L ℚ_[r₀] a *ᵥ b = 0 ↔ ad D.L ℚ_[r₀] h' *ᵥ b = 0
def theta_function_properties_trace_identities_and_valuation_bounds (y : vec_2 D.n ℝ) : Prop := ∃ U₀, D.good_sequence_properties U₀ y ∧ growth_param_conditions D r₀ U₀
end
def prime_existence_in_cover : Prop := ∀ D U₀, Top.good_subspace_with_prime_rank D U₀ → ∃ (r₀ : ℕ) (_ : Fact r₀.Prime), 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ real_span_lie U₀ → theta_function_properties_trace_identities_and_valuation_bounds D r₀ y
def structure_morphism (r₀ : ℕ) (γ : ℕ → sq_matrix D.n ℤ) (t : vec_2 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : vec_2 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ a - a) i ∧
    (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ b - b) i) → ∀ i, (r₀ : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def valuation_subring_condition_uniform_diophantine_structural_data (S : zeta_measure_structure) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) σ y u U, (S.C D).is_Galois_equivariant_pair σ y y u → D.good_sequence_properties U y → perm_agreeing_below u U U
def existence_with_prime_r0 (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : rule_entry p) y γ, theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → congruent_mod_n r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → good_function_structure_probabilistic_independence_bounds (S.C D) v y → (S.C D).is_Galois_equivariant_pair v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ commutant_of_lie_element p (p ^ c') γ w δ
def existence_with_lie_condition (S : zeta_measure_structure) : Prop := dedekind_zeta_nonvanishing → ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : vec_2 D.n ℤ) (B : ℕ), theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → D.good_sequence_properties U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B →
  (∀ i, |t i| ≤ B) → cast_vec_int_to_rat t ∈ U → (∀ a ∈ U, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : rule_entry p) γ, ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).is_Galois_equivariant_pair v.σ y y γ → congruent_mod_n r₀ (γ r₀) 1 → structure_morphism r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        frobenius_lift_framework.Sub p E U t y x γ w 𝔱
def unipotent_approximation_property (S : zeta_measure_structure) : Prop := ∀ D y k, (S.C D).monotone_predicate_le k y → ∀ l (v : rule_entry l), ∃ (s : ℕ) (Z : Fin s → vec_2 D.n ℂ) (g : sq_matrix D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie (D.minimal_sub_object y) : Set (vec_2 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : sq_matrix D.n ℚ) (Q : MvPolynomial (Fin D.n × Fin D.n) ℂ),
    (∀ a, A *ᵥ a ∈ Submodule.span ℚ {b | ∃ x ∈ D.minimal_sub_object y, ∃ x' ∈ D.minimal_sub_object y, b = ad D.L ℚ x *ᵥ x'}) →
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).is_Galois_equivariant_pair σ y y u → Filter.Tendsto (fun j => v.ν (MvPolynomial.eval
      (fun i => ((map_int_to_rat (u (l ^ j)) * A) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (fun i =>
      (g * (1 + (z - 1) • D.filter_add_step y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * A.map (Rat.cast : ℚ → ℂ)) i.1 i.2) Q = 0

variable {l : ℕ} (H : graded_structure n l) (Ψ : Set (Fin l → ℤ)) {R : Type} [CommRing R]
def units_subgroup (A : Subring R) : Submonoid (sq_matrix n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧
  u⁻¹.1 ∈ A ∧ g = H.nat_poly_bound_growth_bound_predicates lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def parameter_conditions (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : sq_matrix n R) : Prop :=
  ∃ k ∈ units_subgroup H Ψ A, ∃ k' ∈ units_subgroup H Ψ A, b = k * H.nat_poly_bound_growth_bound_predicates μ ϖ * k'
def def_null_condition (A : Subring R) (ϖ : Rˣ) (lam : Fin l → ℤ) (k : sq_matrix n R) : Prop :=
  k ∈ units_subgroup H Ψ A ∧ H.nat_poly_bound_growth_bound_predicates (-lam) ϖ * k * H.nat_poly_bound_growth_bound_predicates lam ϖ ∈ units_subgroup H Ψ A
def Loc (Q : ∀ {n l : ℕ} (_ : graded_structure n l) (_ : Set (Fin l → ℤ)) (_ : ℕ) (F : Type) [Field F], ValuationSubring F → Fˣ → Prop) :
    Prop := ∀ n l (H : graded_structure n l) (Ψ : AddSubgroup (Fin l → ℤ)),
  (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨ H.wt i = 0) → (transpose_relation H.L ℚ).det ≠ 0 →
  (∀ f : Fin n → ℤ, (∀ i j k, H.L.c i k j ≠ 0 → f k = f i + f j) → ∃ lam, ∀ i, f i = H.wt i ⬝ᵥ lam) →
  ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
    IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
    Q H Ψ c F O ϖ
def factorization_via_weight_shift : Prop := Loc fun H Ψ _ _ _ O ϖ => ∀ μ lam b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → parameter_conditions H Ψ O.toSubring μ ϖ b →
  parameter_conditions H Ψ O.toSubring μ ϖ (H.nat_poly_bound_growth_bound_predicates (-lam) ϖ * b * H.nat_poly_bound_growth_bound_predicates lam ϖ) → ∃ μ' k₀ k k',
    (∃ w ∈ units_subgroup H Ψ O.toSubring, ∀ u, w * H.nat_poly_bound_growth_bound_predicates μ u = H.nat_poly_bound_growth_bound_predicates μ' u * w) ∧ def_null_condition H Ψ O.toSubring ϖ lam k₀ ∧
    def_null_condition H Ψ O.toSubring ϖ (lam + μ') k ∧ def_null_condition H Ψ O.toSubring ϖ lam k' ∧ b = k₀ * k * H.nat_poly_bound_growth_bound_predicates μ' ϖ * k'
def local_matrix_polynomial_property : Prop := Loc fun H Ψ c F _ O ϖ => ∀ lam k, def_null_condition H Ψ O.toSubring ϖ lam k → ∃ B : sq_matrix _ (Polynomial F),
  (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ (B.map (Polynomial.eval 1)).IsDiag ∧
    def_null_condition H Ψ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) lam B
def gl2_subgroup_generation_uniform_diophantine_structural_data : Prop := ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ G : Subgroup (GL (Fin 2) (ZMod p)),
  (∀ g : GL (Fin 2) (ZMod p), g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : ZMod p, (h.1 - a • (1 : sq_matrix 2 (ZMod p))).det ≠ 0) → G = ⊤

end almost_complex_lattice_automorphic.uniform_diophantine_structural_data
