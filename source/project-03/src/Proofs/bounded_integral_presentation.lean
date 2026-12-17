module
public import Proofs.bounded_kernel_lift_degree

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype
open scoped Nat

section
variable {K ι : Type} [Field K] [CharZero K]

abbrev adjoin_range_bounded_integral_presentation (w : ι → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range w)

def ring_closure_with_inverse (N : ℕ) (w : ι → K) : Subring K := Subring.closure (insert (N : K)⁻¹ (Set.range w))

abbrev kernel_eval_hom (w : ι → K) : Ideal (MvPolynomial ι ℤ) := RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K)

def lead_from_matrix (w : ι → K) (u : MvPolynomial ι ℤ) {k : Type} [Field k] (ω : k) : Ideal (MvPolynomial ι k) :=
  (kernel_eval_hom w).map (int_to_ring_map k) ⊔ Ideal.span {int_to_ring_map k u - C ω}

structure auxiliary_polynomial_system_height_bound_transcendence (g : ℕ) (w : ι → K) where
  dim : ℕ
  base : Fin dim → MvPolynomial ι ℤ
  prim : MvPolynomial ι ℤ
  lead : ℕ
  eqn : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  minimal : Polynomial (MvPolynomial (Fin dim) ℤ)
  den : MvPolynomial (Fin dim) ℤ
  num : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  size : dim ≤ g ∧ lead ≤ g ∧ (∀ k, main_estimates_and_descent g (base k)) ∧ main_estimates_and_descent g prim ∧
    (∀ l, bounded_univariate_poly_of_mv g (eqn l) ∧ bounded_univariate_poly_of_mv g (num l)) ∧ bounded_univariate_poly_of_mv g minimal ∧ main_estimates_and_descent g den
  indep : AlgebraicIndependent ℚ fun k => aeval w (base k)
  h_lead_pos : 0 < lead
  h_eqn_monic : ∀ l, (eqn l).Monic
  eval_in_ideal_2 : ∀ l, (eqn l).eval₂ (aeval base).toRingHom (lead • (X l : MvPolynomial ι ℤ)) ∈ kernel_eval_hom w
  minimal_monic : minimal.Monic
  poly_height_bound : ∀ q : Polynomial (MvPolynomial (Fin dim) ℤ),
    q.eval₂ (aeval base).toRingHom prim ∈ kernel_eval_hom w ↔ minimal ∣ q
  den_ne_zero : den ≠ 0
  den_mul : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom prim ∈ kernel_eval_hom w
end

def mv_poly_approximation_relation (g : ℕ) {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) : Prop := ∃ f : Fin g → MvPolynomial σ ℤ,
  (∀ j, f j ∈ I ∧ main_estimates_and_descent g (f j)) ∧ ∀ F ∈ I, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f)

variable (G : ℕ → ℕ)

def existence_of_special_polynomials : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g w →
  Nonempty (auxiliary_polynomial_system_height_bound_transcendence (G g) w)

def additive_pair_structure : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g w →
  mv_poly_approximation_relation (G g) (kernel_eval_hom w)

def matrix_equivalence : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.good_tuple_structure_truncated_gauge_approximation g w → E.good_tuple_structure_truncated_gauge_approximation g v → card κ ≤ g → ∃ (m : ℕ) (A : Matrix (Fin m) κ (MvPolynomial ι ℤ)),
    choice_admissibility (G g) A ∧ ∀ a : κ → E.K, (∀ j, a j ∈ gen w) →
      ((∀ s, ∑ j, a j * v (j, s) = 0) ↔ ∀ i, ∑ j, aeval w (A i j) * a j = 0)

def full_equivalence_data : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K) (x : μ → E.K), E.good_tuple_structure_truncated_gauge_approximation g w → E.good_tuple_structure_truncated_gauge_approximation g v → E.good_tuple_structure_truncated_gauge_approximation g x → card κ ≤ g →
  (∃ a : κ → adjoin_range_bounded_integral_presentation w, ∀ s, x s = ∑ j, a j * v (j, s)) → ∃ (N : ℕ) (a : κ → MvPolynomial ι ℤ), 0 < N ∧ N ≤ G g ∧
    (∀ j, main_estimates_and_descent (G g) (a j)) ∧ ∀ s, N * x s = ∑ j, aeval w (a j) * v (j, s)

def module_generation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.good_tuple_structure_truncated_gauge_approximation g w → E.good_tuple_structure_truncated_gauge_approximation g v → card κ ≤ g → ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ,
    (∀ i j, main_estimates_and_descent (G g) (b i j)) ∧ (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
    ∀ N, N ≠ 0 → (G g)! ∣ N → ∀ a : κ → ring_closure_with_inverse N w, (∀ s, ∑ j, a j * v (j, s) = 0) →
      ∃ z : Fin (G g) → ring_closure_with_inverse N w, ∀ j, (a j : E.K) = ∑ i, z i * aeval w (b i j)

def smoothness_transfer_bounded_integral_presentation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (w : ι → E.K) (z : κ → E.K),
  E.good_tuple_structure_truncated_gauge_approximation g w → E.good_tuple_structure_truncated_gauge_approximation g z → Algebra.FormallySmooth (adjoin_range_bounded_integral_presentation w) (Algebra.adjoin (adjoin_range_bounded_integral_presentation w) (Set.range z)) →
    ∀ N, N ≠ 0 → (G g)! ∣ N → Algebra.Smooth (ring_closure_with_inverse N w) (Algebra.adjoin (ring_closure_with_inverse N w) (Set.range z))

def irreducibility_transfer : Prop := ∀ (g : ℕ) (σ : Type) [Fintype σ] (Φ : Polynomial ℤ)
  (W : Polynomial (MvPolynomial (Option σ) ℤ)), card σ ≤ g → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  W.Monic → bounded_univariate_poly_of_mv g W → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ ℂ)).toRingHom)) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom)

def prime_ideal_transfer_bounded_integral_presentation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ)
  (Φ : Polynomial ℤ), E.good_tuple_structure_truncated_gauge_approximation g w → main_estimates_and_descent g u → Φ.Monic → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  Polynomial.aeval u Φ ∈ kernel_eval_hom w → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (lead_from_matrix w u ω).IsPrime) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → (lead_from_matrix w u ω).IsPrime ∧
    ∀ h, main_estimates_and_descent g h → h ∉ kernel_eval_hom w → int_to_ring_map k h ∉ lead_from_matrix w u ω ∧ ∀ h', main_estimates_and_descent g h' →
      (∀ x ∈ adjoin_range_bounded_integral_presentation w, aeval w h' * x / aeval w h ∈ adjoin_range_bounded_integral_presentation w → x / aeval w h ∈ adjoin_range_bounded_integral_presentation w) →
        ∀ x, int_to_ring_map k h' * x ∈ lead_from_matrix w u ω ⊔ Ideal.span {int_to_ring_map k h} → x ∈ lead_from_matrix w u ω ⊔ Ideal.span {int_to_ring_map k h}

def integral_span : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g w →
  ∃ z : Fin (G g) → E.K, E.good_tuple_structure_truncated_gauge_approximation (G g) z ∧ (∀ i, z i ∈ gen w ∧ IsIntegral (adjoin_range_bounded_integral_presentation w) (z i)) ∧
    ∀ x ∈ gen w, IsIntegral (adjoin_range_bounded_integral_presentation w) x → x ∈ Submodule.span (adjoin_range_bounded_integral_presentation w) (Set.range z)

section l_function_analytic
variable {τ L : Type} [Field L] [Algebra (MvPolynomial τ ℚ) L]

def height_bound_valuation_framework (M : Submodule (MvPolynomial τ ℚ) L) : Prop :=
  ∀ x : L, (∀ π : MvPolynomial τ ℚ, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ M) → x ∈ M

def divisor_set (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ) : Set L :=
  {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = D • y}

def coeff_submodule (J : Set L) : Set L := {y | ∀ x ∈ J, y * x ∈ J}
end l_function_analytic

def universal_property_template_bounded_integral_presentation (P : ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
    [Algebra (FractionRing (MvPolynomial τ ℚ)) L], Subalgebra (MvPolynomial τ ℚ) L → MvPolynomial τ ℚ → Prop) : Prop :=
  ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
    [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L] (O : Subalgebra (MvPolynomial τ ℚ) L)
    (D : MvPolynomial τ ℚ), O.toSubmodule.FG → D ≠ 0 → (∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) → P τ L O D

def trace_divisibility_criterion_bounded_integral_presentation_3 : Prop := universal_property_template_bounded_integral_presentation fun τ L _ _ _ _ O D => ∀ x ∈ O, x ∈ divisor_set O D ↔ ∀ z ∈ O, ∀ i,
  ∃ c : MvPolynomial τ ℚ, Algebra.trace (FractionRing (MvPolynomial τ ℚ)) L (x * z) * algebraMap _ _ (pderiv i D) =
    algebraMap _ _ (D * c)

def integral_closure_extension_bounded_integral_presentation : Prop := universal_property_template_bounded_integral_presentation fun τ L _ _ _ _ O D => ∃ O' : Subalgebra (MvPolynomial τ ℚ) L,
  (O' : Set L) = coeff_submodule (divisor_set O D) ∧ O ≤ O' ∧ O'.toSubmodule.FG ∧
    (height_bound_valuation_framework O.toSubmodule → height_bound_valuation_framework O'.toSubmodule) ∧
    (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O)

def descending_module_chain : Prop := ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] (δ : ℕ) (e : Fin δ → L)
  (D : MvPolynomial τ ℚ) (M : ℕ → Submodule (MvPolynomial τ ℚ) L), Function.Injective (algebraMap (MvPolynomial τ ℚ) L) →
  LinearIndependent (MvPolynomial τ ℚ) e → D ≠ 0 → Monotone M → (∀ i, e i ∈ M 0) → (∀ j, height_bound_valuation_framework (M j)) →
  (∀ j, ∀ x ∈ M j, D • x ∈ Submodule.span (MvPolynomial τ ℚ) (Set.range e)) → ∃ j ≤ δ * D.totalDegree, M (j + 1) ≤ M j

def integral_basis_extension : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (z : Fin g → E.K) (D : MvPolynomial E.τ ℤ) (O : Subring E.K),
  E.good_tuple_structure_truncated_gauge_approximation g z → main_estimates_and_descent g D → D ≠ 0 → (O : Set E.K) = Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range z) →
  (∀ x ∈ gen (Sum.elim E.y z), IsIntegral (adjoin_range_bounded_integral_presentation E.y) x → aeval E.y D * x ∈ O) →
  ∃ z' : Fin (G g) → E.K, E.good_tuple_structure_truncated_gauge_approximation (G g) z' ∧ (Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range z') : Set E.K) =
    coeff_submodule {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}

def conjunction_of_six_properties_bounded_integral_presentation : Prop := additive_pair_structure G ∧ full_equivalence_data G ∧ module_generation G ∧ smoothness_transfer_bounded_integral_presentation G ∧ prime_ideal_transfer_bounded_integral_presentation G ∧ integral_span G

def approximation_condition_weighted_triple_approximation : Prop := size_bound_class.entropy_admissibility G ∧ size_bound_class.submodule_power_decomposition G

def bounded_integer_combination_independence : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), (∀ k i, (ℓ k i).natAbs ≤ G g) ∧
    E.good_tuple_structure_truncated_gauge_approximation (G g) (fun k => ∑ i, ℓ k i * z i) ∧ AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def bounded_integer_combination_adjoin : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (w : ι → E.K), E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ n : ι → ℤ,
    (∀ l, (n l).natAbs ≤ G g) ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {∑ i, (n i : E.K) * w i}

def polynomial_height_bound_bounded_integral_presentation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (q : MvPolynomial E.τ ℤ), card E.τ ≤ g →
  bounded_dependence_with_constant g E.y (aeval E.y q) → main_estimates_and_descent (G g) q

def lift_preserves_independence_bounded_integral_presentation : Prop := ∀ G G', level_relation 1 G G' → size_bound_class.inverse_and_integer_relation_preservation G → size_bound_class.exists_nonzero_deriv_poly G → bounded_integer_combination_independence G'
def lift_preserves_adjoin_property : Prop := ∀ G G', Lift G G' → size_bound_class.number_field_p_adic_transfer G → size_bound_class.exists_nonzero_deriv_poly G → bounded_integer_combination_adjoin G'
def lift_preserves_polynomial_bound_bounded_integral_presentation : Prop := ∀ G G', Lift G G' → polynomial_height_bound_bounded_integral_presentation G'
def prop_forall_n_implies : Prop := ∀ G G', Lift G G' → approximation_condition_weighted_triple_approximation G → bounded_integer_combination_independence G → bounded_integer_combination_adjoin G → polynomial_height_bound_bounded_integral_presentation G →
  existence_of_special_polynomials G'
def lift_preserves_bounded_integral_presentation_2 : Prop := ∀ G G', Lift G G' → diophantine_height_bounds G → existence_of_special_polynomials G → additive_pair_structure G'
def lift_preserves_bounded_integral_presentation_3 : Prop := ∀ G G', Lift G G' → approximation_condition_weighted_triple_approximation G → matrix_equivalence G'
def lift_preserves_bounded_integral_presentation_4 : Prop := ∀ G G', Lift G G' → diophantine_height_bounds G → additive_pair_structure G → matrix_equivalence G → full_equivalence_data G'
def localization_and_integral_closure : Prop := ∀ G G', Lift G G' → diophantine_height_bounds G → additive_pair_structure G → matrix_equivalence G → module_generation G'
def lift_preserves_bounded_integral_presentation_6 : Prop := ∀ G G', Lift G G' → diophantine_height_bounds G → additive_pair_structure G → smoothness_transfer_bounded_integral_presentation G'
def lift_preserves_bounded_integral_presentation_7 : Prop := ∀ G G', Lift G G' → factorial_in_ideal_from_nonvanishing G → irreducibility_transfer G'
def lift_preserves_bounded_integral_presentation_8 : Prop := ∀ G G', Lift G G' → approximation_condition_weighted_triple_approximation G → diophantine_height_bounds G → existence_of_special_polynomials G → additive_pair_structure G → full_equivalence_data G →
  irreducibility_transfer G → prime_ideal_transfer_bounded_integral_presentation G'
def lift_preserves_conditional : Prop := trace_divisibility_criterion_bounded_integral_presentation_3 → ∀ G G', Lift G G' → approximation_condition_weighted_triple_approximation G → module_generation G → integral_basis_extension G'
def triple_preserves_conditional : Prop := integral_closure_extension_bounded_integral_presentation → descending_module_chain → ∀ G G', level_relation 1 G G' → approximation_condition_weighted_triple_approximation G → existence_of_special_polynomials G → integral_basis_extension G →
  integral_span G'

def iterated_exp_growth : ℕ → ℕ := iterated_99_composition^[6] fun b => (b + 2) ^ (b + 2)

def combined_conclusion_height_bound_roth_theorem : Prop := field_matrix_nullstellensatz_bound ∧ good_function_structure_probabilistic_independence_bounds iterated_exp_growth ∧ Computable iterated_exp_growth ∧ (∀ g, iterated_exp_growth g ≤ ack 11 (g + 5)) ∧
  lift_chain_structure iterated_exp_growth fun G => approximation_condition_weighted_triple_approximation G ∧ diophantine_height_bounds G ∧ conjunction_of_six_properties_bounded_integral_presentation G

end bounded_height_framework.bounded_integral_presentation
