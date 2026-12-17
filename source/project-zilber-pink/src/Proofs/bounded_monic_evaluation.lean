import Proofs.bounded_resolution
import Proofs.bounded_complex_properties
import Proofs.valuation_lifting_main
import Proofs.filtration_convergence_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation Matrix MvPolynomial
open matrix_degree_bounded (transcendental_witness multiplier_structure toroidal_decomposition_data map_int_to_rat transpose_2 admissible_moduli has_good_index ramification_controlled_set chain_and_tails_property mellin_transform_zeta span_condition_with_coprimality_and_red)

def adjoin_set_from_b (b : ℕ) : filtration_structure_filtration_weight_decomposition := .adjoin ℚ {z | vanishing_ideal_cone_geometry b z}
def positive_dot_set (b : ℕ) (P : ∀ p, transcendental_witness p → Prop) : Prop := Ab b fun p V => ∀ h, P p ⟨V, h⟩
def cartan_matrix_condition (b : ℕ) (P : ∀ p, transcendental_witness p → Prop) : Prop := positive_dot_set b fun p v => weight_data_structure_analytic_structural_axioms (adjoin_set_from_b b) v.V p → P p v
section
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (R : ℕ)
def variable_radius_two (x : T.X) : m.κ → ℂ := fun i => T.ev x (m.z i)
def multiplicative_submultiplicative (f : T.R) : Prop := ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, analytic_path_structure R P ∧ f = aeval m.z P
def bounded_moment_condition (f : T.R) : Prop := ∃ Q : Polynomial T.R, Q.Monic ∧ Q.natDegree ≤ R ∧ (∀ i, multiplicative_submultiplicative m R (Q.coeff i)) ∧ Q.eval f = 0
def galois_analytic_division_framework : Prop := growth_param_conditions R ∧ Fintype.card m.κ ≤ R ∧ m.e ≤ R ∧ T.n ≤ R ∧ T.k ≤ R ∧ complex_invariance R (· ∈ Set.range (variable_radius_two m))
def bounded_integral_matrix : Prop := galois_analytic_division_framework m R ∧ ∀ I, multiplicative_submultiplicative m R (m.J I)
def is_bounded_element_bounded_integer_matrix_constructions (x : T.X) : Prop := coordinate_integrality ℂ R (variable_radius_two m x)
def quadratic_form_bound_span (m' : T.main_structure_graded_algebra_evaluation_complex) (g : T.G) : Prop := ∀ j, bounded_moment_condition m R (T.ρ g⁻¹ (m'.z j))
def field_data (ξ : T.X) : Prop := Function.Injective (T.ev ξ)
def AuxiliaryDataStructure {T₀ : structure_equiv_lift} (m₀ : T₀.main_structure_graded_algebra_evaluation_complex) (L : lifting_condition_integrality_embedding_bounded T₀ T) : Prop := L.N ≤ R ∧ ∀ a i, bounded_moment_condition m R (L.lam a (m₀.z i))
end
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def universal_under_hypothesis (P : ∀ T : structure_equiv_lift, T.main_structure_graded_algebra_evaluation_complex → ℕ → Prop) : Prop := ∀ T m R, galois_analytic_division_framework m R → P T m R
def universal_under_enhanced_hypothesis (P : ∀ T : structure_equiv_lift, T.main_structure_graded_algebra_evaluation_complex → ℕ → Prop) : Prop := ∀ T m R, bounded_integral_matrix m R → P T m R

def closure_under_transitivity : Prop := K.is_pull_family ℂ fun α β _ _ R => ∀ (a : α) (b : β) (c : ℂ), triangular_group_structure ℂ R a b → triangular_group_structure ℂ R (a, b) c → triangular_group_structure ℂ (F R) a c
def matrix_vector_solution_existence : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (A : Matrix μ ν (MvPolynomial σ algebraic_closure_Q_in_C)), growth_param_conditions R → Fintype.card σ ≤ R →
  Fintype.card ν ≤ R → (∀ i j, analytic_path_structure R (A i j)) → Ab (F R) fun _ V => ∀ L, adjoin_set_from_b R ≤ L → ∀ x, (∀ i a, ((A *ᵥ x) i).coeff a ∈ V.comap (algebraMap algebraic_closure_Q_in_C ℂ) ∧
    (((A *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, A *ᵥ y = A *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L
def h_prime_avoidance_finite_basis : Prop := universal_under_hypothesis fun T m R => (RingHom.ker (aeval m.z : MvPolynomial m.κ algebraic_closure_Q_in_C →ₐ[algebraic_closure_Q_in_C] T.R) = .span {P | analytic_path_structure (F R) P ∧ aeval m.z P = 0}) ∧
  (∃ ξ : T.X, field_data ξ) ∧ (∃ x, is_bounded_element_bounded_integer_matrix_constructions m (F R) x) ∧ ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ), (∀ i, |s i| ≤ F R ∧ ∀ b, |π b i| ≤ F R) ∧
    let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    AlgebraicIndependent algebraic_closure_Q_in_C x ∧ ∀ i, IsIntegral (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)) (m.z i) ∧ ∃ D ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range x), D ≠ 0 ∧
      D * m.z i ∈ Algebra.adjoin algebraic_closure_Q_in_C (insert (∑ i, s i • m.z i) (Set.range x))
def main_conclusion_algebraic_characterization : Prop := universal_under_hypothesis fun T m R => ∀ f, (∀ ξ, field_data ξ → triangular_group_structure ℂ R (variable_radius_two m ξ) (T.ev ξ f) → bounded_moment_condition m (F R) f) ∧ (bounded_moment_condition m R f →
  (∀ x, triangular_group_structure ℂ (F R) (variable_radius_two m x) (T.ev x f)) ∧ (Ab R fun _ V => f ∈ m.B V ⊥) ∧ (∀ j ≤ R, T.cyclic_vector_property_cartan_subalgebra_spectral j f → f ∈ T.span_implies m.Γ → multiplicative_submultiplicative m (F R) f) ∧
    ∃ A, valuation_frobenius_approximation.OpSubgroupStructure m A ∧ f ∈ T.span_implies A ∧ A.relIndex m.Γ ∣ R.factorial)
def evaluation_range_property : Prop := universal_under_hypothesis fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R), Fintype.card ι ≤ R → (∀ i, bounded_moment_condition m R (u i)) →
  complex_invariance (F R) (· ∈ Set.range fun x => (variable_radius_two m x, fun i => T.ev x (u i)))
def field_containment_structure {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) {ι : Type} (a : ι → T.R) (f : T.R) : Prop :=
  ∃ q ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z ∪ Set.range a), q ≠ 0 ∧ q * f ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z ∪ Set.range a)
def main_conclusion_scheme (P : ∀ (T : structure_equiv_lift) (_ : T.main_structure_graded_algebra_evaluation_complex) (_ : ℕ) (ι : Type) [Fintype ι], (ι → T.R) → Prop) : Prop := universal_under_hypothesis fun T m R =>
  ∀ (ι : Type) [Fintype ι] (a : ι → T.R), Fintype.card ι ≤ R → (∀ i, bounded_moment_condition m R (a i) ∧ ∃ j ≤ R, T.cyclic_vector_property_cartan_subalgebra_spectral j (a i)) → P T m R ι a
def spanning_set_property : Prop := main_conclusion_scheme fun T m R _ _ a => ∃ s : Finset T.R, s.card ≤ F R ∧ (∀ u ∈ s, field_containment_structure m a u ∧ bounded_moment_condition m (F R) u ∧ ∃ j ≤ F R, T.cyclic_vector_property_cartan_subalgebra_spectral j u) ∧
  ∀ f, field_containment_structure m a f → f ∈ Submodule.span (m.A ⊤ ⊤) (s : Set T.R)
def commuting_scaling_property : Prop := main_conclusion_scheme fun T m R ι _ a => ∀ (u : ι → T.R), ∀ j ≤ R, a ≠ 0 → (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral j (u i) ∧ field_containment_structure m a (u i) ∧ ∀ l, u i * a l = u l * a i) →
  (∀ x, ∃ i, T.ev x (u i) ≠ 0) → ∃ c : algebraic_closure_Q_in_C, c ≠ 0 ∧ ∀ i, bounded_moment_condition m (F R) (c • u i)
def ring_homomorphism_transfer : Prop := universal_under_hypothesis fun T m R => ∀ ξ (e : T.Ω →+* ℂ) (t t' : Fin T.n → T.F), field_data ξ → (∀ f, e (T.ι f) = T.ev ξ f) →
  triangular_group_structure ℂ R (variable_radius_two m ξ) (fun b => (e (T.φ (t b)), e (T.φ (t' b)))) → triangular_group_structure ℂ (F R) (variable_radius_two m ξ) (e (T.atom_2 t' / T.atom_2 t))

def uniform_good_prime_statement : Prop := universal_under_enhanced_hypothesis fun T m R => ∃ π s d D, d ≤ F R ∧ T.cyclic_vector_property_cartan_subalgebra_spectral d D ∧ ∀ b, F R ≤ b → m.filtration_submodule_set (adjoin_set_from_b b) ∧ Ab (F b) fun p V => m.good_function_structure_probabilistic_independence_bounds V (adjoin_set_from_b b) π s p ∧
  ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), derivations_valuations_frobenius.divisibility_structure r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, hat_map_def r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral (d + j) a.1 ∧ r D' * b = r a
def universal_equivalence_and_implication_subgroup_valuation_equivalence : Prop := universal_under_hypothesis fun T m R => (∀ m' g, galois_analytic_division_framework m' R → quadratic_form_bound_span m R m' g → quadratic_form_bound_span m' (F R) m g⁻¹ ∧ (∀ f, bounded_moment_condition m' R f → bounded_moment_condition m (F R) (T.ρ g⁻¹ f)) ∧
  (∀ x, is_bounded_element_bounded_integer_matrix_constructions m R x → is_bounded_element_bounded_integer_matrix_constructions m' (F R) (g • x)) ∧ Ab (F R) fun _ V => m.matroid_isomorphism V m' g) ∧ (∀ x, is_bounded_element_bounded_integer_matrix_constructions m R x → Ab R fun _ V => m.triplet_structure V x) ∧
    (m.integrality_expansion ⊤ → Ab (F R) fun _ V => m.integrality_expansion V)
def twist_bound_statement : Prop := universal_under_hypothesis fun T m R => ∀ (ι : Type) [Fintype ι] (f : T.R) (u : ι → T.R), Fintype.card ι ≤ R → bounded_moment_condition m R f → (∀ i, bounded_moment_condition m R (u i)) →
  ∀ P : ℕ → ValuationSubring ℂ → Prop, (P = fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))) → holds_for_all_large_primes_def P → Ab (F R) P
def finite_witness_existence_derivations_valuations_frobenius : Prop := universal_under_hypothesis fun T m R => ∀ d ≤ R, ∀ X : Set T.X, (∀ x ∈ X, is_bounded_element_bounded_integer_matrix_constructions m R x) →
  (∀ f ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral d f → (∀ x ∈ X, T.ev x f = 0) → f = 0) → Ab (F R) fun _ V => small_valuation_membership m V d X
def galois_fixing_property : Prop := universal_under_hypothesis fun T m R => Ab (F R) fun _ V => ∀ x (k : filtration_structure_filtration_weight_decomposition) (σ : ℂ ≃+* ℂ), m.triplet_structure V x → m.rational_point_def k x →
  (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ a ∈ adjoin_set_from_b (F R), σ a = a) → σ ∘ variable_radius_two m x = variable_radius_two m x →
    ∀ f, bounded_moment_condition m R f → σ (T.ev x f) = T.ev x f
def step_2_commutator_property : Prop := universal_under_hypothesis fun T₁ m₁ R => ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) (L : lifting_condition_integrality_embedding_bounded T T₁), galois_analytic_division_framework m R → AuxiliaryDataStructure m₁ R m L → Ab (F R) fun _ V =>
  (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧ ∀ y, m₁.triplet_structure V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.triplet_structure V (t • L.l y)
def group_closure_vanishing : Prop := universal_under_hypothesis fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ w : List T.G, (∀ g ∈ w, g ∈ E) → quadratic_form_bound_span m (F (R + w.length)) m w.prod) →
  (∀ j, ∀ f ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral j f →
    (∀ w : List T.G, w.length ≤ one_le_pow_2 (iterate_99 F) R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0

structure monotone_predicate_le (R : ℕ) {T : structure_equiv_lift} {D D' : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.galois_descent_data_approximation_admissibility) (M : ℕ) (m : T.main_structure_graded_algebra_evaluation_complex) : Prop where
  sz : bounded_integral_element_bounded_integrality D R ∧ bounded_integral_element_bounded_integrality D' R ∧ OpSubgroupStructure M R ∧ bounded_integral_matrix m R ∧ ∃ d, multiplier_structure D D' d α
  is : Is o α C M m
  property_under_scaling : ∀ σ y y' u, (∀ a ∈ adjoin_set_from_b R, σ a = a) → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) 1 → ∃ Φ, T.approximation_property_teichmuller_lift_congruence σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.tag_of N, α * o.mat g = map_int_to_rat γ.1 * α → g ∈ A) → ∀ x x' v,
      C.is_Galois_equivariant_pair σ (transpose_2 α (o.pr x)) (transpose_2 α (o.pr x')) v → congruent_mod_n (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.projector_pair_structure σ Φ A x (s • x')
def germ_bijection_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R (l : ℕ) (D' : Fin l → data_bundle_almost_complex_lattice_automorphic) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ), 0 < l → l ≤ R → bounded_integral_element_bounded_integrality D R →
  (∀ i, (∃ d, multiplier_structure D (D' i) d (α i)) ∧ bounded_integral_element_bounded_integrality (D' i) R ∧ OpSubgroupStructure (M i) R) →
    ∃ (T : structure_equiv_lift) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D), ∀ i, ∃ m, monotone_predicate_le (F R) o (α i) (S.C (D' i)) (M i) m
def unit_action_preservation : Prop := ∀ R T D D' (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) α M m, monotone_predicate_le R o α (S.C D') M m → (∀ D'' β M' m' g (η : Matrix (Fin (data_bundle_almost_complex_lattice_automorphic.n D'')) (Fin (data_bundle_almost_complex_lattice_automorphic.n D')) ℚ), monotone_predicate_le R o β (S.C D'') M' m' → neighborhood_structure R η →
  η * α = β * o.mat g → quadratic_form_bound_span m (F R) m' g) ∧ ∀ y, D'.matrix_entrywise_bounded_analytic y → coordinate_integrality ℝ R y → ∃ x, transpose_2 α (o.pr x) = y ∧ is_bounded_element_bounded_integer_matrix_constructions m (F R) x
def conclusion_holds (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : ℕ) (T : structure_equiv_lift), arithmetic_data_structure_arithmetic_galois_representation_data T D → T.main_structure_graded_algebra_evaluation_complex → ℕ → Prop) : Prop := ∀ D M T o m R, monotone_predicate_le R o 1 (S.C D) M m → P D M T o m R
def eigendecomposition_data {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} (ρ : derivations_valuations_frobenius.triangular_group_structure D 𝔱) (R : ℕ) : Prop := One D 𝔱 ∧ transfer_structure_congruence.bounded_rational_submodule 𝔱 R ∧ (∀ i, coordinate_integrality ℂ R (ρ.e i)) ∧ neighborhood_structure R (map_int_to_rat ρ.ω)
def dc_condition (D : data_bundle_almost_complex_lattice_automorphic) (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) (R : ℕ) : Prop := bounded_integral_element_bounded_integrality D R ∧ matrix_degree_bounded.growth_param_conditions D c 𝔱 ∧ coordinate_integrality ℝ R c ∧ transfer_structure_congruence.bounded_rational_submodule 𝔱 R
def extension_property_2 : Prop := conclusion_holds S fun D _ T o m R => ∀ D₁ M₁ T₁ (o₁ : arithmetic_data_structure_arithmetic_galois_representation_data T₁ D₁) m₁ α (z : vec_2 D.n ℝ), monotone_predicate_le R o₁ 1 (S.C D₁) M₁ m₁ → neighborhood_structure R α → coordinate_integrality ℝ R z →
  Top.morphism_data_spectral_diophantine_framework D₁ D α z → compatible_embedding_structure D₁ D α z → ∃ (T' : structure_equiv_lift) (m' : T'.main_structure_graded_algebra_evaluation_complex) (e : Ext m₁ m') (L : lifting_condition_integrality_embedding_bounded T T'), T'.galois_invariance_graded_algebra_evaluation_complex ∧ bounded_integral_matrix m' R ∧ AuxiliaryDataStructure m' (F R) m L ∧
    (∀ y, o.pr (L.l y) = map_to_real_x α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.cyclic_vector_property_cartan_subalgebra_spectral j f → D₁.smooth_decay_condition fun y => T'.ev (e.x.symm (o₁.sec y)) f
def vanishing_property : Prop := ∀ D 𝔱 (ρ : derivations_valuations_frobenius.triangular_group_structure D 𝔱) M r (w : transcendental_witness r) (δ : Fin ρ.r → sq_matrix D.n ℚ) f, One D 𝔱 → 0 < M → 3 ∣ M → r.Prime →
  (∀ σ, toroidal_decomposition_data w 𝔱 M (ρ.e (σ, 1)) (δ σ)) → D.smooth_decay_condition f →
  (∀ t ∈ Submonoid.closure (Set.range δ), ∀ γ ∈ D.tag_of M, f (transpose_2 t (multiplicative_action_instance γ D.y₀)) = 0) → ∀ y ∈ D.X, f y = 0
def commutation_vanishing : Prop := conclusion_holds S fun D _ T o m R => ∀ 𝔱 (ρ : derivations_valuations_frobenius.triangular_group_structure D 𝔱), eigendecomposition_data ρ R → ∃ x, o.pr x = D.y₀ ∧ is_bounded_element_bounded_integer_matrix_constructions m (F R) x ∧ ∀ d ≤ R, ∀ f ∈ T.span_implies m.Γ,
  T.cyclic_vector_property_cartan_subalgebra_spectral d f → (∀ g, neighborhood_structure (F R) (o.mat g) → Commute (o.mat g) (map_int_to_rat ρ.ω) → T.ev (g • x) f = 0) → f = 0
def uniform_iteration_covering : Prop := ∀ D c 𝔱 R, dc_condition D c 𝔱 R → ∃ s : Finset (sq_matrix D.n ℚ), s.card ≤ F R ∧ (∀ a ∈ s, neighborhood_structure (F R) a ∧ ∃ d, multiplier_structure D D d a) ∧
  positive_dot_set (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → multiplier_structure D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * matrix_degree_bounded.le_pow_base_bound g⁻¹ * matrix_degree_bounded.le_pow_base_bound a * D.pm c +
    (1 - D.pm c) * matrix_degree_bounded.le_pow_base_bound g⁻¹ * matrix_degree_bounded.le_pow_base_bound a * (1 - D.pm c)).det = 1
def prime_divisibility : Prop := ∀ D c 𝔱 R r (w : transcendental_witness r) m h δ, dc_condition D c 𝔱 R → r.Prime → r ≤ R → multiplier_structure D D r δ → toroidal_decomposition_data w 𝔱 m h δ → neighborhood_structure (F R) δ
def ad_image_span_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M R, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure M R → D.stewart_theorem_identity ⊤ D.y₀ → ∀ i, ∃ (s : Finset (gl_int D.n)) (c : gl_int D.n → ℚ),
  (∀ γ ∈ s, γ ∈ D.tag_of M ∧ vanishing_ideal_cone_geometry (F R) (c γ)) ∧ ad D.L ℚ (Pi.single i 1) = ∑ γ ∈ s, c γ • int_vec_to_rat γ
open NumberField in
def real_ranking_asymptotic : Prop := ∀ R (L : filtration_structure_filtration_weight_decomposition) [NumberField L] [IsTotallyComplex L] (m : ℕ), growth_param_conditions R → L ≤ adjoin_set_from_b R → 0 < m → m ≤ R → cartan_matrix_condition (F R) fun p _ =>
  ∀ w : Ideal (𝓞 L), w.IsMaximal → (p : 𝓞 L) ∈ w → ∃ a, Ideal.span {a} = w ∧ (m : 𝓞 L) ∣ a - 1
def existence_x : Prop := ∀ D c 𝔱 m R, dc_condition D c 𝔱 R → 0 < m → m ≤ R → cartan_matrix_condition (F R) fun _ v => ∀ h, centralizing_element 𝔱 h → ∃ δ, toroidal_decomposition_data v 𝔱 m h δ
def valuation_and_prime : Prop := ∀ R, growth_param_conditions R → (positive_dot_set (F R) fun p v => (∀ a ∈ adjoin_set_from_b R, v.V.valuation a < 1 → a / p ∈ v.V) ∧
  ∀ σ, function_definable v.V 1 σ ∨ (weight_data_structure_analytic_structural_axioms (adjoin_set_from_b R) v.V p ∧ function_definable v.V p σ) → ∀ a ∈ adjoin_set_from_b R, σ a = a) ∧ ∃ (r : ℕ) (w : transcendental_witness r), r.Prime ∧ R < r ∧ r ≤ F R ∧ weight_data_structure_analytic_structural_axioms (adjoin_set_from_b R) w.V r
def galois_symmetry : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) c M R, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure M R → D.matrix_entrywise_bounded_analytic c → coordinate_integrality ℝ R c → ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ adjoin_set_from_b (F R), σ a = a) →
  σ ((S.C D).ζ 3) = (S.C D).ζ 3 ∧ (∃ u, (S.C D).is_Galois_equivariant_pair σ c c u) ∧ ∀ u, (S.C D).is_Galois_equivariant_pair σ c c u → congruent_mod_n M (u M) 1
def gamma_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) q R β, bounded_integral_element_bounded_integrality D R → q ≤ R → multiplier_structure D D q β → ∃ γ ∈ D.tag_of 3, neighborhood_structure (F R) (map_int_to_rat γ.1 * β)

def is_valid_section : Prop := ∀ D D' R, bounded_integral_element_bounded_integrality D R → bounded_integral_element_bounded_integrality D' R → positive_dot_set (F R) fun p v =>
  (∀ M ∈ admissible_moduli D.n p, chain_and_tails_property v (S.C D) (3 * M) 0 ∧ ∀ d ∈ admissible_moduli D.n p, mellin_transform_zeta v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, multiplier_structure D D' d α → has_good_index v (S.C D) y → has_good_index v (S.C D') (transpose_2 α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → has_good_index v (S.C D) y
def refinement_existence : Prop := ∀ D c 𝔱 m R, dc_condition D c 𝔱 R → 0 < m → m ≤ R → (positive_dot_set (F R) fun p v => ∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
  cartan_matrix_condition (F R) fun r _ => cartan_matrix_condition (F (R + r)) fun _ v => ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m) c 𝔱 δ
open matrix_degree_bounded in
def m_property (Z : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K N}, ℕ → Set (tale_data_structure C s K N) → Prop) : Prop := ∀ D c 𝔱 m R, dc_condition D c 𝔱 R → 0 < m → m ≤ R →
  ∃ (s : CoefficientData) (l : ℕ) (H : almost_complex_lattice_automorphic.frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ) (r N₀ : ℕ) (K : filtration_structure_filtration_weight_decomposition) (𝒢 : Set (tale_data_structure (S.C D) s K N₀)), valuation_lifting.weight_lattice_compatibility s H μ ∧ choice_admissibility s.L (F R) ∧
    r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ N₀ ≤ F R ∧ K ≤ adjoin_set_from_b (F R) ∧ Z (F R) 𝒢 ∧ good_cover_properties (S.C D) s 𝒢 ∧
    ∀ (p : ℕ) [Fact p.Prime], F R < p → ∀ v : transcendental_witness p, (∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧ (weight_data_structure_analytic_structural_axioms K v.V p →
      ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m) c 𝔱 δ ∧ (norm_bounded_by_p_adic_valuation_galois_2 v → ∃ 𝒜 Φ, full_system_conditions v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end fast_growing_bounds_algebraic.M
