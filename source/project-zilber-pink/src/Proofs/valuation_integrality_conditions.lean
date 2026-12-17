import Proofs.height_ratio_transfer
import Proofs.graded_algebra_evaluation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation Matrix MvPolynomial
open matrix_degree_bounded (multiplier_structure map_int_to_rat le_pow_base_bound transpose_2)
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
def vanishing_on_subgroup : Prop := universal_under_hypothesis fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E ∧ quadratic_form_bound_span m R m g) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ j, ∀ f ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0
def valuation_det_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) c R, bounded_integral_element_bounded_integrality D R → c ∈ D.X → coordinate_integrality ℝ R c → ∃ s : Finset (gl_int D.n), s.card ≤ F R ∧ (∀ a ∈ s, a ∈ D.tag_of 3 ∧ pure_shimura_bounds_composite_structure (F R) a) ∧
  positive_dot_set (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → multiplier_structure D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * le_pow_base_bound g⁻¹ * le_pow_base_bound (map_int_to_rat a.1) * D.pm c +
    (1 - D.pm c) * le_pow_base_bound g⁻¹ * le_pow_base_bound (map_int_to_rat a.1) * (1 - D.pm c)).det = 1
def integral_dependent_polynomial : Prop := universal_under_hypothesis fun T m R => ∀ (x : Fin (T.n + 1) → T.R) f, (∀ b, bounded_moment_condition m R (x b)) → AlgebraicIndependent algebraic_closure_Q_in_C x →
  (∀ i, IsIntegral (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)) (m.z i)) → bounded_moment_condition m R f → ∃ q : Polynomial (MvPolynomial (Fin (T.n + 1)) algebraic_closure_Q_in_C),
    q.Monic ∧ Irreducible q ∧ q.natDegree ≤ F R ∧ (∀ i, analytic_path_structure (F R) (q.coeff i)) ∧ q.eval₂ (aeval x : _ →ₐ[algebraic_closure_Q_in_C] T.R) f = 0
def coefficient_valuation_bound_bounded_integer_matrix_constructions : Prop := universal_under_hypothesis fun T m R => ∀ f, bounded_moment_condition m R f → (T.indicator_nnreal_module_map_teichmuller f).natDegree ≤ R ∧ (∀ j, bounded_moment_condition m (F R) ((T.indicator_nnreal_module_map_teichmuller f).coeff j)) ∧
  (f ∈ T.span_implies m.Γ → ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, analytic_path_structure (F R) P ∧ f = aeval m.z P ∧ ∀ j, T.cyclic_vector_property_cartan_subalgebra_spectral j f → P.IsHomogeneous j)
def scaling_integrality : Prop := universal_under_hypothesis fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R) (ξ : T.X), ∀ j ≤ R, Fintype.card ι ≤ R → field_data ξ →
  (∀ i, u i ∈ T.span_implies m.Γ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j (u i) ∧ ∀ l, triangular_group_structure ℂ R (variable_radius_two m ξ) (T.ev ξ (u i) / T.ev ξ (u l))) → (∀ x, ∃ i, T.ev x (u i) ≠ 0) →
    ∃ c : algebraic_closure_Q_in_C, c ≠ 0 ∧ ∀ i, multiplicative_submultiplicative m (F R) (c • u i)
def ratio_valuation_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M R y, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure M R → D.matrix_entrywise_bounded_analytic y → coordinate_integrality ℝ R y → ∀ i j, vanishing_ideal_cone_geometry (F R) ((S.C D).θ M y i / (S.C D).θ M y j)

end fast_growing_bounds_algebraic.M
