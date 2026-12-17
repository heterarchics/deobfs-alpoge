import Proofs.denominator_integrality_equiv
import Proofs.pos_def_reduction_bound
import Proofs.bounded_orbit_submodule
import Proofs.rational_matrix_bounds
import Proofs.conjugation_transfer
import Proofs.bounded_equivalence_classes
import Proofs.ackermann_growth_bounds
import Proofs.descent_approximation_framework_2
import Proofs.weight_bounded_vanishing

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.W.height_reduction
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation fast_growing_bounds_algebraic.growth_bounds_and_global_properties
open almost_complex_lattice_automorphic.W (p_adic_norm_formula over_morphism_component_properties integrality_conditions_main section_data symplectic_structure irreducibility_and_nonzero theta_functoriality commutant_of_lie_element)
open fast_growing_bounds_algebraic.K (sc_from_ack_two sc_reaches_class count_in_set)

def main_prop_statement_height_reduction : Prop := ∀ (D₀ : data_bundle_almost_complex_lattice_automorphic) y₀ (s : sq_matrix D₀.n ℚ) P₀ n R, bounded_integral_element_bounded_integrality D₀ R → n ≤ R → coordinate_integrality ℝ R y₀ → neighborhood_structure R s → irreducibility_and_nonzero D₀ → y₀ ∈ D₀.X →
  (∀ ω ∈ commutant_of_lie_element D₀, ω * s = s * ω) → structure_idempotent_commutation D₀ P₀ → (∀ W : Submodule ℝ (vec_2 D₀.n ℝ), (∀ x ∈ W, P₀ *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D₀.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₀.pp y₀, over_morphism_component_properties s *ᵥ v = v → ad D₀.L ℝ v *ᵥ x ∈ W) → W = ⊥) → ∀ (D : data_bundle_almost_complex_lattice_automorphic) ι (Y : ℕ) (t : sq_matrix D.n ℚ), irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι Y Y →
  t * ι = ι * s → (∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω) → ∀ l α, N.is_good_transform D α → l * α = α * over_morphism_component_properties t → structure_involution_properties D l (α *ᵥ integrality_conditions_main ι y₀) → ∀ (Z k : ℕ) f, 0 < k → D.smooth_decay_condition f →
  (∀ x ∈ symplectic_structure D l, p_adic_norm_formula D k f x ≤ 1) → ∀ x ∈ symplectic_structure D l, section_data D Z x →
    ∃ x' ∈ symplectic_structure D l, section_data D ((Y + 2) ^ A 892 R) x' ∧ p_adic_norm_formula D k f x ≤ (Y + Z + 2) ^ (A 892 R * k) * p_adic_norm_formula D k f x'

theorem main_prop_holds_height_reduction (nd : growth_bounds_and_global_properties.number_field_height_bounds_2) (implies_E : growth_bounds_and_global_properties.def_energy_form) (gamma_existence_2 : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) : main_prop_statement_height_reduction := by
  intro D₀ y₀ s P₀ n R h l ay sq s₀ m c i w D ι Y t s₁ l' quarter_min e c' u α a e' v Z k f
  have b := h.1
  have : sc_reaches_class (sc_from_ack_two b) D.n 0 := ⟨l'.trans l⟩
  obtain ⟨P₁, i₁, r₁⟩ := substitution.divisor_x_is_variable (F := A 9) ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩ D₀ y₀ (over_morphism_component_properties s) P₀ R b ⟨h.2.1.1, fun i j k => by
    simpa [ad, Pi.single_apply] using h.2.1.2 i j k⟩ ay (fun j => K.P.algebraic_element_preserved_forward (Rat.castHom ℝ) (sq j.1 j.2.1)) m i w
  rw [show iterate_99 (A 9) R = A 891 R from (congrFun (Function.iterate_mul (ack 6) 9 99) R).symm] at r₁
  obtain ⟨P₂, i₂, r₂⟩ := polynomial_aeval_transfer.transfer_projection_unconditional D₀ D ι Y Y _ y₀ s t P₁ s₀ s₁ quarter_min m e c c' i₁ r₁
  obtain ⟨i₃, r₃⟩ := polynomial_aeval_transfer.conjugation_preserves_approximation_property D _ _ _ u P₂ α a e' i₂ r₂
  have dt := quarter_min.2.2.2.2.1
  exact nd D _ u _ (A 891 R) _ _ Y Z k (countable_mv_polynomial D.n) f (implies_E _ _ (count_in_set (sc_from_ack_two b) _ 891)) (Nat.cast_le.2 (by
    unfold countable_mv_polynomial matrix_quadratic_form_bounds.N.truncated_composition_in_kernel; exact count_in_set (sc_from_ack_two b) _ 891)) (entropy_bound_m gamma_existence_2 choice_q_H_pi_bound _) (count_in_set (sc_from_ack_two b) _ 891) (alpha_x_zero_iff_orthogonal _ D Y le_rfl s₁ dt) s₁ dt v i₃ r₃
    ((X_le_A (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by omega))).trans_eq (congrArg _ gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence))

theorem embedding_of_one_is_one {n : ℕ} : over_morphism_component_properties (1 : sq_matrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
variable (h : main_prop_statement_height_reduction) {D₀ : data_bundle_almost_complex_lattice_automorphic} {n R : ℕ} (a : bounded_integral_element_bounded_integrality D₀ R) (l : n ≤ R)
include h a l
theorem height_reduction_step (s₀ : irreducibility_and_nonzero D₀) (D : data_bundle_almost_complex_lattice_automorphic) (ι) (X Z k : ℕ) (f) (s : irreducibility_and_nonzero D) (l' : D.n ≤ n) (quarter_min : theta_functoriality D₀ D ι X X) (kappa_injective : 0 < k) (m : f ∈ D.tempered_analytic_functions)
    (b : ∀ y ∈ D.X, p_adic_norm_formula D k f y ≤ 1) (x) (t : section_data D Z x) :
    ∃ y, section_data D ((X + 2) ^ A 892 R) y ∧ p_adic_norm_formula D k f x ≤ (X + Z + 2) ^ (A 892 R * k) * p_adic_norm_formula D k f y := by
  have y0_in_domain_X : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have property_N : N.is_good_transform D (1 : sq_matrix D.n ℝ) := ⟨by simp, by simp⟩
  refine (h D₀ D₀.y₀ 1 1 n R a l a.2.2 (fun i j => flat_instance_indexed_norm_entropy_fiber.prop_implies_succ ?_) s₀ y0_in_domain_X (by simp) ⟨fun z => s₀.1 (by rw [← one_mulVec D₀.y₀, z, zero_mulVec]),
    mul_one _, by simp⟩ (fun W k => J.isotropic_submodule_trivial W fun x m => ⟨(k x m).2.1, fun v p => (k x m).2.2 v p (by rw [embedding_of_one_is_one, one_mulVec])⟩) D ι X 1 s l' quarter_min
    (by simp) (by simp) 1 1 property_N (by rw [embedding_of_one_is_one]) ⟨⟨property_N, by simp⟩, mul_one _, one_mulVec _, by rw [one_mulVec]; exact quarter_min.2.2.2.1 _ y0_in_domain_X⟩ Z k f kappa_injective m.1
    (fun y m => b y m.1) x ⟨t.1, one_mulVec x⟩ t).imp fun _ => And.right
  have : 1 ≤ R := le_trans (by norm_num) a.1
  rw [one_apply]
  split_ifs
  exacts [⟨this, this⟩, ⟨R.zero_le, this⟩]
theorem growth_bound_property_result (quarter_min : descent_approximation_framework.involution_and_irreducible_submodule) (hk : descent_approximation_framework.unit_action_preservation) {y₀ t₀} (c : matrix_determinant_diophantine_approximation.involutive_structure D₀ y₀ t₀) (ay : coordinate_integrality ℝ R y₀) (sq : ∀ i, neighborhood_structure R (t₀ i)) (D : data_bundle_almost_complex_lattice_automorphic) (ι X t) (s : irreducibility_and_nonzero D)
    (l' : D.n ≤ n) (b : theta_functoriality D₀ D ι X X) (e : W.root_system_parameters D ι t₀ t) (i : Fin 2) : descent_approximation_framework.bounded_growth_condition_descent_approximation_framework (A 892 R) D X t i := by
  intro B Z k f kappa_injective hf u p_lifts_to_ring x m extract_witness_from_existential_bounded_field_degree_framework coefficient_true_branch
  obtain ⟨_, _, -, hB⟩ := quarter_min D₀ y₀ t₀ c n
  obtain ⟨_, hH⟩ := hk n
  obtain ⟨-, -, ty, -, q⟩ := (hB D ι X t s l' b e).2.2.2 i
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := q B u p_lifts_to_ring
  obtain ⟨α, ⟨-, g, -⟩, eα⟩ := p_lifts_to_ring
  have submonoid_element_is_nonsingular : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (over_morphism_component_properties α) := connectedComponentIn_subset {g : sq_matrix D.n ℝ | matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D g} 1 g
  have h_kernel_mul : over_morphism_component_properties u * over_morphism_component_properties α = over_morphism_component_properties α * over_morphism_component_properties (t i) := by rw [← descent_approximation_framework.cast_mul_matrix, ← descent_approximation_framework.cast_mul_matrix, eα]
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := c.nd i
  exact h D₀ y₀ (t₀ i) P n R a l ay (sq i) c.exists_decomposition.1 c.exists_decomposition.2.2.2 (c.inv i).2.2.1 ⟨p2, two_pow_le_ack_three, descent_approximation_framework.span_element_commutes_adjoint D₀ P p1⟩ pow_four_le_two_pow D ι X (t i) s l' b
    (e i).1 (e i).2 _ _ submonoid_element_is_nonsingular.1 h_kernel_mul ⟨(hH D X l' s b.2.2.2.2.1 _ u 0 0 u1 triple_product_of_t_minus_one_is_zero).1, by rw [← descent_approximation_framework.cast_mul_matrix, double_submodule_via_product, embedding_of_one_is_one], by
      rw [mulVec_mulVec, h_kernel_mul, ← mulVec_mulVec]; exact congrArg _ ty, submonoid_element_is_nonsingular.2 _ (b.2.2.2.1 _ c.exists_decomposition.2.2.2)⟩ Z k f kappa_injective hf extract_witness_from_existential_bounded_field_degree_framework x m coefficient_true_branch

end fast_growing_bounds_algebraic.W.height_reduction
