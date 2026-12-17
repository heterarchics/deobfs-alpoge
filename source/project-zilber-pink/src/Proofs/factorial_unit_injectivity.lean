import Proofs.weight_condition_torus
import Proofs.sieve_main_structure
import Proofs.frame_pade_approximation
import Proofs.galois_descent_valuation_6
import Proofs.padic_lift_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.X congruence_adic_lifting IsLocalRing
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over)
open algebraic_group_decomposition (G T)
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : partition_data e L} {b : partition_data e L'}
  {c : partition_data e L''} {α β θ : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {E E' : symplectic_change_of_basis e} {ξ : a.R →+* e.w.V}
variable (e) in
structure enhanced_hypothesis_with_factorial_unit : Prop extends hensel_lift_structure e where
  conditional_select : ∃ c, IsUnit (c.factorial : e.W) ∧ minimal_idempotent_structure e.H c
theorem val_D_L (k : set_indicator_representation hensel_lift_structure) (aut : algebraic_group_decomposition.structural_axioms) : set_indicator_representation enhanced_hypothesis_with_factorial_unit := (k.tower_le_prod (existence_of_smaller_element_for_predicate (Q := fun H c _ => minimal_idempotent_structure H c) fun _ _ _ σ =>
  (conditional_select aut σ).imp fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, factorial_unit_in_local_ring hasDerivAt_product_scaled l (congruence_adic_lifting.twisted_discriminant κ.w_is), u⟩
variable (e) in
abbrev b_jacobi_identity : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem ring_hom_to_complex_injective : Function.Injective (b_jacobi_identity e) := e.w.V.subtype_injective.comp (local_inclusion_map_is_injective_graded_algebra_evaluation_complex e.toLoc)
theorem transform_mul_action {r s t : Type} [Fintype s] (g : Matrix r s e.W) (h : Matrix s t e.W) : matrix_to_complex e (g * h) = matrix_to_complex e g * matrix_to_complex e h :=
  Matrix.map_mul (f := b_jacobi_identity e)
theorem det_one_automorphic_torus_weight : matrix_to_complex e (1 : arithmetic_galois_representation_data e) = 1 := map_one_eq_one_congruence_adic_lifting (b_jacobi_identity e)
theorem ring_hom_extensionality {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => local_inclusion_map_is_injective_graded_algebra_evaluation_complex e.toLoc (DFunLike.congr_fun h r)
theorem m_divisible_by_three : 3 ∣ 3 * M := dvd_mul_right 3 M
namespace enhanced_hypothesis_with_factorial_unit
variable (κ : enhanced_hypothesis_with_factorial_unit e)
include κ
theorem H_satisfies_conditions (j : e.W →+* A) : algebraic_group_decomposition.unit_separated_ring e.H A ∧ algebraic_group_decomposition.differential_order.graded_hopf_algebra_structure e.H A := let ⟨_, u, k⟩ := κ.conditional_select; k.parameterized_level_map A (factorial_isUnit_map u j)
theorem eqv_scaling : algebraic_group_decomposition.hypothesis_structure_nonzero_weights e.H e.W := (κ.H_satisfies_conditions (.id _)).1.tohypothesis_structure_nonzero_weights
theorem from_matrix_block_congruence : algebraic_group_decomposition.hypothesis_structure_nonzero_weights e.H ℂ := (κ.H_satisfies_conditions (b_jacobi_identity e)).1.tohypothesis_structure_nonzero_weights
theorem group_element_satisfies_property {g : arithmetic_galois_representation_data e} (h : g ∈ G e.H ⊤ ⊤) : henselian_generic_fiber_condition e.H g := ⟨κ.eqv_scaling.G_is_in_domain h, fun _ _ f => group_map_ring_hom_preserves_membership f κ.eqv_scaling.two (fun _ _ => trivial) h⟩
theorem unit_avoidance_subset {g : arithmetic_galois_representation_data e} (a : is_good_transform e.H.L g) (h : matrix_to_complex e g ∈ G e.H ⊤ ⊤) : g ∈ G e.H ⊤ ⊤ := let ⟨_, u, k⟩ := κ.conditional_select; k.loc _ u g a ℂ (b_jacobi_identity e) h
theorem max_bound_bounded_arithmetic_instances_3_2 : (project_onto_lie_g p e.W).IsMaximal := show (Ideal.span _).IsMaximal from κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ maximalIdeal.isMaximal e.W
theorem t_pow_r_eq : ∃ ρ : e.w.V →+* e.W ⧸ project_onto_lie_g p e.W, ρ.comp e.ι = Ideal.Quotient.mk _ := by
  let ε := RingEquiv.ofBijective (Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.swap_sum_components.ge) ⟨Ideal.quotientMap_injective' κ.swap_sum_components.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.leaf_2.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((X.max_bound_bounded_arithmetic_instances_3_2 _ _).2 t)).symm⟩⟩
  exact ⟨ε.symm.toRingHom.comp (Ideal.Quotient.mk _), RingHom.ext fun w => ε.symm_apply_apply (Ideal.Quotient.mk _ w)⟩
theorem comp (l : 3 ∣ L) (l' : 3 ∣ L') (hb : b ∈ e.𝒜 L') {η g η' g'} (o : Over a b η g α) (o' : Over b c η' g' β) :
    Over a c (η.comp η') (Units.map η.mapMatrix.toMonoidHom g' * g) (β * α) := by
  obtain ⟨φ, f⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e hb
  have := a.exists_compl_x
  refine ⟨fun i => ?_, (is_unit_iff_eval_eq e.toapprox_condition_A).2 (relation_mul_limit_integral_valuation (quotient_ker_map_first (over_implies_mu_bound o') η) (over_implies_mu_bound o)), fun v => (one_smul _ _).trans
    (e.hH.2.1 ▸ (bounded_mul_F (map_weight_support_and_adic_conditions_3 (over_implies_top_bound o') η) (over_implies_top_bound o)).1.2 v), fun x y E h => ?_⟩
  · have h := almost_complex_lattice_automorphic.weight_decomposition_data.flat_mul_right (over_implies_valuation_compat o (.id _) φ i) ((almost_complex_lattice_automorphic.weight_decomposition_data.lift_condition_for_members (modulus_exponent_shifted.lift_trivial_congruence e hb f)).flat_map_eq (x := η)
      (Ideal.mem_span_singleton_self (p : a.R)) (over_implies_valuation_compat o' φ (.id _)) (a.d i))
    rw [derivation_compatibility_condition_p_adic_valuation_galois_2, e.hH.2.1] at h
    simp only [p_adic_data_structure.prod_pow_units, RingHom.id_apply, cluster_set_def] at h
    exact h
  obtain ⟨E₁, u, v⟩ := pullback_existence_sieve_and_relation_foundation κ.p_gt_three l o h
  obtain ⟨E₂, u', v'⟩ := pullback_existence_sieve_and_relation_foundation κ.p_gt_three l' o' u
  refine ⟨E, E₂, h, hom_composition_action β α y ▸ u', ?_⟩
  rw [Nat.cast_one, one_smul, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, v', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
  exact congrArg (· * E) (Matrix.map_mul (f := e.w.V.subtype.comp x) (L := g'.1.map η)).symm
theorem matrix_image {a : partition_data e (3 * M)} {ξ} (countable_mv_polynomial : M.Coprime p) (ha : a ∈ e.𝒜 _) (o : a.is_pull_family ξ y E) (h : matroid_structure_entropy_decomposition_determinant_4 D p θ) (f : transpose_2 θ y = y) :
    ∃ M', M'.Coprime p ∧ ∃ c ∈ e.𝒜 (3 * M'), ∃ η g η' g' ζ E', Over c a η g 1 ∧ Over c a η' g' θ ∧ RingHom.comp ζ η = ξ ∧
      RingHom.comp ζ η' = ξ ∧ c.is_pull_family ζ y E' := by
  obtain ⟨d, cd, h⟩ := h
  obtain ⟨a₁, m₁, x₁, η₁, g₁, E₁, u₁, v₁, o₁⟩ := image_set_under_morphism ha (mul_assoc 3 M _).symm countable_mv_polynomial cd (norm_one_is_unit h.1) (relation_implies_domain_membership o) ((hom_identity_action y).symm ▸ o)
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, sum_problem_instance_parameters, v₂, o₂⟩ := image_set_under_morphism ha (mul_assoc 3 M _).symm countable_mv_polynomial cd h (relation_implies_domain_membership o) (f.symm ▸ o)
  obtain ⟨c, m, η, η', g, g', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.full_system_cond.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ sum_problem_instance_parameters
  exact ⟨_, countable_mv_polynomial.mul_left (cd.pow_left 2), c, m, _, _, _, _, ζ, E', mul_one (1 : sq_matrix D.n ℚ) ▸ κ.comp m_divisible_by_three m_divisible_by_three m₁ w₁ o₁,
    mul_one θ ▸ κ.comp m_divisible_by_three m_divisible_by_three m₂ w₂ o₂, v₁, v₂, w⟩
theorem of_entries (l : 3 ∣ L) (l' : 3 ∣ L') {η g η' g'} (o : Over a b η g 1) (o' : Over a b η' g' θ) (u : a.is_pull_family ξ y E) (f : transpose_2 θ y = y)
    (h : ξ.comp η' = ξ.comp η) (v : b.is_pull_family (ξ.comp η) y E') : E' * le_pow_base_bound θ = ((g'.1 * g⁻¹.1).map ξ).map e.w.V.subtype * E' := by
  obtain ⟨E₂, s, t⟩ := pullback_existence_sieve_and_relation_foundation κ.p_gt_three l o' u
  rw [f, h] at s
  rw [← uniqueness_sieve_and_relation_foundation κ.p_gt_three l' v s, t, uniqueness_sieve_and_relation_foundation κ.p_gt_three l' (over_trivial_alpha κ.p_gt_three l o u) s, ← Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul,
    Units.inv_mul_cancel_right]
omit κ in
theorem lw_from_8 (i) : i ∈ Set.range (fun j => (e.s.low j).1) ↔ e.H.wt i ⬝ᵥ e.μ = -1 := by
  have := e.hH.2.2 i
  refine ⟨fun ⟨j, h⟩ => ?_, fun h => ⟨e.s.low.symm ⟨i, Fin.ext (by show _ = 0; omega)⟩, by simp⟩⟩
  rw [show e.s.w i = 0 from h ▸ (e.s.low j).2] at this
  exact eq_neg_of_add_eq_zero_left this
omit κ in
theorem low_map_injective : Function.Injective fun j => (e.s.low j).1 := Subtype.val_injective.comp e.s.low.injective
theorem over_matrix_identity {η g} (o : Over a b η g α) : (of fun i j => a.d i (η (b.t j))) * (of fun i j => b.A i (e.s.low j).1).map η =
    (of fun i j => a.A i (e.s.low j).1) * (g.1.submatrix (fun j => (e.s.low j).1) fun j => (e.s.low j).1)ᵀ := Matrix.ext fun i j => by
  have : (∑ r, a.d i (η (b.t r)) • fun c => η (b.A r c)) _ = (g.1 *ᵥ ∑ r, a.d i (a.t r) • fun c => a.A r c) _ :=
    global_lift_condition (κ.h_mu_property ⟨a.list_to_fin_function, a.exists_compl_x⟩) (over_implies_valuation_compat o (.id _) (.id _) i) (over_implies_top_bound o).1 (over_implies_mu_bound o) ((lw_from_8 _).1 ⟨j, rfl⟩)
  rw [cluster_set_def, Finset.sum_apply] at this
  exact this.trans ((low_sum_eq low_map_injective (fun c => (abs_le.1 (wt_mu_dot_product_bound e.toapprox_condition_A c)).1) lw_from_8 (over_implies_mu_bound o) _ j).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _))
end enhanced_hypothesis_with_factorial_unit

theorem factorization_and_diagonal_condition_automorphic_torus_weight (k : set_indicator_representation hensel_lift_structure) (aut : algebraic_group_decomposition.structural_axioms) (lb : algebraic_group_decomposition.conjugation_integrality) (reg : algebraic_group_decomposition.ring_closure_property) (perturbation_weight : expressible_by_small_shifted_circuit.unit_lifting_property_galois_descent_and_valuation_bounds) : factorization_and_diagonal_condition_pade_approximation_main := ((val_D_L k aut).tower_le_prod ((existence_of_smaller_element_for_predicate lb).tower_le_prod
    ((existence_of_smaller_element_for_predicate reg).tower_le_prod perturbation_weight))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, perturbation_weight⟩ M countable_mv_polynomial a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, one_le_I_one, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, gamma_bound_to_self_bound⟩ := κ.matrix_image countable_mv_polynomial ha o pp fx
  obtain ⟨_, u₀, infinite_place_coefficient_data⟩ := κ.conditional_select
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := exists_zero_weight_index e.hH.1 h; one_le_I_one j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have property_N := bounded_mul_F (over_implies_top_bound o₂) (inv_eq_right_inv g₁.mul_inv ▸ action_inverse_id (over_implies_top_bound o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := eigenspace_fixed_point_trivial infinite_place_coefficient_data (factorial_isUnit_map u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (factorial_invertible_in_subring_bounded κ.leaf_2 l₁ (b_jacobi_identity e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (map_weight_support_and_adic_conditions_3 property_N ζ).1 v2
    (lift_factorization_existence o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.of_entries m_divisible_by_three m_divisible_by_three o₁ o₂ gamma_bound_to_self_bound fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), strict_weight_vanishing e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := algebraic_group_decomposition.torus_element_is_diagonal h; relation_mul_limit_integral_valuation (z ▸ diagonal_satisfies_relation _) ((is_unit_iff_eval_eq e.toapprox_condition_A).1
    (frame_scalar_transfer e.toapprox_condition_A (a.fr _ _ _ o).2.1 ((hom_identity_action y).symm ▸ fr) hom_one_x (c := 1) (by rw [one_smul, one_integral_extension_automorphism, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := perturbation_weight _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.over_matrix_identity o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.over_matrix_identity o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.global_lift_condition.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (submatrix_determinant_unit enhanced_hypothesis_with_factorial_unit.low_map_injective (fun c => (abs_le.1 (wt_mu_dot_product_bound e.toapprox_condition_A c)).1) enhanced_hypothesis_with_factorial_unit.lw_from_8
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (quotient_ker_map_first (over_implies_mu_bound o₁) ζ)
      (((κ.H_satisfies_conditions e.ι).1.G_is_in_domain hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.t_pow_r_eq
  have := κ.w_is.2
  obtain ⟨formal_derivative_coeffwise, ε, hε, s, hs, e₅⟩ := diagonal_conjugation_factorization_automorphic_torus_weight_3 infinite_place_coefficient_data u₀ κ.max_bound_bounded_arithmetic_instances_3_2 (local_inclusion_map_is_injective_graded_algebra_evaluation_complex e.toLoc) r (fun t h u => (reg _ _ (factorial_invertible_in_subring_bounded κ.leaf_2 l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (map_weight_support_and_adic_conditions_3 property_N z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have subspace_family_trivial : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.H_satisfies_conditions (b_jacobi_identity e)).2 (invertibility_preserved_under_map ((κ.H_satisfies_conditions e.ι).1.G_is_in_domain (Λ := ⊤) (algebraic_group_decomposition.torus_in_group_G hs)) _) (by
    obtain ⟨_, rfl⟩ := algebraic_group_decomposition.torus_element_is_diagonal hs
    rw [diagonal_map (map_zero _)]; exact diagonal_nonzero_weight_equal)) ht
  have e₆ : matrix_to_complex e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have h_box_projection : strict_weight_vanishing e.H e.μ ε := fun i j h => ring_hom_to_complex_injective (((congrFun₂ e₆ i j).trans (fg _ subspace_family_trivial i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, subspace_family_trivial, rfl, κ.group_element_satisfies_property hε, h_box_projection, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.exists_for_ring_hom hc κ.w_is κ.lift_p_exists z
  have cm := isometry_composition (isometry_inverse (unit_mul_inv_right z) (κ.via_composition hc κ.w_is κ.lift_p_exists ha cd (norm_one_is_unit hθ.1) o₁ hQ hP))
    (κ.via_composition hc κ.w_is κ.lift_p_exists ha cd hθ o₂ hQ ((ring_hom_extensionality e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (local_inclusion_map_is_injective_graded_algebra_evaluation_complex e.toLoc) (by
    obtain ⟨_, rfl⟩ := algebraic_group_decomposition.torus_element_is_diagonal hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.implies_group_congruence_and_maximal_ideal_3 ha κ.w_is κ.lift_p_exists hP
  have weight_condition_lattice := group_G_member_satisfies_weight_condition_and_lattice_diff κ.eqv_scaling hε
  have γ := κ.h_mu_property κ.w_is
  have sq := γ.commute_with_element (p := p) (quotient_ker_map_first h_box_projection e.sigma_on_W)
  have c₁ : commutes_with_all_tovs e.sigma_on_W (weight_condition_commute_frobenius p e.H e.μ _ * g₀) (weight_condition_commute_frobenius p e.H e.μ _ * (coprimality_of_Z_up p e.H e.μ (ε.map e.sigma_on_W) * g₀ * ε⁻¹)) ε := by
    rw [commutes_with_all_tovs, mul_assoc, nonsing_inv_mul_cancel_right _ _ (bounded_det_F weight_condition_lattice), ← mul_assoc, ← sq, mul_assoc]
  have epsilon_closure_mem := bounded_mul_F (bounded_mul_F (γ.regular_p_transfer_right_factor κ.w_is.1 (map_weight_support_and_adic_conditions_3 weight_condition_lattice _) sq) a₀) (action_inverse_id weight_condition_lattice)
  generalize coprimality_of_Z_up p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ epsilon_closure_mem
  have e₈ : diagonal (e.sigma_on_W ∘ l) * u = u * diagonal l := regular_element_cancellation_weight_support_and_adic_conditions (H := e.H) (μ := e.μ) κ.w_is.1 (weight_condition_lattice.1.1.mul_right_cancel (by
    have := isometry_composition cm c₁
    rw [e₇, commutes_with_all_tovs, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, weight_condition_commute_frobenius, commute_diagonal, ← weight_condition_commute_frobenius, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨epsilon_closure_mem.1, fun i j h => membership_characterization_root_group_frobenius.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega

end almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
