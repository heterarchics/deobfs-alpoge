import Proofs.integral_adjoin_evaluation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.W (prime_span_is_prime derivation_as_end Int is_good_basis irreducibility_and_nonzero theta_functoriality commutant_of_lie_element cartan_matrix_condition embedding_data_automorphic_transfer_framework p_adic_norm_formula section_data compatible_subring_structure symplectic_structure isomorphism_intertwining number_field_height_bounds_2 integrality_conditions_main over_morphism_component_properties denominators_bounded_by)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (analytic_at_subalgebra_matrix_regularity_and_sqrt)
open MvPolynomial (eval aeval IsHomogeneous)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
variable {D : data_bundle_almost_complex_lattice_automorphic} {w k c δ Y : ℕ} {s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ} {f g : vec_2 D.n ℝ → ℂ} {Γ : Subgroup (gl_int D.n)}
abbrev contraction_like_map (D : data_bundle_almost_complex_lattice_automorphic) := MvPolynomial (Fin (derivation_as_end D + 1)) ℂ

theorem finite_coset_representatives_bounded_type_annihilators {G : Type} [Group G] {Γ Λ : Subgroup G} (h : 0 < Γ.relIndex Λ) :
    ∃ Δ : Finset G, Δ.card ≤ Γ.relIndex Λ ∧ (∀ δ ∈ Δ, δ ∈ Λ) ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  classical
  have := Subgroup.index_ne_zero_iff_finite.1 h.ne'
  haveI := Fintype.ofFinite (Λ ⧸ Γ.subgroupOf Λ)
  refine ⟨Finset.univ.image fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm,
    Finset.forall_mem_image.2 fun q _ => (q.out⁻¹).2, fun γ a =>
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩⁻¹)), ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm
theorem product_of_bounded_functions_bounded_type_annihilators {k' : ℕ} (a : poly_degree_bound_structure D Γ 1 k f) (b : poly_degree_bound_structure D Γ 1 k' g) : poly_degree_bound_structure D Γ 1 (k + k') fun x => f x * g x :=
  equivariant_function_characterization_filtered_ring_approximation.2 ⟨(symplectic_family_condition D).mul_mem (equivariant_function_characterization_filtered_ring_approximation.1 a).1 (equivariant_function_characterization_filtered_ring_approximation.1 b).1, fun γ i y m => by
    simp only [(equivariant_function_characterization_filtered_ring_approximation.1 a).2 γ i y m, (equivariant_function_characterization_filtered_ring_approximation.1 b).2 γ i y m]; ring⟩
theorem power_of_bounded_function_bounded_type_annihilators (a : poly_degree_bound_structure D Γ 1 k f) (n : ℕ) : poly_degree_bound_structure D Γ 1 (n * k) fun x => f x ^ n :=
  equivariant_function_characterization_filtered_ring_approximation.2 ⟨(symplectic_family_condition D).pow_mem (equivariant_function_characterization_filtered_ring_approximation.1 a).1 n, fun γ i y m => by simp only [(equivariant_function_characterization_filtered_ring_approximation.1 a).2 γ i y m]; ring⟩
theorem linear_combination_of_bounded_functions {ι : Type} [Fintype ι] {F : ι → vec_2 D.n ℝ → ℂ} (a : ∀ i, poly_degree_bound_structure D Γ 1 k (F i)) (u : ι → ℂ) :
    poly_degree_bound_structure D Γ 1 k fun x => ∑ i, u i * F i x :=
  equivariant_function_characterization_filtered_ring_approximation.2 ⟨sum_preserves_S _ fun i => (symplectic_family_condition D).smul_mem (equivariant_function_characterization_filtered_ring_approximation.1 (a i)).1 _, fun γ i y m => by
    simp only [fun j => (equivariant_function_characterization_filtered_ring_approximation.1 (a j)).2 γ i y m, Finset.mul_sum, mul_left_comm]⟩
theorem bounded_type_from_larger_group (l : Γ ≤ D.tag_of 3) (h : D.symplectic_change_of_basis 3 k f) : poly_degree_bound_structure D Γ 1 k f := equivariant_function_characterization_filtered_ring_approximation.2 ⟨h.1, fun γ i => h.2 γ (l i)⟩
theorem invariant_under_delta_shift (cn : image_density_property) (l : Γ ≤ D.tag_of 3) (a : poly_degree_bound_structure D Γ 1 k f) {γ β : gl_int D.n} (i : β ∈ D.tag_of 3) (q : γ * β⁻¹ ∈ Γ) {x} (m : x ∈ D.X) :
    matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ k f x = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β k f x := by
  have m' := group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) m
  rw [← inv_mul_cancel_right γ β, ← galois_descent_framework.K.lifted_composition cn _ i m, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, (equivariant_function_characterization_filtered_ring_approximation.1 a).2 _ q _ m',
    mul_div_cancel_left₀ _ (pow_ne_zero _ (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (l q)) m').1)]

theorem existence_of_annihilating_polynomial_bounded_type_annihilators (fs : ∀ i, D.symplectic_change_of_basis 3 w (s · i)) {C : ℕ} (d0 : ∀ k j (f : Fin j → vec_2 D.n ℝ → ℂ), (∀ i, D.symplectic_change_of_basis 3 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ C * (k + 1) ^ (2 * derivation_as_end D + 1))
    (hδ : δ = C * (w * (c + derivation_as_end D) + 1) ^ (2 * derivation_as_end D + 1)) (h : D.symplectic_change_of_basis 3 (w * c) f) : ∃ P : Polynomial (contraction_like_map D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0 := by
  let t : Fin (δ + 1) × (Fin (derivation_as_end D) → Fin (δ + 1)) → Fin (derivation_as_end D + 1) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((c + derivation_as_end D) * δ - (∑ i, (α.2 i : ℕ) + c * α.1)) fun i => α.2 i)
  have existence_of_torsion_free_subalgebra : ∀ α, (t α).degree + c * α.1 = (c + derivation_as_end D) * δ := fun α => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, add_assoc]
    exact Nat.sub_add_cancel ((add_le_add ((Finset.sum_le_card_nsmul _ _ δ fun i _ => Nat.lt_succ_iff.1 (α.2 i).2))
      (Nat.mul_le_mul_left c (Nat.lt_succ_iff.1 α.1.2))).trans_eq (by simp; ring))
  have hm := fun α (a : ℂ) => MvPolynomial.isHomogeneous_monomial (d := t α) a rfl
  obtain ⟨a, ha, α₀, h0⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent ℂ fun α (x : D.X) =>
      eval (s x) (MvPolynomial.monomial (t α) 1) * f x ^ (α.1 : ℕ) => by
    have := d0 (w * ((c + derivation_as_end D) * δ)) _ (fun i x => eval (s x) (MvPolynomial.monomial (t ((Fintype.equivFin _).symm i)) 1) *
      f x ^ (((Fintype.equivFin _).symm i).1 : ℕ)) (fun i => by
        rw [← existence_of_torsion_free_subalgebra ((Fintype.equivFin _).symm i), mul_add, ← mul_assoc, mul_comm (w * c)]
        exact bounded_fn_mul (homogeneous_mv_poly_bound fs (hm _ 1)) (power_preserves_property_diagonalization_polynomial_relations h _)) (li.comp _ (Fintype.equivFin _).symm.injective)
    have a : w * ((c + derivation_as_end D) * δ) + 1 ≤ (w * (c + derivation_as_end D) + 1) * (δ + 1) := by nlinarith [Nat.zero_le (w * (c + derivation_as_end D))]
    have b := this.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left a _))
    rw [mul_pow, ← mul_assoc, ← hδ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show ((δ + 1) * (δ + 1) ^ derivation_as_end D) ^ 2 = (δ + 1) * (δ + 1) ^ (2 * derivation_as_end D + 1) by generalize δ + 1 = u; ring] at b
    exact absurd (Nat.le_of_mul_le_mul_right b (by positivity)) (by omega)
  refine ⟨∑ α, Polynomial.monomial α.1 (MvPolynomial.monomial (t α) (a α)), fun z => h0 ?_, Polynomial.natDegree_sum_le_of_forall_le _ _
    fun α _ => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 α.1.2), fun x m u => ?_⟩
  · have := congrArg (fun P => (P.coeff α₀.1).coeff (t α₀)) z
    simp only [Polynomial.finset_sum_coeff, MvPolynomial.coeff_sum] at this
    rw [Finset.sum_eq_single α₀ (fun α _ n => ?_) (by simp)] at this
    · simpa using this
    rw [Polynomial.coeff_monomial]
    split_ifs with q
    · exact (MvPolynomial.coeff_monomial _ _ _).trans (if_neg fun r => n (Prod.ext (Fin.ext q) (funext fun i =>
        Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective r) i.succ))))
    · rfl
  · have := congrFun ha ⟨x, m⟩
    rw [Finset.sum_apply] at this
    rw [Polynomial.eval₂_finset_sum, ← mul_zero (u ^ ((c + derivation_as_end D) * δ)), ← show _ = (0 : ℂ) from this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Polynomial.eval₂_monomial, solution_constraints.hom_preserves_smul (hm α _), ← existence_of_torsion_free_subalgebra α, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial]
    ring

section
variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (contraction_like_map D) B] [IsScalarTower ℂ (contraction_like_map D) B] [Algebra.IsIntegral (contraction_like_map D) B]
  [FaithfulSMul (contraction_like_map D) B] {ev : D.X → ℂ → B →ₐ[ℂ] ℂ} (e1 : ∀ a b, (∀ x t, ev x t a = ev x t b) → a = b)
  (e2 : ∀ Q x t, ev x t (algebraMap (contraction_like_map D) B Q) = eval (t ^ w • s x) Q) (w_is_grade_zero : 0 < w)
  (g_inverse_lipschitz : ∀ k f, poly_degree_bound_structure D Γ 1 k f → ∃ b, ∀ x t, ev x t b = t ^ k * f x) (l : filtration_pair D Γ Y)
include e2 in
theorem aeval_evaluation_formula {b : B} (h : ∀ x t, ev x t b = t ^ (w * k) * f x) (P : Polynomial (contraction_like_map D)) (x : D.X) (t : ℂ) :
    ev x t (Polynomial.aeval b P) = P.eval₂ (eval (t ^ w • s x)) ((t ^ w) ^ k * f x) :=
  (Polynomial.hom_eval₂ P _ (ev x t).toRingHom _).trans (congrArg₂ P.eval₂ (RingHom.ext fun Q => e2 Q x t) (pow_mul t w k ▸ h x t))
include e1 e2 w_is_grade_zero g_inverse_lipschitz l
theorem box_sum_over_finite_set (j_sigma_mul_epsilon_sigma : ∀ y ∈ D.X, ∃ f, D.symplectic_change_of_basis 3 (w * c) f ∧ f y = 1 ∧ ∀ x ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.tag_of 3, x = multiplicative_action_instance γ y)
    (re : ∀ f, D.symplectic_change_of_basis 3 (w * c) f → ∃ P : Polynomial (contraction_like_map D), P ≠ 0 ∧ P.natDegree ≤ δ ∧
      ∀ x ∈ D.X, ∀ u : ℂ, P.eval₂ (eval (u • s x)) (u ^ c * f x) = 0) (v : Fin (derivation_as_end D + 1) → ℂ) (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ)
    (h : ∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧ ∀ b ∈ T, ∀ γ ∈ D.tag_of 3, (x b).1 = multiplicative_action_instance γ (x a) → b = a) : T.card ≤ δ := by
  classical
  choose F f1 f2 l_fixes_vector_c using fun a : T => j_sigma_mul_epsilon_sigma _ (x a).2
  have o := equivariant_function_characterization_filtered_ring_approximation.1 (linear_combination_of_bounded_functions (fun a => bounded_type_from_larger_group le_rfl (f1 a)) fun a => a / u a ^ c)
  obtain ⟨b, hb⟩ := g_inverse_lipschitz _ _ (bounded_type_from_larger_group l.1 o)
  obtain ⟨P, p0, p1, p2⟩ := re _ o
  have i := Algebra.IsIntegral.isIntegral (R := (contraction_like_map D)) b
  refine (Finset.card_le_card (t := ((minpoly (contraction_like_map D) b).map (eval v)).roots.toFinset) fun a m => Multiset.mem_toFinset.2
    ((Polynomial.mem_roots ((minpoly.monic i).map _).ne_zero).2 ?_)).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans ((Polynomial.natDegree_le_of_dvd
        (minpoly.isIntegrallyClosed_dvd i (e1 _ _ fun y t =>
          (aeval_evaluation_formula (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb P y t).trans ((p2 _ y.2 _).trans (map_zero _).symm))) p0).trans p1))))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (u a) w_is_grade_zero
  have := aeval_evaluation_formula (f := fun x => ∑ a : T, a / u a ^ c * F a x) e2 hb (minpoly (contraction_like_map D) b) (x a) t
  rw [minpoly.aeval, map_zero, ht, ← (h a m).2.1, Finset.sum_eq_single ⟨a, m⟩ (fun a' _ n => mul_eq_zero_of_right _
    ((l_fixes_vector_c a' _ (x a).2 ⟨(u a')⁻¹ * u a, mul_ne_zero (inv_ne_zero (h _ a'.2).1) (h a m).1, by
      rw [mul_smul, ← (h a m).2.1, (h _ a'.2).2.1, inv_smul_smul₀ (h _ a'.2).1]⟩).resolve_right fun ⟨γ, i, q⟩ =>
        n (Subtype.ext ((h _ a'.2).2.2 a m γ i q).symm))) (by simp), f2 ⟨a, m⟩, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ (h a m).1)] at this
  exact (Polynomial.eval_map _ _).trans this.symm
theorem minpoly_degree_bound_main (lv : F.theta_abelian_variety_heights) (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (mul_e2_eq_self : divisibility_base_property) (witt_trunc_lift : transcendence_flatness_framework.monic_polynomial_separation) (fs : ∀ i, D.symplectic_change_of_basis 3 w (s · i))
    (fb : ∀ v (T : Finset ℂ) (x : ℂ → D.X) (u : ℂ → ℂ), (∀ a ∈ T, u a ≠ 0 ∧ v = u a • s (x a) ∧
      ∀ b ∈ T, ∀ γ ∈ D.tag_of 3, (x b).1 = multiplicative_action_instance γ (x a) → b = a) → T.card ≤ δ) (a : poly_degree_bound_structure D Γ 1 (w * k) f) {b : B}
    (hb : ∀ x t, ev x t b = t ^ (w * k) * f x) : (minpoly (contraction_like_map D) b).natDegree ≤ Y * δ := by
  classical
  obtain ⟨r, θ, 𝒯, bs⟩ := mul_e2_eq_self D 3 three_pos dvd_rfl
  obtain ⟨k₀, wt⟩ : ∃ k, good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 θ k := bs.full
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  choose Θ hΘ using fun i => g_inverse_lipschitz _ _ (bounded_type_from_larger_group l.1 (componentwise_preserves_property wt i))
  have h_grid_option : ∀ Q x t, ev x t (aeval Θ Q) = eval (t ^ (k₀ + 1) • θ x) Q := fun Q x t =>
    (aeval_map_subtype_eq_aeval (ev x t) _ Q).trans (congrArg (eval · Q) (funext fun i => hΘ _ _ _))
  obtain ⟨Δ, d1, d2, d3⟩ := finite_coset_representatives_bounded_type_annihilators l.2.1
  have a' : poly_degree_bound_structure D Γ 1 ((k₀ + 1) * (w * k)) fun x => f x * s x 0 ^ (k₀ * k) := by
    rw [show (k₀ + 1) * (w * k) = w * k + k₀ * k * w by ring]; exact product_of_bounded_functions_bounded_type_annihilators a (power_of_bounded_function_bounded_type_annihilators (bounded_type_from_larger_group l.1 (fs 0)) _)
  obtain ⟨p, -, -, p1, p2⟩ := witt_trunc_lift D 3 _ (w * k) _ θ (Δ.image fun β => D.X.restrict (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β ((k₀ + 1) * (w * k))
    fun x => f x * s x 0 ^ (k₀ * k))) wt (Finset.forall_mem_image.2 fun β q => ⟨_, ((chart_existence_implies_algebra_closure cn matrix_entry_bound_conjTranspose lv D).2.2 β _ _
      (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (d2 β q))).1 (equivariant_function_characterization_filtered_ring_approximation.1 a').1, rfl, fun γ i => let ⟨β', q', r⟩ := d3 _ (mul_mem (d2 β q) i)
        Finset.mem_image.2 ⟨β', q', funext fun x => ((galois_descent_framework.K.lifted_composition cn β i x.2).trans (invariant_under_delta_shift cn l.1 a' (d2 _ q') r x.2)).symm⟩⟩)
  replace p1 := eval2_U_j_scaling (P := p) fun m => mul_comm (w * k) _ ▸ p1 m
  have two_pow_le_ack_three : p.eval₂ (aeval Θ).toRingHom (b * algebraMap (contraction_like_map D) B (.X 0) ^ (k₀ * k)) = 0 := e1 _ _ fun x t => by
    obtain ⟨β, q, r⟩ := d3 1 (one_mem _)
    refine (Polynomial.hom_eval₂ p _ (ev x t).toRingHom _).trans (Eq.trans (congrArg₂ p.eval₂ (RingHom.ext fun Q => h_grid_option Q x t)
      ((map_mul (ev x t) _ _).trans ?_)) ((p1 (t ^ (k₀ + 1)) (f x * s x 0 ^ (k₀ * k)) _).trans ((mul_eq_zero_of_right _ ((p2 x _).trans
        (Finset.prod_eq_zero (Finset.mem_image_of_mem _ q) (sub_eq_zero.2 (Eq.trans ?_ (invariant_under_delta_shift cn l.1 a' (d2 β q) r x.2)))))).trans
          (map_zero _).symm)))
    · rw [map_pow, hb, e2, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]; ring
    · rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from gl_int_to_matrix_R_one, unit_element_one cn x.2, one_pow, div_one]
  choose Q q_bracket_bound pm_identity using fun i => (wt.2 w fun x => s x 0 ^ k₀ * s x i).1 (by rw [add_one_mul]; exact bounded_fn_mul (power_preserves_property_diagonalization_polynomial_relations (fs 0) _) (fs i))
  have ev_negation_identity : ∀ i, algebraMap (contraction_like_map D) B (.X 0 ^ k₀ * .X i) = aeval Θ (Q i) := fun i => e1 _ _ fun x t => by
    rw [e2, h_grid_option, solution_constraints.hom_preserves_smul (q_bracket_bound i), ← pm_identity i x x.2]; simp; ring
  obtain ⟨T, hT, t0⟩ := bs.model.Z_F_family _ zero_mem_V
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (bs.model.ne _ zero_mem_V)
  obtain ⟨v, S, s1, s2⟩ := cartan_element_in_center (e := derivation_as_end D) b (h := algebraMap (contraction_like_map D) B (.X 0) * aeval Θ (.X i₀ * ∏ i ∈ T, .X i)) (mul_ne_zero
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 (MvPolynomial.X_ne_zero 0)) fun z => mul_ne_zero i0 t0 (by
      have := h_grid_option (.X i₀ * ∏ i ∈ T, .X i) ⟨_, zero_mem_V⟩ 1
      rw [z, map_zero] at this
      simpa using this.symm))
  have key : ∀ a ∈ S, ∃ (x : D.X) (u : ℂ), v 0 ≠ 0 ∧ v = u • s x ∧ ∃ γ ∈ D.tag_of 3, a = u ^ k * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (w * k) f x := fun a m => by
    obtain ⟨ψ, n, rfl, c⟩ := s2 a m
    simp only [map_mul, map_prod, MvPolynomial.aeval_X, c, MvPolynomial.eval_X, mul_ne_zero_iff] at n
    obtain ⟨x, m, μ, -, e⟩ := bs.model.image (fun i => ψ (Θ i)) (fun z => n.2.1 (congrFun z i₀)) ⟨T, hT, n.2.2⟩ fun j P q z =>
      (aeval_map_subtype_eq_aeval ψ Θ P).symm.trans (by
        rw [e1 (aeval Θ P) 0 fun x t => by rw [h_grid_option, solution_constraints.hom_preserves_smul q, z x x.2, mul_zero, map_zero], map_zero])
    have h_homogeneous_psi : ∀ P, ψ (aeval Θ P) = eval (μ • θ x) P := fun P => (aeval_map_subtype_eq_aeval ψ Θ P).trans (congrArg (eval · P) e)
    have n0 := n.1
    have block_index_injection : ∀ i, v 0 ^ k₀ * v i = μ ^ w * (s x 0 ^ k₀ * s x i) := fun i => by
      have := congrArg ψ (ev_negation_identity i)
      rw [c, h_homogeneous_psi, solution_constraints.hom_preserves_smul (q_bracket_bound i), ← pm_identity i x m] at this
      simpa using this
    have mu_is_nonzero : μ ^ w ≠ 0 := left_ne_zero_of_mul ((block_index_injection 0).symm.trans_ne (mul_ne_zero (pow_ne_zero _ n0) n0))
    have := (Polynomial.hom_eval₂ p _ ψ.toRingHom _).symm.trans ((congrArg ψ two_pow_le_ack_three).trans (map_zero ψ))
    rw [show ψ.toRingHom.comp (aeval Θ).toRingHom = eval (μ • θ x) from RingHom.ext h_homogeneous_psi, show ψ.toRingHom _ =
      μ ^ (w * k) * (ψ b * v 0 ^ (k₀ * k) / μ ^ (w * k)) from (map_mul ψ _ _).trans (by
        rw [map_pow, c, MvPolynomial.eval_X, mul_div_cancel₀ _ (pow_mul μ w k ▸ pow_ne_zero _ mu_is_nonzero)]), p1, p2 ⟨x, m⟩,
      mul_comm p.natDegree, mul_assoc, pow_mul, mul_eq_zero_iff_left (pow_ne_zero _ mu_is_nonzero), Finset.prod_eq_zero_iff] at this
    obtain ⟨_, q', z⟩ := this
    obtain ⟨β, q, rfl⟩ := Finset.mem_image.1 q'
    have j := (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (d2 β q)) m).1
    refine ⟨⟨x, m⟩, μ ^ w * s x 0 ^ k₀ / v 0 ^ k₀, n0, funext fun i => ?_, β, d2 β q, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← block_index_injection, mul_div_cancel_left₀ _ (pow_ne_zero _ n0)]
    · replace z : _ = f (multiplicative_action_instance β x) * s (multiplicative_action_instance β x) 0 ^ (k₀ * k) / D.twisted_determinant (integer_cast_bound_at_level D β) x ^ ((k₀ + 1) * (w * k)) := sub_eq_zero.1 z
      rw [show s (multiplicative_action_instance β x) 0 = D.twisted_determinant (integer_cast_bound_at_level D β) x ^ w * s x 0 from (fs 0).2 β (d2 β q) x m,
        pow_mul μ, div_eq_iff (pow_ne_zero _ mu_is_nonzero), ← eq_div_iff (pow_ne_zero _ n0)] at z
      change _ = _ * (f (multiplicative_action_instance β x) / D.twisted_determinant (integer_cast_bound_at_level D β) x ^ (w * k))
      rw [z, div_pow]
      field_simp
      ring
  haveI : Nonempty D.X := ⟨⟨_, zero_mem_V⟩⟩
  choose! x u v0 boolean_component_weight γ g1 g2 using key
  have search_elimination : ∀ y y', jet_universe_contains_special_set (D.tag_of 3) {y'} = jet_universe_contains_special_set (D.tag_of 3) {y} → ∃ γ ∈ D.tag_of 3, y' = multiplicative_action_instance γ y := fun y y' q =>
    let ⟨γ, i, _, r, q⟩ := q.le (bounded_lattice_approximation.subset_of_saturation _ _ rfl); ⟨γ, i, r ▸ q⟩
  obtain ⟨T', t1, t2, sum_bounded_by_next_growth⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun a => jet_universe_contains_special_set (D.tag_of 3) {(x a).1}) (S : Set ℂ)
    (S.image fun a => jet_universe_contains_special_set (D.tag_of 3) {(x a).1}) (by simp [Set.SurjOn])
  rw [← s1]
  refine (Finset.card_le_mul_card_image (f := fun a => jet_universe_contains_special_set (D.tag_of 3) {(x a).1}) S Y (Finset.forall_mem_image.2 fun a₀ m₀ =>
    (Finset.card_le_card (t := Δ.image fun β => u a₀ ^ k * matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D β (w * k) f (x a₀)) fun a₁ q => ?_).trans
      (Finset.card_image_le.trans (d1.trans l.2.2)))).trans (Nat.mul_le_mul_left _ (sum_bounded_by_next_growth ▸ Finset.card_image_le.trans
        (fb v T' x u fun a m => ⟨fun z => v0 a (t1 m) (by rw [boolean_component_weight a (t1 m), z, zero_smul]; rfl), boolean_component_weight a (t1 m), fun b m' β i q =>
          t2 m' m (Set.ext fun y => ⟨?_, ?_⟩)⟩)))
  · obtain ⟨m₁, q⟩ := Finset.mem_filter.1 q
    obtain ⟨β, i, e⟩ := search_elimination _ _ q
    obtain ⟨β', q', r⟩ := d3 _ (mul_mem (g1 a₁ m₁) i)
    have j := (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i) (x a₀).2).1
    have h1 : v 0 = u a₀ * s (x a₀) 0 := congrFun (boolean_component_weight a₀ m₀) 0
    have h2 : v 0 = u a₁ * s (x a₁) 0 := congrFun (boolean_component_weight a₁ m₁) 0
    rw [e, show s (multiplicative_action_instance β (x a₀)) 0 = D.twisted_determinant (integer_cast_bound_at_level D β) (x a₀) ^ w * s (x a₀) 0 from (fs 0).2 β i _ (x a₀).2, ← mul_assoc] at h2
    refine Finset.mem_image.2 ⟨β', q', Eq.trans ?_ (g2 a₁ m₁).symm⟩
    rw [← invariant_under_delta_shift cn l.1 a (d2 _ q') r (x a₀).2, ← galois_descent_framework.K.lifted_composition cn _ i (x a₀).2, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, ← e,
      mul_right_cancel₀ (right_ne_zero_of_mul (h1.symm.trans_ne (v0 a₀ m₀))) (h1.symm.trans h2)]
    field_simp
    ring
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' i, _, rfl, by rw [q, action_composition_group_action_height_bounds_2]⟩
  · rintro ⟨β', i', _, rfl, rfl⟩
    exact ⟨_, mul_mem i' (inv_mem i), _, rfl, by rw [q, ← action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩
end

theorem dim (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (witt_trunc_lift : transcendence_flatness_framework.monic_polynomial_separation) (mul_e2_eq_self : divisibility_base_property) (bp : existence_of_spanning_family_with_growth_bound) (fs : descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework) (j_sigma_mul_epsilon_sigma : frame_orthogonality_property)
    (d0 : dimension_bound_matrix_determinant_diophantine_approximation) (h0 : E.quotient_ker_one_minus_sigma_mod_range) : rank_transfer_property := by
  intro D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := j_sigma_mul_epsilon_sigma n
  obtain ⟨c₃, H₃⟩ := d0 D₀ s₀ n
  obtain ⟨e, he⟩ : rho_structure fun W => W ^ c₃ * ((W + 3) ^ c₁ * (c₂ + n) + 1) ^ (2 * n + 1) := by pb
  refine ⟨e, fun D ι X Γ Y k j f s_iota_equals_s_e_iota hn quarter_min l a li => ?_⟩
  obtain ⟨w, r, w_is_grade_zero, w_of_EE_identity, z, f₁, b₁⟩ := H₁ D X hn s_iota_equals_s_e_iota quarter_min.2.2.2.2.1 3 three_pos dvd_rfl
  obtain ⟨s, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := main_interpolation_existence lv fs three_pos dvd_rfl w_is_grade_zero f₁ b₁
  obtain ⟨B, _, _, _, _, _, _, _, ev, e1, e2, g_inverse_lipschitz⟩ := existence_of_integral_extension_with_evaluation le_H_plus_one_times_pi w_is_grade_zero (fun i => (s1 i).1) s2
  replace g_inverse_lipschitz := fun k f (q : poly_degree_bound_structure D Γ 1 k f) => g_inverse_lipschitz k f (equivariant_function_characterization_filtered_ring_approximation.1 q).1 (cancellation_mod_three Γ Y k _ l (power_of_bounded_function_bounded_type_annihilators q w))
  have dg := fun f => @minpoly_degree_bound_main D w k _ Y s f Γ B _ _ _ _ _ _ _ ev e1 e2 w_is_grade_zero g_inverse_lipschitz l lv cn matrix_entry_bound_conjTranspose mul_e2_eq_self witt_trunc_lift s1 (box_sum_over_finite_set e1 e2 w_is_grade_zero g_inverse_lipschitz l (c := c₂) (fun y m =>
    (H₂ D X hn s_iota_equals_s_e_iota quarter_min.2.2.2.2.1 3 w s three_pos dvd_rfl w_is_grade_zero s1 (fun k f => existence_bound_nat_param 3 k f three_pos) _ (mul_comm _ _).le y m _
      ((symplectic_family_condition D).one_mem).1).imp fun _ q => ⟨q.1, q.2.2.1, q.2.2.2.2⟩) fun _ => existence_of_annihilating_polynomial_bounded_type_annihilators s1 (fun k j f => H₃ D ι X k j f s_iota_equals_s_e_iota hn quarter_min) rfl)
  have en : derivation_as_end D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  rcases j.eq_zero_or_pos with rfl | ring_int_embedding
  · exact Nat.zero_le _
  have a' : ∀ i, poly_degree_bound_structure D Γ 1 (w * k) fun x => f i x * f ⟨0, ring_int_embedding⟩ x ^ (w - 1) := fun i => by
    rw [mul_decompose_succ w_is_grade_zero]; exact product_of_bounded_functions_bounded_type_annihilators (a i) (power_of_bounded_function_bounded_type_annihilators (a _) _)
  choose b hb using fun i => g_inverse_lipschitz _ _ (a' i)
  have prime_bound : ∀ (u : Fin j → ℂ) x t, ev x t (∑ i, u i • b i) = t ^ (w * k) * ∑ i, u i * (f i x * f ⟨0, ring_int_embedding⟩ x ^ (w - 1)) := fun u x t => by
    simp only [map_sum, map_smul, hb, smul_eq_mul, Finset.mul_sum, mul_left_comm (u _)]
  refine (rank_bounded_by_card h0 (x := b) (k := k) (Fintype.linearIndependent_iff.2 fun u q => Fintype.linearIndependent_iff.1 li u (funext fun x =>
    (Finset.sum_apply _ _ _).trans ((divisor_x_is_variable le_H_plus_one_times_pi _ (equivariant_function_characterization_filtered_ring_approximation.1 (linear_combination_of_bounded_functions a u)).1 _ (equivariant_function_characterization_filtered_ring_approximation.1 (power_of_bounded_function_bounded_type_annihilators (a ⟨0, ring_int_embedding⟩) (w - 1))).1 fun y m => by
      simpa [q, Finset.sum_mul, mul_assoc] using (prime_bound u ⟨y, m⟩ 1).symm).resolve_right (fun z => li.ne_zero ⟨0, ring_int_embedding⟩
        (funext fun y => pow_eq_zero_iff'.1 (z _ y.2) |>.1)) _ x.2))) fun u => ⟨?_, dg _ (linear_combination_of_bounded_functions a' u) (prime_bound u)⟩).trans
    (Nat.mul_le_mul_right _ ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul (w_of_EE_identity.trans_eq (by ring)) (by omega))) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))) (he (X + 2) (by omega))))))
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := cancellation_mod_three Γ Y k _ l (linear_combination_of_bounded_functions a' u)
  have := e1 _ 0 fun x t => (aeval_evaluation_formula (f := fun x => ∑ i, u i * (f i x * f ⟨0, ring_int_embedding⟩ x ^ (w - 1))) e2 (prime_bound u) P x t).trans
    ((eval2_U_j_scaling (fun m => (p2 m).1) _ _ _).trans
    ((mul_eq_zero_of_right _ (two_pow_le_ack_three x x.2)).trans (map_zero _).symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, add_comm,
    Finset.sum_range] at this
  exact ⟨_, fun i => P.coeff i, fun i => mul_comm k _ ▸ (p2 i).1, this⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
