import Proofs.spanning_family_axioms
import Proofs.automorphic_function_bounds
import Proofs.solution_triple_bounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.orbit_covering_iteration
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K MvPolynomial almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.smoothness_elimination_density.K Function pair_factorization_definitions pair_factorization_definitions.iterate_growth_properties
open pair_factorization_definitions.conjugation_graded_scaling (slash_cocycle_identity twisted_translate_conjugation)
open analytic_homogeneous_polynomial_framework (differential_matrix_data)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (hensel_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level fiber_set_bounded_dependence_structure image_density_property algebra_closure_property)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M w N m b : ℕ} {Γ : Subgroup (gl_int D.n)} {u : vec_2 D.n ℝ → Fin N → Fin m → ℂ} {o : Fin N}

theorem orbit_element_membership (h : transfer_structure_embedding_tower_proportionality D M w u Γ o) (i) : (u · o i) ∈ D.tempered_analytic_functions ∧ hensel_structure D Γ w (u · o i) :=
  ⟨h.1.1 o i, fun γ g y hy => congrFun ((h.2.2.2.1 γ (h.2.2.1 g)).1 g y hy) i⟩
theorem basis_spanning_transfer {η η' : vec_2 D.n ℝ → Fin m → ℂ} (h : irreducible_triple_structure.alternating_bilinear_trace_nondegenerate D η ∧ (∀ i, (η · i) ∈ D.tempered_analytic_functions ∧ hensel_structure D Γ w (η · i)) ∧
    ∀ φ, φ ∈ D.tempered_analytic_functions ∧ hensel_structure D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = ∑ i, c i * η y i) (l : irreducible_triple_structure.alternating_bilinear_trace_nondegenerate D η')
    (f : ∀ i, (η' · i) ∈ D.tempered_analytic_functions ∧ hensel_structure D Γ w (η' · i)) : analytic_set_structure D Γ w η' := by
  have k (φ) (p : φ ∈ D.tempered_analytic_functions ∧ hensel_structure D Γ w φ) : (fun y : D.X => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : D.X) => η y i) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).2 ((h.2.2 φ p).imp fun c e => funext fun y => by simp [e y y.2])
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i (y : D.X) => η y i)
  have e := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => k _ (f i)))
    ((finrank_span_eq_card h.1).trans (finrank_span_eq_card l).symm).le
  refine ⟨l, f, fun φ p q => ((Submodule.mem_span_range_iff_exists_fun ℂ).1 (e.ge (k φ ⟨p, q⟩))).imp fun c e y hy => ?_⟩
  exact (congrFun e ⟨y, hy⟩).symm.trans (by simp [dotProduct])
theorem bilinear_map_span_mem {A : Type} (Y : Set A) (S : (A → ℂ) → Prop) (d : ℕ)
    (h : ∀ n (f : A → Fin n → ℂ), (∀ i, S (f · i)) → (LinearIndependent ℂ fun i (y : Y) => f y i) → n ≤ d) :
    ∃ m ≤ d, ∃ f : A → Fin m → ℂ, (∀ i, S (f · i)) ∧ (LinearIndependent ℂ fun i (y : Y) => f y i) ∧
      ∀ φ, S φ → ∃ c : Fin m → ℂ, ∀ y ∈ Y, φ y = ∑ i, c i * f y i := by
  classical
  let T : ℕ → Prop := fun n => ∃ f : A → Fin n → ℂ, (∀ i, S (f · i)) ∧ LinearIndependent ℂ fun i (y : Y) => f y i
  obtain ⟨f, a, b⟩ : T (Nat.findGreatest T d) := Nat.findGreatest_spec d.zero_le ⟨fun _ => Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  refine ⟨_, Nat.findGreatest_le d, f, a, b, fun φ p => ?_⟩
  have m : (fun y : Y => φ y) ∈ Submodule.span ℂ (Set.range fun i (y : Y) => f y i) := by
    by_contra n
    have t : T (Nat.findGreatest T d + 1) := ⟨fun y => Fin.cons (φ y) (f y), fun i => Fin.cases p a i, by
      convert linearIndependent_finCons.2 ⟨b, n⟩ using 1
      funext i
      refine Fin.cases rfl (fun _ => rfl) i⟩
    obtain ⟨f', a', b'⟩ := id t
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h _ f' a' b') t
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  exact ⟨c, fun y hy => (congrFun e ⟨y, hy⟩).symm.trans (by simp)⟩

theorem product_in_dot_level_set (cn : image_density_property) (property_B_monotone_in_R : algebra_closure_property) (lv : F.theta_abelian_variety_heights) : axiom_of_the_zero_estimate := fun D M w d Γ le _ fintype_index dim sep => by
  have property_N : ∀ g : D.tag_of M, preserves_structure D.L D.y₀ g.1 := fun g => (((lv D M).1 g.1).1 g.2).1
  obtain ⟨m, product_height, f, a, li, b⟩ := bilinear_map_span_mem D.X (fun φ => φ ∈ D.tempered_analytic_functions ∧ hensel_structure D Γ w φ) d fun n f a b => dim n f (fun i =>
    let ⟨⟨p, B, c, q⟩, l⟩ := a i
    ⟨⟨p, B, c, fun y hy => q y hy.1⟩, fun γ hγ _ y hy => l γ hγ y hy.1⟩) b
  let H := Γ.subgroupOf (D.tag_of M)
  let φ : D.tag_of M ⧸ H ≃ Fin (Γ.relIndex (D.tag_of M)) := Nat.equivFinOfCardPos fintype_index
  let U : D.tag_of M → vec_2 D.n ℝ → Fin m → ℂ := fun g y i => fiber_set_bounded_dependence_structure D g⁻¹.1 w (f · i) y
  have u1 : ∀ g g' : D.tag_of M, ∀ y ∈ D.X, U g y = U g' y ↔ (g : D.tag_of M ⧸ H) = g' := fun g g' y hy => by
    rw [QuotientGroup.eq]
    refine ⟨fun e => by_contra fun n => ?_, fun e => funext fun i => ?_⟩
    · obtain ⟨ψ, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := sep _ (group_action_preserves_subset (property_N g'⁻¹) hy)
      obtain ⟨c, q⟩ := b ψ ⟨p1, p2⟩
      have s : ∀ x : D.tag_of M, fiber_set_bounded_dependence_structure D x⁻¹.1 w ψ y = ∑ i, c i * U x y i := fun x => by
        simp only [U, fiber_set_bounded_dependence_structure, q _ (group_action_preserves_subset (property_N x⁻¹) hy), Finset.sum_div, mul_div_assoc]
      have z := pow_four_le_two_pow _ (g⁻¹ * g').2 n
      rw [← action_composition_group_action_height_bounds_2, ← Subgroup.coe_mul, mul_inv_cancel_right] at z
      have r := s g
      rw [e, ← s g', fiber_set_bounded_dependence_structure, z, zero_div] at r
      exact div_ne_zero two_pow_le_ack_three (pow_ne_zero _ (vector_x cn (property_N g'⁻¹) hy).1) r.symm
    · have := twisted_translate_conjugation cn (a i).2 (δ := (g⁻¹ * g').1) e (property_N _) (property_N g'⁻¹) hy
      rwa [← Subgroup.coe_mul, mul_inv_cancel_right] at this
  let u : vec_2 D.n ℝ → Fin (Γ.relIndex (D.tag_of M)) → Fin m → ℂ := fun y q => U (φ.symm q).out y
  have inj : ∀ y ∈ D.X, Function.Injective (u y) := fun y hy q q' e => φ.symm.injective (by
    have := (u1 _ _ y hy).1 e
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this)
  have mv : ∀ (γ : D.tag_of M) q, projector_pair_structure D w u γ.1 q (φ (γ⁻¹ • φ.symm q)) := fun γ q y hy => by
    have e : U (γ⁻¹ * (φ.symm q).out) y = u y (φ (γ⁻¹ • φ.symm q)) := (u1 _ _ y hy).2 (by
      rw [QuotientGroup.out_eq', Equiv.symm_apply_apply]
      exact MulAction.Quotient.mk_smul_out H γ⁻¹ _)
    rw [← e]
    funext i
    have := slash_cocycle_identity cn (w := w) (f := (f · i)) (δ := (φ.symm q).out⁻¹.1) (property_N γ) hy
    rw [← Subgroup.coe_mul, show (φ.symm q).out⁻¹ * γ = (γ⁻¹ * (φ.symm q).out)⁻¹ by rw [mul_inv_rev, inv_inv]] at this
    exact this
  have monomial_to_poly : ∀ γ : D.tag_of M, projector_pair_structure D w u γ.1 (φ (1 : D.tag_of M)) (φ (γ⁻¹ : D.tag_of M)) := fun γ => by
    have := mv γ (φ (1 : D.tag_of M))
    rwa [Equiv.symm_apply_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  have u0 : ∀ y ∈ D.X, u y (φ (1 : D.tag_of M)) = f y := fun y hy => ((u1 _ 1 y hy).2 (by
    rw [QuotientGroup.out_eq', Equiv.symm_apply_apply])).trans (funext fun i => by
      show fiber_set_bounded_dependence_structure D (1 : D.tag_of M)⁻¹.1 w (f · i) y = _
      rw [inv_one, OneMemClass.coe_one, fiber_set_bounded_dependence_structure, gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from L.gl_int_to_matrix_R_one, unit_element_one cn hy, one_pow, div_one])
  suffices matrix_map_subtype : transfer_structure_embedding_tower_proportionality D M w u Γ (φ (1 : D.tag_of M)) from ⟨m, product_height, u, _, matrix_map_subtype, basis_spanning_transfer ⟨li, a, b⟩ (by
    rw [irreducible_triple_structure.alternating_bilinear_trace_nondegenerate, show (fun i (y : D.X) => u y (φ (1 : D.tag_of M)) i) = fun i (y : D.X) => f y i from
      funext fun i => funext fun y => congrFun (u0 y y.2) i]; exact li) (orbit_element_membership matrix_map_subtype)⟩
  refine ⟨⟨fun q i => ((property_B_monotone_in_R D).2.2 _ w _ (property_N _)).1 (a i).1, fun γ hγ =>
    ⟨(φ.symm.trans (MulAction.toPerm (⟨γ, hγ⟩ : D.tag_of M)⁻¹)).trans φ, mv ⟨γ, hγ⟩⟩⟩, inj, le, fun γ hγ => ⟨fun p => ?_, fun p => ?_⟩,
    fun q => ⟨_, (φ.symm q).out⁻¹.2, ?_⟩⟩
  · have := monomial_to_poly ⟨γ, hγ⟩
    rwa [show (((⟨γ, hγ⟩ : D.tag_of M)⁻¹ : D.tag_of M) : D.tag_of M ⧸ H) = (1 : D.tag_of M) from QuotientGroup.eq.2 (by rw [inv_inv, mul_one]; exact p)] at this
  · have e := smul_right_injective _ (pow_ne_zero w (vector_x cn (property_N ⟨γ, hγ⟩) zero_mem_V).1) ((monomial_to_poly ⟨γ, hγ⟩ _ zero_mem_V).symm.trans (p _ zero_mem_V))
    have := QuotientGroup.eq.1 (φ.injective (inj _ zero_mem_V e))
    rwa [inv_inv, mul_one] at this
  · have := monomial_to_poly (φ.symm q).out⁻¹
    rwa [inv_inv, QuotientGroup.out_eq', Equiv.apply_symm_apply] at this

section
variable {κ μ : Type} [Fintype μ] [Fintype κ] [DecidableEq κ] [DecidableEq μ] {d : ℕ}
def state_type_bounded_approximation_arrays (Y : (κ → ℂ) → Prop) (c : monic_weighted_homogeneous_structure (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ T : Option μ → ℂ, T none = 0 → (∀ x, Y x → eval (Sum.elim x T) (perm_cond_apply c) = 0) → ∀ a, T (some a) = 0
theorem evaluation_degree_50_extension (s : Sc) [class_preserves_equivalence base_scale_factor s] [sc_reaches_class s (Fintype.card κ) 2] [sc_reaches_class s d 2] {Y : (κ → ℂ) → Prop} (h : complex_invariance (s.tower_10_pow_100 0) Y) [sc_reaches_class s (Fintype.card μ) 3] :
    complex_invariance (s.tower_10_pow_100 50) (state_type_bounded_approximation_arrays (μ := μ) (d := d) Y) := by
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) h).comp
  unfold state_type_bounded_approximation_arrays
  exact bounded_equivalence_monotone s 50
end
theorem pigeonhole_extension_with_separation (schwarz_lemma_for_polynomials : ramsey_type_neighbor_existence) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (f_preserves_bound : growth_param_conditions b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (col_dot_symm : complex_invariance b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → monic_weighted_homogeneous_structure (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, scaled_evaluation_set Y j N (a i)) →
      ∃ i l, i ≠ l ∧ mu_transform Y j N (a i, a l)) {a : monic_weighted_homogeneous_structure (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : scaled_evaluation_set Y j N a ∧ state_type_bounded_approximation_arrays Y a) :
    ∃ a', (scaled_evaluation_set Y j N a' ∧ state_type_bounded_approximation_arrays Y a') ∧ analytic_path_structure (A 20 b) (perm_cond_apply a') ∧ (mu_transform Y j N (a, a') ∨ mu_transform Y j N (a', a)) := by
  have e0 : (iterated_ack_right_bound f_preserves_bound).tower_10_pow_100 0 = b := rfl
  have nn : ∀ a i, a ≤ b → sc_reaches_class (iterated_ack_right_bound f_preserves_bound) a i := fun a i h => ⟨(h.trans e0.ge).trans (iterated_ack_right_bound f_preserves_bound).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : sc_reaches_class (iterated_ack_right_bound f_preserves_bound) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨count_in_set _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : sc_reaches_class (iterated_ack_right_bound f_preserves_bound) c 9 := ⟨t1.trans (count_in_set _ _ _)⟩
  have l1 : Fintype.card (monic_weighted_homogeneous_structure (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := ackermann_bound_index_leq_A1 f_preserves_bound _
  have choice_q_H_pi_bound : N.factorial ^ c ≤ A 1 b := ackermann_bound_index_leq_A1 f_preserves_bound _
  have m_divisible_by_three : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := ackermann_bound_index_leq_A1 f_preserves_bound _
  have d0 : complex_invariance ((iterated_ack_right_bound f_preserves_bound).tower_10_pow_100 0) Y := P.approx_relation_monotone_approximation_and_algebraic_transfer col_dot_symm e0.ge
  have d2 := P.approx_relation_monotone_approximation_and_algebraic_transfer (pair_decomposable_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (iterated_ack_right_bound f_preserves_bound) d0) (iterated_ack_right_bound_bounded_by_A1 f_preserves_bound 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.approx_relation_monotone_approximation_and_algebraic_transfer (distinct_solutions_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (iterated_ack_right_bound f_preserves_bound) d0) (iterated_ack_right_bound_bounded_by_A1 f_preserves_bound 50)
  have d3 := P.approx_relation_monotone_approximation_and_algebraic_transfer (evaluation_degree_50_extension (μ := Fin m) (d := N * (j + 1)) (iterated_ack_right_bound f_preserves_bound) d0) (iterated_ack_right_bound_bounded_by_A1 f_preserves_bound 50)
  obtain ⟨a', p, q, e⟩ := schwarz_lemma_for_polynomials _ (A 1 b) _ (fun a => scaled_evaluation_set Y j N a ∧ state_type_bounded_approximation_arrays Y a) (mu_transform Y j N) (f_preserves_bound.trans (P.bound_A_monotone 1 b)) l1 choice_q_H_pi_bound
    (fun _ _ _ _ e => .imp (d1 _ _ _ _ e) (d3 _ _ _ _ e)) d2 (fun a p => h a fun i => (p i).1) a g
  exact ⟨a', p, coefficients_bounded_implies_height_bound (fun i => tower_exp_and_integral_bounds.denominator_monotone (q (i, ())) ((irreducible_triple_structure.tower_additivity 9 1 b).trans_le (irreducible_triple_structure.ackermann_level_ordering (by omega) b))) (m_divisible_by_three.trans (irreducible_triple_structure.ackermann_level_ordering (by omega) b)), e⟩
variable {r j d : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} {c : monic_weighted_homogeneous_structure (Fin r ⊕ Option (Fin m)) d → ℂ} (p : ∀ y ∈ D.X, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (perm_cond_apply c) j (θ y) (u y))
include p
theorem membership_implies_convergence (n : state_type_bounded_approximation_arrays (· ∈ differential_matrix_data D.X θ) c) : irreducible_triple_structure.alternating_bilinear_trace_nondegenerate D (u · o) := Fintype.linearIndependent_iff.2 fun g e => n (fun a => a.elim 0 g) rfl (by
  rintro _ ⟨y, hy, s, s0, rfl⟩
  refine (p y hy s s0 0 g).trans (Finset.prod_eq_zero (Finset.mem_univ o) ?_)
  rw [Pi.smul_apply, dotProduct_smul, show g ⬝ᵥ u y o = 0 by simpa [dotProduct] using congrFun e ⟨y, hy⟩, smul_zero, sub_zero])
theorem convergence_implies_membership_automorphic_basis_extension (commutator_x : smoothness_elimination_density.m_def_5) (matrix_map_subtype : transfer_structure_embedding_tower_proportionality D M w u Γ o) (l : irreducible_triple_structure.alternating_bilinear_trace_nondegenerate D (u · o)) : state_type_bounded_approximation_arrays (· ∈ differential_matrix_data D.X θ) c := fun T z h => by
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, ch⟩ := smoothness_elimination_density.K.ex commutator_x hβ
  obtain ⟨y₀, m₀, common_zero_exists_for_analytic_family⟩ := ch.common_zero_exists_for_analytic_family (fun q : Fin N => ∑ a, T (some a) • (u · q a)) fun q =>
    (theta_submodule D).sum_mem fun a _ => (theta_submodule D).smul_mem (matrix_map_subtype.1.1 q a).1 _
  obtain ⟨q, -, e⟩ := Finset.prod_eq_zero_iff.1 ((forget_index (p y₀ m₀) 0 fun a => T (some a)).symm.trans (Eq.trans
    (congrArg (fun z => eval (Sum.elim (θ y₀) z) (perm_cond_apply c)) (funext fun a => a.casesOn z.symm fun _ => rfl)) (h _ (one_le_y_x m₀))))
  obtain ⟨γ, g, v⟩ := matrix_map_subtype.2.2.2.2 q
  refine Fintype.linearIndependent_iff.1 l (fun a => T (some a)) (funext fun y => ?_)
  have m := group_action_preserves_subset (membership_implies_condition (inv_mem g)) y.2
  have t := v _ m
  rw [← action_composition_group_action_height_bounds_2, mul_inv_cancel, gl_rep_one] at t
  have := common_zero_exists_for_analytic_family q (by simpa [dotProduct] using e) _ m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t, mul_left_comm _ (_ ^ w), ← Finset.mul_sum] at this ⊢
  rw [this, mul_zero]
omit p
attribute [local irreducible] perm_cond_apply A
theorem main_result_23 (cn : image_density_property) (global_root_family_existence_instance : orbit_covered_by_translates) (commutator_x : smoothness_elimination_density.m_def_5) (sym : monic_polynomial_separation) (shift_deriv : ring_homomorphism_transfer) (schwarz_lemma_for_polynomials : ramsey_type_neighbor_existence) : axiom_of_persistence := by
  intro D M k r θ _ _ _ B W j N m u Γ o b f_preserves_bound l ge col_dot_symm matrix_map_subtype mul_e2_eq_self
  have pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, e7_structure Φ x u → Injective u →
    ∀ u', e7_structure Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e := fun h i => ((shift_deriv _ _ _ _ _ _ h).2.1 i).2
  obtain ⟨c₀, g₀, p₀⟩ := coefficient_zero_on_inr W sym matrix_map_subtype.1 matrix_map_subtype.2.1
  obtain ⟨T, t1, t2⟩ := approximation_data_main.exists_finite_set_bounded_card_compatibility D.n b
  have growth_subalgebra := adic_cover_finite_subcover (j := j) (ν := Fin m) cn W global_root_family_existence_instance B.model.ne @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := pigeonhole_extension_with_separation (Y := (· ∈ differential_matrix_data D.X θ)) schwarz_lemma_for_polynomials f_preserves_bound l t1 col_dot_symm growth_subalgebra ⟨g₀, convergence_implies_membership_automorphic_basis_extension p₀ commutator_x matrix_map_subtype mul_e2_eq_self.1⟩
  obtain ⟨u', o', h, v⟩ := extract_solution_from_related_config cn W global_root_family_existence_instance B.model.ne @pm commutator_x matrix_map_subtype p₀ gc.1 e
  exact ⟨perm_cond_apply c, u', o', al, h, v, basis_spanning_transfer ⟨mul_e2_eq_self.1, mul_e2_eq_self.2.1, fun φ q => mul_e2_eq_self.2.2 φ q.1 q.2⟩ (membership_implies_convergence v.1 gc.2) (orbit_element_membership h)⟩

end fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.orbit_covering_iteration
