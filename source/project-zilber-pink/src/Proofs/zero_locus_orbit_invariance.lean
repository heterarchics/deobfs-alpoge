import Proofs.admissible_ring_torsion
import Proofs.bounded_lattice_approximation_2
import Proofs.cocycle_lie_ideal

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_finite_fiber_structure
open Matrix Module MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds.F (theta_specialization g_S_bound)
open almost_complex_lattice_automorphic.L (field_property_instance)
open almost_complex_lattice_automorphic.bounded_lattice_approximation (subset_of_saturation y_in equivalence_of_members)

section
variable {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} {f : A → ℂ}
theorem zero_set_in_family (h : f ∈ 𝓕) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 {x ∈ X | f x = 0} := ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem subset_X (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := let ⟨_, _, e⟩ := h; fun _ a => (e.subset a).1
theorem zero_set_idempotent : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X {f | matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 {x ∈ X | f x = 0}} = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 := by
  refine funext fun W => propext ⟨?_, fun ⟨T, a, e⟩ => ⟨T, fun f b => zero_set_in_family (a b), e⟩⟩
  rintro ⟨T, a, rfl⟩
  refine ⟨{g ∈ 𝓕 | ∀ x ∈ X, (∀ f ∈ T, f x = 0) → g x = 0}, fun _ => And.left, Set.ext fun x => and_congr_right fun m =>
    ⟨fun h g b => b.2 x m h, fun h f b => ?_⟩⟩
  obtain ⟨S, c, d⟩ := a b
  exact (d.symm.subset ⟨m, fun g k => h g ⟨c k, fun z p q => (d.subset ⟨p, q f b⟩).2 g k⟩⟩).2
end

section
variable {n : ℕ} {Γ : Subgroup (gl_int n)} {γ : gl_int n} {S S' : Set (vec_2 n ℝ)}
theorem action_inv_left (γ : gl_int n) (x : vec_2 n ℝ) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ x) = x := by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
theorem inverse_image_symmetry (h : multiplicative_action_instance γ⁻¹ '' S = S') : multiplicative_action_instance γ '' S' = S := by rw [← h, ← L.action_composition_group_action_height_bounds_2, mul_inv_cancel, L.gl_rep_one]
theorem orbit_map_monotone (h : S ⊆ S') : jet_universe_contains_special_set Γ S ⊆ jet_universe_contains_special_set Γ S' := fun _ ⟨γ, a, x, b, e⟩ => ⟨γ, a, x, h b, e⟩
theorem orbit_closure_translation_invariant (h : γ ∈ Γ) : jet_universe_contains_special_set Γ (multiplicative_action_instance γ '' S) = jet_universe_contains_special_set Γ S := Set.ext fun _ =>
  ⟨fun ⟨δ, a, _, ⟨x, b, c⟩, e⟩ => ⟨δ * γ, Γ.mul_mem a h, x, b, by rw [bounded_lattice_approximation.action_composition_group_action_height_bounds_2, c, e]⟩,
    fun ⟨δ, a, x, b, e⟩ => ⟨δ * γ⁻¹, Γ.mul_mem a (Γ.inv_mem h), _, ⟨x, b, rfl⟩, by rw [bounded_lattice_approximation.action_composition_group_action_height_bounds_2, action_inv_left, e]⟩⟩
theorem rho_map_commutes_ring_hom (γ : gl_int n) (U : nat_le_mul_class n) : finrank ℚ (U.map (int_vec_to_rat γ).mulVecLin) = finrank ℚ U :=
  (U.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (L.gl_int_to_matrix_R_inv γ).1))).finrank_eq.symm
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {T : transfer_structure_transfer_structure_congruence D} {σ : ℂ ≃+* ℂ} {x x' y y' : vec_2 D.n ℝ} {u v : ℕ → sq_matrix D.n ℤ} {M N : ℕ} {γ : gl_int D.n}
  {U V : nat_le_mul_class D.n} {B W : Set (vec_2 D.n ℝ)}
theorem gamma_in_level3_implies_L_property (h : γ ∈ D.tag_of M) : preserves_structure D.L D.y₀ γ := (((field_property_instance D M).1 γ).1 h).1
theorem set_antitone_in_M (d : M ∣ N) : D.tag_of N ≤ D.tag_of M := Subgroup.closure_mono fun _ h => ⟨h.1, approx_cong_of_dvd d h.2⟩
theorem relation_composition_step (m : T.is_Galois_equivariant_pair σ y y' u) (k : T.transfer_relation_at_N σ v N x x') : T.transfer_relation_at_N σ u 3 x x' :=
  let ⟨w, k, _⟩ := k; ⟨w, k, relation_M_transitive (T.wf _ _ _ _ k).2.2.1 (relation_M_symmetric (T.wf _ _ _ _ m).2.2.1)⟩
theorem relation_divisor_downward (m : T.is_Galois_equivariant_pair σ y y' u) (p : 0 < M) (d : N ∣ M) (k : T.transfer_relation_at_N σ u M x x') : T.transfer_relation_at_N σ u N x x' :=
  let ⟨w, k, c⟩ := k
  ⟨w, k, relation_M_transitive ((T.wf _ _ _ _ k).2.2.2.1 N M p d) (relation_M_transitive (approx_cong_of_dvd d c) (relation_M_symmetric ((T.wf _ _ _ _ m).2.2.2.1 N M p d)))⟩
theorem image_set_finite (h : good_tuple_structure_polynomial_representation_and_determinant_solvers.symmetric_matrix_def D 1 (D.tag_of M)) (S : Set (vec_2 D.n ℝ)) :
    {Z | ∃ γ ∈ D.tag_of 3, Z = jet_universe_contains_special_set (D.tag_of M) (multiplicative_action_instance γ '' S)}.Finite := by
  have := h.2
  refine (Set.finite_range fun q : D.tag_of 1 ⧸ (D.tag_of M).subgroupOf (D.tag_of 1) => jet_universe_contains_special_set (D.tag_of M) (multiplicative_action_instance q.out.1⁻¹ '' S)).subset ?_
  rintro _ ⟨γ, a, rfl⟩
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul ((D.tag_of M).subgroupOf (D.tag_of 1)) ⟨γ⁻¹, inv_mem (set_antitone_in_M (one_dvd 3) a)⟩
  refine ⟨_, (congrArg (fun z : D.tag_of 1 => jet_universe_contains_special_set (D.tag_of M) (multiplicative_action_instance z.1⁻¹ '' S)) e).trans ?_⟩
  rw [Subgroup.coe_mul, _root_.mul_inv_rev, inv_inv, L.action_composition_group_action_height_bounds_2, orbit_closure_translation_invariant (inv_mem δ.2)]
theorem diophantine_union (hB : B ⊆ D.X) (ne : x ∈ B) (divisor_x_is_variable : D.irreducible_set_property B) {𝒞 : Set (Set (vec_2 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions Y) (block_to_move_alt : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra! hc
  suffices ∃ f, D.smooth_decay_condition f ∧ (∀ Y ∈ 𝒞, ∀ x ∈ Y, f x = 0) ∧ ¬ ∀ x ∈ B, f x = 0 from
    let ⟨_, _, a, b⟩ := this; b fun x m => let ⟨Y, c, d⟩ := block_to_move_alt m; a Y c x d
  clear block_to_move_alt
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩, by simp, fun h => one_ne_zero (h _ ne)⟩
  | @insert Y s _ _ ih =>
    rw [Set.forall_mem_insert] at cl hc
    obtain ⟨f, ⟨φ, a, b⟩, f_i_nonzero, f1⟩ := ih cl.2 hc.2
    obtain ⟨S, c, e⟩ := cl.1
    obtain ⟨g, g1, g2⟩ : ∃ g ∈ S, ¬ ∀ x ∈ B, g x = 0 := by
      by_contra! k
      exact hc.1 fun x m => e.symm.subset ⟨hB m, fun g l => k g l x m⟩
    obtain ⟨ψ, a', b'⟩ := (c g1).1
    exact ⟨f * g, ⟨φ * ψ, a.mul a', fun y m => congrArg₂ (· * ·) (b y m) (b' y m)⟩, Set.forall_mem_insert.2
      ⟨fun x m => mul_eq_zero_of_right _ ((e.subset m).2 g g1), fun Z l x m => mul_eq_zero_of_left (f_i_nonzero Z l x m) _⟩,
      fun k => (divisor_x_is_variable f g ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ k).elim f1 g2⟩

section
variable (m0 : galois_analytic_division_framework) (m : T.is_Galois_equivariant_pair σ y y' u)
include m0 m
theorem conjugate_sandwich_eq_id : ∃ u', T.is_Galois_equivariant_pair σ.symm y' y u' ∧ ∀ N, 0 < N → flip (T.transfer_relation_at_N σ u N) = T.transfer_relation_at_N σ.symm u' N :=
  let ⟨u', _, a, b⟩ := (m0 D T σ y y' u m).1
  ⟨u', a, fun N p => funext₂ fun x' x => propext (b N p x x')⟩
theorem surj_onto_image (p : 0 < M) (d : 3 ∣ M) (h : x' ∈ D.X) : ∃ x, T.transfer_relation_at_N σ u M x x' :=
  let ⟨_, a, b⟩ := conjugate_sandwich_eq_id m0 m
  (T.tot M _ _ _ _ p d a x' h).imp fun x => (congrFun₂ (b M p) x' x).mpr
theorem relation_membership_equiv (p : 0 < M) (d : 3 ∣ M) (w : jet_universe_contains_special_set (D.tag_of M) W = W) (r : T.transfer_relation_at_N σ u M x x') : x ∈ W ↔ x' ∈ g_S_bound (T.transfer_relation_at_N σ u M) W :=
  ⟨fun a => ⟨x, a, r⟩, fun ⟨z, a, b⟩ => w.subset (orbit_map_monotone (Set.singleton_subset_iff.2 a)
    ((((m0 D T σ y y' u m).2.2.2 M z x' p d b).2 x x' r).2 (subset_of_saturation _ _ rfl)))⟩
end

open Classical in
theorem main_result_step_one (tr : matrix_quadratic_form_bounds.F.lie_algebra_padic_definitions) (weight_ker_subgroup : approximate_eigenvector_condition) (m0 : galois_analytic_division_framework) : filter_measure_preservation_under_transfer := by
  intro D M κ _ θ 𝒯 p d b T σ y y' u co m W w
  have z := weight_ker_subgroup D M κ θ 𝒯 p d b
  have f : ∀ {σ y y' u}, T.is_Galois_equivariant_pair σ y y' u → ∀ f : _ → ℂ, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) {x ∈ D.X | f x = 0} → ∃ f' : _ → ℂ,
      matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) {x ∈ D.X | f' x = 0} ∧ ∀ x x', T.transfer_relation_at_N σ u M x x' → (f x = 0 ↔ f' x' = 0) := fun {σ _ _ u} m f a => by
    have c := (z _).2 (co M _ _ _ _ p d m _ ((z _).1 a))
    have e := fun x x' => relation_membership_equiv m0 m p d ((z _).1 a).2 (x := x) (x' := x')
    generalize g_S_bound (T.transfer_relation_at_N σ u M) _ = Z at c e
    refine ⟨fun x => if x ∈ Z then 0 else 1, ?_, fun x x' r => ((and_iff_right (T.wf _ _ _ _ r.choose_spec.1).1).symm.trans
      (e x x' r)).trans (by simp)⟩
    convert c using 1
    exact Set.ext fun x => by simpa using @subset_X _ _ _ _ c x
  obtain ⟨u', m', e⟩ := conjugate_sandwich_eq_id m0 m
  have := (tr _ D.X {f | matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) {x ∈ D.X | f x = 0}} _ ⟨fun _ _ ⟨_, a, _⟩ => (T.wf _ _ _ _ a).imp_right And.left,
    T.tot M _ _ _ _ p d m, fun _ => surj_onto_image m0 m p d, f m, fun g a => (f m' g a).imp fun _ => And.imp_right fun h x x' r =>
      (h x' x ((congrFun₂ (e M p) x' x).mp r)).symm⟩).2 W
  simp only [matrix_quadratic_form_bounds.F.irreducible_chain_indices, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3, zero_set_idempotent] at this ⊢
  exact ⟨(this w).1, (this w).2.1, (this w).2.2.2⟩

theorem twisted_gl_map {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (A : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 * k) ∧
      ∀ a b : κ → ℂ, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (fun i => σ (a i)) (A *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  refine ⟨_, h.eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun i => ∑ j, C (A i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => (isHomogeneous_X ℂ j).C_mul _, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e₁ : (eval b).comp (C.comp (σ : ℂ →+* ℂ)) = σ := RingHom.ext fun _ => eval_C _
  have e₂ : (fun i => eval b (∑ j, C (A i j) * MvPolynomial.X j)) = fun i => s * (σ ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e₁, e₂, matrix_quadratic_form_bounds.poly_q.aeval_homogeneous_scaling_rank_dimension_growth h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← σ.map_eq_zero_iff]
  exact Eq.congr_left (eval₂_comp (σ : ℂ →+* ℂ) a P)

theorem main_result_step_two (weight_ker_subgroup : approximate_eigenvector_condition) (m0 : galois_analytic_division_framework) : zero_sum_existence := by
  intro D C M σ y y' u p d m W w
  have z := weight_ker_subgroup D M _ _ _ p d (C.base M p d).1
  obtain ⟨S, a, rfl⟩ := (z W).2 w
  obtain ⟨A, -, h⟩ := C.lin M σ y y' u p d m
  refine (z _).1 ⟨{g ∈ theta_specialization (C.θ M) | ∃ f ∈ S, ∀ x x', (transfer_from_class C).transfer_relation_at_N σ u M x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left,
    Set.ext fun x' => ⟨fun ⟨x, b, r⟩ => ⟨(C.wf _ _ _ _ r.choose_spec.1).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩,
      fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := surj_onto_image m0 m p d b.1
  refine ⟨x, ⟨(C.wf _ _ _ _ r.choose_spec.1).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := twisted_gl_map σ A h1
  have e := fun x x' (r : (transfer_from_class C).transfer_relation_at_N σ u M x x') => let ⟨v, k, c⟩ := r; e _ _ ((h x (C.wf _ _ _ _ k).1).2 x' v k c)
  exact (e x x' r).2 (b.2 _ ⟨⟨_, Q, q, fun _ => trivial, rfl⟩, _, c, e⟩)

theorem main_result_step_three (base : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) (alg : master_axioms) (action_preserves_subspace_and_rank : F.axiom_equivariance) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (idx : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (m0 : galois_analytic_division_framework) : m_def_11 := by
  intro D T σ x' x u U y B co m hn hx' hB divisor_x_is_variable h
  obtain ⟨u', m', fl⟩ := conjugate_sandwich_eq_id m0 m
  suffices ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ D.tag_of 3, Y = multiplicative_action_instance γ '' D.shifted_set U y ∧ x ∈ Y}, ∀ b ∈ B, ∃ z ∈ Y, T.transfer_relation_at_N σ u n b z by
    obtain ⟨_, ⟨γ, a, rfl, b⟩, c⟩ := matrix_quadratic_form_bounds.poly_q.integer_weight_existence (((derive_transcendence_axioms_from_chain D U y hn).1 {x} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m).2.1)
      isCompact_singleton).subset (by exact fun Y ⟨γ, a, e, b⟩ => ⟨⟨γ, gamma_in_level3_implies_L_property a, e⟩, x, b, rfl⟩))
      (fun Y n => ∀ b ∈ B, ∃ z ∈ Y, T.transfer_relation_at_N σ u n b z) (fun Y n n' p d c b k => (c b k).imp fun _ => And.imp_right (relation_divisor_downward m p d)) this
    exact ⟨γ, a, b, c⟩
  intro n quadratic_form_real_part_nonnegativity
  have p := Nat.mul_pos three_pos quadratic_form_real_part_nonnegativity
  have d := dvd_mul_right 3 n
  obtain ⟨_, θ, 𝒯, b⟩ := base D _ p d
  have cl : ∀ γ ∈ D.tag_of 3, compatible_subring_structure D (3 * n) (jet_universe_contains_special_set (D.tag_of (3 * n)) (multiplicative_action_instance γ '' D.shifted_set U y)) := fun γ a =>
    let ⟨c, e, _⟩ := bounded_lattice_approximation.transpose_2 field_property_instance action_preserves_subspace_and_rank (gamma_in_level3_implies_L_property a) hn
    e ▸ (weight_ker_subgroup D _ _ θ 𝒯 p d b _).1 (alg D _ _ θ 𝒯 p d b _ _ c).1.1
  obtain ⟨_, ⟨_, ⟨γ, a, rfl⟩, rfl⟩, s⟩ := diophantine_union hB hx' divisor_x_is_variable ((image_set_finite ((idx D).1 _ p) (D.shifted_set U y)).image
    (g_S_bound (T.transfer_relation_at_N σ.symm u' (3 * n)))) (by rintro _ ⟨_, ⟨γ, a, rfl⟩, rfl⟩; exact (co _ _ _ _ _ p d m' _ (cl γ a)).1) fun b k => by
      obtain ⟨_, ⟨γ, a, z, c, rfl⟩, r⟩ := h b k
      obtain ⟨_, r'⟩ := T.tot _ _ _ _ _ p d m b (hB k)
      obtain ⟨δ, a', _, rfl, rfl⟩ := (((m0 D T σ x' x u m).2.2.2 3 _ _ three_pos dvd_rfl r).2 _ _ (relation_composition_step m r')).1 (subset_of_saturation _ _ rfl)
      exact ⟨_, ⟨_, ⟨δ * γ, mul_mem a' a, rfl⟩, rfl⟩, _, subset_of_saturation _ _ ⟨z, c, bounded_lattice_approximation.action_composition_group_action_height_bounds_2 δ γ z⟩, (congrFun₂ (fl _ p) _ b).mp r'⟩
  obtain ⟨δ, a', z, c, e⟩ := (relation_membership_equiv m0 m' p d (cl γ a).2 ⟨u', m', congruent_mod_N_refl⟩).2 (s hx')
  rw [← orbit_closure_translation_invariant a', ← L.action_composition_group_action_height_bounds_2, ← fl _ p] at s
  refine ⟨_, ⟨δ * γ, mul_mem (set_antitone_in_M d a') a, rfl, L.action_composition_group_action_height_bounds_2 δ γ _ ▸ ⟨z, c, e.symm⟩⟩, fun b k => ?_⟩
  obtain ⟨_, ⟨ε, a₂, z, c, rfl⟩, v, k, r⟩ := s k
  exact ⟨z, c, relation_divisor_downward m p (dvd_mul_left n 3) ⟨_, action_inv_left ε z ▸ ((m0 D T σ _ _ v k).2.2.1 ε⁻¹ (inv_mem (set_antitone_in_M d a₂))).1,
    (one_mul (u (3 * n))).subst (approx_cong_mul (((field_property_instance D _).1 _).1 (inv_mem a₂)).2 r)⟩⟩

theorem main_result_final (base : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) (partial_sum_mul_element : bounded_lattice_approximation) (alg : master_axioms) (field_descent_valuation_3 : F.field_descent_valuation) (box_projection_property : F.local_orbit_stability) (hx : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (m0 : galois_analytic_division_framework) (tr : filter_measure_preservation_under_transfer)
    (main_result_step_three : m_def_11) (linear_bound_coefficient : functor_preserves_fn) : functor_preserves_tg := by
  intro D T σ y' y u₀ U y₀ co m ht
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  obtain ⟨u', m', fl⟩ := conjugate_sandwich_eq_id m0 m
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  replace tr := tr D 3 _ θ 𝒯 three_pos dvd_rfl b T
  have cartan_positive_definite_data := (tr _ _ _ _ co m' _ (alg U y₀ ht.1).1.1).2.2.1 (alg U y₀ ht.1).1
  rw [← fl 3 three_pos] at cartan_positive_definite_data
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, w_is_grade_zero⟩, block_to_move_alt, divisor_x_is_variable, sc_inv_lam_pow_c, mono⟩ := partial_sum_mul_element D 3 _ θ 𝒯 three_pos dvd_rfl b _ cartan_positive_definite_data
  obtain ⟨c, e, -⟩ := tr _ _ _ _ co m _ (zero_set_in_family hh)
  obtain ⟨⟨S, s1, s2⟩, cancellation_mod_three⟩ := (weight_ker_subgroup D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 c
  obtain ⟨f, f1, z, integer_matrix_one, total_scale⟩ : ∃ f ∈ S, ∃ z ∈ D.shifted_set U y₀, f z ≠ 0 := by
    by_contra! k
    obtain ⟨t, a, r⟩ := hw
    exact w_is_grade_zero ((e w t r).2 (cancellation_mod_three.subset (orbit_map_monotone (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) a))).2
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := box_projection_property D U y₀ O ht.1 one_le_I_one ⟨z, (one_le_two_pow_nat.subset ⟨total_scale, integer_matrix_one.1⟩).1, integer_matrix_one⟩
  obtain ⟨x'', r⟩ := surj_onto_image m0 m three_pos dvd_rfl hg.1.1
  have k : x'' ∈ g_S_bound (flip (T.transfer_relation_at_N σ u₀ 3)) (jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y₀)) := ⟨x, subset_of_saturation _ _ hg.1, r⟩
  obtain ⟨ε, a, x', hx', rfl⟩ := block_to_move_alt x'' k fun h0 => (one_le_two_pow_nat.symm.subset ⟨x1, hg.1.1⟩).1
    ((s2.subset ⟨x'', ⟨subset_X cartan_positive_definite_data.1 k, h0⟩, r⟩).2 f f1)
  obtain ⟨v, m₁, -⟩ := r
  have m₂ := ((m0 D T σ _ x v m₁).2.2.1 ε⁻¹ (inv_mem a)).2
  rw [action_inv_left] at m₂
  obtain ⟨δ, a', ⟨t, t1, t2⟩, exists_subalgebra_with_measure_equality⟩ := main_result_step_three D T σ x' x _ U y₀ B co m₂ ht.1 hx' (hB.trans (subset_X cartan_positive_definite_data.1)) divisor_x_is_variable fun b k =>
    (hB k).imp fun _ => And.imp_right (relation_composition_step m₂)
  rw [inverse_image_symmetry (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, action_inv_left])), ← equivalence_of_members hg.1.2] at exists_subalgebra_with_measure_equality
  exact ⟨U', x', x, _, (sc_inv_lam_pow_c x' hx').1, hg, m₂, linear_bound_coefficient D T σ x' x _ U U' B m₂ (((field_descent_valuation_3 D U y₀).2 ht).1 x hg.1) (equivalence_of_members hg.1.2 ▸ hg :)
    hx' exists_subalgebra_with_measure_equality (sc_inv_lam_pow_c x' hx').1 mono, (cartan_positive_definite_data.2.2 _ _ (alg U' x' (sc_inv_lam_pow_c x' hx').1.1).1.1 (zero_set_in_family hh) fun t a => (em (h t = 0)).elim
      (fun z => .inr ⟨subset_X cartan_positive_definite_data.1 a, z⟩) fun z => .inl (orbit_map_monotone (sc_inv_lam_pow_c x' hx').2 (block_to_move_alt t a z))).resolve_right fun s => w_is_grade_zero (s hw).2⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_finite_fiber_structure
