import Proofs.boundary_point_uniform_bound
import Proofs.transcendence_degree_bound_2
import Proofs.zero_set_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence MvPolynomial
open automorphic_forms.complex_factorization (separation_iff_pointwise filter_set_subset_of_base)
open matrix_quadratic_form_bounds.F (theta_specialization)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level shift_le_out)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ Λ : Subgroup (gl_int D.n)} {k w : ℕ} {u f : vec_2 D.n ℝ → ℂ} {V : Set (vec_2 D.n ℝ)}

theorem weighted_degree_multiplication (a : hensel_structure D Γ k u) (b : hensel_structure D Γ w f) : hensel_structure D Γ (k + w) (u * f) := fun γ g y m => by
  rw [Pi.mul_apply, a γ g y m, b γ g y m, pow_add, mul_mul_mul_comm]; rfl
variable (D Λ w V) in
def separating_set_condition : Prop := V ⊆ D.X ∧ ∀ y ∈ D.X, y ∉ V → ∃ u ∈ D.tempered_analytic_functions, hensel_structure D Λ w u ∧ u y ≠ 0 ∧ ∀ x ∈ V, u x = 0
variable (v : p_adic_data_structure)
include v
theorem poincare_series_term (le : Λ ≤ D.tag_of 1) (nm : ∀ γ ∈ D.tag_of 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) {γ} (g : γ ∈ D.tag_of 1) (m : u ∈ D.tempered_analytic_functions)
    (l : hensel_structure D Λ w u) : ∃ f ∈ D.tempered_analytic_functions, hensel_structure D Λ w f ∧ ∀ y ∈ D.X, f y = 0 ↔ u (multiplicative_action_instance γ y) = 0 := by
  have K := (v.nu D).2 _ le_rfl
  refine ⟨(fun y => u (multiplicative_action_instance γ y)) * (D.twisted_determinant (integer_cast_bound_at_level D γ))⁻¹ ^ w, ?_, fun s a y b => ?_, fun y b =>
    mul_eq_zero.trans (or_iff_left (pow_ne_zero _ (inv_ne_zero (K.nonvanishing_of_jacobian ⟨γ, g⟩ b))))⟩
  · obtain ⟨C, n, n0, hC⟩ := K.dec
    exact mul_mem (compose_group_action_preserves_subring v.ho (gamma_in_level3_implies_L_property v.lv g) m) (pow_mem (membership_in_function_space (k := 1) v.nu (inverse_of_nonvanishing_diff ((v.ho D).1 _) fun y b => K.nonvanishing_of_jacobian ⟨γ, g⟩ b)
      (matrix_bounded_iff_entrywise.2 ⟨max 1 C, fun y b => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem ⟨γ, g⟩ y b)
        rw [pow_one, ← K.teichm_ller_lift ⟨γ, g⟩ y b, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.nonvanishing_of_jacobian ⟨γ, g⟩ b))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem ⟨γ, g⟩ y b)))⟩)) w)
  · have e := l _ (nm γ g s a) _ (group_action_preserves_subset v.lv g b)
    have e1 : D.twisted_determinant (integer_cast_bound_at_level D (γ * s)) y = D.twisted_determinant (integer_cast_bound_at_level D γ) (multiplicative_action_instance s y) * D.twisted_determinant (integer_cast_bound_at_level D s) y := (K.mul ⟨γ, g⟩ ⟨s, le a⟩ y b).2
    have e2 : D.twisted_determinant (integer_cast_bound_at_level D (γ * s * γ⁻¹ * γ)) y = D.twisted_determinant (integer_cast_bound_at_level D (γ * s * γ⁻¹)) (multiplicative_action_instance γ y) * D.twisted_determinant (integer_cast_bound_at_level D γ) y :=
      (K.mul ⟨_, le (nm γ g s a)⟩ ⟨γ, g⟩ y b).2
    have n1 : D.twisted_determinant (integer_cast_bound_at_level D γ) y ≠ 0 := K.nonvanishing_of_jacobian ⟨γ, g⟩ b
    have shift_two : D.twisted_determinant (integer_cast_bound_at_level D γ) (multiplicative_action_instance s y) ≠ 0 := K.nonvanishing_of_jacobian ⟨γ, g⟩ (group_action_preserves_subset v.lv (le a) b)
    rw [inv_mul_cancel_right, e1] at e2
    rw [action_composition_group_action_height_bounds_2, action_inv_right, action_composition_group_action_height_bounds_2, (eq_div_iff n1).2 e2.symm] at e
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, e, div_pow, mul_pow, inv_pow]
    field_simp
theorem separating_set_convergence_bound (fiber_norm_scaling : m_def_14) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (f : symmetric_matrix_def D 3 Λ) (w : ℕ) :
    ∃ N, ∀ V, separating_set_condition D Λ w V → involutive_structure D.X θ N (jet_universe_contains_special_set (D.tag_of 3) V) := by
  classical
  obtain ⟨N, h⟩ := fiber_norm_scaling D 3 κ θ 𝒯 three_pos dvd_rfl B Λ w f
  obtain ⟨T, t, r⟩ := finite_transversal f.2
  refine ⟨N, fun V ⟨a, b⟩ => ⟨{P | P.IsHomogeneous N ∧ ∀ x ∈ jet_universe_contains_special_set (D.tag_of 3) V, eval (θ x) P = 0}, fun _ => And.left,
    Subset.antisymm (fun x m => ⟨m.elim fun _ ⟨g, _, i, e⟩ => e ▸ group_action_preserves_subset v.lv g (a i), fun _ p => p.2 x m⟩)
      fun y m => by_contra fun n => ?_⟩⟩
  choose u u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero u4 using fun s : T => b _ (group_action_preserves_subset v.lv (t s s.2) m.1) fun z => n ⟨_, inv_mem (t s s.2), _, z, (action_inv_right _ y).symm⟩
  obtain ⟨P, p1, p2⟩ := h T u fun i => ⟨u1 i, double_submodule_via_product i⟩
  have q : ∀ (a : T → ℂ) x, eval (θ x) (eval (C ∘ a) P) = eval a (map (eval (θ x)) P) := fun a x => by
    rw [map_eval]; exact congrArg (eval · _) (funext fun _ => eval_C _)
  obtain ⟨γ, g, o⟩ := uniform_orthogonality_via_finite_group v (u := fun y i => u i y) f double_submodule_via_product m.1 ⊤ fun c _ => (p2 c y m.1).1 ((q c y).symm.trans (m.2 _ ⟨by
    rw [eval_eq']
    refine IsHomogeneous.sum _ _ _ fun d _ => (p1 d).mul (n := 0) ?_
    simpa only [map_prod, map_pow, Function.comp_apply] using isHomogeneous_C κ (∏ i, c i ^ d i), fun _ ⟨γ, g, x, i, e⟩ =>
      (q c _).trans ((p2 c _ (e ▸ group_action_preserves_subset v.lv g (a i))).2 ⟨_, inv_mem g, by simp [e, action_inv_right, u4 _ x i]⟩)⟩))
  obtain ⟨β, i, s, j, rfl⟩ := r γ g
  have := o (Pi.single ⟨β, i⟩ 1) trivial
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, action_composition_group_action_height_bounds_2,
    double_submodule_via_product _ s j _ (group_action_preserves_subset v.lv (t β i) m.1)] at this
  exact mul_ne_zero (pow_ne_zero _ (((v.nu D).2 _ le_rfl).nonvanishing_of_jacobian ⟨s, congruent_implies_filtration_one v.lv (gamma_in_level3_implies_L_property v.lv (f.1 j))⟩
    (group_action_preserves_subset v.lv (t β i) m.1))) (triple_product_of_t_minus_one_is_zero ⟨β, i⟩) this

theorem uniform_bounded_ratio_finite (zp : main_subgroup_property) (fb : pushout_property) (sc : finite_irreducible_components_conjecture) (matrix_map_subtype : function_growth_property) (fiber_norm_scaling : m_def_14) (col_dot_symm : submodule_correspondence_property) (dg : cocycle_vanishing) (c2 : group_action_zero_set_transfer) (quarter_min : bounded_intersection_zero_set)
    (S : zeta_measure_structure) (ar : galois_scheme_definitions D.L D.y₀ Γ) : uniform_bounded_degree D.L D.y₀ Γ := by
  have h := compatible_structure_canonical_family v ar
  refine ⟨fun V ⟨T, t, e⟩ => ?_, fun δ => ?_⟩
  · obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, modular_form_structure D.L D.y₀ Γ k f},
      ∀ B, matrix_factorization_of_submodule D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    refine ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨Λ, g1, m_divisible_by_three, le, iterate_B_le_ack_iterate_3, nm, c, c', -, n, -⟩ := normal_basis_exists v.n1 v.proj_second_component v.p2 v.lv v.main_bounded_result v.fintype_index v.ho v.embed_to_r_vector v.theta_specialization v.sp B ar
  have a := compatible_structure_canonical_family v (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv (Γ := Λ) ⟨le.trans g1, ⟨Subgroup.relIndex_ne_zero_trans c.fin.index_ne_zero
    ((v.fintype_index D).1 3 three_pos).2.index_ne_zero⟩⟩)
  have mv : ∀ S, schneider_transcendence_height D.L D.y₀ Λ S → ∀ γ ∈ D.tag_of 1, schneider_transcendence_height D.L D.y₀ Λ (multiplicative_action_instance γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := exists_image_cover v.lv g a
    exact ⟨U', a', e ▸ b.image _, (image_measure_invariance nm g _).trans (congrArg _ e)⟩
  obtain ⟨k₀, kappa_injective, triple_y_one_one_y_inv⟩ := B.full
  obtain ⟨N, hN⟩ := separating_set_convergence_bound v fiber_norm_scaling B ⟨iterate_B_le_ack_iterate_3, c.fin⟩ (k₀ * δ)
  obtain ⟨C, hC⟩ := sc _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (few_optimal_unfold v zp fb B) N
  obtain ⟨C', up⟩ := (matrix_map_subtype _ _ _ _ _ _ _ _ D.is_toric_image_set c n (fun S h γ => mv S h _ (m_divisible_by_three γ.2))
    (fun S => by simpa only [group_span_via_action] using dense_set_propagation iterate_B_le_ack_iterate_3 S) (a.snd v)).2 C
  have ceil_t_pow : ∀ V ∈ {V | separating_set_condition D Λ (k₀ * δ) V}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Λ) V ∧ (∀ γ : D.tag_of 3, separating_set_condition D Λ (k₀ * δ) (multiplicative_action_instance γ.1 '' V)) ∧
      ∀ V' ∈ {V | separating_set_condition D Λ (k₀ * δ) V}, separating_set_condition D Λ (k₀ * δ) (V ∩ V') := fun V b => ⟨(a.cl V).2 ⟨separation_iff_pointwise.2 ⟨b.1, fun y i j =>
      (b.2 y i j).imp fun _ z => ⟨z.1, z.2.2⟩⟩, closure_eq_invariant_set.2 fun γ g x i => by_contra fun j =>
      let ⟨_, _, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := b.2 _ (group_action_preserves_subset v.lv (iterate_B_le_ack_iterate_3 g) (b.1 i)) j
      triple_product_of_t_minus_one_is_zero ((double_submodule_via_product γ g x (b.1 i)).trans (mul_eq_zero_of_right _ (u4 x i)))⟩,
    fun γ => ⟨forall_mem_image.2 fun x i => group_action_preserves_subset v.lv γ.2 (b.1 i), fun y i j => by
      obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := b.2 _ (group_action_preserves_subset v.lv γ⁻¹.2 i) fun z => j ⟨_, z, action_inv_right γ.1⁻¹ y⟩
      obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := poincare_series_term v a.g1 nm (m_divisible_by_three γ⁻¹.2) u1 double_submodule_via_product
      exact ⟨f, f1, f2, mt (l_fixes_vector_c y i).1 triple_product_of_t_minus_one_is_zero, forall_mem_image.2 fun x z => (l_fixes_vector_c _ (group_action_preserves_subset v.lv γ.2 (b.1 z))).2
        ((congrArg u (action_inv_right γ.1 x)).trans (u4 x z))⟩⟩,
    fun V' b' => ⟨inter_subset_left.trans b.1, fun y i j => (not_and_or.1 j).elim
      (fun j => (b.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.1⟩)
      fun j => (b'.2 y i j).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1, fun x s => z.2.2.2 x s.2⟩⟩⟩
  replace up := up _ fun V b => ⟨(ceil_t_pow V b).1, (ceil_t_pow V b).2.1, (ceil_t_pow V b).2.2, (group_span_via_action _ V).symm ▸ hC _ (hN V b)⟩
  obtain ⟨N', dg⟩ := dg _ _ _ _ _ _ _ _ _ B.model (v.spec S D) (few_optimal_unfold v zp fb B) N
  obtain ⟨-, u1, double_submodule_via_product, -⟩ := c2 _ _ _ _ _ _ _ _ D.is_toric_image_set c n (fun S h γ => mv S h _ (m_divisible_by_three γ.2))
    (fun S => by simpa only [group_span_via_action] using dense_set_propagation iterate_B_le_ack_iterate_3 S) (a.snd v)
  obtain ⟨triple_product_of_t_minus_one_is_zero, -, -, u4⟩ := c2 _ _ _ _ _ _ _ _ (schneider_transcendence_height D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2))
    (fun S => by simpa only [group_span_via_action] using dense_set_propagation le S) (a.snd v)
  have := c'.fin
  choose b quarter_min using quarter_min D Γ _ _ _ ar B N' (Γ ⧸ Λ.subgroupOf Γ) fun q => q.out
  obtain ⟨C₁, c1⟩ := (finite_range b).bddAbove
  obtain ⟨F, d1, d2, d3⟩ := col_dot_symm D
  refine ⟨C' + C₁, fun V ⟨T, t, e⟩ => ?_⟩
  have cl : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Γ) V := h.e ▸ ⟨T, fun f i => (t f i).imp fun _ => And.right, e⟩
  have a1_2 : separating_set_condition D Λ (k₀ * δ) V := ⟨fun _ i => (e.le i).1, fun y i j => by
      obtain ⟨f, f1, G, f2, l_fixes_vector_c⟩ : ∃ f ∈ T, ∃ G, matrix_factorization_of_submodule D.L D.y₀ y G ∧ f G ≠ 0 := by
        by_contra! z
        exact j (e.ge ⟨i, z⟩)
      obtain ⟨k, l, b⟩ := t f f1
      obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (d3 Γ g1 k).1 f b
      obtain ⟨s, -, q⟩ := d2 y G f2
      obtain ⟨r, p⟩ := Function.ne_iff.1 (B.model.ne y i)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨x1, c0_prime_bound⟩ := (triple_y_one_one_y_inv m fun x => (S.C D).θ 3 x r ^ m).2 ⟨_, isHomogeneous_X_pow r m, by simp⟩
      exact ⟨_, mul_mem (pow_mem (membership_in_function_space v.nu bound_iterated card_le_two_pow_T) k₀) (show _ ∈ product_height D from x1), mul_add k₀ k m ▸ weighted_degree_multiplication
        (power_preserves_weight_condition (fun γ g => k_leq_R_bound γ (le g)) k₀) fun γ g => c0_prime_bound γ (iterate_B_le_ack_iterate_3 g), mul_ne_zero
          (pow_ne_zero _ (right_ne_zero_of_mul (q Γ k f b ▸ l_fixes_vector_c))) (pow_ne_zero _ p), fun x z => mul_eq_zero_of_left
            (pow_eq_zero_iff kappa_injective.ne' |>.2 ((e.le z).2 f f1 _ (d1 x (e.le z).1))) _⟩⟩
  unfold is_maximal_irreducible_in codimension_irreducible_component_dimension_3 dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3
  rw [h.e]
  refine ⟨(((matrix_map_subtype _ _ _ _ _ _ _ _ (schneider_transcendence_height D.L D.y₀ Γ) c' n (fun S h γ => mv S h _ (g1 γ.2)) (fun S => by
    simpa only [group_span_via_action] using dense_set_propagation le S) (a.snd v)).1 V cl).trans (up V a1_2)).trans (Nat.cast_le.2 le_self_add), fun W w => ?_⟩
  obtain ⟨Y, y, rfl⟩ := triple_product_of_t_minus_one_is_zero V W cl w
  obtain ⟨V', i, j⟩ := u1 _ ceil_t_pow V a1_2 Y y
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := dg _ ((group_span_via_action _ V').symm ▸ hN V' i) _ j
  have z : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization ((S.C D).θ 3)) Z := let ⟨T, a, e⟩ := integer_matrix_one; ⟨(fun P x => eval ((S.C D).θ 3 x) P) '' T,
    forall_mem_image.2 fun P m => ⟨N', P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, o⟩ := u4 Z Y ((c.cl Z).1 z).1 (double_submodule_via_product Z Y z y.1 total_scale)
  obtain ⟨R, r1, r2⟩ := quarter_min s Z integer_matrix_one
  exact ⟨_, ⟨R, fun f m => (r1 f m).imp fun _ l => ⟨l.1.trans ((c1 ⟨s, rfl⟩).trans le_add_self), l.2⟩, (group_span_via_action _ _).trans r2⟩, o⟩

end almost_complex_lattice_automorphic.derivation_basis_structure
