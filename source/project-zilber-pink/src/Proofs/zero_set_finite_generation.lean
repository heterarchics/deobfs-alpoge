import Proofs.zero_set_decomposition
import Proofs.bounded_dependence_structure
import Proofs.transcendence_degree_bound_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.eigenvalue_lattice_bounds
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open automorphic_forms.complex_factorization (separation_iff_pointwise)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R gl_int_to_matrix_R_one)

theorem zero_set_finite_generation {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (n : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 X 𝓕) (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 W) :
    ∃ T ⊆ 𝓕, T.Finite ∧ W = {τ ∈ X | ∀ f ∈ T, f τ = 0} := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨_, ⟨T, t, f, rfl⟩, m⟩ := n.wf {Y | ∃ T ⊆ S, T.Finite ∧ Y = {τ ∈ X | ∀ f ∈ T, f τ = 0}} ⟨_, ∅, empty_subset _, finite_empty, rfl⟩
    fun _ ⟨T, t, _, e⟩ => ⟨T, t.trans s, e⟩
  exact ⟨T, t.trans s, f, Subset.antisymm (fun _ u => ⟨u.1, fun g a => u.2 g (t a)⟩) fun τ u => ⟨u.1, fun g a =>
    (m ⟨insert g T, insert_subset a t, f.insert g, rfl⟩ (fun _ w => ⟨w.1, fun g' a' => w.2 g' (mem_insert_of_mem _ a')⟩) u).2 g (mem_insert ..)⟩⟩
theorem separation_preservation_under_subsets (v : p_adic_data_structure) {E : data_bundle_almost_complex_lattice_automorphic} {Δ} (a : galois_scheme_definitions E.L E.y₀ Δ) {R} (c : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X E.tempered_analytic_functions R) (i : jet_universe_contains_special_set (E.tag_of 3) R = R)
    {S : Set (gl_int E.n)} (s : S ⊆ Δ) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X (alternating_form E Δ) (jet_universe_contains_special_set Δ {z ∈ R | ∀ g ∈ S, multiplicative_action_instance g z ∈ R}) := by
  obtain ⟨le, Λ, -, f1, l_fixes_vector_c, nm⟩ := (v.fintype_index E).2 Δ a
  obtain ⟨T, t1, t2⟩ := finite_transversal (Λ := Λ) (H := Δ) ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) f1.2.1⟩
  obtain ⟨c1, c2⟩ := separation_iff_pointwise.1 c
  refine ((compatible_structure_canonical_family v a).cl _).2 ⟨separation_iff_pointwise.2 ⟨fun _ ⟨g, u, z, w, e⟩ => e ▸ group_action_preserves_subset v.lv (le u) (c1 w.1), fun τ u n => ?_⟩,
    closure_eq_invariant_set.2 fun γ u _ ⟨g, u', z, w, e⟩ => ⟨_, mul_mem u u', z, w, by rw [e, good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2]⟩⟩
  choose! f g1 g2 eta2_over_eta3_cubed using fun t (w : t ∈ T) => show ∃ f ∈ product_height E, f (multiplicative_action_instance t τ) ≠ 0 ∧ ∀ z ∈ R, (∀ g ∈ S, multiplicative_action_instance g z ∈ R) → f z = 0 by
    have m := group_action_preserves_subset v.lv (le (t1 t w)) u
    by_cases o : multiplicative_action_instance t τ ∈ R
    · obtain ⟨g, p, q⟩ : ∃ g ∈ S, multiplicative_action_instance g (multiplicative_action_instance t τ) ∉ R := by_contra fun z => n ⟨_, inv_mem (t1 t w), _,
        ⟨o, fun g p => by_contra fun q => z ⟨g, p, q⟩⟩, (good_tuple_structure_polynomial_representation_and_determinant_solvers.action_inv_right t τ).symm⟩
      obtain ⟨f, b, b', d⟩ := c2 _ (group_action_preserves_subset v.lv (le (s p)) m) q
      exact ⟨_, compose_group_action_preserves_subring v.ho (a.1 g (s p)) b, b', fun z _ k => d _ (k g p)⟩
    · exact (c2 _ m o).imp fun f b => ⟨b.1, b.2.1, fun z k _ => b.2.2 z k⟩
  refine ⟨fun z => ∏ t ∈ T, f t (multiplicative_action_instance t z), prod_preserves_S (R := product_height E) fun t w => compose_group_action_preserves_subring v.ho (a.1 t (t1 t w)) (g1 t w), Finset.prod_ne_zero_iff.2 g2, ?_⟩
  rintro _ ⟨g, w, z, k, rfl⟩
  obtain ⟨t, p, l, q, e⟩ := t2 _ (inv_mem w)
  refine Finset.prod_eq_zero p ?_
  rw [← good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2, show t * g = l⁻¹ by rw [← inv_inv g, e, _root_.mul_inv_rev, mul_inv_cancel_left]]
  refine eta2_over_eta3_cubed t p _ (closure_eq_invariant_set.1 i _ (l_fixes_vector_c.1 (inv_mem q)) z k.1) fun g' p' => ?_
  rw [← good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2, ← inv_mul_cancel_right (g' * l⁻¹) g', good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2]
  exact closure_eq_invariant_set.1 i _ (l_fixes_vector_c.1 (nm _ (le (s p')) _ (inv_mem q))) _ (k.2 g' p')

theorem conditional_bounded_intersection_zero_set : good_structure_implies_bounded_intersection_zero_set := fun v inverse_determinant_scalar D Γ κ _ θ 𝒯 ar B N ι _ γ s => by
  obtain ⟨μ, hu⟩ := relation_image_theta_series_lie_algebra (X := D.X) (θ := θ) N
  suffices ∀ r, ∃ C, ∀ y : Fin r → _, (∀ l, y l ∈ D.X) → ∀ Z, Z = {p ∈ D.X | cyclic_vector_property_cartan_subalgebra_spectral θ N (Fin.cons p y : Fin (r + 1) → _)} →
      bounded_degree_cut D.L D.y₀ Γ C (jet_universe_contains_special_set Γ (Z ∩ ⋂ q ∈ s, multiplicative_action_instance (γ q).1 '' Z)) by
    choose C c using this
    refine ⟨(Finset.range (μ + 1)).sup C, fun Z z => ?_⟩
    obtain ⟨r, l, y, a, b⟩ := hu Z z
    exact (c r y a Z b).imp fun T t => ⟨fun f u => (t.1 f u).imp fun k w =>
      ⟨w.1.trans (Finset.le_sup (f := C) (Finset.mem_range.2 (Nat.lt_succ_of_le l))), w.2⟩, t.2⟩
  intro r
  obtain ⟨P, π, p1, p2⟩ := nat_poly_bound_growth_bound_predicates v D r
  obtain ⟨E, e, h⟩ := prime_span_is_prime P D
  have a3 := fun D => arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv ((v.fintype_index D).1 3 three_pos)
  obtain ⟨Δ, g, a⟩ := product_extension_exists h v (a3 P) ar
  obtain ⟨R, c, i, m⟩ : ∃ R, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X E.tempered_analytic_functions R ∧ jet_universe_contains_special_set (E.tag_of 3) R = R ∧ ∀ x ∈ P.X, ∀ p,
      vec_concat e x p ∈ R ↔ p ∈ D.X ∧ cyclic_vector_property_cartan_subalgebra_spectral θ N (Fin.cons p fun l => π l x : Fin (r + 1) → _) := by
    obtain ⟨c, i⟩ := ((compatible_structure_canonical_family v (a3 E)).cl _).1 (fiber_set_is_measure_zero (δ := N) v B (compatible_structure_canonical_family v (a3 E)) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
      (Fin.cases (at_4 v h).2 fun l => (p1 l).comp (at_4 v h).1))
    refine ⟨_, c, i, fun x w p => and_congr ((product_domain_iff h x p).trans (and_iff_right w)) (iff_of_eq (congrArg (cyclic_vector_property_cartan_subalgebra_spectral θ N) (funext fun l => ?_)))⟩
    cases l using Fin.cases
    exacts [sumElimReindex_inr_recovers_xprime (e := e) x p, congrArg (π _) (sumElimReindex_inl_recovers_x (e := e) x p)]
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := zero_set_finite_generation (compatible_structure_canonical_family v a).n (separation_preservation_under_subsets v a c i (S := (fun q => pair_height_add e 1 (γ q).1⁻¹) '' s)
    (forall_mem_image.2 fun q _ => (g _).2 ⟨1, one_mem _, _, inv_mem (γ q).2, rfl⟩))
  choose! k matrix_right_inverse using fun f (u : f ∈ T) => t1 u
  obtain ⟨C, hC⟩ := (t2.image k).bddAbove
  refine ⟨C, fun y u Z z => ?_⟩
  obtain ⟨x, w, rfl⟩ := p2 y u
  obtain ⟨Φ, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := inverse_determinant_scalar D
  have g_at_base : matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up P x ≠ 0 := fun o => by
    obtain ⟨_, _, q⟩ := (v.nu P).1
    exact (q x w).not_gt (by simp [o])
  have delta_x_expansion_sum : P.twisted_determinant (gl_int_to_matrix_R ℂ 1) x = 1 := by
    have := (cocycle_property v.fr (gamma_in_level3_implies_L_property v.lv (one_mem (P.tag_of 1))) w).2 (matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component P x)
    rw [good_tuple_structure_polynomial_representation_and_determinant_solvers.gl_rep_one, show matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component P x * integer_cast_bound_at_level P 1 = _ from (congrArg _ gl_int_to_matrix_R_one).trans (mul_one _)] at this
    exact (left_eq_mul₀ (norm_ne_zero_iff.1 g_at_base)).1 this
  choose! F f1 f2 using fun f (u : f ∈ T) => (card_le_two_pow_T Γ (compatible_structure_canonical_family v ar).g1 (k f)).2 (fun p => f (vec_concat e x p))
    (partial_fix_preserves_space_Dprime h v.ch ((v.embed_to_r_vector E Δ (compatible_structure_canonical_family v a).g1).1 (t1 u)) w).1 (fun β m p q => by
      have := (matrix_right_inverse f u).2.1 _ ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) _ ((product_domain_iff h x p).2 ⟨w, q⟩)
      rwa [action_pair_decompose, good_tuple_structure_polynomial_representation_and_determinant_solvers.gl_rep_one, integer_cast_bound_at_level, unit_pair_map_cast, product_map_multiplicative h v.ch w q, delta_x_expansion_sum, one_mul] at this) ((matrix_right_inverse f u).2.2.elim fun C o => ⟨C / matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up P x ^ k f, fun p q => by
      have := o _ ((product_domain_iff h x p).2 ⟨w, q⟩)
      rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up, matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component, product_map_co_with_basepoint h v.ch w q, show -star (vec_concat e _ _) = _ from sum_embedding_map_commutes _ _ fun t : ℂ => -star t, product_map_commutes_with_e2 h, product_map_multiplicative h v.ch w q, norm_mul,
        mul_pow, mul_comm (_ ^ k f), ← mul_assoc] at this
      exact (le_div_iff₀ (pow_pos ((norm_nonneg _).lt_of_ne' g_at_base) _)).2 this⟩)
  replace m : ∀ p, p ∈ Z ↔ vec_concat e x p ∈ R := fun p => by rw [z]; exact (m x w p).symm
  refine ⟨F '' T, forall_mem_image.2 fun f u => ⟨_, hC ⟨f, u, rfl⟩, f1 f u⟩, Set.ext fun p => Iff.trans ?_ ((Set.ext_iff.1 sum_bounded_by_next_growth (vec_concat e x p)).trans
    ((and_congr_left' ((product_domain_iff h x p).trans (and_iff_right w))).trans (and_congr_right fun q => ⟨fun o => forall_mem_image.2 fun f u G b => ?_,
      fun o f u => (f2 f u p q).symm.trans (o _ ⟨f, u, rfl⟩ _ (bound_iterated p q))⟩)))⟩
  · refine ⟨fun ⟨β, o, p', q, r⟩ => ⟨_, (g _).2 ⟨1, one_mem _, β, o, rfl⟩, vec_concat e x p', ⟨(m _).1 q.1, forall_mem_image.2 fun j l => ?_⟩, by
      rw [action_pair_decompose, good_tuple_structure_polynomial_representation_and_determinant_solvers.gl_rep_one, r]⟩, fun ⟨δ, o, z', q, r⟩ => ?_⟩
    · obtain ⟨t, l', rfl⟩ := mem_iInter₂.1 q.2 j l
      rwa [action_pair_decompose, good_tuple_structure_polynomial_representation_and_determinant_solvers.gl_rep_one, good_tuple_structure_polynomial_representation_and_determinant_solvers.action_inv_right, ← m]
    obtain ⟨α, one_le_I_one, β, one_le_two_pow_nat, rfl⟩ := (g δ).1 o
    obtain ⟨x', p', rfl⟩ := sumElimReindex_surjective e z'
    rw [action_pair_decompose, sum_embedding_injective] at r
    have n : ∀ t, vec_concat e x' t ∈ R → t ∈ Z := fun t l => (m t).2 (by
      simpa only [action_pair_decompose, good_tuple_structure_polynomial_representation_and_determinant_solvers.gl_rep_one, ← r.1] using closure_eq_invariant_set.1 i _ ((product_relation_base h v _).2 ⟨α, one_le_I_one, 1, one_mem _, rfl⟩) _ l)
    exact ⟨β, one_le_two_pow_nat, p', ⟨n _ q.1, mem_iInter₂.2 fun j l => ⟨_, n _ (by simpa only [action_pair_decompose, good_tuple_structure_polynomial_representation_and_determinant_solvers.gl_rep_one] using q.2 _ ⟨j, l, rfl⟩),
      good_tuple_structure_polynomial_representation_and_determinant_solvers.action_inv_right (γ j).1⁻¹ p'⟩⟩, r.2⟩
  · obtain ⟨t, -, l⟩ := k_leq_R_bound p G b
    rw [l Γ _ _ (f1 f u), f2 f u p q, o f u, mul_zero]

end almost_complex_lattice_automorphic.derivation_basis_structure.eigenvalue_lattice_bounds
