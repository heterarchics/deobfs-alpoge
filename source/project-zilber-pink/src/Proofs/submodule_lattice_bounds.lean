import Proofs.spectral_diophantine_framework
import Proofs.matrix_entry_bounds_3
import Proofs.block_matrix_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Top.height_lattice_bounds
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.solution_constraints almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)

theorem uniform_bound_on_meet (gamma_existence_2 : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) (E : data_bundle_almost_complex_lattice_automorphic) (N₀ : ℕ) : ∃ k : ℕ, ∀ y (A B G H : nat_le_mul_class E.n) X,
    (∀ U ∈ [A, B, G, H], E.compatible_tau_lie U y ∧ ∃ N ≤ X + N₀, E.valuation_divisibility_property_bounded_integer_matrix_constructions U N) → E.compatible_tau_lie ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ k, E.valuation_divisibility_property_bounded_integer_matrix_constructions ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, hc, R⟩ := gamma_existence_2 E
  obtain ⟨a, ha⟩ := submatrix_2 E
  choose C1 h1 using fun P : gl_int E.n => bounded_approximation_properties.existence_of_bounded_coefficients_bounded_approximation_properties_3 monomial_inverse_map P hc
  obtain ⟨k, hk⟩ := polynomial_nat_bounded_by_power (((C (PP.sup C1) * (.X + C N₀) ^ 2 + 2) ^ a + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun y A B G H X h o => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have l := Finset.le_sup (f := C1) hP
  have s : ∀ U ∈ [A, B, G, H], bounded_rational_submodule (U.map (int_vec_to_rat γ).mulVecLin) (PP.sup C1 * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (h1 P _ _ N r (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).1 (bounded_lattice_approximation.map_preserves_dependence g d)).1 (by gcongr)
  have inv_apply_2 : ∀ x, (int_vec_to_rat γ⁻¹).mulVecLin ((int_vec_to_rat γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (gl_int_to_matrix_R_inv (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (height_sup_le_bounded_arithmetic_instances_3 (height_sup_le_bounded_arithmetic_instances_3 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective inv_apply_2)] at s'
  obtain ⟨N, nb, bounded_of_succ⟩ := (ha _ _ s').1 _ (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).1
  have := bounded_lattice_approximation.map_preserves_dependence (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 bounded_of_succ
  rw [← Submodule.map_comp, show (int_vec_to_rat γ⁻¹).mulVecLin ∘ₗ (int_vec_to_rat γ).mulVecLin = LinearMap.id from LinearMap.ext inv_apply_2,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩

variable {D D' : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {V : nat_le_mul_class D'.n} {y : vec_2 D.n ℝ} {y' : vec_2 D'.n ℝ} {W : Submodule ℚ (vec_2 D.n ℚ × vec_2 D'.n ℚ)} {N : ℕ}
theorem predicate_iff : D.compatible_tau_lie U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [compatible_tau_lie, toR_mem_span_toR, ad_map_linear_eq]
def linear_map_lift (W : Submodule ℚ (vec_2 D.n ℚ × vec_2 D'.n ℚ)) : nat_le_mul_class (diag_combine D D').n := W.map (matrix_sum_linear_map ℚ)
theorem ring_hom_to_complex_injective : Function.Injective (matrix_sum_linear_map ℚ (n := D.n) (n' := D'.n)) := fun _ _ e => Prod.ext_iff.2 ((sum_embedding_injective _ _ _ _).1 e)
theorem product_map_preserves_sup (W' : Submodule ℚ (vec_2 D.n ℚ × vec_2 D'.n ℚ)) : linear_map_lift W ⊔ linear_map_lift W' = linear_map_lift (W ⊔ W') := (Submodule.map_sup W W' (matrix_sum_linear_map ℚ)).symm
theorem product_map_preserves_inf (W' : Submodule ℚ (vec_2 D.n ℚ × vec_2 D'.n ℚ)) : linear_map_lift W ⊓ linear_map_lift W' = linear_map_lift (W ⊓ W') := (Submodule.map_inf (matrix_sum_linear_map ℚ) ring_hom_to_complex_injective).symm
theorem product_structure_membership (h : y ∈ D.X) (h' : y' ∈ D'.X) (s : ∀ p ∈ W, ∀ q ∈ W, (ad D.L ℚ p.1 *ᵥ q.1, ad D'.L ℚ p.2 *ᵥ q.2) ∈ W)
    (t : ∀ q ∈ W, ∀ φ : ℝ →ₗ[ℚ] ℚ, (ad D.L ℚ (φ ∘ y) *ᵥ q.1, ad D'.L ℚ (φ ∘ y') *ᵥ q.2) ∈ W) :
    (diag_combine D D').compatible_tau_lie (linear_map_lift W) (vec_concat y y') := by
  have e : ∀ a b (q : vec_2 D.n ℚ × vec_2 D'.n ℚ), matrix_sum_linear_map ℚ (ad D.L ℚ a *ᵥ q.1, ad D'.L ℚ b *ᵥ q.2) =
      ad (graph_subalgebra D.L D'.L) ℚ (vec_concat a b) *ᵥ vec_concat q.1 q.2 := fun a b q => by rw [ad_blockDiag_decomp, block_diag_mul_vec]; rfl
  refine predicate_iff.2 ⟨(product_domain_iff y y').2 ⟨h, h'⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨_, s p hp q hq, e _ _ q⟩
  · rintro _ ⟨q, hq, rfl⟩ φ
    exact ⟨_, t q hq φ, (e _ _ q).trans (congrArg (fun u => ad (graph_subalgebra D.L D'.L) ℚ u *ᵥ vec_concat q.1 q.2) (sum_embedding_map_commutes y y' φ).symm)⟩
theorem product_of_memberships (h : D.compatible_tau_lie U y) (h' : D'.compatible_tau_lie V y') : (diag_combine D D').compatible_tau_lie (linear_map_lift (U.prod V)) (vec_concat y y') :=
  product_structure_membership h.1 h'.1 (fun _ a _ b => ⟨h.2.1 _ a.1 _ b.1, h'.2.1 _ a.2 _ b.2⟩)
    fun _ a φ => ⟨(predicate_iff.1 h).2.2 _ a.1 φ, (predicate_iff.1 h').2.2 _ a.2 φ⟩
theorem block_diag_int_cast (a : vec_2 D.n ℤ) (a' : vec_2 D'.n ℤ) : cast_vec_int_to_rat (vec_concat a a') = vec_concat (cast_vec_int_to_rat a) (cast_vec_int_to_rat a') := sum_embedding_map_commutes a a' Int.cast
theorem dot_product_decomposition_height_lattice_bounds (a b : vec_2 D.n ℤ) (a' b' : vec_2 D'.n ℤ) (x x') :
    ((N : ℚ) • cast_vec_int_to_rat (vec_concat a a') - cast_vec_int_to_rat (vec_concat b b')) ⬝ᵥ transpose_relation (graph_subalgebra D.L D'.L) ℚ *ᵥ vec_concat x x' =
      ((N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat b) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x + ((N : ℚ) • cast_vec_int_to_rat a' - cast_vec_int_to_rat b') ⬝ᵥ transpose_relation D'.L ℚ *ᵥ x' := by
  simp only [block_diag_int_cast, basis_blockDiag_decomp, block_diag_mul_vec, sub_dotProduct, smul_dotProduct, sum_embedding_dot_product, smul_eq_mul]
  ring
theorem rat_matrix_integer_lift (h : (diag_combine D D').valuation_divisibility_property_bounded_integer_matrix_constructions (linear_map_lift (U.prod V)) N) : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N := ⟨h.1, fun a => by
  obtain ⟨b, ⟨p, m, e⟩, o⟩ := h.2 (vec_concat a 0)
  obtain ⟨b, b', rfl⟩ := sumElimReindex_surjective (n := D.n) (n' := D'.n) b
  refine ⟨b, ((sum_embedding_injective _ _ _ _).1 (e.trans (block_diag_int_cast b b'))).1 ▸ m.1, fun x hx => ?_⟩
  have := (dot_product_decomposition_height_lattice_bounds a b 0 b' x 0).symm.trans (o _ ⟨(x, 0), ⟨hx, zero_mem _⟩, rfl⟩)
  rwa [mulVec_zero, dotProduct_zero, add_zero] at this⟩
theorem bottom_product_avoidance (h : D'.valuation_divisibility_property_bounded_integer_matrix_constructions V N) : (diag_combine D D').valuation_divisibility_property_bounded_integer_matrix_constructions (linear_map_lift ((⊥ : nat_le_mul_class D.n).prod V)) N := ⟨h.1, fun a => by
  obtain ⟨a, a', rfl⟩ := sumElimReindex_surjective (n := D.n) (n' := D'.n) a
  obtain ⟨b, m, o⟩ := h.2 a'
  refine ⟨vec_concat 0 b, ⟨(cast_vec_int_to_rat 0, cast_vec_int_to_rat b), ⟨funext fun _ => Int.cast_zero, m⟩, (block_diag_int_cast 0 b).symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (dot_product_decomposition_height_lattice_bounds a 0 a' b p.1 p.2).trans (by rw [o _ hp.2, show p.1 = 0 from hp.1, mulVec_zero, dotProduct_zero, add_zero])⟩
theorem subset_of_avoidance_set : D.Sub (D.exists_commute U) := fun a ha b hb => mem_iff_ad_zero.2 fun x hx => by
  rw [twisted_discriminant, mem_iff_ad_zero.1 ha x hx, mem_iff_ad_zero.1 hb x hx, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]
theorem orthogonality_implies_membership_avoidance_set (h : ∀ x ∈ U, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0) : y ∈ real_span_lie (D.exists_commute U) := toR_mem_span_toR.2 fun φ => mem_iff_ad_zero.2 fun x hx => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, h x hx, neg_eq_zero]
  exact funext fun _ => φ.map_zero

theorem opaque_theorem_11 (gamma_existence_2 : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) : order_bound_under_map := fun D D' α z p_lifts_to_ring => by
  have commutator_x : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, p_lifts_to_ring.lie, mulVec_mulVec]
  have complex_test_function : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.minimal_sub_object z := toR_mem_span_toR.1 (mem_real_span_sInf.2 fun _ => And.right)
  have ad_orthogonality : ∀ t ∈ D'.minimal_sub_object z, ∀ t' ∈ D'.minimal_sub_object z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    p_lifts_to_ring.exists_commute.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.minimal_sub_object z ≤ D'.exists_commute (LinearMap.range α.mulVecLin) := sInf_le ⟨subset_of_avoidance_set, orthogonality_implies_membership_avoidance_set (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← coe_matrix_vecMul_commute, mulVec_mulVec, p_lifts_to_ring.exists_commute.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.minimal_sub_object z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => mem_iff_ad_zero.1 (l a) _ ⟨x, rfl⟩
  generalize D'.minimal_sub_object z = T at complex_test_function ad_orthogonality cm
  have k_leq_R_bound : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, cm x t' b, ad_orthogonality t a t' b, ad_antisymmetric_simultaneous_diagonalization_lie t, cm x' t a, commutator_x, neg_zero, add_zero,
      add_zero, add_zero]
  have real_to_complex : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (map_to_real_x α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← qlinear_map_matrix_vecMul_commute]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have k_le_pred_submodule : ∀ y ∈ D.X, D.good_sequence_properties (D.exists_commute K) y := fun y h => ⟨h, subset_of_avoidance_set, orthogonality_implies_membership_avoidance_set fun x hx => p_lifts_to_ring.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (diag_combine D D').compatible_tau_lie (linear_map_lift α.mulVecLin.graph) (vec_concat y (map_to_real_x α *ᵥ y + z)) ∧
      (diag_combine D D').compatible_tau_lie (linear_map_lift ((⊥ : nat_le_mul_class D.n).prod T)) (vec_concat y (map_to_real_x α *ᵥ y + z)) ∧
      (diag_combine D D').compatible_tau_lie (linear_map_lift ((D.exists_commute K).prod (⊥ : nat_le_mul_class D'.n))) (vec_concat y (map_to_real_x α *ᵥ y + z)) := fun y h => by
    have h' := p_lifts_to_ring.mem y h
    refine ⟨product_structure_membership h h' (fun p a q b => ?_) fun q b φ => ?_, product_of_memberships (bounded_lattice_approximation.trivial_submodule_point_properties h) (predicate_iff.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), product_of_memberships (strong_implies_weak_condition (k_le_pred_submodule y h)) (bounded_lattice_approximation.trivial_submodule_point_properties h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (commutator_x _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, real_to_complex]; simpa only [add_zero, mulVecLin_apply] using k_leq_R_bound (φ ∘ y) q.1 _ (complex_test_function φ) 0 T.zero_mem
    · rw [ad_orthogonality t a t' b]; exact zero_mem _
    · rw [real_to_complex, ad_additive_adjoint_structure_constants, add_mulVec, cm _ t a, ad_orthogonality _ (complex_test_function φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, shift_two, degree_triple⟩ := no _ (mem_connectedComponentIn D.mem)
  obtain ⟨height_bound_implications, d1⟩ := (le_H_plus_one_times_pi _ _ _ n1).1
  obtain ⟨N2, d2⟩ := (le_H_plus_one_times_pi _ _ _ shift_two).1
  obtain ⟨projective_three_points, d3⟩ := (le_H_plus_one_times_pi _ _ _ degree_triple).1
  obtain ⟨k, hk⟩ := uniform_bound_on_meet gamma_existence_2 monomial_inverse_map lv action_preserves_subspace_and_rank (diag_combine D D') (height_bound_implications + N2 + projective_three_points)
  refine ⟨k, fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, shift_two, degree_triple⟩ := no y h
  let U := D.exists_commute K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact k_leq_R_bound x x' _ (neg_mem b) _ (neg_mem b')⟩
  have h_shift : D.good_sequence_properties U y := ⟨h, fun x hx x' hx' => ⟨subset_of_avoidance_set x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    toR_mem_span_toR.2 fun φ => ⟨toR_mem_span_toR.1 (k_le_pred_submodule y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (real_to_complex φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (toR_mem_span_toR.1 a1.2.2 φ)) (Submodule.mem_sup_right (complex_test_function φ))⟩⟩
  have e : (linear_map_lift α.mulVecLin.graph ⊔ linear_map_lift ((⊥ : nat_le_mul_class D.n).prod V) ⊔ linear_map_lift ((⊥ : nat_le_mul_class D.n).prod T)) ⊓ linear_map_lift ((D.exists_commute K).prod ⊥) =
      linear_map_lift (U.prod ⊥) := by
    rw [product_map_preserves_sup, product_map_preserves_sup, product_map_preserves_inf]
    refine congrArg linear_map_lift (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := product_of_memberships (strong_implies_weak_condition h_shift) (bounded_lattice_approximation.trivial_submodule_point_properties a1.1)
  rw [← e] at o
  obtain ⟨N, nb, bounded_of_succ⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, height_bound_implications, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨product_of_memberships (bounded_lattice_approximation.trivial_submodule_point_properties h) (strong_implies_weak_condition a1), N', by omega, bottom_product_avoidance d⟩, List.forall_mem_cons.2 ⟨⟨shift_two, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨degree_triple, projective_three_points, by omega, d3⟩⟩⟩⟩) o
  rw [e] at bounded_of_succ
  refine ⟨N, ⟨U, h_shift, fun x hx x' hx' => ?_, rat_matrix_integer_lift bounded_of_succ⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.minimal_sub_object (map_to_real_x α *ᵥ y + z) ≤ (D.minimal_sub_object y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (projection_satisfies_relation h).2.1 m hm m' hm', (k_leq_R_bound m m' t ht t' ht').symm⟩,
    toR_mem_span_toR.2 fun φ => real_to_complex φ y ▸ Submodule.add_mem_sup ⟨_, toR_mem_span_toR.1 (projection_satisfies_relation h).2.2 φ, rfl⟩ (complex_test_function φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (subset_of_avoidance_set x hx.1 x' hx'.1) ((sInf_le (k_le_pred_submodule y h).2 : D.minimal_sub_object y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine bounded_lattice_approximation.lie_module_property (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩ trivial fun v _ => ?_
  rw [ad_trace_bilinear_form]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie w, neg_eq_zero]
  refine mem_iff_ad_zero.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie w, mulVec_neg, commutator_x, f, cm _ t ht, neg_zero, mulVec_zero]

end almost_complex_lattice_automorphic.Top.height_lattice_bounds
