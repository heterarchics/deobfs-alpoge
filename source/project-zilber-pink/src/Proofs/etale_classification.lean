import Proofs.approximation_ring_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism IsLocalRing
open Subring (inclusion)
open evaluation_subspace (matroid_isomorphism differential_matrix_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {l N : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {p : ℕ} [hp : Fact p.Prime] {v : transcendental_witness p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.quaternion_structure v M R} {δ' : W.quaternion_structure v M' R'} {a : refined_local_solution_data v C s M} {b : refined_local_solution_data v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : vec_2 D.n ℝ} {α : sq_matrix D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem main_classification_result (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (exists_compl_x : p_adic_completion_uniqueness) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (block_to_move_alt : function_growth_property) (pushout_derivation_lifting : pushout_and_derivation_lifting) : monomial_decomposition := by
  intro D C s K W l H N A p hp v P r m c 𝔱 den M cp a ⟨R, _, δ, ι, h⟩ U hU x y hy E n b g t u
  haveI := residue_field_alg_closed_valuation_etale_compatibility v.V
  choose g₀ e₀ using fun l => h.cp.2.2.1 (g l)
  have real_span_lie : ∀ z : a.R →+* v.V, IsUnit (∑ l, b l * z (g l)) ↔ ∑ l, residue _ (b l) * residue _ (z (ι (g₀ l))) ≠ 0 := fun z => by
    simp only [← residue_ne_zero_iff_isUnit, map_sum, map_mul, fun l => congruent_mod_prime_same_residue (power_divisibility_implies_divisibility z (e₀ l))]
  have t := relation_forward_direction h t
  have etale_and_subring := lam_is_etale A etale_eval2_hom_property δ
  obtain ⟨Q, _, η, η', cm, -, e, -, un, -⟩ := pushout_derivation_lifting δ.S (MvPolynomial (Fin n) δ.S) R MvPolynomial.C δ.lam
  have matrix_int_to_zmod : ∀ (ζ : Q →+* ResidueField v.V) (z : a.R →+* v.V) (ε : δ.S →+* v.V), ζ.comp η = (residue _).comp (eval₂Hom ε b) →
      ζ.comp η' = (residue _).comp (z.comp ι) → (ζ (∑ l, η (X l) * η' (g₀ l)) ≠ 0 ↔ IsUnit (∑ l, b l * z (g l))) := fun ζ z ε e e' => by
    have e : ∀ q, ζ (η q) = _ := RingHom.congr_fun e
    have e' : ∀ q, ζ (η' q) = _ := RingHom.congr_fun e'
    simp only [real_span_lie, map_sum, map_mul, e, e', RingHom.comp_apply, eval₂Hom_X']
  obtain ⟨ζ, integer_matrix_one, total_scale⟩ := un _ ((residue _).comp (eval₂Hom ((x.comp ι).comp δ.lam) b)) ((residue _).comp (x.comp ι))
    (RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := (block_to_move_alt _ Unit (fun _ => Q) (fun _ => η) fun _ => e etale_and_subring).1 () _ (RingHom.ker ζ) (RingHom.ker_isPrime ζ)
    ((matrix_int_to_zmod ζ x _ integer_matrix_one total_scale).2 u)
  obtain ⟨lv, le, k, lqlam_eq_j, kappa_injective, inverse_mul_self_eq_one_conjugate_transpose_eigenvalue, op⟩ := δ.left_right_mul.cocycle_ray_open
  have finite_intersection_property : k ∈ W.B v.V.toSubring (3 * M) (W.i δ.j) :=
    (op 1 (one_mem _)).elim fun n u => ⟨lqlam_eq_j, IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)⟩
  obtain ⟨G, abelian_variety_realization, finsupp_sum_finite⟩ := P.modular_product_norm_decay_bound _ _ lv k finite_intersection_property
  have ch : ∀ {y} {ε : δ.S →+* v.V}, W.triplet_structure y (orbit_embedding v ε) → matrix_inverse_data v C (W.i δ.j) y := fun t => A.prod_pow_units (ε := RingHom.comp _ (inclusion δ.left_right_mul.le)) (t.lift_zmod_equidistribution_approximation δ.left_right_mul.le)
  have key : ∃ (n : ℕ) (f : _), shift_le_out v C (3 * M) (W.i δ.j) f ∧ ∀ y (ε : δ.S →+* v.V), W.triplet_structure y (orbit_embedding v ε) → f y = G y ^ n * eval₂Hom ε b β := by
    clear bound_iterated k_leq_R_bound
    induction β using MvPolynomial.induction_on with
    | C q =>
      obtain ⟨n, u⟩ := op q q.2
      obtain ⟨f, B, e⟩ := P.modular_product_norm_decay_bound _ _ lv _ ⟨mul_mem (pow_mem lqlam_eq_j _) (le q.2), u⟩
      exact ⟨n + 1, f, B, fun y ε t => by
        rw [eval₂Hom_C]; exact (e y t.lift_zero_mem (ch t).2.1).is_lift_unique (((finsupp_sum_finite y t.lift_zero_mem (ch t).2.1).pow _).mul (t q))⟩
    | add q q' i i' =>
      obtain ⟨n, f, B, e⟩ := i
      obtain ⟨n', f', B', e'⟩ := i'
      exact ⟨n + n', _, (predicate_closed_under_add_mul (predicate_closed_under_add_mul B (predicate_closed_under_pow abelian_variety_realization n')).2 (predicate_closed_under_add_mul B' (predicate_closed_under_pow abelian_variety_realization n)).2).1, fun y ε t => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, e y ε t, e' y ε t, map_add]; push_cast; ring⟩
    | mul_X q l i =>
      obtain ⟨n, f, B, e⟩ := i
      exact ⟨n, _, (predicate_closed_under_add_mul B (constant_relation_holds (b l))).2, fun y ε t => by
        simp only [Pi.mul_apply, e y ε t, map_mul, eval₂Hom_X']; push_cast; ring⟩
  obtain ⟨n', f, class_preserves_equivalence, valuation_subring_integrality_condition_def⟩ := key
  have one_le_y_x : ∃ y ∈ D.shifted_set U c, matrix_inverse_data v C (W.i δ.j) y ∧ v.V.valuation ((f * G) y) = 1 := by
    have c := ch (ε := (x.comp ι).comp δ.lam) t
    obtain ⟨z, h_z_in_v, int_weight_to_lie⟩ := (mem_integral_closure_subring_iff c.1).1 (inverse_relation_from_unit (center_le_image_subring A c finite_intersection_property.2) (integral_closure_monotone_of_subset (sup_le (ring_hom_image_in_subring_valuation_etale_compatibility (ε := (x.comp ι).comp δ.lam) t) (field_subring_le_image A c.1)) inverse_mul_self_eq_one_conjugate_transpose_eigenvalue))
    have g1 := v_invariant_under_proj (abelian_variety_realization.1 y c) h_z_in_v (by rw [((finsupp_sum_finite y c.1 c.2.1).mul int_weight_to_lie).is_lift_unique (mul_inv_cancel₀ kappa_injective ▸ cong_app_one c.1), map_one])
    refine ⟨y, hy, c, ?_⟩
    rw [Pi.mul_apply, valuation_subring_integrality_condition_def y ((x.comp ι).comp δ.lam) t, map_mul, map_mul, map_pow, g1, drop_first_variable_ring_hom.1 fun w => bound_iterated ((RingHom.congr_fun integer_matrix_one β).trans w)]
    simp
  have bounded_equivalence_extension := (predicate_closed_under_add_mul class_preserves_equivalence abelian_variety_realization).2
  obtain ⟨j, α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, c', w⟩ := den M cp U hU _ _ _ bounded_equivalence_extension bounded_equivalence_extension (fun _ => rfl) one_le_y_x one_le_y_x
  have w := v_invariant_under_proj (bounded_equivalence_extension.1 _ c') (bounded_equivalence_extension.1 _ c') w
  have g1 := v_invariant_under_proj (abelian_variety_realization.1 _ c') (class_preserves_equivalence.1 _ c') (mul_comm (f _) _ ▸ w)
  obtain ⟨ε, t'⟩ := weierstrass_hyp_of_approximation (S := δ.S) v fun q u => (op q u).elim fun _ u => (mem_integral_closure_subring_iff c'.1).1 (cancel_power_in_subring kappa_injective ((mem_integral_closure_subring_iff c'.1).2
    ⟨_, (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, g1, inv_one]), A.action_preserves_membership (finsupp_sum_finite _ c'.1 c'.2.1) fun e => by simp [e] at g1⟩) (center_le_image_subring A c' u))
  obtain ⟨ζ', power_p_minus_one_in_closure, four_vector_interleave⟩ := k_leq_R_bound _ ((residue _).comp (eval₂Hom ε b)) (drop_first_variable_ring_hom.2 (by
    simpa only [Pi.mul_apply, valuation_subring_integrality_condition_def _ ε t', map_mul, map_pow, g1, one_pow, one_mul, mul_one] using w))
  obtain ⟨x₁, ⟨rfl, convexity_bound⟩, -⟩ := (lift_zeros_mod_nilpotent _ _ _ etale_and_subring).1 v.V ε (ζ'.comp η') (by
    rw [RingHom.comp_assoc, ← cm, ← RingHom.comp_assoc, power_p_minus_one_in_closure]; exact RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨x', rfl, E', o⟩ := on exists_compl_x P h (x₀ := x₁) t'
  exact ⟨α, x', E', ⟨⟨j, a1⟩, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩, o, (matrix_int_to_zmod ζ' x' _ power_p_minus_one_in_closure convexity_bound.symm).1 four_vector_interleave⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
