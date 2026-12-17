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

theorem mul_preservation (A : W.main_axioms_valuation_subring_equivalence H N) (P : W.valuation_subring_properties N v) (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (partition_log_bound : complement_retraction_property) (exists_compl_x : p_adic_completion_uniqueness) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (main_existence_property_ring_hom_extension_gluing : main_existence_property_integral_extension_automorphism_2) (fib : pushout_property) (new : global_solution_property) (is_adic_complete_of_two_conditions : isomorphism_extension_property_integral_extension_automorphism)
    (extend_by_default : uniqueness_compatibility_property) {𝒢} (ok : W.is_complete_family N 𝒢) (h' : compatibility_condition_extension_data_boundedness b δ' ι') (hα : multiplier_structure D D d α) (indicator_vec : M' * d ^ 2 ∣ M) (cp : M.Coprime p) (m : y ∈ D.X) {x'}
    (t : b.is_pull_family x' (transpose_2 α y) E) : ∃ a ∈ W.is_compatible_with_data v M, ∃ x η c, (∃ E, a.is_pull_family x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c α := by
  have pair_relation_preserves_integrality := P.extract_witness_from_existential_bounded_field_degree_framework d α⁻¹ _ (inv_integral_extension_automorphism hα) (b.fr _ _ _ t).1
  rw [← hom_composition_action, left_inv_2 hα, hom_identity_action] at pair_relation_preserves_integrality
  obtain ⟨n1, shift_two, -⟩ := new _ _ _ _ W _ H _ A p v P
  obtain ⟨j, ε₀, t₀⟩ := n1 y pair_relation_preserves_integrality
  obtain ⟨S, left_right_mul, cs, le⟩ := ((main_existence_property_ring_hom_extension_gluing _ _ _ _ W _ H _ A p v P j).2.2 δ'.j d α M hα cp).1 ((mul_dvd_mul_right δ'.left_right_mul.cocycle_ray_open.1.2 _).trans indicator_vec)
  have t' := relation_forward_direction h' t
  have pl : ∀ a : W.S δ'.j, W.set_indicator_representation y (W.π α a) (x' (ι' (δ'.φ a))) := fun a => (A.pull d α hα y m _ _).2 (t'.lift_zmod_equidistribution_approximation δ'.left_right_mul.le a)
  obtain ⟨ε, cross_term_hyp⟩ := weierstrass_hyp_of_approximation v fun s u => (mem_integral_closure_subring_iff m).1 (subring_transitivity_via_center left_right_mul.cocycle_ray_open (center_le_image_subring A (A.prod_pow_units t₀)) (le.trans (integral_closure_monotone_of_subset (sup_le (sup_le (ring_hom_image_in_subring_valuation_etale_compatibility t₀)
    fun _ ⟨a, u, e⟩ => (mem_integral_closure_subring_iff m).2 ⟨_, (x' _).2, e ▸ pl ⟨a, u⟩⟩) (field_subring_le_image A m)))) u)
  obtain ⟨R₀, _, φ, g, x₀, etale_and_subring, is, e₀⟩ := lifted_char_poly_eval lift_zeros_mod_nilpotent ok (ε.comp (inclusion left_right_mul.le))
  obtain ⟨Q₀, _, δ₀, -, x₁, rfl, rfl, -, -, -, t₁, -⟩ := shift_two M j S left_right_mul ε y R₀ φ g x₀ cp cross_term_hyp etale_and_subring is e₀
  obtain ⟨Q, _, η, η', ζ, to_onnf_abbrev, cm, rfl, e, -⟩ := partition_log_bound _ Q₀ _ δ₀.to_onnf_abbrev.1 p _ R' v.V (δ₀.lam.comp
    (((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ₀.S fun a => cs.1 ⟨a, a.2, rfl⟩)) δ'.φ (maximalIdeal v.V) x₁ (x'.comp ι')
    hp.out (phi_is_etale_valuation_etale_compatibility A etale_eval2_hom_property δ') inferInstance (p_mem_E v) one_plus_maximal_ideal_is_unit (RingHom.ext fun a => Subtype.ext ((t₁ ⟨W.π α a, _⟩).is_lift_unique (pl a)))
  obtain ⟨δ₁, monomial_to_poly, t₂, -⟩ := (fib _ _ _ _ W _ H _ A p v P M Q (push δ₀ η to_onnf_abbrev ζ t₁) M' R' δ').2 d α η' ζ y hα indicator_vec cs
    (fun a c u => (RingHom.congr_fun cm a).symm.trans (congrArg (η.comp δ₀.lam) (Subtype.ext u))) t₁ (e ▸ t')
  obtain ⟨a, ι, h⟩ := mk A P exists_compl_x is_adic_complete_of_two_conditions δ₁
  obtain ⟨x, rfl, o⟩ := on exists_compl_x P h t₂
  obtain ⟨θ, c, k⟩ := compatibility_uniqueness A P exists_compl_x extend_by_default h h' monomial_to_poly e
  exact ⟨a, lift_zero_mem h, x, θ, c, o, k⟩

theorem abs_le_one_cases (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (partition_log_bound : complement_retraction_property) (exists_compl_x : p_adic_completion_uniqueness) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (reg : ring_closure_property) (main_existence_property_ring_hom_extension_gluing : main_existence_property_integral_extension_automorphism_2) (fib : pushout_property) (new : global_solution_property) (is_adic_complete_of_two_conditions : isomorphism_extension_property_integral_extension_automorphism) (extend_by_default : uniqueness_compatibility_property) : ring_hom_commutes := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  have fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ W.is_compatible_with_data v (3 * M), 𝓕.Finite ∧ ∀ y, has_good_index v C y → ∃ a ∈ 𝓕, ∃ x E, a.is_pull_family x y E := fun M c => by
    obtain ⟨n, R, _, δ, k, -⟩ := (new _ _ _ _ W _ H _ A p v P).2.2 𝒢 ok _ (distance_bound_for_approximants_probabilistic_independence_bounds P c).1 (distance_bound_for_approximants_probabilistic_independence_bounds P c).2
    choose a ι h using fun i => mk A P exists_compl_x is_adic_complete_of_two_conditions (δ i)
    refine ⟨Set.range a, Set.range_subset_iff.2 fun i => lift_zero_mem (h i), Set.finite_range a, fun y u => ?_⟩
    obtain ⟨i, x, t⟩ := k y u
    obtain ⟨x, -, o⟩ := on exists_compl_x P (h i) t
    exact ⟨_, ⟨i, rfl⟩, x, o⟩
  refine ⟨fun M y c u => ?_, fin, ?_, ?_, ?_⟩
  · obtain ⟨𝓕, w, -, k⟩ := fin M c
    exact (k y u).imp fun a h => ⟨w h.1, h.2⟩
  · rintro M d α y b ⟨R, _, δ, ι, h⟩ x' E c c' hα m t
    exact mul_preservation A P etale_eval2_hom_property partition_log_bound exists_compl_x lift_zeros_mod_nilpotent main_existence_property_ring_hom_extension_gluing fib new is_adic_complete_of_two_conditions extend_by_default ok h hα dvd_rfl ((distance_bound_for_approximants_probabilistic_independence_bounds P c).2.mul_left (c'.pow_left 2)) m t
  · rintro L M u c b ⟨R, _, δ, ι, h⟩ x' y E t
    exact mul_preservation A P etale_eval2_hom_property partition_log_bound exists_compl_x lift_zeros_mod_nilpotent main_existence_property_ring_hom_extension_gluing fib new is_adic_complete_of_two_conditions extend_by_default ok h positive_d (by simpa using u) (distance_bound_for_approximants_probabilistic_independence_bounds P c).2 (relation_forward_direction h t).lift_zero_mem ((hom_identity_action y).symm ▸ t)
  · rintro M a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x x' y E E' t t'
    have F := fib _ _ _ _ W _ H _ A p v P M
    have t := relation_forward_direction h t
    have t' := relation_forward_direction h' t'
    obtain ⟨Q, _, δ₁, η, η', ζ, monomial_to_poly, successor_index_selector, C_times_plus_T_pow, cm, e, e'⟩ := (F R δ M R' δ').1 v.V (maximalIdeal v.V) (x.comp ι) (x'.comp ι') inferInstance
      (p_mem_E v) one_plus_maximal_ideal_is_unit P.pr.2.2.1.toIsHausdorff fun l l' a b a' b' h1 h2 h3 h4 => Subtype.ext <|
        (congrArg₂ (· * ·) (eval_formula_theta A (t.lift_zmod_equidistribution_approximation δ.left_right_mul.le) h1) (eval_formula_theta A (t'.lift_zmod_equidistribution_approximation δ'.left_right_mul.le) h4)).trans
          (Eq.trans (by ring) (congrArg₂ (· * ·) (eval_formula_theta A (t.lift_zmod_equidistribution_approximation δ.left_right_mul.le) h2) (eval_formula_theta A (t'.lift_zmod_equidistribution_approximation δ'.left_right_mul.le) h3)).symm)
    have choice_q_H_pi_bound : W.S δ'.j ≤ δ₁.S := C_times_plus_T_pow ▸ le_sup_right
    have t₁ : δ₁.shift_le_x ζ y := triplet_structure.lift_zmod_equidistribution_approximation (ε := ((orbit_embedding v ζ).comp δ₁.lam).comp (inclusion C_times_plus_T_pow.ge)) (triplet_structure.height_sup_le_bounded_arithmetic_instances_3 (fun r => by
      obtain ⟨u, w⟩ := monomial_to_poly.2.1 r
      have := t r
      rw [← e] at this
      exact (congrArg (fun z => W.set_indicator_representation y r (ζ z : ℂ)) (w.trans (congrArg δ₁.lam (Subtype.ext (A.pi_one_eq_id _))))).mp this) fun r => by
      have := t'.lift_zmod_equidistribution_approximation δ'.left_right_mul.le r
      rw [← e'] at this
      exact (congrArg (fun z => W.set_indicator_representation y r (ζ z : ℂ)) (cm r ⟨r.1, choice_q_H_pi_bound r.2⟩ rfl)).mp this) C_times_plus_T_pow.le
    obtain ⟨δ₂, h_exists_13, t₂, k⟩ := (F Q δ₁ M R' δ').2 1 1 η' ζ y positive_d (by simp) ⟨A.pS_one_equals_S.le.trans choice_q_H_pi_bound, fun r r' => by
      have := (reg _ _ _ _ W _ H _ A δ₁.j δ'.j).2.1 1 (one_mem _) r r'
      rw [Units.val_one, norm_one_integral_extension_automorphism] at this
      exact this.imp (sup_le δ₁.left_right_mul.le choice_q_H_pi_bound ·) (sup_le δ₁.left_right_mul.le choice_q_H_pi_bound ·)⟩ (fun r r' u => cm r r' ((A.pi_one_eq_id _).symm.trans u)) t₁
      (by rw [hom_identity_action, e']; exact t')
    obtain ⟨c, ι₂, h₂⟩ := mk A P exists_compl_x is_adic_complete_of_two_conditions δ₂
    obtain ⟨z, rfl, o⟩ := on exists_compl_x P h₂ t₂
    obtain ⟨θ, g, matrix_right_inverse, matrix_left_inverse⟩ := compatibility_uniqueness A P exists_compl_x extend_by_default h₂ h (k _ _ δ _ _ monomial_to_poly) e
    obtain ⟨θ', g', unit_shift_lemma, pair_four_eq_neg_2⟩ := compatibility_uniqueness A P exists_compl_x extend_by_default h₂ h' h_exists_13 e'
    exact ⟨c, lift_zero_mem h₂, θ, θ', g, g', z, matrix_left_inverse, pair_four_eq_neg_2, matrix_right_inverse, unit_shift_lemma, o⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.eigenvalue_bound_set
