module
public import Proofs.elliptic_modular_j_invariant
public import Proofs.symmetric_difference_shattering

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace modular_forms_core.D
open H
variable {Y B B' E : int_matrix_2x2} {x x' z z' s t : ℍ} {σ : ℂ ≃+* ℂ} {l p : ℕ}

def is_related_by_automorphism (x s : ℍ) : Prop := ∃ σ : ℂ ≃+* ℂ, σ (modular_j_invariant_ratio x) = modular_j_invariant_ratio s
def filtered_ring_structure_witt_verschiebung_filtration (x : ℍ) (n : ℤ) : Prop := ∃ y Y, is_related_by_automorphism x y ∧ primitive Y ∧ perm_preserves_agreement_sets Y x y ∧ Y.det = n
def good_function_structure_probabilistic_independence_bounds (l : ℕ) (x : ℍ) (B : int_matrix_2x2) : Prop :=
  ∀ y Y, is_related_by_automorphism x y → primitive Y → perm_preserves_agreement_sets Y x y → (l : ℤ) ∣ Y.det → subgroup_map l B * (subgroup_map l Y).adjugate = 0

theorem is_related_by_automorphism.symm (h : is_related_by_automorphism s t) : is_related_by_automorphism t s := let ⟨σ, e⟩ := h; ⟨σ.symm, σ.symm_apply_eq.2 e.symm⟩
theorem is_related_by_automorphism.trans (h : is_related_by_automorphism x s) (h' : is_related_by_automorphism s t) : is_related_by_automorphism x t :=
  let ⟨σ, e⟩ := h; let ⟨σ', e'⟩ := h'; ⟨σ.trans σ', by simp [e, e']⟩
theorem surjective_cover (σ : ℂ ≃+* ℂ) (s : ℍ) : ∃ t, σ (modular_j_invariant_ratio s) = modular_j_invariant_ratio t := (j_invariant_surjectivity.1 _).imp fun _ => Eq.symm

theorem squarefree_product_gcd_identity {a b c k : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (h : a * b = k ^ 2 * c) :
    c * a.gcd b ^ 2 = a * b := by
  have drop_first_var_aeval : k ≠ 0 := fun z => mul_ne_zero ha.ne_zero hb.ne_zero (by simp [h, z])
  rw [h, mul_comm, Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha.ne_zero) drop_first_var_aeval fun q => ?_]
  have := congrArg (·.factorization q) h
  simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_mul (pow_ne_zero 2 drop_first_var_aeval) hc.ne_zero,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  have := ha.natFactorization_le_one q
  have := hb.natFactorization_le_one q
  have := hc.natFactorization_le_one q
  rw [Nat.factorization_gcd ha.ne_zero hb.ne_zero, Finsupp.inf_apply]
  omega

theorem squarefree_order_compl_from_condition (h : squarefree_det_condition p x) {n : ℤ} (d : filtered_ring_structure_witt_verschiebung_filtration x n) : Squarefree (ordCompl[p] n.natAbs) := by
  obtain ⟨y, Y, a, b, c, rfl⟩ := d
  exact (h ![x, y, y] Y 1 Y (fun k => by
    fin_cases k
    exacts [⟨.refl _, rfl⟩, a, a]) b (squarefree_det_implies (by simp)) b c (identity_equivalence _) c).1

theorem exists_lattice_det_preservation [Fact l.Prime] (c : no_nontrivial_self_pairs x) (g : good_function_structure_probabilistic_independence_bounds l x B) (g' : good_function_structure_probabilistic_independence_bounds l x' B') (j : is_related_by_automorphism x x') (b : perm_preserves_agreement_sets B x z)
    (b' : perm_preserves_agreement_sets B' x' z') (d : B.det = l) (d' : B'.det = l) (pr : primitive E) (e : perm_preserves_agreement_sets E x x') {n : ℤ}
    (w : filtered_ring_structure_witt_verschiebung_filtration x n) (w' : (l : ℤ) ∣ n) : ∃ W, perm_preserves_agreement_sets W z z' ∧ W.det = E.det ∧ ((l : ℤ) ^ 2 ∣ E.det → subgroup_map l W = 0) := by
  have relative_measure_of_cell_submodule := (negation_vector l).ne_zero
  by_cases u : (l : ℤ) ∣ E.det
  · obtain ⟨Z, a, f, h⟩ := scaled_difference (l := l) (e.swap_sum_components (relation_adjugate_swap b)) (by
      simpa [cast_zmod_mul, reduction_mod_N_preserves_adjugate, adjugate_mul_distrib, adjugate_adjugate_eq_self_elliptic_equivalence_adjugate] using congrArg adjugate (g _ _ j pr e u))
    obtain rfl : E = Z * B := smul_right_injective _ relative_measure_of_cell_submodule (by
      simp only [← Matrix.smul_mul, ← f, Matrix.mul_assoc, adjugate_mul, d, Matrix.mul_smul, Matrix.mul_one])
    refine ⟨_, b'.swap_sum_components a, by rw [det_mul, det_mul, d, d', mul_comm], fun v => ?_⟩
    rw [det_mul, d, sq, mul_dvd_mul_iff_right relative_measure_of_cell_submodule, ← adjugate_det_eq_det_elliptic_equivalence_adjugate] at v
    have := g' _ _ j.symm (adjugate_preserves pr) (relation_adjugate_swap e) (by rwa [adjugate_det_eq_det_elliptic_equivalence_adjugate])
    rw [reduction_mod_N_preserves_adjugate, adjugate_adjugate_eq_self_elliptic_equivalence_adjugate] at this
    have k := mod_l_times_adjugate_zero_when_det_divisible v
    rw [reduction_mod_N_preserves_adjugate, adjugate_adjugate_eq_self_elliptic_equivalence_adjugate] at k
    rw [cast_zmod_mul, ← adjugate_adjugate_eq_self_elliptic_equivalence_adjugate (subgroup_map l Z)]
    exact T_r_determine_point (implies_mod_l_nonzero pr) this (by rw [cast_zmod_mul, ← Matrix.mul_assoc, k, Matrix.zero_mul])
  · obtain ⟨y, Y, a, indexed_family_pullback_along_sigma, discriminant_coeff, rfl⟩ := w
    obtain ⟨Y', y_prime_lft, relation_witness⟩ := exists_relation_with (discriminant_coeff.swap_sum_components (relation_adjugate_swap e))
    obtain ⟨k, f, h⟩ := uniqueness_up_to_scalar c indexed_family_pullback_along_sigma discriminant_coeff (relation_witness.swap_sum_components e)
    have := T_r_determine_point (V := subgroup_map l B * (subgroup_map l E).adjugate) (reduction_mod_N_preserves_adjugate l Y' ▸ implies_mod_l_nonzero (adjugate_preserves y_prime_lft)) (g' _ _ (j.symm.trans a)
      y_prime_lft relation_witness (((negation_vector l).dvd_or_dvd (by rw [← det_mul, h]; exact w'.mul_left _)).resolve_right u)) (by
        rw [Matrix.mul_assoc, ← adjugate_mul_distrib, ← cast_zmod_mul, f, reduction_mod_N_scalar_compat, adjugate_smul, Matrix.mul_smul,
          g _ _ a indexed_family_pullback_along_sigma discriminant_coeff w', smul_zero])
    obtain ⟨W, a, -, h⟩ := scaled_difference (l := l) (b'.swap_sum_components (e.swap_sum_components (relation_adjugate_swap b))) (by
      rwa [cast_zmod_mul, cast_zmod_mul, reduction_mod_N_preserves_adjugate, ← adjugate_adjugate_eq_self_elliptic_equivalence_adjugate (subgroup_map l E), ← adjugate_mul_distrib])
    rw [det_mul, det_mul, adjugate_det_eq_det_elliptic_equivalence_adjugate, d, d'] at h
    exact ⟨W, a, mul_left_cancel₀ (pow_ne_zero 2 relative_measure_of_cell_submodule) (by rw [← h]; ring),
      fun v => absurd ((dvd_pow_self _ two_ne_zero).trans v) u⟩

variable (hC : frobenius_data_unitary_approximation_setup) (hI : pair_compatibility_modular_forms_core)
include hC hI

theorem det_in_module_predicate (c : no_nontrivial_self_pairs x) (a : is_related_by_automorphism x s) (b : is_related_by_automorphism x t) (pr : primitive Y) (h : perm_preserves_agreement_sets Y s t) : filtered_ring_structure_witt_verschiebung_filtration x Y.det := by
  obtain ⟨σ, e⟩ := a.symm
  obtain ⟨y, f⟩ := surjective_cover σ t
  obtain ⟨Z, u, v, w⟩ := move hI (transport_under_sigma hC c a.choose_spec) h e f
  exact ⟨y, Z, b.trans ⟨σ, f⟩, w pr, u, v⟩

theorem predicate_from_squarefree_condition (c : no_nontrivial_self_pairs x) (h : ∀ n, filtered_ring_structure_witt_verschiebung_filtration x n → Squarefree (ordCompl[p] n.natAbs)) : squarefree_det_condition p x :=
  fun t X Y Z j ideal_comap_inl indexed_family_pullback_along_sigma h_orthogonal_family_z variable_in_iterated_poly_has_degree_one discriminant_coeff int_to_complex_embedding_multivariate_system_framework => by
    have a := h _ (det_in_module_predicate hC hI c (j 0) (j 1) ideal_comap_inl variable_in_iterated_poly_has_degree_one)
    obtain ⟨k, -, e⟩ := uniqueness_up_to_scalar (transport_under_sigma hC c (j 0).choose_spec) h_orthogonal_family_z int_to_complex_embedding_multivariate_system_framework (discriminant_coeff.swap_sum_components variable_in_iterated_poly_has_degree_one)
    refine ⟨a, squarefree_product_gcd_identity (k := ordCompl[p] k.natAbs) a (h _ (det_in_module_predicate hC hI c (j 1) (j 2) indexed_family_pullback_along_sigma discriminant_coeff))
      (h _ (det_in_module_predicate hC hI c (j 0) (j 2) h_orthogonal_family_z int_to_complex_embedding_multivariate_system_framework)) ?_⟩
    simp only [sup_value, sq, ← Nat.ordCompl_mul, ← Int.natAbs_mul]
    rw [← sq, ← e, det_mul, mul_comm]

theorem dual_main_dichotomy [Fact l.Prime] (c : no_nontrivial_self_pairs x) {N : ℕ} (valuation_bound_submodule : N ≠ 0) (hN : ∀ n, filtered_ring_structure_witt_verschiebung_filtration x n → n ∣ N) {n : ℤ} (w : filtered_ring_structure_witt_verschiebung_filtration x n)
    (w' : (l : ℤ) ∣ n) : ∃ B : int_matrix_2x2, B.det = l ∧ good_function_structure_probabilistic_independence_bounds l x B := by
  obtain ⟨a, ⟨_, ⟨y, Y, j, pr, discriminant_coeff, rfl⟩, u⟩, v⟩ : ∃ a, (∃ n, filtered_ring_structure_witt_verschiebung_filtration x n ∧ (l : ℤ) ^ (a + 1) ∣ n) ∧
      ¬∃ n, filtered_ring_structure_witt_verschiebung_filtration x n ∧ (l : ℤ) ^ (a + 1 + 1) ∣ n := by
    by_contra! k
    obtain ⟨m, a, b⟩ : ∃ n, filtered_ring_structure_witt_verschiebung_filtration x n ∧ (l : ℤ) ^ (N + 1) ∣ n := N.rec ⟨n, w, by simpa⟩ k
    have := Nat.le_of_dvd valuation_bound_submodule.bot_lt (by exact_mod_cast b.trans (hN m a) : l ^ (N + 1) ∣ N)
    have := Nat.lt_pow_self (n := N + 1) (Fact.out : l.Prime).one_lt
    omega
  obtain ⟨B, d, -, e⟩ := succ_construction (A := (subgroup_map l Y).adjugate) (by
    rw [← reduction_mod_N_preserves_adjugate, reduction_mod_N_preserves_det, adjugate_det_eq_det_elliptic_equivalence_adjugate, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (dvd_pow_self _ a.succ_ne_zero).trans u)
  refine ⟨B, d, fun y' Y' j' h_annihilator relation_witness u' => T_r_determine_point (reduction_mod_N_preserves_adjugate l Y ▸ implies_mod_l_nonzero (adjugate_preserves pr)) e (by_contra fun f => v ?_)⟩
  have h := relation_witness.swap_sum_components (relation_adjugate_swap discriminant_coeff)
  obtain ⟨R, growth_bound_extraction, nat_matrix_to_real⟩ := exists_relation_with h
  obtain ⟨k, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := uniqueness_up_to_scalar (preservation_of_property_under_equivalence c discriminant_coeff) growth_bound_extraction nat_matrix_to_real h
  refine ⟨_, det_in_module_predicate hC hI c j j' growth_bound_extraction nat_matrix_to_real, (negation_vector l).pow_dvd_of_dvd_mul_left _ (a := k ^ 2) (fun z => f ?_) ?_⟩
  · rw [← reduction_mod_N_preserves_adjugate, ← cast_zmod_mul, ceiling_quotient_formula, reduction_mod_N_scalar_compat, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 ((negation_vector l).dvd_of_dvd_pow z),
      zero_smul]
  · rw [← degree_formula_local_embedding_approximation, det_mul, adjugate_det_eq_det_elliptic_equivalence_adjugate, pow_succ']
    exact mul_dvd_mul u' u

theorem lattice_transfer_under_equiv [Fact l.Prime] (c : no_nontrivial_self_pairs x) (g : good_function_structure_probabilistic_independence_bounds l x B) (b : perm_preserves_agreement_sets B x z) (d : B.det = l)
    (e : σ (modular_j_invariant_ratio x) = modular_j_invariant_ratio x') (f : σ (modular_j_invariant_ratio z) = modular_j_invariant_ratio z') : ∃ B', perm_preserves_agreement_sets B' x' z' ∧ B'.det = l ∧ good_function_structure_probabilistic_independence_bounds l x' B' := by
  obtain ⟨B', b', d', -⟩ := move hI c b e f
  rw [d] at d'
  refine ⟨B', b', d', fun y' Y' j pr relation_witness u => ?_⟩
  obtain ⟨y, h⟩ := surjective_cover σ.symm y'
  have c' := transport_under_sigma hC c e
  obtain ⟨Y, discriminant_coeff, imaginary_part_det, indexed_family_pullback_along_sigma⟩ := move hI c' relation_witness (σ.symm_apply_eq.2 e.symm) h
  obtain ⟨W, power_of_two_bound_approximation_framework, -, simple_weierstrass_curve⟩ := scaled_difference (l := l) (b.swap_sum_components (relation_adjugate_swap discriminant_coeff)) (by
    rw [cast_zmod_mul, reduction_mod_N_preserves_adjugate, g y Y ((is_related_by_automorphism.trans ⟨σ, e⟩ j).trans ⟨_, h⟩) (indexed_family_pullback_along_sigma pr) discriminant_coeff (imaginary_part_det ▸ u)])
  obtain ⟨W', h_deriv_continuous, term_rzusvf, -⟩ := move hI (preservation_of_property_under_equivalence c discriminant_coeff) power_of_two_bound_approximation_framework (σ.symm_apply_eq.1 h).symm f
  rw [det_mul, adjugate_det_eq_det_elliptic_equivalence_adjugate, d, sq, mul_assoc, mul_right_inj' (negation_vector l).ne_zero] at simple_weierstrass_curve
  have k : subgroup_map l (B' * (B'.adjugate * W')) = 0 :=
    mod_l_zero_iff_l_multiple.2 ⟨W', by rw [← Matrix.mul_assoc, mul_adjugate, d', smul_one_mul]⟩
  rw [← reduction_mod_N_preserves_adjugate, ← cast_zmod_mul]
  rcases weighted_by_measure (preservation_of_property_under_equivalence c' relation_witness) (adjugate_preserves pr) (relation_adjugate_swap relation_witness) ((relation_adjugate_swap b').swap_sum_components h_deriv_continuous) (by
    rw [det_mul, adjugate_det_eq_det_elliptic_equivalence_adjugate, adjugate_det_eq_det_elliptic_equivalence_adjugate, d', term_rzusvf, ← simple_weierstrass_curve, imaginary_part_det]) with r | r
  · rwa [← r]
  · rwa [r, Matrix.mul_neg, ← neg_one_smul ℤ, reduction_mod_N_scalar_compat, smul_eq_zero_iff_right (by simp)] at k

variable [Fact p.Prime] {K : Type} [Field K] {ι : K →+* ℂ} {φ : mat2_zmod_p p}

theorem exists_tau_prime_predicate (N : ℕ) (valuation_bound_submodule : N ≠ 0) (hN : ∀ n, filtered_ring_structure_witt_verschiebung_filtration x n → n ∣ N) (S : good_ordinary_point ι x φ) :
    ∃ (τ' : ℍ) (φ' : mat2_zmod_p p), good_ordinary_point ι τ' φ' ∧ φ'.det = φ.det ∧ squarefree_det_condition p τ' := by
  induction N using Nat.strong_induction_on generalizing x φ with | _ N ih => ?_
  by_cases q : ∀ n, filtered_ring_structure_witt_verschiebung_filtration x n → Squarefree (ordCompl[p] n.natAbs)
  · exact ⟨x, φ, S, rfl, predicate_from_squarefree_condition hC hI S.cm q⟩
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at q
  obtain ⟨n, w, l, hl, q⟩ := q
  have := Fact.mk hl
  have between_points_inequality : (l : ℤ) * l ∣ n := by exact_mod_cast Int.natCast_dvd.2 (q.trans (Nat.ordCompl_dvd _ _))
  have period_matrix_col0 := dvd_of_mul_left_dvd between_points_inequality
  have h_integrability := between_points_inequality.trans (hN n w)
  have base_step : (l : ZMod p) ≠ 0 := fun z => Nat.not_dvd_ordCompl Fact.out
    (Int.natAbs_ne_zero.2 (ne_zero_of_dvd_ne_zero (by simpa) (hN n w)))
    (((ZMod.natCast_eq_zero_iff _ _).1 z).trans (dvd_of_mul_left_dvd q))
  obtain ⟨B, d, g⟩ := dual_main_dichotomy hC hI S.cm valuation_bound_submodule hN w period_matrix_col0
  obtain ⟨z, b⟩ := mapped_sub (X := B) x (by rw [d]; exact_mod_cast hl.pos)
  obtain ⟨N, rfl⟩ : l ∣ N := by exact_mod_cast dvd_of_mul_left_dvd h_integrability
  rw [Nat.cast_mul, mul_dvd_mul_iff_left (negation_vector l).ne_zero] at h_integrability
  have u : IsUnit (subgroup_map p B).det := by rw [reduction_mod_N_preserves_det, d]; simpa
  have height_bound_implications := right_ne_zero_of_mul valuation_bound_submodule
  have char_zero_extension := preservation_of_property_under_equivalence S.cm b
  have U := (isUnit_iff_isUnit_det _).2 u
  rw [← det_conj U φ]
  refine ih N (lt_mul_of_one_lt_left height_bound_implications.bot_lt hl.one_lt) (x := z) height_bound_implications ?_ ⟨char_zero_extension, fun e => S.ne ?_, ?_, fun σ h => ?_⟩
  · rintro _ ⟨z', R, ⟨σ, f⟩, growth_bound_extraction, nat_matrix_to_real, rfl⟩
    obtain ⟨x', e⟩ := surjective_cover σ x
    obtain ⟨B', b', d', g'⟩ := lattice_transfer_under_equiv hC hI S.cm g b d e f
    obtain ⟨E, pE, pi_form_sum⟩ := exists_relation_with ((relation_adjugate_swap b').swap_sum_components (nat_matrix_to_real.swap_sum_components b))
    obtain ⟨W, power_of_two_bound_approximation_framework, simple_weierstrass_curve, k⟩ := exists_lattice_det_preservation S.cm g g' ⟨σ, e⟩ b b' d d' pE pi_form_sum w period_matrix_col0
    have h := hN _ ⟨x', E, ⟨σ, e⟩, pE, pi_form_sum, rfl⟩
    rw [Nat.cast_mul] at h
    by_cases v : (l : ℤ) ^ 2 ∣ E.det
    · obtain ⟨V, base_exp_two_b_pow_b, -, formal_derivative_lift⟩ := scaled_difference power_of_two_bound_approximation_framework (k v)
      rw [← simple_weierstrass_curve, formal_derivative_lift, sq, mul_assoc, mul_dvd_mul_iff_left (negation_vector l).ne_zero] at h
      exact (det_divisibility_under_equivalence char_zero_extension growth_bound_extraction nat_matrix_to_real base_exp_two_b_pow_b).trans (dvd_of_mul_left_dvd h)
    refine (det_divisibility_under_equivalence char_zero_extension growth_bound_extraction nat_matrix_to_real power_of_two_bound_approximation_framework).trans (simple_weierstrass_curve ▸ ?_)
    by_cases v' : (l : ℤ) ∣ E.det
    · obtain ⟨m, hm⟩ := v'
      rw [hm, sq, mul_dvd_mul_iff_left (negation_vector l).ne_zero] at v
      rw [hm, mul_dvd_mul_iff_left (negation_vector l).ne_zero] at h
      exact hm ▸ ((negation_vector l).coprime_iff_not_dvd.2 v).mul_dvd h_integrability h
    · exact ((negation_vector l).coprime_iff_not_dvd.2 v').symm.dvd_of_dvd_mul_left h
  · rw [← U.mul_right_eq_zero, ← nonsing_inv_mul_cancel_right _ (subgroup_map p B * φ) u, e, Matrix.zero_mul]
  · rw [trace_mul_cycle, nonsing_inv_mul _ u, Matrix.one_mul, S.tr]
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    have e := a ▸ sigma_tau_consistency r
    obtain ⟨z', f⟩ := surjective_cover σ z
    obtain ⟨B', b', d', g'⟩ := lattice_transfer_under_equiv hC hI S.cm g b d e f
    obtain ⟨W, power_of_two_bound_approximation_framework, simple_weierstrass_curve, -⟩ := exists_lattice_det_preservation S.cm g g' ⟨σ, e⟩ b b' d d' (squarefree_det_implies (by simp)) (identity_equivalence _) w period_matrix_col0
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := automorphism_same_tau_compatibility hC hI S.cm b (squarefree_det_implies (d ▸ (negation_vector l).squarefree)) a r
      (f.trans (j_invariant_cubed_formula power_of_two_bound_approximation_framework (by simp [simple_weierstrass_curve])).symm)
    refine ⟨Q, Q', M', c, a1, a2, r', U.mul_right_cancel ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one, o, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u]
    rw [← Matrix.mul_assoc, o, Matrix.smul_mul, Matrix.mul_assoc, k, Matrix.mul_smul, smul_comm]

omit [Fact p.Prime] in
theorem sequence_term (hE : Ext) : special_inverse_set := fun p _ K _ _ ι x φ _ S => by
  obtain ⟨j, hj⟩ := (hE K ι).2 (modular_j_invariant_ratio x) fun σ h => by
    obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
    rw [sigma_tau_consistency r, a]
  have f : {n | filtered_ring_structure_witt_verschiebung_filtration x n}.Finite := (Set.finite_iUnion (f := fun ι' : K →+* ℂ =>
    {n | ∃ y Y, ι' j = modular_j_invariant_ratio y ∧ primitive Y ∧ perm_preserves_agreement_sets Y x y ∧ Y.det = n}) fun ι' => Set.Subsingleton.finite (by
      rintro _ ⟨y, Y, a, b, c, rfl⟩ _ ⟨y', Y', a', b', c', rfl⟩
      obtain ⟨Z, u, v, w⟩ := move (σ := .refl _) hI S.cm c rfl (a.symm.trans a')
      exact v ▸ Int.dvd_antisymm u.1.le c'.1.le (det_divisibility_under_equivalence S.cm (w b) u c') (det_divisibility_under_equivalence S.cm b' c' u))).subset
    fun n ⟨y, Y, ⟨σ, a⟩, b⟩ => Set.mem_iUnion.2 ⟨σ.toRingHom.comp ι, y, Y, by simp [hj, a], b⟩
  refine exists_tau_prime_predicate hC hI (∏ n ∈ f.toFinset, n).natAbs (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun n h => ?_))
    (fun n h => Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 h))) S
  obtain ⟨_, _, _, _, c, rfl⟩ := f.mem_toFinset.1 h
  exact c.1.ne'

omit [Fact p.Prime] in
theorem global_map : Dual := fun p hp K _ _ ι x φ _ S d0 ce => by
  obtain ⟨B, d, index_three, drop_first_var_aeval⟩ := succ_construction d0
  obtain ⟨z, b⟩ := mapped_sub (X := B) x (by rw [d]; exact_mod_cast hp.out.pos)
  have char_zero_extension := preservation_of_property_under_equivalence S.cm b
  have pB := squarefree_det_implies (d ▸ (negation_vector p).squarefree)
  refine ⟨z, !![0, 0; 1, 0], B, ⟨char_zero_extension, fun e => by simpa using congrFun (congrFun e 1) 0, by simp, fun σ h => ?_⟩,
    by simp, predicate_from_squarefree_condition hC hI char_zero_extension ?_, b, d⟩
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    obtain ⟨z', f⟩ := surjective_cover σ z
    obtain ⟨-, -, M', Y, m, -, -, -, y, imaginary_part_det, m0, o⟩ := one_point_inversion hC hI S.cm b r f
    have U := (isUnit_iff_isUnit_det _).2 r.2.2.1
    obtain ⟨W, power_of_two_bound_approximation_framework, -, simple_weierstrass_curve⟩ := scaled_difference (l := p) (y.swap_sum_components (a ▸ relation_adjugate_swap b)) (by
      rw [cast_zmod_mul, reduction_mod_N_preserves_adjugate]
      refine T_r_determine_point (mt U.mul_right_eq_zero.1 S.ne) ?_ ?_
      · rw [← smul_eq_zero_iff_right m0, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← o, Matrix.mul_assoc, drop_first_var_aeval,
          Matrix.mul_zero]
      · rw [k, Matrix.mul_smul, ← Matrix.mul_assoc, drop_first_var_aeval, Matrix.zero_mul, smul_zero])
    rw [det_mul, adjugate_det_eq_det_elliptic_equivalence_adjugate, imaginary_part_det, d, ← sq, left_eq_mul₀ (pow_ne_zero 2 (negation_vector p).ne_zero)] at simple_weierstrass_curve
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := automorphism_same_tau_compatibility hC hI S.cm b pB a r (f.trans (j_invariant_cubed_formula power_of_two_bound_approximation_framework simple_weierstrass_curve).symm)
    have e : M' 0 1 = 0 := by_contra fun e => implies_mod_l_nonzero (l := p) pB (ext fun i j => by
      have := congrFun (congrFun o 0) j
      simp only [mul_apply, Matrix.smul_apply, Fin.sum_univ_two, index_three, Pi.zero_apply, mul_zero, zero_mul, zero_add, smul_zero,
        mul_eq_zero_iff_left e] at this
      fin_cases i
      exacts [congrFun index_three j, this])
    have n : M' 0 0 ≠ 0 := fun n => r'.2.2.1.ne_zero (by simp [det_fin_two, e, n])
    refine ⟨Q, Q', M', M' 1 1 / M' 0 0, a1, a2, r', ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [mul_apply, vecMul, dotProduct, e, n]
  · rintro _ ⟨z', R, ⟨σ, f⟩, growth_bound_extraction, nat_matrix_to_real, rfl⟩
    obtain ⟨x', e⟩ := surjective_cover σ x
    obtain ⟨B', b', d', -⟩ := move hI S.cm b e f
    obtain ⟨E, pE, pi_form_sum⟩ := exists_relation_with ((relation_adjugate_swap b').swap_sum_components (nat_matrix_to_real.swap_sum_components b))
    refine (squarefree_order_compl_from_condition ce ⟨x', E, ⟨σ, e⟩, pE, pi_form_sum, rfl⟩).squarefree_of_dvd ((Nat.ordCompl_dvd_ordCompl_of_dvd
      (Int.natAbs_dvd_natAbs.2 (det_divisibility_under_equivalence char_zero_extension growth_bound_extraction nat_matrix_to_real (b'.swap_sum_components (pi_form_sum.swap_sum_components (relation_adjugate_swap b))))) p).trans (dvd_of_eq ?_))
    rw [det_mul, det_mul, adjugate_det_eq_det_elliptic_equivalence_adjugate, d', d, Int.natAbs_mul, Int.natAbs_mul, Nat.ordCompl_mul, Nat.ordCompl_mul]
    simp [hp.out.factorization_self, Nat.div_self hp.out.pos]

end modular_forms_core.D
