import Mathlib
import Proofs.transcendence_degree_derivations
import Proofs.aeval_filtered_submodule_bound
import Proofs.algebraic_degree_bounds
import Proofs.transcendence_degree_bound_4
import Proofs.specialization_coordinate_relation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.G

open abc_analytic_foundation ideal_geometry_conjectures bounded_height_finiteness MvPolynomial
open ideal_geometry_conjectures.Z (tuple_relation_property_singleton CoefficientData extend_polynomials_to_complex)
open roth_type_height_bounds (height_of_evaluation)

theorem intermediate_field_countable_and_D_ge_one {D : ℕ} {K : IntermediateField ℚ ℂ} (h : graded_finite_generation D K) : Countable K ∧ 1 ≤ D := by
  obtain ⟨r, t, K₀, -, hf, hD, rfl⟩ := h
  have : Countable (abc_analytic_foundation.C.equivariance_data t) := R.countable_adjoin (Set.countable_range t)
  have h1 : Countable K₀ := (Module.finBasis (abc_analytic_foundation.C.equivariance_data t) K₀).equivFun.injective.countable
  exact ⟨h1, le_trans Module.finrank_pos hD⟩

theorem ex_monotone_transcendence_degree_bounds_4 {m n : ℕ} (h : m ≤ n) : ex m ≤ ex n := mono_right_2 3 (by omega)
theorem ex_positive (n : ℕ) : 1 ≤ ex n := le_trans (by omega) (iterate_extensive 3 (n + 8))
theorem exp_power_rule {m n a b : ℕ} (h : m ≤ n) (h' : a ≤ b) : ex m ^ a ≤ ex n ^ b :=
  (Nat.pow_le_pow_left (ex_monotone_transcendence_degree_bounds_4 h) _).trans (Nat.pow_le_pow_right (ex_positive n) h')

variable {A B D n δ v : ℕ} {ν : ℕ → ℕ}

theorem fourADnu_pow_monotone (h : lie_submodule_congruence_data A B ν n) {a b : ℕ} (hab : a ≤ b) :
    (4 * A * D * ν a) ^ (2 * entropy_bound_function B) ≤ (4 * A * D * ν b) ^ (2 * entropy_bound_function B) :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h.mono hab)) _

theorem a_le_fourADnu_pow (h : lie_submodule_congruence_data A B ν n) (hD : 1 ≤ D) (a : ℕ) : a ≤ (4 * A * D * ν a) ^ (2 * entropy_bound_function B) := by
  have h1 : 2 * entropy_bound_function B ≠ 0 := by unfold entropy_bound_function; positivity
  have h2 : 0 < 4 * A * D := Nat.mul_pos (Nat.mul_pos (by norm_num) h.one) hD
  exact ((h.le a).trans (Nat.le_mul_of_pos_left _ h2)).trans (Nat.le_self_pow h1 _)

theorem restrict_transcendence_degree_bounds_4 (h : lie_submodule_congruence_data A B ν n) {m : ℕ} (hm : m ≤ n) : lie_submodule_congruence_data A B ν m :=
  ⟨h.one, h.abc, h.mono, h.le, fun k hk => h.nat_poly_bound_growth_bound_predicates k (hk.trans hm)⟩

theorem extend_via_injection {m X Y : ℕ} {e : Fin m → Fin n} (he : Function.Injective e) {x : Fin n → ℂ} (h : gamma_delta_compatibility X (x ∘ e))
    (hX : X ≤ Y) : gamma_delta_compatibility Y x := by
  obtain ⟨i, k, N, hN, h1, h2⟩ := h
  exact ⟨e i, e k, N, hN.trans hX, h1, fun h' => h2 (he h')⟩

theorem le_v {K : IntermediateField ℚ ℂ} {y : Fin n → ℂ} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers K δ v y) : height_of_evaluation K y ≤ v := by
  by_contra hc
  obtain ⟨I, hI, hi, -⟩ := R.independent_evaluations_bound (k := K) y
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := I) (n := v + 1) (by omega)
  obtain ⟨G, g1, -, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := h S hc
  exact g1 (R.alg_indep_vanishing_implies_zero hi (fun i h => hS (eta2_over_eta3_cubed i h)) analytic_zeta_polynomial_dependence_result)

theorem aeval_vanishing_preserves_degree_bound (phi : pairwise_relation_polynomial) {K : IntermediateField ℚ ℂ} {ξ x : Fin n → ℂ}
    (h : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0) {N : ℕ} {i a : Fin n}
    (hN : j_related_by_hecke N (ξ i) (ξ a)) : j_related_by_hecke N (x i) (x a) := by
  have h1 : 1 ≤ N := by
    obtain ⟨τ, τ', e, -⟩ := hN
    refine Nat.pos_of_ne_zero fun h0 => τ'.ne_zero ?_
    rw [e, h0, Nat.cast_zero, zero_mul]
  obtain ⟨Φ, -, hΦ⟩ := phi N h1
  have e : ∀ y : Fin n → ℂ, aeval y (rename ![i, a] (map (algebraMap ℚ K) Φ)) = aeval ![y i, y a] Φ := fun y => by
    rw [aeval_rename, aeval_map_algebraMap, show y ∘ ![i, a] = ![y i, y a] from funext fun j => by fin_cases j <;> rfl]
  exact (hΦ _ _).1 ((e x).symm.trans (h _ ((e ξ).trans ((hΦ _ _).2 hN))))

theorem extend_field_containing_algebraically_independent_set {K : IntermediateField ℚ ℂ} (h : graded_finite_generation D K) {ι : Type} [Fintype ι] {u : ι → ℂ}
    (hu : AlgebraicIndependent K u) : ∃ K', graded_finite_generation D K' ∧ K ≤ K' ∧ ∀ i, u i ∈ K' := by
  obtain ⟨r, t, K₀, ht, hf, hD, rfl⟩ := h
  let e := Fintype.equivFin (ι ⊕ Fin r)
  have h1 : AlgebraicIndependent ℚ (Sum.elim u t) := ht.sumElim_of_tower (S := K₀.restrictScalars ℚ) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨t j, K₀.algebraMap_mem ⟨t j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩⟩, rfl⟩) hu
  have hm : ∀ s, Sum.elim u t s ∈ abc_analytic_foundation.C.equivariance_data (Sum.elim u t ∘ e.symm) := fun s =>
    IntermediateField.subset_adjoin _ _ ⟨e s, by simp⟩
  obtain ⟨K0, a, b, c⟩ := algebraic_degree_field_extensions.rep_ratfunc_extension (F := abc_analytic_foundation.C.equivariance_data t) (E := abc_analytic_foundation.C.equivariance_data (Sum.elim u t ∘ e.symm))
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hm (.inr j))) K₀
  exact ⟨K0.restrictScalars ℚ, ⟨_, _, K0, h1.comp _ e.symm.injective, a, b.trans hD, rfl⟩, c,
    fun i => K0.algebraMap_mem ⟨_, hm (.inl i)⟩⟩

theorem degree_bound_monotone_in_field_extension {K K' : IntermediateField ℚ ℂ} (hK : K ≤ K') {x : Fin n → ℂ} {I : Finset (Fin n)}
    (hI : AlgebraicIndependent K fun i : I => x i) (hm : ∀ i : I, x i ∈ K') (h : good_tuple_structure_polynomial_representation_and_determinant_solvers K δ (v + I.card) x) (hδ : 1 ≤ δ) :
    good_tuple_structure_polynomial_representation_and_determinant_solvers K' δ v x := by
  intro S hS
  by_cases hd : Disjoint S I
  swap
  · obtain ⟨i, h1, h2⟩ := Finset.not_disjoint_iff.1 hd
    refine ⟨X i - C ⟨x i, hm ⟨i, h2⟩⟩, fun h0 => ?_, (totalDegree_sub_C_le _ _).trans ((totalDegree_X i).le.trans hδ),
      fun j hj => ?_, by simp⟩
    · have := congrArg (aeval (fun _ => x i + 1) : MvPolynomial (Fin n) K' →ₐ[K'] ℂ) h0
      simp at this
    · have := vars_sub_subset _ hj
      simp only [vars_X, vars_C, Finset.union_empty, Finset.mem_singleton] at this
      exact this ▸ h1
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := h (S ∪ I) (by rw [Finset.card_union_of_disjoint hd]; omega)
  letI : Algebra K K' := (IntermediateField.inclusion hK).toAlgebra
  haveI : IsScalarTower K K' ℂ := .of_algebraMap_eq fun _ => rfl
  have h1 : AlgebraicIndependent K fun i : I => (⟨x i, hm i⟩ : K') :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K K' ℂ) hI
  let g : Fin n → Fin n ⊕ I := fun i => if h : i ∈ I then .inr ⟨i, h⟩ else .inl i
  have hg : Function.Injective g := Function.LeftInverse.injective (g := Sum.elim id Subtype.val) fun i => by
    simp only [g]; split_ifs <;> rfl
  have h2 := (h1.sumElim_comp (algebraicIndependent_X (Fin n) K')).comp g hg
  generalize hf : Sum.elim X (algebraMap K' (MvPolynomial (Fin n) K') ∘ fun i : I => (⟨x i, hm i⟩ : K')) ∘ g = f at h2
  have f1 : ∀ i (h : i ∈ I), f i = C ⟨x i, hm ⟨i, h⟩⟩ := fun i h => by rw [← hf]; simp [g, h]
  have f2 : ∀ i, i ∉ I → f i = X i := fun i h => by rw [← hf]; simp [g, h]
  have e : bind₁ f (map (algebraMap K K') G) = aeval f G := by rw [← aeval_eq_bind₁, aeval_map_algebraMap]
  refine ⟨aeval f G, fun h0 => g1 (h2.eq_zero_of_aeval_eq_zero G h0), ?_, fun j hj => ?_, ?_⟩
  · refine (mem_restrictTotalDegree _ _ _).1 (R.aeval_degree_bound_in_filtered_submodule (fun e => (restrictTotalDegree (Fin n) K' e).restrictScalars K)
      ((mem_restrictTotalDegree _ _ _).2 totalDegree_one.le)
      ((mem_restrictTotalDegree _ _ _).2 (totalDegree_one.le.trans zero_le_one))
      (fun a b p q hp hq => (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans
        (add_le_add ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))))
      f (fun i => (mem_restrictTotalDegree _ _ _).2 ?_) g2)
    by_cases hi : i ∈ I
    · rw [f1 i hi, totalDegree_C]; exact zero_le_one
    · rw [f2 i hi, totalDegree_X]
  · rw [← e] at hj
    obtain ⟨i, hi, hj⟩ := mem_vars_bind₁ _ _ hj
    by_cases hi' : i ∈ I
    · rw [f1 i hi', vars_C] at hj; simp at hj
    · rw [f2 i hi', vars_X, Finset.mem_singleton] at hj
      exact hj ▸ (Finset.mem_union.1 (eta2_over_eta3_cubed i (vars_map _ _ hi))).resolve_right hi'
  · rw [← e, aeval_bind₁, aeval_map_algebraMap, ← analytic_zeta_polynomial_dependence_result]
    congr 2
    funext i
    by_cases hi : i ∈ I
    · rw [f1 i hi, aeval_C]; rfl
    · rw [f2 i hi, aeval_X]

end transcendence_approximation_main.G

namespace transcendence_approximation_main

open abc_analytic_foundation ideal_geometry_conjectures bounded_height_finiteness MvPolynomial G ideal_geometry_conjectures.Z.combined_six_hypotheses_bundle
open ideal_geometry_conjectures.Z (tuple_relation_property_singleton CoefficientData extend_polynomials_to_complex)
open roth_type_height_bounds (height_of_evaluation)

theorem core_true_implies_core_false : Core True → Core False := by
  intro h A B ν n δ D r v K x hy hK hδ _ hs hr hlt
  obtain ⟨I, hc, hI, ha⟩ := R.independent_evaluations_bound (k := K) x
  obtain ⟨K', h1, h2, h3⟩ := extend_field_containing_algebraically_independent_set hK hI
  obtain ⟨w, rfl⟩ : ∃ w, v = w + I.card := ⟨v - I.card, by have := le_v hs; omega⟩
  refine h A B ν n δ D r w K' x hy h1 hδ (fun _ i => is_algebraic_of_subfield _ K' (fun z hz => ?_) (ha i))
    (degree_bound_monotone_in_field_extension h2 hI h3 hs (by omega)) hr (by omega)
  exact (IntermediateField.adjoin_le_iff (T := IntermediateField.extendScalars h2)).2
    (by rintro _ ⟨j, rfl⟩; exact h3 j) hz

theorem core_false_implies_coordinate_separation : Core False → is_special_vector_id := by
  intro h A B ν n δ D K p q hy hK hδ hp hq hpq hd hlt
  have h_prime_spec := ideal_geometry_conjectures.Z.polynomial_specialization.prime_ideal_specialization_existence_main
  have h_coord_relation := ideal_geometry_conjectures.Z.polynomial_specialization.specialization_coordinate_relation_holds
  obtain ⟨T', hT⟩ := exists_special_finset p
  obtain ⟨x, hx, hr, hg⟩ := h_prime_spec n q hq K (intermediate_field_countable_and_D_ge_one hK).1
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := h_coord_relation n q hq x hx hg
  have hxp := zero_set_antitone hpq hx
  let e : Fin T'.card → Fin n := fun a => T'.equivFin.symm a
  have he : Function.Injective e := Subtype.val_injective.comp T'.equivFin.symm.injective
  have hm : T'.card ≤ n := by simpa using T'.card_le_univ
  have exists_integer_valued_element_sharing_kernel : bounded_coordinate_growth (complex_affine_variety q) (sInf {r | bounded_coordinate_growth (complex_affine_variety q) r}) := Nat.sInf_mem (s := {r | bounded_coordinate_growth (complex_affine_variety q) r}) ⟨n, bounded_coordinate_growth_for_sets _⟩
  have htd : ideal_transcendence_degree q ≤ height_of_evaluation K (analytic_subset T' x) := by
    have := hr.trans (adjoin_range_monotone_trunc ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_2_transcendence_degree_algebraic_union ideal_geometry_conjectures.Z.complex_endomorphism_extension.hecke_relation_implies_algebraicity_instance hT.1 hxp K)
    rw [← roth_type_height_bounds.gaussian_sum_period_domain.transcendence_degree_eq_range] at this
    exact_mod_cast this
  have hst : good_tuple_structure_polynomial_representation_and_determinant_solvers K δ (ideal_transcendence_degree p) (analytic_subset T' x) := fun S hS => by
    obtain ⟨G, g_at_base, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := hd (S.image e) (by rw [Finset.card_image_of_injective _ he, hS])
    obtain ⟨G', rfl⟩ := algebraic_degree_field_extensions.lift_mul_vec_decomposition K analytic_zeta_polynomial_dependence_result
    refine (R.predicate_reindex_iff he (y := x)).1 ⟨G', fun h0 => g1 (by rw [h0, map_zero]), ?_,
      fun i hi => eta2_over_eta3_cubed (by rwa [vars_map_of_injective _ (algebraMap K ℂ).injective]),
      (aeval_map_algebraMap ℂ x G').symm.trans (hxp _ g_at_base)⟩
    rwa [totalDegree, support_map_of_injective _ (algebraMap K ℂ).injective] at g2
  obtain ⟨i, k, N, hN, hR⟩ := h A B ν _ δ D _ (ideal_transcendence_degree p) K (analytic_subset T' x) (restrict_transcendence_degree_bounds_4 hy hm) hK hδ False.elim hst
    (eval_trunc_preserves_degree hT.1 hxp ((k_leq_R_bound _).1 exists_integer_valued_element_sharing_kernel)) (by unfold codimension_irreducible_component_dimension_3 at hlt; rw [← hT.2] at hlt; omega)
  exact ⟨e i, e k, N, hN.trans (fourADnu_pow_monotone hy (Nat.pow_le_pow_right (by omega) (exp_power_rule hm (by omega)))), bound_iterated N _ _ hR.1,
    fun cubic_diophantine_bound_for_helper_fn => prime_ideal_no_uniform_dependence h_prime_spec h_coord_relation p hp T' hT (e i) (T'.equivFin.symm i).2 (e k) (T'.equivFin.symm k).2 N
      fun y hy => ⟨cubic_diophantine_bound_for_helper_fn y hy, fun h' => hR.2 (he h')⟩⟩

theorem hypotheses_imply_core_true : subharmonic_constancy → field_specialization_property → separation_implies_finiteness → pairwise_relation_polynomial → Core True := by
  intro matrix_left_inverse acc wz phi A B ν n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro δ D r v K x hy hK hδ ha hs hr hlt
  classical
  have ha := ha trivial
  have h0 : height_of_evaluation K x ≤ 0 := transcendence_degree_and_diophantine_approximation.is_bounded_degree_poly_eval.trans_degree_bound_by_spanning x (Empty.elim) fun i => transcendence_degree_and_diophantine_approximation.is_bounded_degree_poly_eval.mem_algebraic_closure_adjoin_iff.2 ((ha i).tower_top _)
  have e1 : ex n ≤ ex n ^ (n + 1) := Nat.le_self_pow (by omega) _
  have e2 : δ ≤ δ ^ ex n := Nat.le_self_pow (by have := ex_positive n; omega) _
  have g_inverse_lipschitz : δ ^ ex n ≤ δ ^ ex n ^ (n + 1) := Nat.pow_le_pow_right (by omega) e1
  unfold good_tuple_structure_polynomial_representation_and_determinant_solvers respects_quadratic_scaling at hs
  choose! quasi_regular_sequence g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result using hs
  let quadratic_form_bound_span := (Finset.univ.filter fun S : Finset (Fin n) => S.card = v + 1).image quasi_regular_sequence
  rcases matrix_left_inverse A B ν n δ D r K x quadratic_form_bound_span hy hK hδ ha hr (by omega) (fun G hG => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hG
    exact ⟨g2 S (Finset.mem_filter.1 hS).2, analytic_zeta_polynomial_dependence_result S (Finset.mem_filter.1 hS).2⟩) with
    ht | ⟨σ, T, main_structure_valuation_subgroup_factorization, a, p, hT, h_approx_cond_3, hp, hacc, hj⟩
  · exact extend_via_injection Function.injective_id ht (fourADnu_pow_monotone hy (e2.trans g_inverse_lipschitz))
  obtain ⟨k, x', J, T1, I, hk, pos, hc, hG, exists_integer_valued_element_sharing_kernel⟩ := acc n K quadratic_form_bound_span T main_structure_valuation_subgroup_factorization a p (intermediate_field_countable_and_D_ge_one hK).1 hp h_approx_cond_3.2.1
    (fun i hi => (h_approx_cond_3.2.2.2 i hi).1) hacc
  obtain ⟨ξ, ⟨d1, d2, d3⟩, hl, hw⟩ := wz n δ K k x' J T1 I hk pos hδ
  have sp : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0 := fun G h => by
    have := exists_integer_valued_element_sharing_kernel G (d1 G h)
    rw [hj, ← comp_aeval_apply] at this
    exact (map_eq_zero σ).1 this
  have boolean_component_weight : height_of_evaluation K ξ ≤ v := le_v (δ := δ) fun S hS => ⟨quasi_regular_sequence S, g1 S hS, g2 S hS, eta2_over_eta3_cubed S hS,
    d2 _ (g2 S hS) (hG _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)))⟩
  by_cases hc' : ∃ i, i ∉ J ∧ ∃ b, i ≠ b ∧ ∃ N, j_related_by_hecke N (ξ i) (ξ b)
  · obtain ⟨i, hi, b, kernel_nonzero, N, hN⟩ := hc'
    exact ⟨i, b, N, ((hl i b N hi hN).trans g_inverse_lipschitz).trans (a_le_fourADnu_pow hy (intermediate_field_countable_and_D_ge_one hK).2 _), aeval_vanishing_preserves_degree_bound phi sp hN,
      fun h => absurd h kernel_nonzero⟩
  have h1 := hw Jᶜ disjoint_compl_left fun i hi b _ kernel_nonzero N hN => hc' ⟨i, Finset.mem_compl.1 hi, b, kernel_nonzero, N, hN⟩
  rw [Finset.card_compl, Fintype.card_fin] at h1
  have left_kernel_of_one_minus_eps : J.card < n := by
    obtain ⟨i, hi⟩ := pos.ne
    simpa using Finset.card_lt_univ_of_notMem (s := J) fun h => pos.ind.transcendental ⟨i, hi⟩ ((pos.mem i).1 h)
  let e : Fin J.card → Fin n := fun s => J.equivFin.symm s
  have he : Function.Injective e := Subtype.val_injective.comp J.equivFin.symm.injective
  have h_e_s_in_j : ∀ s, e s ∈ J := fun s => (J.equivFin.symm s).2
  refine extend_via_injection he (ih J.card left_kernel_of_one_minus_eps (δ ^ ex n) D ((J \ main_structure_valuation_subgroup_factorization).image a).card (height_of_evaluation K fun i : J => ξ i) K (x ∘ e)
    (restrict_transcendence_degree_bounds_4 hy left_kernel_of_one_minus_eps.le) hK (hδ.trans e2) (fun _ i => ha _) (fun S hS => ?_) ?_ (by omega)) (fourADnu_pow_monotone hy ?_)
  · rcases d3 (S.image e) with hi | ⟨G, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩
    · have := transcendence_degree_and_diophantine_approximation.is_bounded_degree_poly_eval.independent_subset_lower_bound_trans_degree (fun i : J => ξ i) (fun s : S.image e => ⟨s, by
        obtain ⟨s', -, h⟩ := Finset.mem_image.1 s.2
        exact h ▸ h_e_s_in_j s'⟩) hi
      rw [Fintype.card_coe, Finset.card_image_of_injective _ he] at this
      omega
    · exact (R.predicate_reindex_iff he).1 ⟨G, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, sp G u4⟩
  · have : Nonempty (Fin J.card) := ⟨⟨0, by omega⟩⟩
    have hc : ∀ b ∈ (J \ main_structure_valuation_subgroup_factorization).image a, ∃ s : Fin J.card, e s ∉ main_structure_valuation_subgroup_factorization ∧ a (e s) = b := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
      have : e (J.equivFin ⟨i, (Finset.mem_sdiff.1 hi).1⟩) = i := by simp [e]
      exact ⟨_, this.symm ▸ (Finset.mem_sdiff.1 hi).2, congrArg a this⟩
    choose! c c1 c2 using hc
    refine (transcendence_basis_characterization_inductive_transcendence_bound _ _).2 ⟨((J \ main_structure_valuation_subgroup_factorization).image a).image c, Finset.card_image_le, fun i => ?_⟩
    by_cases hi : e i ∈ main_structure_valuation_subgroup_factorization
    · exact Or.inl ((h_approx_cond_3.1 _).1 hi)
    have hb : a (e i) ∈ (J \ main_structure_valuation_subgroup_factorization).image a := Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨h_e_s_in_j i, hi⟩)
    obtain ⟨height_bound_implications, n1⟩ := (h_approx_cond_3.2.2.2 _ (c1 _ hb)).2.2
    obtain ⟨N2, shift_two⟩ := (h_approx_cond_3.2.2.2 _ hi).2.2
    rw [c2 _ hb] at n1
    exact Or.inr ⟨_, Finset.mem_image_of_mem _ hb, algebraic_dependence_transitive_inductive_transcendence_bound (abc_analytic_foundation.J.smith_normal_form_main_result_e _ _ _ n1) shift_two⟩
  · rw [← pow_mul, pow_succ' (ex n)]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (exp_power_rule left_kernel_of_one_minus_eps.le left_kernel_of_one_minus_eps))

end transcendence_approximation_main
