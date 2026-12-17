import Proofs.p_adic_norm_dominance
import Proofs.eigenvalue_period_relation
import Proofs.scheme_morphism_identity

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix galois_stabilizer_spec

variable {g k m n : ℕ} {K : field_structure_def}

def auxiliary_data_structure_matrix_quadratic_forms.is_g_invariant_measurable (c : auxiliary_data_structure_matrix_quadratic_forms g k m) (γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ l, ∀ a ∈ c.classes, ∀ t, up l = (4 * scaled_tower_exponent_bound g k) • (up a + k • t) →
    ∀ i j, γ (c.value i l / c.value j l) = c.value i l / c.value j l

theorem auxiliary_data_structure_matrix_quadratic_forms.good_hypotheses.existence_of_dim_g_field_with_property [NumberField K] {c : auxiliary_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K n) :
    ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, dim A = g ∧ c.chamber_condition A ∧ ∀ w, ¬ derivation_structure_standard_etale_charts w 2 → (ramification_condition_ramification_uniformization A w ↔
      ∀ E : padic_data w, p_adic_norm_dominance_condition E.e c.evaluate_quadratic_form ∧ ∀ s : stabilizer_of_intermediate_field K, p_adic_power_condition E.e 1 s.1 → c.is_g_invariant_measurable s.1) := by
  obtain ⟨e, Ω, κ, sym_implies, infinite_place_coefficient_data, table⟩ := v.gauss_sum_injective_transfer
  have k₀ := v.ne_zero
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  have := NeZero.mk (show 4 * k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : main_result_degree_four (scaled_tower_exponent_bound g k) (up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k))) = 0 :=
    (congrArg _ zero_eq_zero_theta_exponential_symmetry).trans (smul_zero _)
  have hy (b) : matrix_quadratic_forms_2.evaluate_quadratic_form 8 Ω b = κ * e (c.evaluate_quadratic_form b) := by
    obtain ⟨b', q⟩ := exists_scaling_lift (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, theta_shift_identity_matrix_quadratic_forms_2 sym_implies, sqrt_eight_lambda_eta, sym_zero_right, zero_add, eq_scaled_up b', q,
      show lattice_span ((2 * k) • up b) = (2 * k) • lattice_span (up b) from map_nsmul (lattice_to_module_homomorphism g) _ _, matrix_quadratic_forms_2.evaluate_quadratic_form, eq_scaled_up]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_module_with_exponent_structure sym_implies k₀ (L := c.kahler_span) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existence_of_interpolating_functions infinite_place_coefficient_data M₀ (dvd_mul_right _ _) (fun b => by
    rw [show matrix_quadratic_forms_2.evaluate_quadratic_form 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_coefficient_data]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.finite_rank_spanning_set.trans (by
      simp only [c.membership_iff_map_condition k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.period_matrix_implies_approximation
  have cone := @h.kernel_span_characterization _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  have residue_pair (l) {a} (q : 16 • a = main_result_degree_four (scaled_tower_exponent_bound g k) (up l)) : residue_pair_def e (c.value · l) (f (P a)) :=
    (h.value a).imp fun _ r => ⟨r.1, hP ▸ r.2.trans (congrArg _ (funext fun i => q ▸ val i l))⟩
  have pred_zero_iff : residue_pair_def e c.origin (f 0) := by
    simpa only [origin, map_zero] using residue_pair 0 ((smul_zero _).trans t₀.symm)
  have fix (σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, holds_commutation_under_algebra_map, coord, implies_4⟩ := auxiliary_function_factorization_matrix_quadratic_forms_2 K h.embeds
    (fun n z n₀ q => (tor.alg z n n₀ q).elim fun a ⟨y, r⟩ =>
      ⟨y, a, left_ne_zero_of_smul (r.symm.trans_ne (tor.ne z)), r⟩)
    fun σ => ⟨pred_zero_iff.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.bounded_degree_polynomial_representation_height_integrality_etal.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.bounded_degree_polynomial_representation_height_integrality_etal.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  have mem (a) : P a ∈ Λ ↔ X.map a = 0 := hP ▸ h.mem_iff a
  have inj : Function.Injective (valuation_ring_structure.map A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl) := axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) e rfl
  have rep (Q : main_structure_unitary_approximation_setup A) : ∃ a, valuation_ring_structure.map A e rfl Q = F.exp (T (P a)) :=
    ((F.schematization_data_2.surj.comp (T.surjective.comp P.surjective)) _).imp fun _ => Eq.symm
  have linear_chaining_inequality (l x) (hl : up l = (4 * scaled_tower_exponent_bound g k) • x) : ∃ R : main_structure_unitary_approximation_setup A,
      valuation_ring_structure.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • lattice_to_module_homomorphism g x))) ∧ ∀ γ : stabilizer_of_intermediate_field K, γ • R = R ↔
        ∀ i j, γ.1 (c.value i l / c.value j l) = c.value i l / c.value j l := by
    have M₁ : (scaled_tower_exponent_bound g k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    have y := residue_pair l (a := (4 : ℝ)⁻¹ • lattice_to_module_homomorphism g x) (by
      rw [main_result_degree_four, hl, show lattice_span (_ • x) = _ • lattice_to_module_homomorphism g x from map_nsmul (lattice_to_module_homomorphism g) _ _]
      match_scalars
      field_simp
      norm_num)
    exact (holds_commutation_under_algebra_map _ _ y).imp fun R hR => ⟨hR, fun γ => implies_4 R _ γ ((coord R _ _ hR).2 y)⟩
  refine ⟨A, F.dim_eq, ⟨ch, (coord 0 _ 0 (by simp)).2 pred_zero_iff, fun y => ?_⟩, fun w odd =>
    (F.property_transfer_via_forget k₀ ⟨sym_implies, LinearMap.toMatrix' T.toLinearMap, ?_, fun z q => ?_, fun z q => ?_⟩ ⟨κ, infinite_place_coefficient_data, funext hy⟩
      odd).trans (forall_congr' fun E => and_congr_right' (forall₂_congr fun γ _ =>
        ⟨fun four l a ha t hl => ?_, fun galois_elem_fixes_algebraic Q hQ => ?_⟩))⟩
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have triple_from_pair (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.triple_from_pair, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := rep Q
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (triple_from_pair y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (triple_from_pair y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : residue_pair_def e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (holds_commutation_under_algebra_map _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [LinearMap.toMatrix'_mulVec] at q
    obtain ⟨l, rfl⟩ := X.integral a ((mem a).1 ((ker _).1 q))
    exact eigenvalue_membership_char.2 ⟨l, by rw [hP]⟩
  · obtain ⟨l, rfl⟩ := eigenvalue_membership_char.1 q
    rw [LinearMap.toMatrix'_mulVec, ← hP, ← map_nsmul, ← map_nsmul]
    exact (ker _).2 ((mem _).2 (X.exponent l))
  · obtain ⟨R, hR, iff⟩ := linear_chaining_inequality l _ hl
    refine (iff γ).1 (four R (inj ?_))
    rw [map_nsmul, hR, ← map_nsmul, ← map_nsmul, ← map_nsmul, map_zero,
      show ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x from fun x => by module]
    exact (ker _).2 ((mem _).2 ((QuotientAddGroup.eq_zero_iff _).2
      ⟨_, AddSubgroup.subset_closure ⟨a, ha, t, rfl⟩, rfl⟩))
  · have all : ∀ l ∈ c.kahler_span, ∃ R : main_structure_unitary_approximation_setup A,
        valuation_ring_structure.map A e rfl R = F.exp (T (P ((4 : ℝ)⁻¹ • lattice_to_module_homomorphism g l))) ∧ γ • R = R := fun l hl => by
      induction hl using AddSubgroup.closure_induction with
      | mem _ q =>
        obtain ⟨a, ha, t, rfl⟩ := q
        obtain ⟨r, hr⟩ := subgroup_map (m := 4 * k) (up a + k • t)
        obtain ⟨u, hu⟩ := hr 0
        rw [show up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (4 * k)) = 0 from rfl, zero_add, zero_add] at hu
        obtain ⟨l, hl⟩ := exists_scaling_lift (s := 4 * scaled_tower_exponent_bound g k) (t := 16 * k * scaled_tower_exponent_bound g k) (by positivity)
          (by ring) r
        obtain ⟨R, hR, iff⟩ := linear_chaining_inequality l _ hl
        refine ⟨R, ?_, (iff γ).2 (galois_elem_fixes_algebraic l a ha (t - 4 • u) ?_)⟩
        · rw [hR, hu, map_add, map_zsmul, smul_add, map_add, map_add, map_add,
            show (4 : ℝ)⁻¹ • ((4 * k : ℕ) : ℤ) • lattice_to_module_homomorphism g u = k • lattice_to_module_homomorphism g u by module,
            (ker _).2 ((mem (k • lattice_to_module_homomorphism g u)).2 (X.exponent u)), add_zero]
        · rw [hl, smul_sub, ← add_sub_assoc, hu]
          module
      | zero => exact ⟨0, by simp, smul_zero _⟩
      | add _ _ _ _ p q =>
        obtain ⟨R, p, p'⟩ := p
        obtain ⟨S, q, q'⟩ := q
        exact ⟨R + S, by simp only [map_add, smul_add, p, q], by rw [smul_add, p', q']⟩
      | neg _ _ p =>
        obtain ⟨R, p, p'⟩ := p
        exact ⟨-R, by simp only [map_neg, smul_neg, p], by rw [smul_neg, p']⟩
    obtain ⟨a, ha⟩ := rep Q
    obtain ⟨l, hl, q⟩ := (QuotientAddGroup.eq_zero_iff _).1 ((mem (4 • a)).1 ((ker _).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, ← ha, ← map_nsmul, hQ, map_zero])))
    obtain ⟨R, hR, hR'⟩ := all l hl
    rwa [show Q = R from inj (by rw [hR, ha, q, show (4 : ℝ)⁻¹ • 4 • a = a by module])]

open CategoryTheory in
theorem isomorphic_divisor_classes.predicate_transfer_between_fields {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} (i : isomorphic_divisor_classes A B) {w : rule_entry K} (h : ramification_condition_ramification_uniformization B w) : ramification_condition_ramification_uniformization A w := by
  obtain ⟨f, φ, hφ⟩ := i
  intro γ u n P o z
  have e := congrArg valuation_ring_structure.hom (h γ u n (φ P) o (by rw [← map_nsmul, z, map_zero]))
  change spec_over_morphism _ (galois_aut_compatible γ) ≫ (φ P).hom = _ at e
  rw [hφ, ← Category.assoc] at e
  exact (cancel_mono f.hom).1 e

theorem auxiliary_data_structure_matrix_quadratic_forms.good_hypotheses.property_transfer_via_forget [NumberField K] {c : auxiliary_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K n) {A : proper_integral_group_object_galois_stabilizer_arithmetic K}
    (d : c.chamber_condition A) (w : rule_entry K) (h : ¬ derivation_structure_standard_etale_charts w 2) : ramification_condition_ramification_uniformization A w ↔
      ∀ E : padic_data w, p_adic_norm_dominance_condition E.e c.evaluate_quadratic_form ∧ ∀ s : stabilizer_of_intermediate_field K, p_adic_power_condition E.e 1 s.1 → c.is_g_invariant_measurable s.1 := by
  obtain ⟨B, -, ⟨b, b₀, hb⟩, good⟩ := v.existence_of_dim_g_field_with_property
  obtain ⟨a, a₀, ha⟩ := d
  exact Iff.trans ⟨(equivalence_preserves_zero_witness b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).predicate_transfer_between_fields,
    (equivalence_preserves_zero_witness a b (fun y => (ha y).trans (hb y).symm) a₀ b₀).predicate_transfer_between_fields⟩ (good w h)

end matrix_quadratic_forms_2
