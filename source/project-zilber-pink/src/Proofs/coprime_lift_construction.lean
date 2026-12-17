import Proofs.power_series_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L M N d : ℕ} {r : PerfectoidData e.toLoc} {𝔞 : local_data_structure_p_adic_valuation_galois_2 r N}
  {P P' Q Q' Q₁ Q₂ : triplet_structure e} {γ : gl_int D.n}
variable (𝔞) in
structure divisibility_structure (i : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) : Prop where
  hi : (r.A d).subtype.comp i = r.ι
  pd : subspace_data_structure p I π
  ex : ∃ t ev, r.set_indicator_representation d t ev
  sep : ∀ y : r.A d, (∀ t ev, r.set_indicator_representation d t ev → ev y = 0) → y = 0
  ev : ∀ t ev, r.set_indicator_representation d t ev → ev π ∈ maximalIdeal _ ∧ ev.comp (i.comp C) = e.ι ∧ cell_lifting_data (maximalIdeal _) (e.ι.comp constantCoeff) (ev.comp i)
  valuation_pair_lex_order : ∀ L : ℕ, L.Coprime p → ∀ a ∈ e.𝒜 (3 * L), ∀ a' ∈ e.𝒜 (3 * L), ∀ κ f f' k k' G G',
    composed_joint_approximation a a' r N κ f f' (k'⁻¹ * exponent_q_P r.φ₁ 𝔞.G 𝔞.Γ N * k) → lift_approximation_property a r.φ₁ G f k → lift_approximation_property a' r.φ₁ G' f' k' →
    ∃ x' Y, cell_lifting_data (Ideal.span {π}) (i.comp f') x' ∧ ideal_congruence_condition a' I (i.comp f') x' Y ∧ pairing_with_nu_definition e N a a' κ (r.ι.comp C) (r.ι.comp f)
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * exponent_q_P r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map (r.A d).subtype) ∧ ∀ t ev, r.set_indicator_representation d t ev →
      ∃ α y, principal_element_conditions e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * exponent_q_P r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map ev)
variable (e) in
structure construction_data_with_factorization_existence : Prop extends extended_solution_structure e where
  embed_to_r_vector : main_inductive_structure_p_adic_valuation_galois_2 e
  congruence_transfer_under_global_hypotheses : def_sieve_and_relation_foundation (rfl : congruence_transfer_property = set_indicator_representation _) e
  gamma_existence_2 : ∀ r N (𝔞 : local_data_structure_p_adic_valuation_galois_2 (e := e) r N), ∃ d i I π, divisibility_structure (d := d) 𝔞 i I π
theorem construction_data_implies_elementwise_implication (k : set_indicator_representation extended_solution_structure) (congruence_transfer_under_global_hypotheses : congruence_transfer_property) (valuation_pair_lex_order : local_solution_existence_property) (main_structural_result_adic_completeness_and_polynomial_factorization : filtration_pair_condition) (den : uniform_bound_condition) : set_indicator_representation fun e => main_inductive_structure_p_adic_valuation_galois_2 e → construction_data_with_factorization_existence e :=
  (k.tower_le_prod (set_indicator_representation.tower_le_prod congruence_transfer_under_global_hypotheses ((existence_for_discriminant_predicate valuation_pair_lex_order).tower_le_prod ((eval_mod_p main_structural_result_adic_completeness_and_polynomial_factorization).tower_le_prod (eval_mod_p (den 0)))))).mono
  fun {_ _ p _} e ⟨κ, u, ⟨_, valuation_pair_lex_order⟩, ⟨_, main_structural_result_adic_completeness_and_polynomial_factorization⟩, _, den⟩ embed_to_r_vector => ⟨κ, embed_to_r_vector, u, fun r N 𝔞 => by
    obtain ⟨j, pl, -⟩ := den r ⊤ N _ _ _ _ _ _ 𝔞.ok
    obtain ⟨-, mem, -, main_structural_result_adic_completeness_and_polynomial_factorization⟩ := main_structural_result_adic_completeness_and_polynomial_factorization r
    obtain ⟨u, π, hu, hπ, pd, ex, sep⟩ := main_structural_result_adic_completeness_and_polynomial_factorization (2 * j) j le_rfl
    have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hasDerivAt_product_scaled.one_lt)
    refine ⟨2 * j, r.ι.codRestrict _ (mem _), _, π, rfl, pd, ?_, sep, fun t ev ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ => ?_,
      fun L c a ha a' ha' _ f f' k k' _ _ l ⟨_, _, F⟩ ⟨_, _, F'⟩ => valuation_pair_lex_order r embed_to_r_vector L c a ha a' ha' N _ f f' _ k k' j _ l
        ((κ.h_mu_property κ.pS).pair_doubling_exponent (κ.trivial_implication_to r N 𝔞).1).up (by rintro _ (rfl | rfl); exacts [⟨F.1, F.2.1⟩, ⟨F'.1, F'.2.1⟩]) pl le_rfl _ u π rfl hu hπ⟩
    · obtain ⟨t, h⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (2 * j).succ_pos
      have q := congrArg e.v.ν h
      rw [map_pow, e.v.hp.2] at q
      have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) (2 * j).succ_ne_zero).1 (q ▸ p1)
      exact ⟨⟨t, (e.valuation_power_set_bound t).2 l.le⟩, ex _ l (q ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos fun z => hasDerivAt_product_scaled.ne_zero
        (Nat.cast_eq_zero.1 (h.symm.trans (by rw [z]; exact zero_pow (2 * j).succ_ne_zero)))) l (Nat.lt_succ_self _))⟩
    have x : ev ⟨r.ι (X 0), mem _ _⟩ = t := (congrArg ev (Subtype.ext r.nat_poly_bound_growth_bound_predicates.2.2.symm)).trans (opaque_implication_3 (r.nat_poly_bound_growth_bound_predicates.2.2 ▸ mem _ _))
    refine ⟨(max_bound_bounded_arithmetic_instances_3_2 _ _).2 ?_, RingHom.ext fun c => sum_bounded_by_next_growth c _, fun s => ?_⟩
    · have : π * ⟨r.ι (X 0), mem _ _⟩ ^ j = p := Subtype.ext (by
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hπ, ← r.nat_poly_bound_growth_bound_predicates.2.2, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rfl)
      have := congrArg (fun z => e.v.ν (ev z).1) this
      simp only [map_mul, map_pow, x, map_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
      refine lt_of_mul_lt_mul_right (a := e.v.ν t.1 ^ j) ?_ (pow_nonneg (e.v.ν.nonneg _) j)
      rw [this, one_mul]
      exact (e.v.hp.2.trans_lt t2).trans_le (pow_le_pow_of_le_one (e.v.ν.nonneg _) t1.le (by omega))
    · obtain ⟨g, h⟩ := x_divides_polynomial_minus_constant_term s
      have := congrArg (ev.comp (r.ι.codRestrict _ (mem _))) h
      rw [map_sub, map_mul] at this
      exact (congrArg (_ - ·) (sum_bounded_by_next_growth _ _).symm).trans this ▸ Ideal.mul_mem_right _ _ (x.symm ▸ (max_bound_bounded_arithmetic_instances_3_2 _ _).2 t1 : ev _ ∈ _)⟩
theorem membership_transfer_via_coprime_data {j α κ} (h : multiplier_structure D D (p ^ j) α) (c : p_adic_approximation_p_adic_valuation_galois_2 (3 * L) (semiconj_map p α) κ) (m : κ ∈ unit_approximation_set D p 3) : semiconj_map p α ∈ unit_approximation_set D p 3 :=
  power_construction_in_modular_set h (equiv_from_data three_pos (equiv_iff_valuation.2 fun q => map_preserves_one_p_adic_valuation_galois_2 (p := p) (n := D.n) ▸
    ((equiv_iff_valuation.1 c q).mono (norm_monotone_divisibility q (dvd_mul_right 3 L))).trans (equiv_iff_valuation.1 m.2.1 q)))
theorem triv : P.y = transpose_2 1 P.y ∧ P.a = semiconj_map p 1 * P.a ∧ P.E * le_pow_base_bound (1 : sq_matrix D.n ℚ) = P.E :=
  ⟨(hom_identity_action _).symm, by rw [map_preserves_one_p_adic_valuation_galois_2, one_mul], by rw [one_integral_extension_automorphism, Matrix.mul_one]⟩
theorem trivial_identity_variant : P.y = transpose_2 1 P.y ∧ P.a = semiconj_map p 1 * P.a * 1 ∧ P.E * le_pow_base_bound (1 : sq_matrix D.n ℚ) = P.E := ⟨triv.1, triv.2.1.trans (mul_one _).symm, triv.2.2⟩
theorem ring_hom_injective_via_comp {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => local_inclusion_map_is_injective_graded_algebra_evaluation_complex _ (DFunLike.congr_fun h r)
theorem relation_respects_equality_substitution (h : 𝔞.shift_le_x M P Q) (u : Eq P P') (v : Eq Q Q') : 𝔞.shift_le_x M P' Q' :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds u) s, eq_trans_idempotent_eigenvalue_bounds (eq_symm_idempotent_eigenvalue_bounds v) t, w⟩
theorem relation_implies_field_property (h : 𝔞.shift_le_x M P Q) : Q.base_change_data :=
  let ⟨_, _, _, _, _, _, _, t, w⟩ := h; eq_type_family_transport (eq_symm_idempotent_eigenvalue_bounds t) ⟨(solution_pair_exists w).2.elim fun _ => valuation_implies, w.2.2.2.1.1⟩
variable {a a' b a₁ a₂ : refined_local_solution_data e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W} {x₁ : a₁.R →+* e.W} {x₂ : a₂.R →+* e.W}
theorem block_to_move_alt (cp : L.Coprime p) (ha : a ∈ e.𝒜 _) (hb : b ∈ e.𝒜 _) (u : γ ∈ D.tag_of 3) {y z z' E E'} (o : a.is_pull_family z y E)
    (o' : b.is_pull_family z' (transpose_2 (int_vec_to_rat γ) y) E') : ∃ c ∈ e.𝒜 (3 * L), ∃ c' ∈ e.𝒜 (3 * L), ∃ η g η₂ g₂ η₁ g₁ w E, Over c a η g 1 ∧
      Over c c' η₂ g₂ 1 ∧ Over c' b η₁ g₁ (int_vec_to_rat γ) ∧ c.is_pull_family w y E ∧ w.comp η = z ∧ (w.comp η₂).comp η₁ = z' := by
  obtain ⟨c', h', w', η₁, g₁, E₁, o₁, rfl, v₁⟩ := image_set_under_morphism (L := 3 * L) hb (by ring) cp (Nat.coprime_one_left p) (unit_for u) (relation_implies_domain_membership o) o'
  obtain ⟨c, h, η, η₂, g, g₂, w, v, v₂, rfl, rfl, E₂, o₂⟩ := e.full_system_cond.meet _ a ha c' h' _ _ _ _ _ o o₁
  exact ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, E₂, v, v₂, v₁, o₂, rfl, rfl⟩
variable (a Q x 𝔞) in
def imaginary_part_pairing (i : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) (f : a.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (k : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) (z : a.R →+* r.A d)
    (Y : sq_matrix e.s.N (r.A d)) : Prop := constantCoeff.comp f = x ∧ weight_condition_and_lattice_diff e.H ⊤ k ∧ strict_weight_vanishing e.H e.μ k ∧
  uniformly_for_all_pairs a Q x (e.iterated_twist 𝔞.b N 𝔞.h') (k.map constantCoeff) ∧ cell_lifting_data (Ideal.span {π}) (i.comp f) z ∧ ideal_congruence_condition a I (i.comp f) z Y
theorem divisibility_structure.fiber_norm_scaling {i I π} (R : divisibility_structure (d := d) 𝔞 i I π) {f k z Y} (h : imaginary_part_pairing 𝔞 Q a x i I π f k z Y) {t ev} (v : r.set_indicator_representation d t ev) :
    cell_lifting_data (maximalIdeal _) (e.ι.comp x) (ev.comp z) :=
  h.1 ▸ congruent_trans (relation_respects_composition (R.ev t ev v).2.2 f) (relation_respects_ideal_map h.2.2.2.2.1 ev (span_le_comap_of_mem _ (R.ev t ev v).1))
namespace construction_data_with_factorization_existence
variable (κ : construction_data_with_factorization_existence e) (cp : L.Coprime p)
include κ
theorem relation_right_transport (s : 𝔞.matrix_reduction_relation a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : multiplier_structure D D 1 α) (o : Over a' b η g α) (m : Q'.a ∈ unit_approximation_set D p 3)
    (v : Q'.y = transpose_2 α Q.y ∧ Q'.a = semiconj_map p α * Q.a ∧ Q'.E * le_pow_base_bound α = Q.E) : 𝔞.matrix_reduction_relation a b x (x'.comp η) P Q' :=
  κ.relation_preservation_under_composition (θ := 1) s s.1 hb (Nat.coprime_one_left p) (by simp) positive_d h over_refl_id o s.2.2.1 m trivial_identity_variant
    ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩
theorem relation_left_transport (s : 𝔞.matrix_reduction_relation a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : multiplier_structure D D 1 α) (o : Over a b η g α) (m : P'.a ∈ unit_approximation_set D p 3)
    (v : P'.y = transpose_2 α P.y ∧ P'.a = semiconj_map p α * P.a ∧ P'.E * le_pow_base_bound α = P.E) : 𝔞.matrix_reduction_relation b a' (x.comp η) x' P' Q :=
  κ.relation_preservation_under_composition (θ := 1) s hb s.2.1 (Nat.coprime_one_left p) (by simp) h positive_d o over_refl_id m s.2.2.2.1 ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩ trivial_identity_variant
theorem relation_uniqueness_relation_factorization_and_transfer (ha : a ∈ e.𝒜 _) {f k f' k'} (T : rep_compatible_with_ring_map a r P 𝔞.h 𝔞.G f k) (T' : rep_compatible_with_ring_map a r P 𝔞.h 𝔞.G f' k')
    (h : constantCoeff.comp f' = constantCoeff.comp f) : f' = f ∧ k' = k := by
  obtain ⟨F, E, o, t⟩ := T
  obtain ⟨F', E', o', t'⟩ := T'
  obtain rfl := uniqueness_sieve_and_relation_foundation κ.p_gt_three (dvd_mul_right 3 L) o (h ▸ o')
  exact Prod.mk.inj ((κ.bounded_iff_threshold ha (κ.trivial_implication_to r N 𝔞).1.wn.1 (G_property_under_ring_hom F constantCoeff (local_ring_hom_commutes_with_constant_coeff r))).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨F', h, Matrix.map_injective (f := e.W.subtype) Subtype.val_injective ((IsUnit.of_mul_eq_one _ (κ.unit_inverse_in_group (κ.trivial_implication_to r N 𝔞).2.1.1).1).mul_left_cancel
      (Matrix.map_injective (f := e.K.subtype) Subtype.val_injective (lift_factorization_existence o (t'.symm.trans t))))⟩ ⟨F, rfl, rfl⟩)
include cp
theorem existence_of_delta_theta_evaluation_matrix_construction (s : 𝔞.matrix_reduction_relation a a' x x' P Q) (t : Eq Q Q') (m : Q'.a ∈ unit_approximation_set D p 3) (hb : b ∈ e.𝒜 _) {z E} (o : b.is_pull_family z Q'.y E) :
    ∃ z₀, z = e.ι.comp z₀ ∧ 𝔞.matrix_reduction_relation a b x z₀ P Q' := by
  obtain ⟨γ, u, v⟩ := eq_from_gamma_data κ.p_gt_three t s.2.2.2.1 m
  obtain ⟨_, o'⟩ := (solution_pair_exists s).2
  obtain ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, q, rfl⟩ := block_to_move_alt cp s.2.1 hb u o' (v.1 ▸ o)
  obtain ⟨w, rfl⟩ := κ.factor_through h s.2.1 v₀ q
  obtain rfl : w.comp η = x' := ring_hom_injective_via_comp q
  exact ⟨_, rfl, κ.relation_right_transport (κ.relation_right_transport (κ.matrix_preserves_spanned_submodule κ.congruence_transfer_under_global_hypotheses cp h v₀ o₂ s) h' positive_d v₂ s.2.2.2.1 triv) hb (unit_for u) v₁ m v⟩
theorem pre (s₁ : 𝔞.matrix_reduction_relation a a₁ x x₁ P Q₁) (s₂ : 𝔞.matrix_reduction_relation a a₂ x x₂ P Q₂) {i I π} (R : divisibility_structure (d := d) 𝔞 i I π) : ∃ f₁ k₁ z₁ Y₁ f₂ k₂ z₂ Y₂,
    imaginary_part_pairing 𝔞 Q₁ a₁ x₁ i I π f₁ k₁ z₁ Y₁ ∧ imaginary_part_pairing 𝔞 Q₂ a₂ x₂ i I π f₂ k₂ z₂ Y₂ ∧ ∀ t ev, r.set_indicator_representation d t ev → ∃ γ ∈ D.tag_of 3,
      p_adic_approximation_p_adic_valuation_galois_2 (3 * L) (semiconj_map p (int_vec_to_rat γ)) (Q₂.a * Q₁.a⁻¹) ∧ ∃ y E E', a₁.is_pull_family (ev.comp z₁) y E ∧ a₂.is_pull_family (ev.comp z₂) (transpose_2 (int_vec_to_rat γ) y) E' ∧
        E' * le_pow_base_bound (int_vec_to_rat γ) = ((Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev).map e.w.V.subtype * E := by
  obtain ⟨ha, h₁, action_end, m₁, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, W₁⟩, l₁⟩ := s₁
  obtain ⟨-, h₂, -, m₂, f', k', f₂, k₂, q, rfl, T', ⟨F₂, W₂⟩, l₂⟩ := s₂
  obtain ⟨rfl, rfl⟩ := κ.relation_uniqueness_relation_factorization_and_transfer ha T T' q
  obtain ⟨z₁, Y₁, n₁, t₁, ψ₁, -⟩ := R.valuation_pair_lex_order L cp a ha a₁ h₁ _ _ _ _ _ _ _ l₁ T.1 F₁
  obtain ⟨z₂, Y₂, n₂, t₂, ψ₂, -⟩ := R.valuation_pair_lex_order L cp a ha a₂ h₂ _ _ _ _ _ _ _ l₂ T.1 F₂
  obtain ⟨A₁, B₁, -⟩ := characterization_of_G_property.1 F₁
  obtain ⟨A₂, B₂, -⟩ := characterization_of_G_property.1 F₂
  refine ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, ⟨rfl, A₁, B₁, W₁, n₁, t₁⟩, ⟨rfl, A₂, B₂, W₂, n₂, t₂⟩, fun t ev v => ?_⟩
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.exists_unit_factor_decomposition ha T.1 hs
  have U₁ := bounded_mul_F (κ.implies_conditions h₁ R.pd n₁ t₁).1 (map_weight_support_and_adic_conditions_3 (action_inverse_id A₁) i)
  have U₂ := bounded_mul_F (κ.implies_conditions h₂ R.pd n₂ t₂).1 (map_weight_support_and_adic_conditions_3 (action_inverse_id A₂) i)
  have fintype_instance := inverse_in_level_set κ.p_gt_three action_end
  have ψ := κ.embed_to_r_vector.teichm_ller_lift L cp a ha _ _ _ (local_ring_lift_condition r) N _ _ a₁ h₁ a₂ h₂ _ (modular_set_mul_closed m₁ fintype_instance) _ (modular_set_mul_closed m₂ fintype_instance) _ _ _ _ fr u
    (map_weight_support_and_adic_conditions_3 (bounded_mul_F U₂ (action_inverse_id U₁)) (r.A d).subtype).1.1 ψ₁ (by
      rwa [← Matrix.map_mul, mul_assoc k₁⁻¹, Matrix.map_mul (L := k₁⁻¹), ← mul_assoc Y₁, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ (bounded_det_F U₁), mul_assoc, ← Matrix.map_mul, ← mul_assoc k₂⁻¹])
  rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc Q₂.a, right_inverse_in_units_set κ.p_gt_three fintype_instance.1, mul_one, ← R.hi] at ψ
  have := valuation_condition_preserved_under_ring_hom ev (valuation_condition_reflected_by_injective_ring_hom (j := i.comp C) (r.A d).subtype Subtype.val_injective (strong_implies_weak_valuation_condition r.local_ring_lift_condition.1 ψ))
  obtain ⟨α, y, h, c, E, E', o, o', w⟩ := κ.embed_to_r_vector.vanishing_set_closure L cp a₁ h₁ a₂ h₂ _ _ _ _ _ ((R.ev t ev v).2.1 ▸ this)
  obtain ⟨γ, g, rfl⟩ := lift_to_set_member h (Nat.coprime_one_left p) three_pos (abs_le_one_cases κ.p_gt_three) (membership_transfer_via_coprime_data h c (modular_set_mul_closed m₂ (inverse_in_level_set κ.p_gt_three m₁)))
  exact ⟨γ, g, c, y, E, E', o, o', (one_smul ℂ _).symm.trans w⟩
theorem relation_eq_via_congruence {x₁ x₂ : a'.R →+* e.W} (s₁ : 𝔞.matrix_reduction_relation a a' x x₁ P Q₁) (s₂ : 𝔞.matrix_reduction_relation a a' x x₂ P Q₂)
    (m : cell_lifting_data (maximalIdeal _) (e.ι.comp x₁) (e.ι.comp x₂)) (c : p_adic_approximation_p_adic_valuation_galois_2 (3 * L) Q₁.a Q₂.a) : ∃ k ∈ unit_approximation_set D p (3 * L), Eq Q₁ (Q₂.mul_preservation k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.gamma_existence_2 r N 𝔞
  obtain ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  have m₁ := s₁.2.2.2.1
  have m₂ := s₂.2.2.2.1
  have ha := s₁.2.1
  have h : ∀ t ev, r.set_indicator_representation d t ev → ev.comp z₁ = ev.comp z₂ ∧ (Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev = 1 := fun t ev v => by
    obtain ⟨γ, u, q, y, E, E', o, o', w⟩ := h t ev v
    obtain ⟨δ, u', s⟩ := lift_to_set_member (unit_for u) (Nat.coprime_one_left p) (coprime_implies_positive_sieve_and_relation_foundation ((abs_le_one_cases κ.p_gt_three).mul_left cp)) ((abs_le_one_cases κ.p_gt_three).mul_left cp)
      ⟨(gamma_map_in_sieve_and_relation_foundation u).1, equiv_iff_valuation.2 fun l => (equiv_iff_valuation.1 q l).trans (right_inverse_in_units_set κ.p_gt_three m₁.1 ▸ (equiv_iff_valuation.1 c l).symm.sandwich_mul_distrib (integral_zero_diff (norm_nonneg _))
        (norm_nonneg _) (modular_set_implies_condition m₂) (integral_iff_unit_everywhere.1 m₁.2.2 l)), (gamma_map_in_sieve_and_relation_foundation u).2.2⟩
    rw [s] at o' w
    have o' := relation_gamma_twist u' o'
    have z := joint_condition_transfer o o' (congruent_trans (congruent_symm (R.fiber_norm_scaling H₁ v)) (congruent_trans m (R.fiber_norm_scaling H₂ v)))
    rw [← z] at o'
    rw [uniqueness_sieve_and_relation_foundation κ.p_gt_three (dvd_mul_right 3 L) o o'] at w
    exact ⟨z, Matrix.map_injective (f := e.w.V.subtype) Subtype.val_injective ((lift_factorization_existence o (w.symm.trans (Matrix.one_mul E).symm)).trans
      (Matrix.map_one _ rfl rfl).symm)⟩
  obtain rfl : z₁ = z₂ := RingHom.ext fun s => sub_eq_zero.1 (R.sep _ fun t ev v =>
    (map_sub ev _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun (h t ev v).1 s)))
  have g : Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹ = 1 := Matrix.ext fun s s' => sub_eq_zero.1 (R.sep _ fun t ev v => (map_sub ev _ _).trans
    (sub_eq_zero.2 (congrFun₂ ((h t ev v).2.trans (Matrix.map_one _ (map_zero ev) (map_one ev)).symm) s s')))
  obtain ⟨rfl, A₁, B₁, ⟨E₁, o₁, w₁⟩, n₁, t₁⟩ := H₁
  obtain ⟨rfl, A₂, B₂, ⟨E₂, o₂, w₂⟩, n₂, t₂⟩ := H₂
  have n := congruent_trans n₁ (congruent_symm n₂)
  obtain ⟨Y, t⟩ := κ.unique_transition_matrix ha R.pd n
  obtain rfl := κ.unique_group_congruence_and_maximal_ideal ha R.pd n₁ (κ.transitive_product ha R.pd n t n₂ t₂) t₁
  have u₁ := map_weight_support_and_adic_conditions_3 (action_inverse_id A₁) i
  have g : k₂⁻¹.map i = Y * k₁⁻¹.map i := (κ.implies_conditions ha R.pd n₂ t₂).1.1.1.mul_left_cancel (by
    rw [← nonsing_inv_mul_cancel_right _ (Y₂ * _) (bounded_det_F (bounded_mul_F (κ.implies_conditions ha R.pd n₁ t₁).1 u₁)), g, one_mul, mul_assoc])
  obtain ⟨q, rfl⟩ := κ.semitriviality_mod_p ha R.pd n t (cancel_2 (quotient_ker_map_first (product_inverse_in_S B₁ (bounded_det_F A₁)) i) (bounded_det_F u₁).isRegular (g ▸ quotient_ker_map_first (product_inverse_in_S B₂ (bounded_det_F A₂)) i))
  have ii : Function.Injective i := .of_comp (f := (r.A d).subtype) (R.hi ▸ κ.local_inclusion_injective r : Function.Injective ((r.A d).subtype.comp i))
  obtain rfl : f₁ = f₂ := RingHom.ext fun s => ii (DFunLike.congr_fun q s)
  obtain rfl : k₂ = k₁ := inv_inj (Matrix.map_injective ii (g.trans (one_mul _))) (bounded_det_F A₂)
  obtain ⟨γ, u, y, w⟩ := (equiv_under_restriction o₁).1 o₂
  have eta2_over_eta3_cubed := modular_set_mul_closed (gamma_map_in_sieve_and_relation_foundation (p := p) (set_antitone_in_M (dvd_mul_right 3 L) u)) m₁
  exact ⟨_, (coset_membership_ratio κ.p_gt_three eta2_over_eta3_cubed m₂).1 (equiv_iff_valuation.2 fun l => one_mul Q₂.a ▸ (equiv_iff_valuation.1 (gamma_map_in_sieve_and_relation_foundation u).2.1 l).sandwich_mul_distrib (equiv_iff_valuation.1 c l) (norm_nonneg _)
    (base_element_satisfies_condition _) (modular_set_implies_condition m₂)), componentwise_eq_implies_eq u ⟨y, (mul_assoc _ _ _).symm.trans (by rw [right_inverse_in_units_set κ.p_gt_three m₂.1, one_mul]),
      show Q₂.E * _ = _ by rw [w₂, w₁, Matrix.mul_assoc, w]⟩⟩
theorem relation_eq_unconditional (s₁ : 𝔞.matrix_reduction_relation a a₁ x x₁ P Q₁) (s₂ : 𝔞.matrix_reduction_relation a a₂ x x₂ P Q₂) : ∃ k ∈ unit_approximation_set D p (3 * L), Eq Q₁ (Q₂.mul_preservation k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.gamma_existence_2 r N 𝔞
  obtain ⟨_, _, _, _, _, _, _, _, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨γ, u, q, y, E, E', o, o', -⟩ := h t ev v
  obtain ⟨_, o₁⟩ := (solution_pair_exists s₁).2
  have c1 := Nat.coprime_one_left p
  have m₁ := s₁.2.2.2.1
  obtain ⟨z, ⟨⟨_, w⟩, n⟩, -⟩ := p_adic_norm_bound o' (approximation_symm ((e.M_of.sub_fin_succ L 0 cp).2.2 1 c1 _ _ _ (unit_for u) (by
    rw [one_pow, mul_one]; exact good_theta_instance o₁ o (R.fiber_norm_scaling H₁ v))))
  have t := extend_characterization (P := Q₁) (unit_for u) c1
  obtain ⟨z, rfl, s⟩ := κ.existence_of_delta_theta_evaluation_matrix_construction cp s₁ t (modular_set_mul_closed (gamma_map_in_sieve_and_relation_foundation u) m₁) s₂.2.1 w
  obtain ⟨k, m, g⟩ := κ.relation_eq_via_congruence cp s s₂ (congruent_trans n (congruent_symm (R.fiber_norm_scaling H₂ v))) (equiv_iff_valuation.2 fun l => by
    have := (equiv_iff_valuation.1 q l).sandwich_mul_distrib (integral_zero_diff (a := Q₁.a) (norm_nonneg _)) (norm_nonneg _) (base_element_satisfies_condition _) (modular_set_implies_condition m₁)
    rwa [mul_assoc, left_inverse_in_units_set κ.p_gt_three m₁.1, mul_one] at this)
  exact ⟨k, m, eq_trans_idempotent_eigenvalue_bounds t g⟩
omit cp
theorem lift_to_base_relation (exs : def_sieve_and_relation_foundation (rfl : approximation_extension_property_p_adic_valuation_galois_2 = set_indicator_representation _) e) (c : M.Coprime p) (f : period_domain_seminorm_axiom_bundle P 𝔞.h 𝔞.b) (h : 𝔞.shift_le_x M P Q) (m : P.a ∈ unit_approximation_set D p 3)
    (m' : Q.a ∈ unit_approximation_set D p 3) {a a' : refined_local_solution_data e.w 𝒞 e.s (3 * M ^ 2)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {x E x' E'} (o : a.is_pull_family x P.y E)
    (o' : a'.is_pull_family x' Q.y E') : ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.matrix_reduction_relation a a' x₀ x₀' P Q := by
  obtain ⟨P', Q', b, b', z, z', u, v, s⟩ := h
  have cp := c.pow_left 2
  obtain ⟨γ, g, u⟩ := eq_from_gamma_data κ.p_gt_three u m s.2.2.1
  obtain ⟨_, o₁⟩ := (solution_pair_exists s).1
  obtain ⟨c₁, h, c', h', η, g₀, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, rfl, q⟩ := block_to_move_alt cp ha s.1 g o (u.1 ▸ o₁)
  obtain ⟨w, -, rfl, -⟩ := κ.existence_of_decomposition_group_congruence_and_maximal_ideal f (κ.trivial_implication_to r N 𝔞).2.1 m c h o₂
  obtain rfl : (w.comp η₂).comp η₁ = z := ring_hom_injective_via_comp q
  obtain ⟨a₂, x₂, Q₂, s₂⟩ := exs r κ.embed_to_r_vector N 𝔞 P f m M c c₁ h w _ o₂
  obtain ⟨k, mk, t⟩ := κ.relation_eq_unconditional cp s (κ.relation_left_transport (κ.relation_left_transport s₂ h' positive_d v₂ m triv) s.1 (unit_for g) v₁ s.2.2.1 u)
  obtain ⟨z₀, rfl, s₃⟩ := κ.existence_of_delta_theta_evaluation_matrix_construction cp (κ.relation_preservation_under_twist (κ.relation_left_transport s₂ ha positive_d v₀ m triv) mk) (eq_symm_idempotent_eigenvalue_bounds (eq_trans_idempotent_eigenvalue_bounds v t)) m' ha' o'
  exact ⟨_, _, rfl, rfl, s₃⟩
end construction_data_with_factorization_existence
theorem relation_eq_unconditional (k : set_indicator_representation fun e => main_inductive_structure_p_adic_valuation_galois_2 e → construction_data_with_factorization_existence e) : approximation_uniqueness_property := k.mono fun _ κ _ embed_to_r_vector _ _ _ _ _ _ _ _ _ _ _ _ cp => (κ embed_to_r_vector).relation_eq_unconditional cp
theorem lift_to_base_relation (k : set_indicator_representation fun e => main_inductive_structure_p_adic_valuation_galois_2 e → construction_data_with_factorization_existence e) (exs : approximation_extension_property_p_adic_valuation_galois_2) : approximation_from_pair_property := (k.tower_le_prod exs).mono
  fun _ ⟨κ, u⟩ _ embed_to_r_vector _ _ _ _ _ c f h m m' _ ha _ ha' _ _ _ _ => (κ embed_to_r_vector).lift_to_base_relation u c f h m m' ha ha'

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
