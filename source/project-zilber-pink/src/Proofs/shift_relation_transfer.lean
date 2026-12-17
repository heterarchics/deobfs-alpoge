import Proofs.lattice_relation_transfer
import Proofs.bounded_field_degree_2
import Proofs.relation_transport_factorization
import Proofs.level_transfer_conjugation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L M N d : ℕ} {r : PerfectoidData e.toLoc} {𝔞 : local_data_structure_p_adic_valuation_galois_2 r N} {P P' Q Q' : triplet_structure e}
namespace good_point_structure_sieve_and_relation_foundation
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X.construction_data_with_factorization_existence
variable (κ : good_point_structure_sieve_and_relation_foundation e)
include κ
theorem transfer_property_via_morphism (coherence_axiom_holds : prop_at_level_sieve_and_relation_foundation (rfl : strong_equivalence_and_integral_property = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e) (local_ring_membership_result : local_ring_group_membership_condition e) (combine_tori : valuation_subring e) (upper_triangular_forces_zero_column : frame_scalar_multiplication_property e) (f : period_domain_seminorm_axiom_bundle P 𝔞.h 𝔞.b)
    {a a' : refined_local_solution_data e.w 𝒞 e.s 3} {x x'} (s : 𝔞.matrix_reduction_relation a a' x x' P Q) : period_domain_seminorm_axiom_bundle Q (e.iterated_twist 𝔞.b N 𝔞.h') 𝔞.b := by
  have b := κ.membership_in_top coherence_axiom_holds f
  obtain ⟨ha, ha', m, m', z, k, z', k', rfl, rfl, ⟨F, E₀, orthogonal_pair_l, w₀⟩, ⟨F', W'⟩, l⟩ := s
  obtain ⟨d, i, I, π, R⟩ := κ.gamma_existence_2 r N 𝔞
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨y, Y, n, ty, -, h⟩ := R.valuation_pair_lex_order 1 (Nat.coprime_one_left p) a ha a' ha' _ _ _ _ _ _ _ l F F'
  obtain ⟨α, _, hk, c, E, E', o, o', q⟩ := h t ev v
  let j := e.w.V.subtype.comp e.ι
  have A := (characterization_of_G_property.1 F).1
  have A' := (characterization_of_G_property.1 F').1
  have wf := κ.trivial_implication_to r N 𝔞
  obtain ⟨g₁, m₁, q₁⟩ := upper_triangular_forces_zero_column _ α _ _ hk (membership_transfer_via_coprime_data (L := 1) hk c (modular_set_mul_closed m' (inverse_in_level_set κ.p_gt_three m))) (a'.fr _ _ _ o').2.1
  obtain ⟨g₂, m₂, q₂⟩ := e.full_system_cond.property_downward _ _ a ha a' ha' _ _ _ _ _ _ o o'
  obtain ⟨g₃, m₃, q₃⟩ := additive_sieve_and_relation_foundation (ring_hom_map_sieve_and_relation_foundation (κ.congruence_pair_from_group_element local_ring_membership_result b).1 (r.φ₁ ^ N)) (congruence_preserved_under_twist (φ := r.φ₁) (κ.congruence_pair_from_group_element local_ring_membership_result b).2 N) ℂ
    (e.w.V.subtype.comp (ev.comp i))
  have m₄ : (k.map (ev.comp i)).map e.w.V.subtype ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := κ.group_membership_transfer_via_maximal_ideal local_ring_membership_result (map_weight_support_and_adic_conditions_3 A _) (map_weight_support_and_adic_conditions_3 A (e.ι.comp constantCoeff))
    (fun _ _ => (R.ev t ev v).2.2 _) (by
      obtain ⟨k₃, -, -, u, c₃, x₃, t₃, -⟩ := f
      obtain ⟨E₃, tolerance_epsilon, w₃⟩ := implies_existence_sieve_and_relation_foundation κ.p_gt_three t₃ m
      obtain ⟨g, entropy_bound_m, rfl⟩ := e.full_system_cond.property_downward _ _ a ha c₃ t₃.1 _ _ _ _ _ _ orthogonal_pair_l tolerance_epsilon
      exact κ.right_division_in_group j (group_map_ring_hom_preserves_membership e.K.subtype iterate_R_ge_two (fun _ _ => trivial) wf.2.1.1) ((lift_factorization_existence orthogonal_pair_l ((Matrix.mul_assoc _ _ _).trans
        (w₃.symm.trans w₀))).trans (degree_bound_smul _ _ _) ▸ mul_mem (group_map_ring_hom_preserves_membership e.K.subtype iterate_R_ge_two (fun _ _ => trivial) u) entropy_bound_m))
  obtain ⟨coefficient_inl, discriminant_coeff⟩ := κ.implies_conditions ha' R.pd n ty
  have h_closure_3 : (Y.map ev).map e.w.V.subtype ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := κ.group_membership_transfer_via_maximal_ideal local_ring_membership_result (map_weight_support_and_adic_conditions_3 coefficient_inl _) (map_weight_support_and_adic_conditions_3 one_weight_support_and_adic_conditions ev)
    (fun s s' => map_sub ev _ _ ▸ span_le_comap_of_mem ev (R.ev t ev v).1 (discriminant_coeff s s') : ∀ s s', ev (Y s s') - ev ((1 : sq_matrix _ _) s s') ∈ _)
    (by rw [Matrix.map_map, Matrix.map_one _ (by simp) (by simp)]; exact one_mem _)
  rw [q₁, show E' = g₂ * E from q₂, ← Matrix.mul_assoc, ← Matrix.smul_mul] at q
  have q := lift_factorization_existence o q
  simp only [Matrix.map_mul] at q
  rw [show (((exponent_q_P r.φ₁ 𝔞.G 𝔞.Γ N).map i).map ev).map e.w.V.subtype = _ from q₃, mul_smul_comm, smul_mul_assoc, mul_smul_comm, two_mul] at q
  have h_rank_mono := κ.group_membership_transfer_via_maximal_ideal local_ring_membership_result (map_weight_support_and_adic_conditions_3 (action_inverse_id A') (e.ι.comp constantCoeff)) (map_weight_support_and_adic_conditions_3 (action_inverse_id A') (ev.comp i)) (fun _ _ => congruent_symm (R.ev t ev v).2.2 _)
    (κ.left_division_in_group j m₃ (κ.left_division_in_group j m₄ (κ.right_division_in_group j h_closure_3 (smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)) q ▸ mul_mem m₁ m₂))))
  obtain ⟨φ, p_lifts_to_ring, A₀, B₀, G₁, fb, cm⟩ := G_property_under_ring_hom F' constantCoeff (local_ring_hom_commutes_with_constant_coeff r)
  have h_extra_bound_7 := group_map_ring_hom_preserves_membership e.W.subtype (κ.iterated_power_tower_bounded_height_finiteness (.id _)) (A' := e.W.toSubring) (fun w _ => w.2) (κ.right_division_in_group (.id _) (h := k'.map constantCoeff)
    (combine_tori _ (map_weight_support_and_adic_conditions_3 (action_inverse_id A') constantCoeff).1 h_rank_mono) (by rw [inv_map_ring_hom (bounded_det_F A'), nonsing_inv_mul _ (bounded_det_F A₀)]; exact one_mem _))
  have wf := Galois_action_preserves_structure b wf.2.2 N
  exact ⟨_, h_extra_bound_7, quotient_ker_map_first B₀ _, mul_mem wf.1 (seq_q_param_toM h_extra_bound_7), a', _, ⟨ha', ⟨W'.elim fun _ h => valuation_implies h.1, m'.1⟩, Q, eq_refl, m', W'⟩, φ, G₁, p_lifts_to_ring, fb,
    scalar_mul_sigma_identity wf.2.2 (constant_coeff_commutes_with_twist r _ N ▸ cm)⟩
theorem property_preserved_under_step (h : 𝔞.shift_le_x M P Q) {k} (m : k ∈ unit_approximation_set D p (3 * M ^ 2)) : 𝔞.shift_le_x M P (Q.mul_preservation k) :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', s, eq_respects_sieve_and_relation_foundation t k, κ.relation_preservation_under_twist w m⟩
variable (exs : prop_at_level_sieve_and_relation_foundation (rfl : level_15_uniform_property = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e) (f : period_domain_seminorm_axiom_bundle P 𝔞.h 𝔞.b) (m : P.a ∈ unit_approximation_set D p 3) (c : M.Coprime p)
include exs f m c
theorem existence_of_valid_Q_relation_factorization_and_transfer_2 : ∃ Q : triplet_structure e, Q.a ∈ unit_approximation_set D p 3 ∧ 𝔞.shift_le_x M P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.full_system_cond.cover _ _ (c.pow_left 2) (implies_sieve_and_relation_foundation f).1
  obtain ⟨x, -, rfl, -⟩ := κ.existence_of_decomposition_group_congruence_and_maximal_ideal f (κ.trivial_implication_to r N 𝔞).2.1 m c ha o
  obtain ⟨a', x', Q, s⟩ := exs r κ.embed_to_r_vector N 𝔞 P f m M c a ha x _ o
  exact ⟨Q, s.2.2.2.1, P, Q, a, a', x, x', eq_refl, eq_refl, s⟩
variable (m' : Q.a ∈ unit_approximation_set D p 3)
include m'
theorem teichmuller_downward (c' : d.Coprime p) (h : 𝔞.shift_le_x (M * d) P Q) {α α' θ} (k : multiplier_structure D D d α) (k' : multiplier_structure D D d α') (n : P'.a ∈ unit_approximation_set D p 3)
    (n' : Q'.a ∈ unit_approximation_set D p 3) (u : P'.y = transpose_2 α P.y ∧ P'.a = semiconj_map p α * P.a * θ ∧ P'.E * le_pow_base_bound α = P.E)
    (v : Q'.y = transpose_2 α' Q.y ∧ Q'.a = semiconj_map p α' * Q.a * θ ∧ Q'.E * le_pow_base_bound α' = Q.E) : 𝔞.shift_le_x M P' Q' := by
  have cp := c.pow_left 2
  obtain ⟨b, hb, z, E, o⟩ := e.full_system_cond.cover _ _ cp (e.extract_witness_from_existential_bounded_field_degree_framework _ _ _ k (implies_sieve_and_relation_foundation f).1)
  obtain ⟨b', hb', z', E', o'⟩ := e.full_system_cond.cover _ _ cp (e.extract_witness_from_existential_bounded_field_degree_framework _ _ _ k' (relation_implies_field_property h).1)
  obtain ⟨a, ha, x, η, g, _, w, -, s⟩ := image_set_under_morphism (L := 3 * (M * d) ^ 2) hb (by ring) cp c' k ((implies_sieve_and_relation_foundation f).1.elim fun _ h => h.1) o
  obtain ⟨a', ha', x', η', g', _, w', -, s'⟩ := image_set_under_morphism (L := 3 * (M * d) ^ 2) hb' (by ring) cp c' k' ((relation_implies_field_property h).1.elim fun _ h => h.1) o'
  obtain ⟨x, x', -, -, t⟩ := κ.lift_to_base_relation exs (c.mul_left c') f h m m' ha ha' w w'
  exact ⟨_, _, b, b', _, _, eq_refl, eq_refl, κ.relation_preservation_under_composition t hb hb' c' (mul_pow M d 2).symm.dvd k k' s s' n n' u v⟩
theorem property_downward_divisor {M₀} (l : M₀ ∣ M) (h : 𝔞.shift_le_x M P Q) : 𝔞.shift_le_x M₀ P Q := by
  obtain ⟨d, rfl⟩ := l
  have k : multiplier_structure D D d 1 := norm_one_is_unit (coprime_implies_positive_sieve_and_relation_foundation c.coprime_mul_left)
  exact κ.teichmuller_downward (θ := 1) exs f m c.coprime_mul_right m' c.coprime_mul_left h k k m m' trivial_identity_variant trivial_identity_variant
theorem property_implies_existential_decomposition (h : 𝔞.shift_le_x M P Q) : ∃ a a' x x', 𝔞.matrix_reduction_relation (L := 3 * M ^ 2) a a' x x' P Q := by
  obtain ⟨a, ha, x, E, o⟩ := e.full_system_cond.cover _ _ (c.pow_left 2) (implies_sieve_and_relation_foundation f).1
  obtain ⟨a', ha', x', E', o'⟩ := e.full_system_cond.cover _ _ (c.pow_left 2) (relation_implies_field_property h).1
  obtain ⟨x, x', -, -, t⟩ := κ.lift_to_base_relation exs c f h m m' ha ha' o o'
  exact ⟨a, a', x, x', t⟩
theorem scaled_entry_preserves_relation (h : 𝔞.shift_le_x M P Q) (n : Q'.a ∈ unit_approximation_set D p 3) (h' : 𝔞.shift_le_x M P Q') {γ} (u : γ ∈ D.tag_of 3) (y : Q'.y = transpose_2 (int_vec_to_rat γ) Q.y) :
    p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (int_vec_to_rat γ) * Q.a) Q'.a := by
  obtain ⟨a, a', x, x', s⟩ := κ.property_implies_existential_decomposition exs f m c m' h
  obtain ⟨_, o⟩ := (solution_pair_exists s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.full_system_cond.cover _ _ (c.pow_left 2) (relation_implies_field_property h').1
  obtain ⟨_, z, q, -, t⟩ := κ.lift_to_base_relation exs c f h' m n s.1 hb o o'
  obtain ⟨k, mk, t⟩ := κ.relation_eq_unconditional (c.pow_left 2) s (ring_hom_injective_via_comp q ▸ t)
  obtain ⟨δ, v, y', w, -⟩ := eq_from_gamma_data κ.p_gt_three t m' (modular_set_mul_closed n (membership_divisibility_monotone mk (dvd_mul_right _ _)))
  have := of_card_le_r κ.p_gt_three (relation_implies_field_property h).1 (mul_mem (inv_mem u) v) (by
    rw [character_mul_homomorphism, hom_composition_action, ← y', ← is_unit_inverse]; exact (inv_apply_apply_eq_id (unit_for u)).symm.trans (congrArg _ y.symm))
  rw [character_mul_homomorphism, ← is_unit_inverse] at this
  rw [coset_membership_ratio κ.p_gt_three (modular_set_mul_closed (gamma_map_in_sieve_and_relation_foundation u) m') n, right_inv_eq_right_inv (left_inv_2 (unit_for u)) this, ← w, triplet_structure.mul_preservation, ← mul_assoc, left_inverse_in_units_set κ.p_gt_three n.1, one_mul]
  exact membership_divisibility_monotone mk ((dvd_pow_self M two_ne_zero).mul_left 3)
omit c
theorem existence_of_index_matching (h : 𝔞.shift_le_x 1 P Q) (n : Q'.a ∈ unit_approximation_set D p 3) (h' : 𝔞.shift_le_x 1 P Q') : ∃ k ∈ unit_approximation_set D p 3, Eq Q (Q'.mul_preservation k) := by
  have c := Nat.coprime_one_left p
  obtain ⟨a, a', x, x', s⟩ := κ.property_implies_existential_decomposition exs f m c m' h
  obtain ⟨_, o⟩ := (solution_pair_exists s).1
  obtain ⟨b, hb, z, E', o'⟩ := e.full_system_cond.cover _ _ (c.pow_left 2) (relation_implies_field_property h').1
  obtain ⟨_, z, q, -, t⟩ := κ.lift_to_base_relation exs c f h' m n s.1 hb o o'
  obtain rfl := ring_hom_injective_via_comp q
  obtain ⟨k, mk, t⟩ := κ.relation_eq_unconditional (c.pow_left 2) s t
  exact ⟨k, membership_divisibility_monotone mk (dvd_mul_right _ _), t⟩
omit m'
theorem existence_of_valid_Q_relation_factorization_and_transfer_3 : ∃ Q : triplet_structure e, Q.a ∈ unit_approximation_set D p 3 ∧ ∀ M : ℕ, M.Coprime p → 𝔞.shift_le_x M P Q := by
  obtain ⟨Q, m', h⟩ := κ.existence_of_valid_Q_relation_factorization_and_transfer_2 exs f m (Nat.coprime_one_left p)
  have : ∀ M : ℕ, M.Coprime p → ∃ u ∈ unit_approximation_set D p 3, 𝔞.shift_le_x M P ⟨Q.y, u, Q.E⟩ := fun M c => by
    obtain ⟨Q', n, h'⟩ := κ.existence_of_valid_Q_relation_factorization_and_transfer_2 exs f m c
    obtain ⟨k, mk, t⟩ := κ.existence_of_index_matching exs f m n (κ.property_downward_divisor exs f m c n (one_dvd M) h') m' h
    exact ⟨_, modular_set_mul_closed m' mk, relation_respects_equality_substitution h' eq_refl t⟩
  choose! u mu hu using this
  have g1 : int_vec_to_rat (1 : gl_int D.n) = 1 := norm_one_integral_extension_automorphism
  obtain ⟨a, ha⟩ := K.ultralimit hasDerivAt_product_scaled u fun M M' _ c l => by
    have c₀ := c.coprime_dvd_left l
    simpa only [g1, map_preserves_one_p_adic_valuation_galois_2, one_mul] using κ.scaled_entry_preserves_relation exs f m c₀ (mu M c₀) (hu M c₀) (mu M' c)
      (κ.property_downward_divisor exs f m c (mu M' c) l (hu M' c)) (one_mem _) (by rw [g1, hom_identity_action])
  have i := inverse_in_level_set κ.p_gt_three m
  have n := modular_set_mul_closed (coprime_power_membership κ.p_gt_three (κ := a * P.a⁻¹) fun M c => by
    obtain ⟨_, _, _, _, -, -, -, -, _, _, _, _, -, -, -, -, _, _, -, ψ⟩ := κ.property_implies_existential_decomposition exs f m c (mu M c) (hu M c)
    obtain ⟨α, k, t⟩ := seminorm_nonvanishing (fun z => r.local_ring_lift_condition.2.2.1.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 z))) ψ
    exact ⟨α, k, equiv_iff_valuation.2 fun q => ((equiv_iff_valuation.1 t q).mono (norm_monotone_divisibility q ((dvd_pow_self M two_ne_zero).mul_left 3))).trans
      ((equiv_iff_valuation.1 (ha M (coprime_implies_positive_sieve_and_relation_foundation c) c) q).sandwich_mul_distrib (integral_zero_diff (norm_nonneg _)) (norm_nonneg _) (modular_set_implies_condition (mu M c)) (modular_set_implies_condition i)),
      membership_transfer_via_coprime_data k t (modular_set_mul_closed (mu M c) i)⟩) m
  rw [mul_assoc, left_inverse_in_units_set κ.p_gt_three m.1, mul_one] at n
  refine ⟨⟨Q.y, a, Q.E⟩, n, fun M c => ?_⟩
  have c' := (abs_le_one_cases κ.p_gt_three).mul_left (c.pow_left 2)
  have := κ.property_preserved_under_step (κ.property_downward_divisor exs f m c' (mu _ c') ((dvd_pow_self M two_ne_zero).mul_left 3) (hu _ c'))
    ((coset_membership_ratio κ.p_gt_three n (mu _ c')).1 (equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 (ha _ (coprime_implies_positive_sieve_and_relation_foundation c') c') q).symm))
  rwa [triplet_structure.mul_preservation, ← mul_assoc, right_inverse_in_units_set κ.p_gt_three (mu _ c').1, one_mul] at this
omit m
theorem tow (coherence_axiom_holds : prop_at_level_sieve_and_relation_foundation (rfl : strong_equivalence_and_integral_property = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e) (local_ring_membership_result : local_ring_group_membership_condition e) (combine_tori : valuation_subring e) (upper_triangular_forces_zero_column : frame_scalar_multiplication_property e) :
    (∃ Q, 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q) ∧ ∀ Q Q', 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q → 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q' → Eq Q Q' := by
  obtain ⟨P', t, m⟩ := exists_eq_with_a_in_set f
  have f' := eq_integer_lift t f
  have c := Nat.coprime_one_left p
  refine ⟨?_, fun Q Q' s s' => ?_⟩
  · obtain ⟨Q, n, h⟩ := κ.existence_of_valid_Q_relation_factorization_and_transfer_3 exs f' m
    obtain ⟨a, a', x, x', s⟩ := κ.property_implies_existential_decomposition exs f' m c n (h 1 c)
    exact ⟨Q, f, κ.transfer_property_via_morphism coherence_axiom_holds local_ring_membership_result combine_tori upper_triangular_forces_zero_column f' (a := a) (a' := a') s, fun M c => relation_respects_equality_substitution (h M c) (eq_symm_idempotent_eigenvalue_bounds t) eq_refl⟩
  obtain ⟨T, u, n⟩ := exists_eq_with_a_in_set s.2.1
  obtain ⟨T', u', n'⟩ := exists_eq_with_a_in_set s'.2.1
  obtain ⟨k, mk, v⟩ := κ.existence_of_index_matching exs f' m n (relation_respects_equality_substitution (s.2.2 1 c) t u) n' (relation_respects_equality_substitution (s'.2.2 1 c) t u')
  obtain ⟨γ, g, y, -, w⟩ := eq_from_gamma_data κ.p_gt_three v n (modular_set_mul_closed n' mk)
  exact eq_trans_idempotent_eigenvalue_bounds u (eq_trans_idempotent_eigenvalue_bounds (componentwise_eq_implies_eq (Q := T') g ⟨y, (prime_gt_three_implies_equal hasDerivAt_product_scaled κ.p_gt_three fun M l => κ.scaled_entry_preserves_relation exs f' m l.2.2 n (relation_respects_equality_substitution (s.2.2 M l.2.2) t u) n'
    (relation_respects_equality_substitution (s'.2.2 M l.2.2) t u') g y).symm, w⟩) (eq_symm_idempotent_eigenvalue_bounds u'))
omit f
theorem relation_preservation_under_theta (red : prop_at_level_sieve_and_relation_foundation (rfl : equivalence_relation_and_approximation = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e) (coherence_axiom_holds : prop_at_level_sieve_and_relation_foundation (rfl : strong_equivalence_and_integral_property = sieve_level_predicate (term_lkhxgh := _) (Sₜ := _) _) e) (gi : e.good_p_adic_elements ⊆ transfer_structure_congruence D p)
    (product_sum_eval : ∀ a ∈ transfer_structure_congruence D p, ∃ d α, Nat.Coprime d p ∧ multiplier_structure D D d α ∧ (semiconj_map p α)⁻¹ * a ∈ unit_approximation_set D p 3) (s : 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q) {θ} (u : θ ∈ e.good_p_adic_elements) :
    𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers (P.mul_preservation θ) (Q.mul_preservation θ) := ⟨κ.relation_preserved_under_theta red coherence_axiom_holds s.1 u, κ.relation_preserved_under_theta red coherence_axiom_holds s.2.1 u, fun M c => by
  obtain ⟨P', t, m⟩ := exists_eq_with_a_in_set s.1
  obtain ⟨Q', t', m'⟩ := exists_eq_with_a_in_set s.2.1
  obtain ⟨d, α, c₁, k, n⟩ := product_sum_eval _ (target_set_mul_closed m.1 (gi u))
  obtain ⟨d', α', c₂, k', n'⟩ := product_sum_eval _ (target_set_mul_closed m'.1 (gi u))
  rw [det_inv_eq_inv_det k] at n
  rw [det_inv_eq_inv_det k'] at n'
  have c₃ := c₁.mul_left c₂
  have l := relation_multiplicative_in_degree (inv_integral_extension_automorphism k) k'.1
  have l' := mul_comm d' d ▸ relation_multiplicative_in_degree (inv_integral_extension_automorphism k') k.1
  exact relation_respects_equality_substitution (κ.teichmuller_downward (P' := map_submodule_by_linear _ (P'.mul_preservation θ)) (Q' := map_submodule_by_linear _ (Q'.mul_preservation θ)) exs (eq_integer_lift t s.1) m c m' c₃ (relation_respects_equality_substitution (s.2.2 _ (c.mul_left c₃)) t t')
    l l' n n' ⟨rfl, (mul_assoc _ _ _).symm, scale_E_recovers_original l⟩ ⟨rfl, (mul_assoc _ _ _).symm, scale_E_recovers_original l'⟩)
    (eq_symm_idempotent_eigenvalue_bounds (eq_trans_idempotent_eigenvalue_bounds (eq_respects_sieve_and_relation_foundation t θ) (extend_characterization l c₃))) (eq_symm_idempotent_eigenvalue_bounds (eq_trans_idempotent_eigenvalue_bounds (eq_respects_sieve_and_relation_foundation t' θ) (extend_characterization l' c₃)))⟩
end good_point_structure_sieve_and_relation_foundation
theorem main_result_10_2 (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 10)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e => main_inductive_structure_p_adic_valuation_galois_2 e → good_point_structure_sieve_and_relation_foundation e) (exs : level_15_uniform_property) (coherence_axiom_holds : strong_equivalence_and_integral_property) (local_ring_membership_result : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) local_ring_group_membership_condition) (combine_tori : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) valuation_subring) (upper_triangular_forces_zero_column : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 7)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) frame_scalar_multiplication_property) : level_21_uniform_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.uniform_property_quantifier_p_adic_valuation_galois_2.up (
  (k.tower_le_prod (sieve_level_predicate.tower_le_prod exs (sieve_level_predicate.tower_le_prod coherence_axiom_holds (local_ring_membership_result.tower_le_prod (combine_tori.tower_le_prod upper_triangular_forces_zero_column))))).mono fun _ ⟨κ, a, b, c, d, g⟩ _ embed_to_r_vector _ _ _ f => (κ embed_to_r_vector).tow a f b c d g)
theorem main_result_10_with_group (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 10)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e => main_inductive_structure_p_adic_valuation_galois_2 e → good_point_structure_sieve_and_relation_foundation e) (exs : level_15_uniform_property) (red : equivalence_relation_and_approximation) (coherence_axiom_holds : strong_equivalence_and_integral_property) (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) : galois_action_compatibility := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.uniform_property_quantifier_p_adic_valuation_galois_2.up (
  (k.tower_le_prod (sieve_level_predicate.tower_le_prod exs (sieve_level_predicate.tower_le_prod red (sieve_level_predicate.tower_le_prod coherence_axiom_holds (sieve_bound_disc_30k grp))))).mono fun _ ⟨κ, a, b, c, _, g⟩ _ embed_to_r_vector _ _ _ _ s =>
    ⟨fun _ => (κ embed_to_r_vector).relation_preservation_under_theta a b c g.2.1 (fun a h => (g.2.2.1 a h).2) s, fun _ => existence_of_conjugate_element (κ embed_to_r_vector).tohensel_lift_structure c s⟩)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
