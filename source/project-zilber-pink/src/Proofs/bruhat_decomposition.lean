import Proofs.reflection_map_properties
import Proofs.vanishing_submodule_stabilizer
import Proofs.frobenius_stabilizing_elements
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : lie_algebra_basis_structure l} {Ψ : Set (Fin l → ℤ)} {g g' u : sq_matrix n R}

def eval_grid_pair (w : integer_vector_equiv l) : commutant_of_J l := w.toAddMonoidHom.toIntLinearMap
variable (H R Λ) in
def cross_ratio_def : Submonoid (sq_matrix n R) where
  carrier := {g | g ∈ G H Λ ⊤ ∧ ∃ w, spanning_communicator_condition H w g ∧ eval_grid_pair w ∈ transform_submonoid H Λ}
  one_mem' := ⟨one_mem _, _, differential_order.torus_weight_shifted_refl (one_mem (T H ⊤)), one_mem (transform_submonoid H Λ)⟩
  mul_mem' := fun ⟨a, _, b, c⟩ ⟨d, _, e, f⟩ => ⟨mul_mem a d, _, b.mul e, mul_mem c f⟩
theorem torus_le_submonoid : T H ⊤ ≤ cross_ratio_def H R Λ := fun _ h => ⟨torus_in_group_G h, _, differential_order.torus_weight_shifted_refl h, one_mem (transform_submonoid H Λ)⟩
theorem root_element_product_in_group (c : weight_pair_condition H i j m ν) (h : H.wt i ∈ Λ) (a b : R) : x H i a * x H j b * x H i a ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (root_elem_in_group_G c.hi_expand h trivial) (root_elem_in_group_G c.weight_at_j_nonzero (c.neg_2 ▸ neg_mem h) trivial)) (root_elem_in_group_G c.hi_expand h trivial)
theorem unit_separated_ring.linear_map_lift_to_group_element (γ : unit_separated_ring H R) {ω} (h : ω ∈ transform_submonoid H Λ) : ∃ s ∈ G H Λ (⊤ : Subring R), ∃ w, spanning_communicator_condition H w s ∧ eval_grid_pair w = ω := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨1, one_mem _, _, differential_order.torus_weight_shifted_refl (one_mem (T H ⊤)), rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, s1, w, s2, rfl⟩ := ha
    obtain ⟨t, t1, v, t2, rfl⟩ := hb
    exact ⟨_, mul_mem s1 t1, _, s2.mul t2, rfl⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    obtain ⟨p, hp, up⟩ := γ.unit_factor_of_two (γ.matrix_block_embedding c)
    obtain ⟨q, hq⟩ := up.exists_right_inv
    exact ⟨_, root_element_product_in_group c h q (-1), _, differential_order.quadratic_form_identity_root_group_frobenius γ.tohypothesis_structure_nonzero_weights c hp (by rw [hq, one_mul]), rfl⟩
theorem unit_separated_ring.bruhat_decomposition_gauss {k : Type} [Field k] {g : sq_matrix n k} (γ : unit_separated_ring H k) (hμ : PerfectoidData H Λ μ) (hν : PerfectoidData H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ s ∈ cross_ratio_def H k Λ, ∃ u' ∈ p_adic_field_data H Λ ⊤ ν, g = u * s * u' := by
  have := differential_order.diophantine_union γ.tohypothesis_structure_nonzero_weights γ.constant_direction_field (Z := {z | ∃ s ∈ cross_ratio_def H k Λ, ∃ u' ∈ p_adic_field_data H Λ ⊤ ν, z = s * u'}) ?_ hμ
    ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, mul_mem (torus_le_submonoid (differential_order.diagonal_in_full_torus t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi matrix_right_inverse e a _ ⟨s, s0, u, hu, rfl⟩
  obtain ⟨s1, w, s2, -⟩ := id s0
  obtain ⟨i', c, e1, p1, p2, two_pow_le_ack_three⟩ := s2.pass γ.tohypothesis_structure_nonzero_weights s1 hi matrix_right_inverse
  obtain ⟨j', d, e2, q_bracket_bound, pm_identity, ev_negation_identity⟩ := s2.pass γ.tohypothesis_structure_nonzero_weights s1 (differential_order.wt_sum_zero_ne_zero e hi) (differential_order.wt_sum_zero_mem_of_mem e matrix_right_inverse)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν
  · exact ⟨0, _, ⟨s, s0, _, mul_mem (differential_order.x_mem_G_prime p2 f (a := c * a) trivial) hu, rfl⟩, by rw [x_at_zero_is_one, one_mul, ← mul_assoc, two_pow_le_ack_three, mul_assoc]⟩
  by_cases a0 : a = 0
  · exact ⟨0, _, ⟨s, s0, u, hu, rfl⟩, by rw [a0, x_at_zero_is_one, x_at_zero_is_one]⟩
  obtain ⟨m, η, o⟩ := γ.constant_direction_field.matrix_block_embedding (differential_order.wt_sum_zero_ne_zero e hi) ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := γ.unit_factor_of_two (γ.matrix_block_embedding o)
  refine ⟨(p * a)⁻¹, _, ⟨_, mul_mem (⟨root_element_product_in_group o (differential_order.wt_sum_zero_mem_of_mem e matrix_right_inverse) (-(p * a)⁻¹) a, _, differential_order.quadratic_form_identity_root_group_frobenius γ.tohypothesis_structure_nonzero_weights o hp
    (by have := up.ne_zero; field_simp), generator_membership o (differential_order.wt_sum_zero_mem_of_mem e matrix_right_inverse)⟩ : _ ∈ cross_ratio_def H k Λ) s0, _, mul_mem (differential_order.x_mem_G_prime pm_identity
      (by have := hν i' p1 p2; rw [differential_order.weight_dot_product_negation e']; omega) (a := d * (p * a)⁻¹) trivial) hu, rfl⟩, ?_⟩
  rw [mul_assoc _ s, ← mul_assoc s (x H j' _), ← ev_negation_identity]
  simp only [← mul_assoc, γ.x_function_additive_in_second_arg o.hi_expand, add_neg_cancel, x_at_zero_is_one, one_mul]
  rw [mul_assoc (x H i a) (x H j _), γ.x_function_additive_in_second_arg o.hi_expand, neg_add_cancel, x_at_zero_is_one, mul_one]

section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
theorem map_matrix_preserves_group (h : g ∈ G H Λ ⊤) : φ.mapMatrix g ∈ G H Λ ⊤ :=
  (sup_le (t_upper_bound fun ν u _ _ => Submonoid.mem_comap.2 (phi_map_matrix_commutes φ ν u ▸ torus_in_group_G (unit_action_in_T ν trivial trivial)))
    (upper_monotone_in_level fun i a b c _ => Submonoid.mem_comap.2 (map_x_component φ h2 i c ▸ root_elem_in_group_G a b trivial)) : _ ≤ (G H Λ ⊤).comap φ.mapMatrix) h
variable (s : Function.Surjective φ)
include s
theorem unipotent_le_image_under_map : U H ⊤ Ψ ≤ (U H ⊤ Ψ).map φ.mapMatrix := upper_monotone_in_level fun i a b c _ => by
  obtain ⟨c, rfl⟩ := s c; exact ⟨_, root_elem_in_unipotent a b trivial, map_x_component φ h2 i c⟩
omit h2 in
theorem torus_le_image_under_local_hom [IsLocalHom φ] : T H ⊤ ≤ (T H ⊤).map φ.mapMatrix := t_upper_bound fun ν u _ _ => by
  obtain ⟨a, ha⟩ := s u
  obtain ⟨v, rfl⟩ := isUnit_of_map_unit φ a (ha ▸ u.isUnit)
  exact ⟨_, unit_action_in_T ν (u := v) trivial trivial, (phi_map_matrix_commutes φ ν v).trans (congrArg _ (Units.ext ha))⟩
theorem G_over_A_lifts_to_top [IsLocalHom φ] : G H Λ ⊤ ≤ (G H Λ ⊤).map φ.mapMatrix :=
  sup_le ((torus_le_image_under_local_hom φ s).trans (Submonoid.monotone_map torus_in_group_G)) ((unipotent_le_image_under_map φ h2 s).trans (Submonoid.monotone_map U_le_G))
end
theorem Std.refine (σ : Std H) (ν) : ∃ ρ, (∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0) ∧ (∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) ∧
    ∀ a, 0 < H.wt a ⬝ᵥ -ρ → 0 ≤ H.wt a ⬝ᵥ -ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => |H.wt a ⬝ᵥ 1|
  have k : ∀ a, (H.wt a ⬝ᵥ ν < 0 → H.wt a ⬝ᵥ ((M + 1) • ν + 1) < 0) ∧ (0 < H.wt a ⬝ᵥ ν → 0 < H.wt a ⬝ᵥ ((M + 1) • ν + 1)) := fun a => by
    have := abs_le.1 (hM a)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
  refine ⟨(M + 1) • ν + 1, fun a b c => ?_, fun a b => by have := k a; omega, fun a => by
    have := k a; rw [dotProduct_neg, dotProduct_neg]; omega⟩
  have z : H.wt a ⬝ᵥ ν = 0 := by have := k a; omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at c
  exact differential_order.all_ones_satisfies_weight_condition (Λ := ⊤) σ a b trivial c
section
variable (γ : hypothesis_structure_nonzero_weights H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
theorem hypothesis_structure_nonzero_weights.p_adic_norm_formula (h : g ∈ G H Λ' ⊤) (h' : g' ∈ G H Λ' ⊤) (e : g * g' = 1) (hu : u ∈ p_adic_field_data H Λ ⊤ μ) : g * u * g' ∈ p_adic_field_data H Λ ⊤ μ := by
  have k : ∀ v ∈ Λ', ∀ w ∈ tower_10_pow_100 Λ μ 0, v + w ∈ tower_10_pow_100 Λ μ 0 := fun v a w b =>
    ⟨add_mem (z v a).1 b.1, by rw [add_dotProduct, (z v a).2, zero_add]; exact b.2⟩
  refine γ.up_positive_definite_criterion.2 ⟨((γ.group_G_le_weight_submonoid h).1.mul (γ.up_positive_definite_criterion.1 hu).1).mul (γ.group_G_le_weight_submonoid h').1, ?_⟩
  rw [← e, ← sub_mul, ← mul_sub_one]
  exact weight_support_mul (weight_support_mul (γ.group_G_le_weight_submonoid h).2 (γ.up_positive_definite_criterion.1 hu).2 k) (γ.group_G_le_weight_submonoid h').2 fun v a w b => add_comm w v ▸ k w b v a
def hypothesis_structure_nonzero_weights.matrix_entrywise_polynomial_growth_bound : Submonoid (sq_matrix n R) where
  carrier := {g | ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ m ∈ G H Λ' ⊤, g = u * m}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, (one_mul _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, a, m, b, rfl⟩ ⟨v, c, t, d, rfl⟩
    obtain ⟨m', m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := γ.G_has_inverses b
    exact ⟨_, mul_mem a (γ.p_adic_norm_formula z b m1 double_poly_map c), _, mul_mem b d, by simp only [mul_assoc, ← mul_assoc m', ad_J_is_idempotent_cubed, one_mul]⟩
theorem hypothesis_structure_nonzero_weights.reverse_factorization_in_submonoid (h : g ∈ γ.matrix_entrywise_polynomial_growth_bound z) : ∃ m ∈ G H Λ' ⊤, ∃ u ∈ p_adic_field_data H Λ ⊤ μ, g = m * u := by
  obtain ⟨u, a, m, b, rfl⟩ := h
  obtain ⟨m', m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := γ.G_has_inverses b
  exact ⟨m, b, _, γ.p_adic_norm_formula z m1 b ad_J_is_idempotent_cubed a, by rw [← mul_assoc, ← mul_assoc, double_poly_map, one_mul]⟩
theorem hypothesis_structure_nonzero_weights.group_embeds_in_submonoid (h : g ∈ G H Λ' ⊤) : g ∈ γ.matrix_entrywise_polynomial_growth_bound z := ⟨1, one_mem _, g, h, (one_mul _).symm⟩
theorem hypothesis_structure_nonzero_weights.weight_bound_under_orthogonality (z' : ∀ v ∈ Λ, v ⬝ᵥ μ = 0 → v ∈ Λ') (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ μ) : p_adic_field_data H Λ ⊤ ρ ≤ γ.matrix_entrywise_polynomial_growth_bound z :=
  upper_monotone_in_level fun i a b _ _ => (r i b.2).eq_or_lt.elim (fun e => γ.group_embeds_in_submonoid z (root_elem_in_group_G a (z' _ b.1 e.symm) trivial))
    fun e => ⟨_, differential_order.x_mem_G_prime b.1 e trivial, 1, one_mem _, (mul_one _).symm⟩
end

variable (γ : unit_separated_ring H R) (δ : graded_hopf_algebra_structure H R)
include γ δ
theorem unit_separated_ring.div_nat_map {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (hs : g ∈ approx_condition_A H R Λ) (hs' : g' ∈ approx_condition_A H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ (-ρ), ∃ t ∈ T H ⊤, ∃ u' ∈ p_adic_field_data H Λ ⊤ ρ, g = u * t * u' :=
  let ⟨u, a, u', b, m, c, d, f⟩ := γ.gamma_component_divisibility φ r hm e hs hs' h1
  ⟨u, a, m, δ.tor c.2 c.1.exists_right_inv.choose_spec f fun _ => trivial, u', b, d⟩
theorem unit_separated_ring.lift {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (s : Function.Surjective φ)
    (hm : parabolic_automorphism_structure H.L g) (e : g * g' = 1) (hs : g ∈ approx_condition_A H R Λ) (hs' : g' ∈ approx_condition_A H R Λ) (h1 : φ.mapMatrix g ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := G_over_A_lifts_to_top φ γ.two s h1
  obtain ⟨k', unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := γ.G_has_inverses matrix_right_inverse
  obtain ⟨u, a, t, b, u', c, d⟩ := γ.div_nat_map δ φ (fun a b => differential_order.all_ones_satisfies_weight_condition (Λ := ⊤) γ.constant_direction_field a b trivial) (hm.mul (γ.group_G_le_weight_submonoid unit_shift_lemma).1) (differential_order.product_of_inverses e K_difference_in_span)
    (weight_support_mul hs (γ.group_G_le_weight_submonoid unit_shift_lemma).2 (differential_order.cone_closed_under_addition_root_group_frobenius Λ)) (weight_support_mul (γ.group_G_le_weight_submonoid matrix_right_inverse).2 hs' (differential_order.cone_closed_under_addition_root_group_frobenius Λ)) (by rw [map_mul, ← matrix_left_inverse, ← map_mul, pair_four_eq_neg_2, map_one])
  rw [← mul_one g, ← K_difference_in_span, ← mul_assoc, d]
  exact mul_mem (mul_mem (mul_mem (mem_G_of_mem_G_prime a) (torus_in_group_G b)) (mem_G_of_mem_G_prime c)) matrix_right_inverse
theorem unit_separated_ring.bound_uniform {w} (hg : g ∈ G H Λ ⊤) (h : spanning_communicator_condition H w g) (hw : eval_grid_pair w ∈ transform_submonoid H Λ') : g ∈ G H Λ' ⊤ := by
  obtain ⟨s, s1, w', s2, cancellation_mod_three⟩ := γ.linear_map_lift_to_group_element hw
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun cancellation_mod_three)
  obtain ⟨t, ht, rfl⟩ := δ.ratio_in_torus (γ.map (Subring.topEquiv (R := R)).symm.toRingHom).two (G_monotone_in_Lambda le_top hg) (G_monotone_in_Lambda le_top s1) h s2
  exact mul_mem s1 (torus_in_group_G ht)
theorem unit_separated_ring.at_2 [IsLocalRing R] (hg : g ∈ G H Λ ⊤) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ p_adic_field_data H Λ ⊤ (-ν), ∃ u' ∈ p_adic_field_data H Λ ⊤ ν, ∃ m ∈ G H (weight_ker_subgroup Λ ν) ⊤, g = u * m * u' := by
  obtain ⟨ρ, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := γ.constant_direction_field.refine ν
  have r : PerfectoidData H Λ ρ := fun a b _ => r1 a b
  let φ := IsLocalRing.residue R
  have sj : Function.Surjective φ := IsLocalRing.residue_surjective
  have γ' := γ.map φ
  obtain ⟨u, u1, s, ⟨s1, w, s2, cancellation_mod_three⟩, v, v1, e⟩ := γ'.bruhat_decomposition_gauss r.neg_2 r (map_matrix_preserves_group φ γ.two hg)
  have l := hl.map φ
  rw [lead_map_commutes, e, lead_mul_of_cone_membership (Or.inr (nonneg_stabilizer_decomposition (γ'.unipotent_le_weight_submonoid (fun a _ b => r2 a b.2) v1).2).2),
    lead_mul_of_cone_membership (Or.inl (nonneg_stabilizer_decomposition (γ'.unipotent_le_weight_submonoid (fun a _ b => minimum_exponential_sum_implies_zero_derivative a b.2) u1).2).1)] at l
  have d : ∀ v, transcendence_setup_transcendence_approximation_main H ρ Λ v → 0 ≤ v ⬝ᵥ ν := by rintro _ ⟨⟨a, rfl⟩, -, b⟩; exact r2 a b
  obtain ⟨s, existence_bound_nat_param, rfl⟩ := G_over_A_lifts_to_top φ γ.two sj (γ'.bound_uniform (δ.map φ) s1 s2 (γ.constant_direction_field.omega_preserves_nonneg_dot_product r d cancellation_mod_three (by
    rintro _ ⟨⟨b, rfl⟩, -, f⟩
    exact by_contra fun t => (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left l)).ne_zero
      (det_eq_zero_of_column_eq_zero ⟨b, r2 b f⟩ fun a => s2 a b fun q => t (a.2.trans_eq (congrArg (· ⬝ᵥ ν) q))))))
  replace u1 := unipotent_le_image_under_map φ γ.two sj u1
  replace v1 := unipotent_le_image_under_map φ γ.two sj v1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨u', double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := γ.G_has_inverses (mem_G_of_mem_G_prime u1)
  obtain ⟨t, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := γ.G_has_inverses (mul_mem (G_monotone_in_Lambda inf_le_left existence_bound_nat_param) (mem_G_of_mem_G_prime v1))
  have g1 := mul_mem (mul_mem double_submodule_via_product hg) t2
  obtain ⟨g', g2, eta2_over_eta3_cubed, -⟩ := γ.G_has_inverses g1
  obtain ⟨a, a1, b, bound_iterated, c, c1, f⟩ := γ.div_nat_map δ φ r1 (γ.group_G_le_weight_submonoid g1).1 eta2_over_eta3_cubed (γ.group_G_le_weight_submonoid g1).2 (γ.group_G_le_weight_submonoid g2).2 (by
    rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [mul_assoc u, ← mul_assoc u', u4, one_mul, sum_bounded_by_next_growth, map_one])
  have z : ∀ v ∈ weight_ker_subgroup Λ ν, v ∈ Λ ∧ v ⬝ᵥ ν = 0 := fun _ a => a
  have z' : ∀ v ∈ weight_ker_subgroup Λ ν, v ∈ Λ ∧ v ⬝ᵥ -ν = 0 := fun v a => by simpa using z v a
  have p := γ.weight_bound_under_orthogonality z (fun _ a b => ⟨a, b⟩) r2
  obtain ⟨y, one_le_y_x, m, m1, y2⟩ := γ.weight_bound_under_orthogonality z' (fun _ a b => ⟨a, neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans b)⟩) minimum_exponential_sum_implies_zero_derivative (mul_mem u1 a1)
  obtain ⟨m', double_poly_map, y', h_zero_set_cover, def_delta_weighted_term⟩ := γ.reverse_factorization_in_submonoid z (mul_mem (mul_mem (γ.group_embeds_in_submonoid z (mul_mem m1 (torus_in_group_G bound_iterated))) (p c1)) (mul_mem (γ.group_embeds_in_submonoid z existence_bound_nat_param) (p v1)))
  refine ⟨y, one_le_y_x, y', h_zero_set_cover, m', double_poly_map, ?_⟩
  rw [mul_assoc, ← def_delta_weighted_term, ← mul_assoc, ← mul_assoc y, ← mul_assoc y, ← y2, mul_assoc u, mul_assoc u, ← f, mul_assoc, mul_assoc, opaque_implication_3, mul_one,
    ← mul_assoc, triple_product_of_t_minus_one_is_zero, one_mul]
omit γ δ
theorem Std.parameterized_level_map (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → unit_separated_ring H R ∧ graded_hopf_algebra_structure H R :=
  let ⟨c, a, _, b⟩ := σ.H_satisfies_conditions; let ⟨d, e⟩ := differential_order.graded_hopp_exists_for_large_factorial σ
  ⟨c + d, by omega, fun c' f R _ u => ⟨b c' (by omega) R u, e c' (by omega) R u⟩⟩
theorem norm_growth_bounds : prime_field_extension := fun n l H σ => by
  obtain ⟨c, c0, c1⟩ := σ.parameterized_level_map
  refine ⟨c, c0, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.tower_one_lower_bound h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.lead_is_unit_of_unipotent_times_block_diagonal a b c.1 e⟩, fun _ => γ.at_2 δ⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition
