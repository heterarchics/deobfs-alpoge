module
public import Proofs.field_encoding_injectivity
public import Proofs.measure_lift_carry_bounds
public import Proofs.labeling_bad_fraction
public import Proofs.basis_encoding_decoding
public import Proofs.field_inequality_bounds
public import Proofs.zmod_encode_decode

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def quotient_and_exponent_map (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : uniform_ball D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (inv_apply_2 b x), quotient_by_omega Ω x)

theorem lattice_point_counting_bound_field_valuation_galois {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : field_good_constant b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (eval_le : 𝔫 ≠ ⊥) (h_ideal_le_span : 𝔫 ≤ Ideal.span {π}) {auxiliary_structure_analytic_functions_and_graded_rings : ℝ}
    (h_integrally_closed : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ auxiliary_structure_analytic_functions_and_graded_rings) (h_one_le_aux : 1 ≤ auxiliary_structure_analytic_functions_and_graded_rings) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (inv_pos_r : NumberField.house ((π : L)⁻¹) ≤ R) {Ω : ℕ} (sym_implies : 1 ≤ Ω)
    {q is_clearable_by_scaling : ℕ} [NeZero q] [NeZero is_clearable_by_scaling] {X'' : saturation_set → uniform_ball D q} {Y₀ : saturation_set → uniform_ball D is_clearable_by_scaling} (hU : proper_analytic_action_data (pair_height_add X'' Y₀)) :
    let X : saturation_set → uniform_ball D q := fun ω => X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω))
    let τ₀ : ℝ := 10 * c ^ 5 * (R * is_clearable_by_scaling / q + R * ((Ω : ℝ) + auxiliary_structure_analytic_functions_and_graded_rings) / is_clearable_by_scaling + auxiliary_structure_analytic_functions_and_graded_rings / Ω)
    ∃ (C : saturation_set → ℕ) (Y' : saturation_set → uniform_ball D is_clearable_by_scaling), measurable_wrt C (pair_height_add X'' Y₀) ∧ Indep C X'' ∧ measurable_wrt Y' (pair_height_add X Y₀) ∧
      measurable_wrt Y₀ (pair_height_add X Y') ∧ proper_analytic_action_data (pair_height_add X Y') ∧
      ∃ (f : uniform_ball D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × uniform_ball D is_clearable_by_scaling)
        (g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × uniform_ball D is_clearable_by_scaling → uniform_ball D q × ℕ),
        probability_x (fun ω => f (X'' ω, C ω) ≠ (quotient_and_exponent_map b 𝔫 Ω (X ω), Y' ω)) ≤ τ₀ ∧
        probability_x (fun ω => g (quotient_and_exponent_map b 𝔫 Ω (X ω), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  classical
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  have proj_complement_in_span : (π : L) ≠ 0 := (NumberField.RingOfIntegers.coe_ne_zero_iff).2 hπ
  have hR1 : 1 ≤ R :=
    le_trans (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe π) proj_complement_in_span) hR
  have zero_character_bounded_denominator : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have scaling_nonzero : 0 < is_clearable_by_scaling := Nat.pos_of_ne_zero (NeZero.ne is_clearable_by_scaling)
  have h_indep_gen : Indep X'' Y₀ := (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).2.2
  have upper_unipotent_witness : proper_analytic_action_data X'' := (indep_pair_iff_probabilistic_independence_bounds_3.1 hU).1
  let e1 : uniform_ball D q × uniform_ball D is_clearable_by_scaling ≃ uniform_ball D q × uniform_ball D is_clearable_by_scaling :=
    { toFun := fun p => (p.1 - basis_repr_to_zmod b q (π * inv_apply_2 b p.2), p.2)
      invFun := fun p => (p.1 + basis_repr_to_zmod b q (π * inv_apply_2 b p.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h_proper_analytic_22 : proper_analytic_action_data (pair_height_add X Y₀) := hU.comp (equiv_is_measurable e1)
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℕ, c * auxiliary_structure_analytic_functions_and_graded_rings ≤ t ∧ (t : ℝ) < c * auxiliary_structure_analytic_functions_and_graded_rings + 1 :=
    ⟨⌈c * auxiliary_structure_analytic_functions_and_graded_rings⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by nlinarith)⟩
  by_cases h_card_eq_5 : 2 * t < Ω
  swap
  · have h1 : (1 : ℝ) ≤ τ₀ :=
      encoding_decoding_and_field_inequality.field_inequality_lower_bound hc1 (by linarith) h_one_le_aux ht' sym_implies (by omega) zero_character_bounded_denominator scaling_nonzero
    exact ⟨fun _ => 0, Y₀, fun _ _ _ => rfl,
      h_indep_gen.symm.mono (fun _ _ _ => rfl) (independent_family_measure.Z_independent_of_itself X''),
      independent_family_measure.Z_satisfies_property_with_shift _ _, independent_family_measure.Z_satisfies_property_with_shift _ _, h_proper_analytic_22, fun _ => 0, fun _ => 0,
      (independent_family_measure.probability_at_most_one _).trans h1, (independent_family_measure.probability_at_most_one _).trans h1⟩
  obtain ⟨rep, hrep, h_measurable_rep_4⟩ := hb.tov_nonempty eval_le
  have h_basis_repr_bound : ∀ r, basis_repr_max_nat_abs b (rep r) ≤ t := by
    intro r
    have h1 : (basis_repr_max_nat_abs b (rep r) : ℝ) ≤ t :=
      (h_measurable_rep_4 r).trans ((mul_le_mul_of_nonneg_left h_integrally_closed (by linarith)).trans ht)
    exact_mod_cast h1
  have h_card_eq_3 : (Fintype.card (uniform_ball D is_clearable_by_scaling) : ℝ) = (is_clearable_by_scaling : ℝ) ^ Fintype.card D := by
    simp [uniform_ball, Fintype.card_fun, ZMod.card]
  have h_approx_6 : ∀ x : uniform_ball D q, ∃ (H : uniform_ball D is_clearable_by_scaling → ℕ) (I : (D → ℤ) × (𝓞 L ⧸ 𝔫) → ℕ)
      (J : ℕ → (D → ℤ) × (𝓞 L ⧸ 𝔫)),
      (∃ e : uniform_ball D is_clearable_by_scaling ≃ Fin (Fintype.card (uniform_ball D is_clearable_by_scaling)),
        ∀ y, H y = (e y : ℕ) / ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊) ∧
      (((Finset.univ.filter fun y => ¬ (encoding_decoding_and_field_inequality.approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x (encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω x y) ∧
          J (H y) = encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω x y ∧ I (encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω x y) = H y)).card : ℕ) : ℝ) ≤
        (2 * c ^ 4 * R * (Ω + t + 1) / is_clearable_by_scaling +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (uniform_ball D is_clearable_by_scaling) := by
    intro x
    have hg := encoding_decoding_and_field_inequality.approximation_existence_encoding_decoding_and_field_inequality hb hπ eval_le h_ideal_le_span h_integrally_closed h_one_le_aux hR inv_pos_r ht h_card_eq_5 (is_clearable_by_scaling := is_clearable_by_scaling) x
    dsimp only at hg
    obtain ⟨hs1, hsa, last_component_5, ht_result⟩ := hg
    exact labeling_existence_with_bad_fraction (encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω x) (encoding_decoding_and_field_inequality.approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x) hs1 hsa last_component_5
      (by rw [h_card_eq_3]; exact ht_result)
  choose H I J h_nonneg_16 nonzero_on_nonempty using h_approx_6
  choose E hE using h_nonneg_16
  let g_inverse_lipschitz : uniform_ball D q × uniform_ball D is_clearable_by_scaling ≃ uniform_ball D q × uniform_ball D is_clearable_by_scaling :=
    { toFun := fun p => (p.1, p.2 + basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.decode_element b 𝔫 rep Ω π p.1))
      invFun := fun p => (p.1, p.2 - basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.decode_element b 𝔫 rep Ω π p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let Φ : uniform_ball D q × uniform_ball D is_clearable_by_scaling ≃ uniform_ball D q × Fin (Fintype.card (uniform_ball D is_clearable_by_scaling)) :=
    { toFun := fun p => (p.1, E p.1 p.2)
      invFun := fun p => (p.1, (E p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let C : saturation_set → ℕ := fun ω => H (X'' ω) (Y₀ ω)
  let Y' : saturation_set → uniform_ball D is_clearable_by_scaling := fun ω => Y₀ ω + basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.decode_element b 𝔫 rep Ω π (X ω))
  have hW : probability_x (fun ω => inv_apply_2 b (X ω) ≠ encoding_decoding_and_field_inequality.basis_linear_combination_diff b π (X'' ω) (Y₀ ω)) ≤
      Fintype.card D * ⌊c ^ 3 * R * is_clearable_by_scaling⌋₊ / q := by
    have hind : Indep X'' (fun ω => -(π * inv_apply_2 b (Y₀ ω))) :=
      h_indep_gen.mono (independent_family_measure.Z_independent_of_itself X'') (fun ω ω' h => by
        have h' : Y₀ ω = Y₀ ω' := h
        show -(π * inv_apply_2 b (Y₀ ω)) = -(π * inv_apply_2 b (Y₀ ω'))
        rw [h'])
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have hB : ∀ ω, basis_repr_max_nat_abs b (-(π * inv_apply_2 b (Y₀ ω))) ≤ ⌊c ^ 3 * R * is_clearable_by_scaling⌋₊ := by
      intro ω
      apply Nat.le_floor
      have hneg : basis_repr_max_nat_abs b (-(π * inv_apply_2 b (Y₀ ω))) = basis_repr_max_nat_abs b (π * inv_apply_2 b (Y₀ ω)) := by
        simp [basis_repr_max_nat_abs]
      rw [hneg]
      have h1 := hb.field_height_mul_le_c3_house_height π (inv_apply_2 b (Y₀ ω))
      have h2 : (basis_repr_max_nat_abs b (inv_apply_2 b (Y₀ ω)) : ℝ) ≤ is_clearable_by_scaling := by exact_mod_cast (field_repr_coeff_lt_q b (Y₀ ω)).le
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR hc3) h2 (Nat.cast_nonneg _)
        (mul_nonneg hc3 (by linarith)))
    refine le_trans (zmod_encode_decode.outer_measure_monotone_zmod_encode_decode ?_) (lift_carry_failure_bound b upper_unipotent_witness hind hB)
    intro ω hω heq
    apply hω
    have hX : X ω = add_basis_repr_to_zmod b (X'' ω) (-(π * inv_apply_2 b (Y₀ ω))) := by
      show X'' ω - basis_repr_to_zmod b q (π * inv_apply_2 b (Y₀ ω)) = X'' ω + basis_repr_to_zmod b q (-(π * inv_apply_2 b (Y₀ ω)))
      rw [← encode_hom_coe_apply, ← encode_hom_coe_apply, map_neg, sub_eq_add_neg]
    rw [hX, heq]
    simp [encoding_decoding_and_field_inequality.basis_linear_combination_diff, sub_eq_add_neg]
  have hF : probability_x (fun ω => ¬ (encoding_decoding_and_field_inequality.approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t (X'' ω) (encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω (X'' ω) (Y₀ ω)) ∧
      J (X'' ω) (H (X'' ω) (Y₀ ω)) = encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω (X'' ω) (Y₀ ω) ∧
      I (X'' ω) (encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω (X'' ω) (Y₀ ω)) = H (X'' ω) (Y₀ ω))) ≤
      2 * c ^ 4 * R * (Ω + t + 1) / is_clearable_by_scaling +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫)) := by
    let P : uniform_ball D q × uniform_ball D is_clearable_by_scaling → Prop := fun p =>
      ¬ (encoding_decoding_and_field_inequality.approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t p.1 (encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω p.1 p.2) ∧
        J p.1 (H p.1 p.2) = encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω p.1 p.2 ∧
        I p.1 (encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω p.1 p.2) = H p.1 p.2)
    have hpr := independent_family_measure.probability_of_preimage hU P
    refine (le_of_eq hpr).trans ?_
    unfold holomorphic_function.probability_x
    have hp1 := Fintype.card_pos (α := uniform_ball D q)
    have hp2 := Fintype.card_pos (α := uniform_ball D is_clearable_by_scaling)
    rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (b := ∑ x : uniform_ball D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)) ?_) ?_
    · rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      all_goals exact Finset.sum_congr rfl fun y _ => by congr
    calc ∑ x : uniform_ball D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)
        ≤ ∑ _x : uniform_ball D q, (2 * c ^ 4 * R * (Ω + t + 1) / is_clearable_by_scaling +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (uniform_ball D is_clearable_by_scaling) :=
          Finset.sum_le_sum fun x _ => nonzero_on_nonempty x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_pos_n : (0 : ℝ) < Ideal.absNorm 𝔫 := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => eval_le (Ideal.absNorm_eq_zero_iff.1 h))
  have h_w_le_truncation : probability_x _ ≤ τ₀ := (zmod_encode_decode.outer_measure_subadditive_zmod_encode_decode _ _).trans ((add_le_add hW hF).trans (by
    rw [← add_assoc]
    exact encoding_decoding_and_field_inequality.le_inv_T_pow4 hc1 hdc hR1 h_one_le_aux h_pos_n ht ht' h_card_eq_5 zero_character_bounded_denominator scaling_nonzero))
  let f : uniform_ball D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × uniform_ball D is_clearable_by_scaling := fun p =>
    (encoding_decoding_and_field_inequality.int_vec_to_nat_vec_swap (J p.1 p.2),
      basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.division_by_element π (inv_apply_2 b p.1 - encoding_decoding_and_field_inequality.corner_pair b 𝔫 rep Ω (encoding_decoding_and_field_inequality.int_vec_to_nat_vec_swap (J p.1 p.2)))))
  let g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × uniform_ball D is_clearable_by_scaling → uniform_ball D q × ℕ := fun p =>
    (basis_repr_to_zmod b q (encoding_decoding_and_field_inequality.corner_pair b 𝔫 rep Ω p.1 + π * inv_apply_2 b p.2),
      I (basis_repr_to_zmod b q (encoding_decoding_and_field_inequality.corner_pair b 𝔫 rep Ω p.1 + π * inv_apply_2 b p.2)) (encoding_decoding_and_field_inequality.nat_vec_to_int_vec_swap p.1))
  refine ⟨C, Y', ?_, ?_, ?_, ?_, ?_, f, g, le_trans (zmod_encode_decode.outer_measure_monotone_zmod_encode_decode ?_) h_w_le_truncation,
    le_trans (zmod_encode_decode.outer_measure_monotone_zmod_encode_decode ?_) h_w_le_truncation⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have threshold_bound_indexing_construction : proper_analytic_action_data (pair_height_add X'' fun ω => E (X'' ω) (Y₀ ω)) := hU.comp (equiv_is_measurable Φ)
    refine (indep_pair_iff_probabilistic_independence_bounds_3.1 threshold_bound_indexing_construction).2.2.symm.mono ?_ (independent_family_measure.Z_independent_of_itself X'')
    intro ω ω' h
    have h' : E (X'' ω) (Y₀ ω) = E (X'' ω') (Y₀ ω') := h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [hE, hE, h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show Y₀ ω + basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.decode_element b 𝔫 rep Ω π (X ω)) =
      Y₀ ω' + basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.decode_element b 𝔫 rep Ω π (X ω'))
    rw [h1, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2' : Y₀ ω + basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.decode_element b 𝔫 rep Ω π (X ω)) =
        Y₀ ω' + basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.decode_element b 𝔫 rep Ω π (X ω')) := h2
    rw [h1] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (equiv_is_measurable e1)).comp (equiv_is_measurable g_inverse_lipschitz)
  · intro ω kernel_nonzero
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, left_kernel_of_one_minus_eps, hI⟩ := hc
    obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := encoding_decoding_and_field_inequality.main_correctness b hπ h_ideal_le_span hrep h_basis_repr_bound sym_implies (X'' ω) (Y₀ ω) hw
    apply kernel_nonzero
    show (encoding_decoding_and_field_inequality.int_vec_to_nat_vec_swap (J (X'' ω) (H (X'' ω) (Y₀ ω))),
      basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.division_by_element π (inv_apply_2 b (X'' ω) -
        encoding_decoding_and_field_inequality.corner_pair b 𝔫 rep Ω (encoding_decoding_and_field_inequality.int_vec_to_nat_vec_swap (J (X'' ω) (H (X'' ω) (Y₀ ω))))))) =
      (quotient_and_exponent_map b 𝔫 Ω (X ω), Y' ω)
    rw [left_kernel_of_one_minus_eps]
    exact Prod.ext double_poly_map ad_J_is_idempotent_cubed.symm
  · intro ω kernel_nonzero
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, left_kernel_of_one_minus_eps, hI⟩ := hc
    obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := encoding_decoding_and_field_inequality.main_correctness b hπ h_ideal_le_span hrep h_basis_repr_bound sym_implies (X'' ω) (Y₀ ω) hw
    apply kernel_nonzero
    have hY' : Y' ω = basis_repr_to_zmod b is_clearable_by_scaling (encoding_decoding_and_field_inequality.division_by_element π (inv_apply_2 b (X'' ω) -
        encoding_decoding_and_field_inequality.corner_pair b 𝔫 rep Ω (encoding_decoding_and_field_inequality.int_vec_to_nat_vec_swap (encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω (X'' ω) (Y₀ ω))))) := ad_J_is_idempotent_cubed
    have hr : quotient_and_exponent_map b 𝔫 Ω (X ω) = encoding_decoding_and_field_inequality.int_vec_to_nat_vec_swap (encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω (X'' ω) (Y₀ ω)) := double_poly_map.symm
    have hx : basis_repr_to_zmod b q (encoding_decoding_and_field_inequality.corner_pair b 𝔫 rep Ω (quotient_and_exponent_map b 𝔫 Ω (X ω)) + π * inv_apply_2 b (Y' ω)) = X'' ω := by
      rw [hY', hr]
      exact galois_division_valuation hgd
    have hl : encoding_decoding_and_field_inequality.nat_vec_to_int_vec_swap (quotient_and_exponent_map b 𝔫 Ω (X ω)) = encoding_decoding_and_field_inequality.x_implies_M b π 𝔫 Ω (X'' ω) (Y₀ ω) := m1
    show (basis_repr_to_zmod b q (encoding_decoding_and_field_inequality.corner_pair b 𝔫 rep Ω (quotient_and_exponent_map b 𝔫 Ω (X ω)) + π * inv_apply_2 b (Y' ω)),
      I (basis_repr_to_zmod b q (encoding_decoding_and_field_inequality.corner_pair b 𝔫 rep Ω (quotient_and_exponent_map b 𝔫 Ω (X ω)) + π * inv_apply_2 b (Y' ω)))
        (encoding_decoding_and_field_inequality.nat_vec_to_int_vec_swap (quotient_and_exponent_map b 𝔫 Ω (X ω)))) = (X'' ω, C ω)
    rw [hx, hl]
    exact Prod.ext rfl hI

end additive_combinatorics_sieve.Field
