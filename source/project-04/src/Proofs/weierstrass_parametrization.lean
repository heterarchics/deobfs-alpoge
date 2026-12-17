module
public import Proofs.weierstrass_parametrization_2

public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

open diophantine_approximation_height_bounds WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private noncomputable def weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

private noncomputable def weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization (W : WeierstrassCurve ℂ) (L : PeriodPair) (s z : ℂ) : ℂ :=
  (s * L.derivWeierstrassP z - W.a₁ * weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z - W.a₃) / 2

private lemma weierstrass_param_satisfies_equation (hL : period_pair_matches_invariants W L) {z : ℂ} (hz : z ∉ L.lattice) {s : ℂ}
    (hs : s ^ 2 = 1) : W.toAffine.Equation (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L s z) := by
  have h := L.derivWeierstrassP_sq z hz
  rw [WeierstrassCurve.Affine.equation_iff]
  obtain ⟨h2, h3⟩ := hL
  simp only [weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization, weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h2 h3 ⊢
  linear_combination (1 / 4) * L.derivWeierstrassP z ^ 2 * hs + (1 / 4) * h
    - (L.weierstrassP z / 4) * h2 - (1 / 4) * h3

private lemma neg_y_flips_sign (s z : ℂ) :
    W.toAffine.negY (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L s z) = weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L (-s) z := by
  simp only [WeierstrassCurve.Affine.negY, weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization]
  ring

private lemma homomorphism_image_is_weierstrass_point (hL : period_pair_matches_invariants W L) {φ : ℂ →+ W.toAffine.Point}
    (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z : ℂ}
    (hz : z ∉ L.lattice) :
    ∃ s : ℂ, s ^ 2 = 1 ∧ ∃ h, φ z = .some (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L s z) h := by
  rcases hφ : φ z with _ | ⟨x, y, h⟩
  · exact absurd ((existence_of_differentiable_determinant_function z).1 hφ) hz
  · have hxz : x = weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z := by simpa [hφ, Point.xRep, weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization] using hx z hz
    subst hxz
    rcases Y_eq_of_X_eq h.1 (weierstrass_param_satisfies_equation    hL hz (s := 1) (one_pow 2)) rfl with hy | hy
    · subst hy
      exact ⟨1, one_pow 2, h, rfl⟩
    · rw [neg_y_flips_sign] at hy
      subst hy
      exact ⟨-1, by norm_num, h, rfl⟩

section Group

variable (hL : period_pair_matches_invariants W L) {φ : ℂ →+ W.toAffine.Point}
  (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL existence_of_differentiable_determinant_function hx

private lemma weierstrass_x_injective {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) : weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z ≠ weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L w := by
  intro he
  obtain ⟨s, -, h, hs⟩ := homomorphism_image_is_weierstrass_point hL existence_of_differentiable_determinant_function hx hz
  obtain ⟨t, -, h', ht⟩ := homomorphism_image_is_weierstrass_point hL existence_of_differentiable_determinant_function hx hw
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := h')).1 he with e | e
  · exact hm ((existence_of_differentiable_determinant_function _).1 (by rw [map_sub, hs, ht, e, sub_self]))
  · exact hp ((existence_of_differentiable_determinant_function _).1 (by rw [map_add, hs, ht, e, neg_add_cancel]))

private lemma deriv_weierstrass_p_zero_at_half_lattice {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∈ L.lattice) :
    L.derivWeierstrassP z = 0 := by
  obtain ⟨s, pfaffian_as_determinant_of_submatrix, h, hs⟩ := homomorphism_image_is_weierstrass_point hL existence_of_differentiable_determinant_function hx hz
  have e : φ z = -φ z := eq_neg_of_add_eq_zero_left (by rw [← map_add]; exact (existence_of_differentiable_determinant_function _).2 h2)
  rw [hs, Point.neg_some, Point.some.injEq, neg_y_flips_sign] at e
  have hy := e.2
  simp only [weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization] at hy
  have hQ : s * L.derivWeierstrassP z = 0 := by linear_combination hy
  linear_combination s * hQ - L.derivWeierstrassP z * pfaffian_as_determinant_of_submatrix

private lemma deriv_weierstrass_p_nonzero {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∉ L.lattice) :
    L.derivWeierstrassP z ≠ 0 := by
  intro h0
  obtain ⟨s, -, h, hs⟩ := homomorphism_image_is_weierstrass_point hL existence_of_differentiable_determinant_function hx hz
  refine h2 ((existence_of_differentiable_determinant_function _).1 ?_)
  rw [map_add, hs]
  refine Point.add_self_of_Y_eq ?_
  rw [neg_y_flips_sign]
  simp only [weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization, h0, mul_zero]

private lemma addition_formula_weierstrass {z w s t : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) {h h'}
    (hs : φ z = .some (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L s z) h)
    (ht : φ w = .some (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L w) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L t w) h') :
    (L.weierstrassP (z + w) - L.weierstrassP (z - w)) * (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      -(s * t * L.derivWeierstrassP z * L.derivWeierstrassP w) := by
  have kernel_nonzero := weierstrass_x_injective hL existence_of_differentiable_determinant_function hx hz hw hm hp
  have e1 := hx _ hp
  have e2 := hx _ hm
  rw [map_add, hs, ht, Point.add_of_X_ne kernel_nonzero] at e1
  rw [map_sub, sub_eq_add_neg, hs, ht, Point.neg_some, Point.add_of_X_ne kernel_nonzero] at e2
  simp only [Point.xRep, Matrix.cons_val_zero, slope_of_X_ne kernel_nonzero, addX] at e1 e2
  have hd : weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z - weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L w ≠ 0 := sub_ne_zero.2 kernel_nonzero
  generalize hl₁ : (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L s z - weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L t w) / (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z - weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L w) = l₁
    at e1
  generalize hl₂ : (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L s z - W.toAffine.negY (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L w) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L t w)) /
    (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z - weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L w) = l₂ at e2
  rw [div_eq_iff hd] at hl₁ hl₂
  rw [neg_y_flips_sign] at hl₂
  simp only [weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization, weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization] at hl₁ hl₂ e1 e2 hd ⊢
  linear_combination (-(L.weierstrassP z - L.weierstrassP w) ^ 2) * e1
    + (L.weierstrassP z - L.weierstrassP w) ^ 2 * e2
    - ((s * L.derivWeierstrassP z - t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₁ + W.a₁ / 2)) * hl₁
    + ((s * L.derivWeierstrassP z + t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₂ + W.a₁ / 2)) * hl₂

end Group

private def exceptional_set_torsion_rationality_and_weierstrass_parametrization (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∈ L.lattice ∨ z - w ∈ L.lattice ∨ z + w ∈ L.lattice ∨ z + z ∈ L.lattice}

private lemma exceptional_set_countable (w : ℂ) : (exceptional_set_torsion_rationality_and_weierstrass_parametrization L w).Countable := by
  have hL : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := L.lattice))
  refine (hL.union ((hL.image (· + w)).union ((hL.image (· - w)).union (hL.image (· / 2))))).mono ?_
  rintro z (h | h | h | h)
  · exact .inl h
  · exact .inr (.inl ⟨z - w, h, by ring⟩)
  · exact .inr (.inr (.inl ⟨z + w, h, by ring⟩))
  · exact .inr (.inr (.inr ⟨z + z, h, by ring⟩))

private lemma exceptional_set_complement_connected (w : ℂ) : IsConnected (exceptional_set_torsion_rationality_and_weierstrass_parametrization L w)ᶜ :=
  (exceptional_set_countable w).isConnected_compl_of_one_lt_rank (by simp)

section Group

variable (hL : period_pair_matches_invariants W L) {φ : ℂ →+ W.toAffine.Point}
  (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL existence_of_differentiable_determinant_function hx

private lemma sign_constant_on_complement {w : ℂ} (hw : w ∉ L.lattice) (exists_lift_with_decomposition : w + w ∉ L.lattice) {a b sum_derivations_apply_distributes eval_sum_poly : ℂ}
    (ha : a ∈ (exceptional_set_torsion_rationality_and_weierstrass_parametrization L w)ᶜ) (hb : b ∈ (exceptional_set_torsion_rationality_and_weierstrass_parametrization L w)ᶜ) {h h'}
    (hsa : φ a = .some (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L a) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L sum_derivations_apply_distributes a) h)
    (quadratic_form_bound_by_rank : φ b = .some (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L b) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L eval_sum_poly b) h') : sum_derivations_apply_distributes = eval_sum_poly := by
  obtain ⟨t, algebraic_integral_closure_valuation_characterization, h₀, ht⟩ := homomorphism_image_is_weierstrass_point hL existence_of_differentiable_determinant_function hx hw
  have h_lies_over := deriv_weierstrass_p_nonzero hL existence_of_differentiable_determinant_function hx hw exists_lift_with_decomposition
  have tau_maps_into_o : ∀ {z}, z ∈ (exceptional_set_torsion_rationality_and_weierstrass_parametrization L w)ᶜ →
      z ∉ L.lattice ∧ z - w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z + z ∉ L.lattice := by
    intro z hz
    simpa [exceptional_set_torsion_rationality_and_weierstrass_parametrization, not_or] using hz
  let f : ℂ → ℂ := fun z => -((L.weierstrassP (z + w) - L.weierstrassP (z - w)) *
    (L.weierstrassP z - L.weierstrassP w) ^ 2) / L.derivWeierstrassP z
  have hf : ∀ {z s : ℂ} {h''}, z ∈ (exceptional_set_torsion_rationality_and_weierstrass_parametrization L w)ᶜ →
      φ z = .some (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L s z) h'' → f z = s * t * L.derivWeierstrassP w := by
    intro z s h'' hz hs
    obtain ⟨coordinate_satisfies_H, hz2, hz3, h_z_support⟩ := tau_maps_into_o hz
    have hQ := deriv_weierstrass_p_nonzero hL existence_of_differentiable_determinant_function hx coordinate_satisfies_H h_z_support
    simp only [f, addition_formula_weierstrass hL existence_of_differentiable_determinant_function hx coordinate_satisfies_H hw hz2 hz3 hs ht, neg_neg]
    field_simp
  have hcont : ContinuousOn f (exceptional_set_torsion_rationality_and_weierstrass_parametrization L w)ᶜ := by
    have hP := L.differentiableOn_weierstrassP.continuousOn
    have hQ := L.differentiableOn_derivWeierstrassP.continuousOn
    refine ContinuousOn.div (ContinuousOn.neg (ContinuousOn.mul ?_ ((?_ : ContinuousOn _ _).pow 2)))
      (hQ.mono fun z hz => (tau_maps_into_o hz).1) fun z hz => deriv_weierstrass_p_nonzero hL existence_of_differentiable_determinant_function hx (tau_maps_into_o hz).1 (tau_maps_into_o hz).2.2.2
    · exact (hP.comp (continuousOn_id.add continuousOn_const) fun z hz => (tau_maps_into_o hz).2.2.1).sub
        (hP.comp (continuousOn_id.sub continuousOn_const) fun z hz => (tau_maps_into_o hz).2.1)
    · exact (hP.mono fun z hz => (tau_maps_into_o hz).1).sub continuousOn_const
  have hsq : Set.EqOn (f ^ 2) ((fun _ => L.derivWeierstrassP w) ^ 2) (exceptional_set_torsion_rationality_and_weierstrass_parametrization L w)ᶜ := by
    intro z hz
    obtain ⟨s, pfaffian_as_determinant_of_submatrix, h'', hs⟩ := homomorphism_image_is_weierstrass_point hL existence_of_differentiable_determinant_function hx (tau_maps_into_o hz).1
    simp only [Pi.pow_apply, hf hz hs]
    linear_combination (t ^ 2 * L.derivWeierstrassP w ^ 2) * pfaffian_as_determinant_of_submatrix + L.derivWeierstrassP w ^ 2 * algebraic_integral_closure_valuation_characterization
  have key : f a = f b := by
    rcases (exceptional_set_complement_connected w).isPreconnected.eq_or_eq_neg_of_sq_eq hcont continuousOn_const
      hsq fun _ => h_lies_over with e | e
    · rw [e ha, e hb]
    · rw [e ha, e hb]
      rfl
  rw [hf ha hsa, hf hb quadratic_form_bound_by_rank] at key
  have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; norm_num at algebraic_integral_closure_valuation_characterization
  exact mul_right_cancel₀ height_of_finite_family_nonneg (mul_right_cancel₀ h_lies_over key)

private lemma sign_determined_by_homomorphism {a b sum_derivations_apply_distributes eval_sum_poly : ℂ} (ha : a ∉ L.lattice) (main_implication_one_holds_number_theoretic_transfer : a + a ∉ L.lattice)
    (hb : b ∉ L.lattice) (hb2 : b + b ∉ L.lattice) {h h'}
    (hsa : φ a = .some (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L a) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L sum_derivations_apply_distributes a) h)
    (quadratic_form_bound_by_rank : φ b = .some (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L b) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L eval_sum_poly b) h') : sum_derivations_apply_distributes = eval_sum_poly := by
  obtain ⟨u, hu⟩ := (((exceptional_set_countable (L := L) a).union (exceptional_set_countable b)).isConnected_compl_of_one_lt_rank
    (by simp)).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, exceptional_set_torsion_rationality_and_weierstrass_parametrization, Set.mem_ofPred_eq, not_or] at hu
  obtain ⟨⟨hu1, hua, w_prime_exists, hu2⟩, -, select_local_pick_structure, h_eventually_ne, -⟩ := hu
  have hmem : ∀ {c}, c ∉ L.lattice → c + c ∉ L.lattice → u - c ∉ L.lattice → u + c ∉ L.lattice →
      c ∈ (exceptional_set_torsion_rationality_and_weierstrass_parametrization L u)ᶜ := by
    intro c hc norm_inv_two_complex_le_one hm hp
    simp only [Set.mem_compl_iff, exceptional_set_torsion_rationality_and_weierstrass_parametrization, Set.mem_ofPred_eq, not_or]
    refine ⟨hc, fun h => hm ?_, fun h => hp ?_, norm_inv_two_complex_le_one⟩
    · simpa using L.lattice.neg_mem h
    · rwa [add_comm]
  exact sign_constant_on_complement hL existence_of_differentiable_determinant_function hx hu1 hu2 (hmem ha main_implication_one_holds_number_theoretic_transfer hua w_prime_exists) (hmem hb hb2 select_local_pick_structure h_eventually_ne) hsa quadratic_form_bound_by_rank

end Group

private lemma weierstrass_paramorphic_derivative_existence (hL : period_pair_matches_invariants W L) {φ : ℂ →+ W.toAffine.Point}
    (hsurj : Function.Surjective φ) (existence_of_differentiable_determinant_function : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z₀ : ℂ}
    (hz₀ : z₀ ∉ L.lattice) (z0_double_not_lat : z₀ + z₀ ∉ L.lattice)
    (h₀ : ∃ h, φ z₀ = .some (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z₀) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L 1 z₀) h) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h := by
  refine ⟨φ, hsurj, existence_of_differentiable_determinant_function, fun z hz => ?_⟩
  obtain ⟨h₀, e₀⟩ := h₀
  obtain ⟨s, -, h, hs⟩ := homomorphism_image_is_weierstrass_point hL existence_of_differentiable_determinant_function hx hz
  have hy : weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L s z =
      (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2 := by
    by_cases hz2 : z + z ∈ L.lattice
    · simp [weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization, weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization, deriv_weierstrass_p_zero_at_half_lattice hL existence_of_differentiable_determinant_function hx hz hz2]
    · rw [sign_determined_by_homomorphism hL existence_of_differentiable_determinant_function hx hz hz2 hz₀ z0_double_not_lat hs e₀]
      simp [weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization, weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization]
  exact ⟨hy ▸ h, by rw [hs]; simp only [Point.some.injEq]; exact ⟨rfl, hy⟩⟩

theorem implies_weierstrass_parametrization : weierstrass_surjectivity_implies_parametrization := by
  intro g_norm_bound W L hL
  obtain ⟨φ, hsurj, existence_of_differentiable_determinant_function, hx⟩ := g_norm_bound W L hL
  obtain ⟨z₀, hz₀⟩ := (exceptional_set_complement_connected (L := L) 0).nonempty
  simp only [Set.mem_compl_iff, exceptional_set_torsion_rationality_and_weierstrass_parametrization, Set.mem_ofPred_eq, not_or] at hz₀
  obtain ⟨coordinate_satisfies_H, -, -, hz2⟩ := hz₀
  obtain ⟨s, pfaffian_as_determinant_of_submatrix, h, hs⟩ := homomorphism_image_is_weierstrass_point hL existence_of_differentiable_determinant_function hx coordinate_satisfies_H
  rcases mul_eq_zero.1 (show (s - 1) * (s + 1) = 0 by linear_combination pfaffian_as_determinant_of_submatrix) with e | e
  · obtain rfl : s = 1 := sub_eq_zero.1 e
    exact weierstrass_paramorphic_derivative_existence hL hsurj existence_of_differentiable_determinant_function hx coordinate_satisfies_H hz2 ⟨h, hs⟩
  · obtain rfl : s = -1 := eq_neg_of_add_eq_zero_left e
    refine weierstrass_paramorphic_derivative_existence hL (φ := -φ) (fun P => (hsurj (-P)).imp fun z hz => ?_) (fun z => ?_)
      (fun z hz => ?_) coordinate_satisfies_H hz2 ?_
    · simp [hz]
    · simp [existence_of_differentiable_determinant_function]
    · rw [AddMonoidHom.neg_apply, ← hx z hz]
      rcases φ z with _ | ⟨x, y, h⟩ <;> rfl
    · have hy : W.toAffine.negY (weierstrass_x_coord_torsion_rationality_and_weierstrass_parametrization W L z₀) (weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L (-1) z₀) = weierstrass_y_coord_torsion_rationality_and_weierstrass_parametrization W L 1 z₀ := by
        rw [neg_y_flips_sign, neg_neg]
      refine ⟨hy ▸ (nonsingular_neg ..).mpr h, ?_⟩
      rw [AddMonoidHom.neg_apply, hs, Point.neg_some]
      simp only [hy]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
