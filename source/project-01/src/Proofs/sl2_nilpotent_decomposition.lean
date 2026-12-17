import Proofs.canonical_commutation_relations

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
open scoped InnerProductSpace
open derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.symmetry_condition

theorem F_b_relation {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {N L Λ h X : 𝔤} {ε : ℂ} (commutator_eq_h : ⁅L, Λ⁆ = h) (hΛ : ⁅h, Λ⁆ = (-2 : ℂ) • Λ)
    (commute_p_lambda : ⁅N, Λ⁆ = 0) (h_lx_zero : ⁅L, X⁆ = 0) (hX : ⁅h, X⁆ = (1 : ℂ) • X) (h_bracket_n_x : ⁅N, X⁆ = ε • X)
    (sl : ∀ Z : 𝔤, ⁅L, Z⁆ = 0 → ⁅h, Z⁆ = (-3 : ℂ) • Z → Z = 0) :
    ⁅N + I • (L - Λ), X - I • ⁅Λ, X⁆⁆ = (ε + 1) • (X - I • ⁅Λ, X⁆) ∧
      ⁅N + I • (L - Λ), X + I • ⁅Λ, X⁆⁆ = (ε - 1) • (X + I • ⁅Λ, X⁆) := by
  rw [one_smul] at hX
  have lie_bracket_eq_x : ⁅L, ⁅Λ, X⁆⁆ = X := by rw [leibniz_lie, commutator_eq_h, h_lx_zero, hX, lie_zero, add_zero]
  have hY : ⁅h, ⁅Λ, X⁆⁆ = -⁅Λ, X⁆ := by rw [leibniz_lie, hΛ, hX, smul_lie]; module
  have h_lie_bracket : ⁅N, ⁅Λ, X⁆⁆ = ε • ⁅Λ, X⁆ := by rw [leibniz_lie, commute_p_lambda, h_bracket_n_x, zero_lie, zero_add, lie_smul]
  have Z : ⁅Λ, ⁅Λ, X⁆⁆ = 0 := sl _ (by rw [leibniz_lie, commutator_eq_h, lie_bracket_eq_x, hY, neg_add_cancel])
    (by rw [leibniz_lie h, hΛ, hY, smul_lie, lie_neg]; module)
  constructor
  · simp only [add_lie, sub_lie, smul_lie, lie_sub, lie_smul, h_bracket_n_x, h_lx_zero, lie_bracket_eq_x, h_lie_bracket, Z]
    linear_combination (norm := module) -(I_mul_I • X)
  · simp only [add_lie, sub_lie, smul_lie, lie_add, lie_smul, h_bracket_n_x, h_lx_zero, lie_bracket_eq_x, h_lie_bracket, Z]
    linear_combination (norm := module) I_mul_I • X

section ring
variable {A : Type} [Ring A] [Algebra ℂ A] {N L Λ h d σ c p q p' q' X Y : A}

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
theorem F_a_relation {ε : ℂ} (commutator_eq_h : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ) (commute_p_lambda : Commute N Λ) (h_lx_zero : Commute L X)
    (hX : h * X - X * h = (1 : ℂ) • X) (h_bracket_n_x : N * X - X * N = ε • X)
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) {T : A} (hT : T = N + I • (L - Λ)) (hY : Y = Λ * X - X * Λ) :
    T * (X - I • Y) - (X - I • Y) * T = (ε + 1) • (X - I • Y) ∧ T * (X + I • Y) - (X + I • Y) * T = (ε - 1) • (X + I • Y) := by
  subst hT hY
  exact F_b_relation (𝔤 := A) commutator_eq_h hΛ (sub_eq_zero.2 commute_p_lambda.eq) (sub_eq_zero.2 h_lx_zero.eq) hX h_bracket_n_x fun Z a b => sl Z (sub_eq_zero.1 a) b

theorem nilpotent_decomposition (commutator_eq_h : L * Λ - Λ * L = h) (commute_p_n_p_l : Commute N L) (commute_p_lambda : Commute N Λ) (sq : d * d = 0) (unique_min_weight_coeff : Commute L d)
    (hd : h * d - d * h = (1 : ℂ) • d) (hc : c = N * d - d * N) (is_constructible_curve : N * c - c * N = d)
    (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c)) :
    (p * p = 0 ∧ q * q = 0 ∧ q * p + p * q = 0 ∧ d = p + q) ∧ N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧
      h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧ Commute L p ∧ Commute L q := by
  rw [one_smul] at hd
  have e : N * h = h * N := commutator_eq_h ▸ ((commute_p_n_p_l.mul_right commute_p_lambda).sub_right (commute_p_lambda.mul_right commute_p_n_p_l)).eq
  have continuity_law_structure : Commute L c := hc ▸ (commute_p_n_p_l.symm.mul_right unique_min_weight_coeff).sub_right (unique_min_weight_coeff.mul_right commute_p_n_p_l.symm)
  have hc' : h * c - c * h = c := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * hd - hd * N - e * d + d * e
  have commutator_N_d : d * c + c * d = 0 := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * sq - sq * N
  have cc : c * c + c * c = 0 := by
    linear_combination (norm := noncomm_ring) N * commutator_N_d - commutator_N_d * N - d * is_constructible_curve - is_constructible_curve * d - sq - sq + hc * c + c * hc
  subst hp hq
  refine ⟨⟨?_, ?_, ?_, by module⟩, ?_, ?_, ?_, ?_, (unique_min_weight_coeff.add_right continuity_law_structure).smul_right _, (unique_min_weight_coeff.sub_right continuity_law_structure).smul_right _⟩
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq + (1 / 4 : ℂ) • commutator_N_d + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq - (1 / 4 : ℂ) • commutator_N_d + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • sq - (1 / 4 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • is_constructible_curve - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      -((1 / 2 : ℂ) • is_constructible_curve) - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd + (1 / 2 : ℂ) • hc'
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd - (1 / 2 : ℂ) • hc'

theorem involution_determines_Y (s : σ * σ = 1) (a : σ * (X - I • Y) = -((X - I • Y) * σ)) (b : σ * (X + I • Y) = (X + I • Y) * σ) :
    Y = I • -(σ * X * σ) := by
  have e : σ * X = I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y
theorem conjugation_y_formula (s : σ * σ = 1) (a : σ * (X - I • Y) = (X - I • Y) * σ) (b : σ * (X + I • Y) = -((X + I • Y) * σ)) :
    Y = -I • -(σ * X * σ) := by
  have e : σ * X = -I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y

theorem nilpotent_anticommutation_closure (pp : p * p = 0) (qq : q * q = 0) (qp : q * p + p * q = 0) (s : σ * σ = 1) (hp : p' = -(σ * q * σ))
    (hq : q' = -(σ * p * σ)) (a : Λ * q - q * Λ = -I • p') (b : Λ * p - p * Λ = I • q') :
    q' * q' = 0 ∧ p' * p' = 0 ∧ q * p' + p' * q = 0 ∧ q' * p + p * q' = 0 ∧ q' * p' + p' * q' = 0 ∧
      p * p' + p' * p = q * q' + q' * q := by
  have a' : p' = I • (Λ * q - q * Λ) := by rw [a]; linear_combination (norm := module) I_mul_I • p'
  have b' : q' = -I • (Λ * p - p * Λ) := by rw [b]; linear_combination (norm := module) I_mul_I • q'
  have conjugate_clm : ∀ x y : A, -(σ * x * σ) * -(σ * y * σ) = σ * (x * y) * σ := fun x y => by
    linear_combination (norm := noncomm_ring) σ * x * s * y * σ
  refine ⟨by rw [hq, conjugate_clm, pp, mul_zero, zero_mul], by rw [hp, conjugate_clm, qq, mul_zero, zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [a']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qq) - I • (qq * Λ)
  · rw [b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (pp * Λ) - I • (Λ * pp)
  · rw [hp, hq, conjugate_clm, conjugate_clm]
    linear_combination (norm := noncomm_ring) σ * qp * σ
  · rw [a', b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qp) - I • (qp * Λ)
end ring

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}

theorem adjoint_identity : auxiliary_data_transcendence_bounded_freeness (1 : Module.End ℂ S) 1 := fun _ _ => rfl
theorem adjoint_add (a : auxiliary_data_transcendence_bounded_freeness X X') (b : auxiliary_data_transcendence_bounded_freeness Y Y') : auxiliary_data_transcendence_bounded_freeness (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, a, b]
theorem adjoint_sub (a : auxiliary_data_transcendence_bounded_freeness X X') (b : auxiliary_data_transcendence_bounded_freeness Y Y') : auxiliary_data_transcendence_bounded_freeness (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, a, b]
theorem adjoint_mul_anti (a : auxiliary_data_transcendence_bounded_freeness X X') (b : auxiliary_data_transcendence_bounded_freeness Y Y') : auxiliary_data_transcendence_bounded_freeness (X * Y) (Y' * X') := fun u v => by
  rw [Module.End.mul_apply, Module.End.mul_apply, a, b]
theorem adjoint_smul_complex (c : ℂ) (a : auxiliary_data_transcendence_bounded_freeness X X') : auxiliary_data_transcendence_bounded_freeness (c • X) ((starRingEnd ℂ c) • X') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, a]
theorem adjoint_smul_real (c : ℝ) (a : auxiliary_data_transcendence_bounded_freeness X X') : auxiliary_data_transcendence_bounded_freeness ((c : ℂ) • X) ((c : ℂ) • X') := by
  have b := adjoint_smul_complex c a
  rwa [conj_ofReal] at b
theorem adjoint_self_sum {N L Λ : Module.End ℂ S} (a : auxiliary_data_transcendence_bounded_freeness N N) (b : auxiliary_data_transcendence_bounded_freeness L Λ) : auxiliary_data_transcendence_bounded_freeness (N + I • (L - Λ)) (N + I • (L - Λ)) := by
  have c := adjoint_add a (adjoint_smul_complex I (adjoint_sub b b.symm))
  rwa [conj_I, neg_smul, ← smul_neg, neg_sub] at c
theorem norm_squared_of_linear_combination (a : auxiliary_data_transcendence_bounded_freeness X X') (s : X * X = 0) (u : S) : ‖(X + X') u‖ ^ 2 = ‖X u‖ ^ 2 + ‖X' u‖ ^ 2 := by
  have z : ⟪X u, X' u⟫_ℂ = 0 := by
    rw [← a (X u) u, ← Module.End.mul_apply, s, LinearMap.zero_apply, inner_zero_left]
  rw [LinearMap.add_apply, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
theorem squared_norm_vector (a : auxiliary_data_transcendence_bounded_freeness X X') (u : S) : ((‖(X + X') u‖ ^ 2 : ℝ) : ℂ) = ⟪u, ((X + X') * (X + X')) u⟫_ℂ := by
  have b := adjoint_add a a.symm
  rw [add_comm X'] at b
  rw [Module.End.mul_apply, ← b, inner_self_eq_norm_sq_to_K]
  simp

theorem from_avg {N L Λ h d σ T c p q d' p' q' : Module.End ℂ S} (commutator_eq_h : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ)
    (commute_p_n_p_l : Commute N L) (commute_p_lambda : Commute N Λ) (sq : d * d = 0) (unique_min_weight_coeff : Commute L d) (hd : h * d - d * h = (1 : ℂ) • d)
    (hc : c = N * d - d * N) (is_constructible_curve : N * c - c * N = d) (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c))
    (hT : T = N + I • (L - Λ)) (hd' : d' = -(σ * d * σ)) (hp' : p' = -(σ * q * σ)) (hq' : q' = -(σ * p * σ))
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) (s : σ * σ = 1)
    (s0 : ∀ X, T * X = X * T → σ * X = X * σ) (s1 : ∀ X, T * X - X * T = (2 : ℂ) • X → σ * X = -(X * σ))
    (s2 : ∀ X, T * X - X * T = (-2 : ℂ) • X → σ * X = -(X * σ)) (linear_factor_bound_expression_positivity : auxiliary_data_transcendence_bounded_freeness N N)
    (st : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) :
    (kahler_pair_anticommutation q q' p p' ∧ d = p + q ∧ d' = p' + q') ∧
    (N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧ h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧
      Commute L p ∧ Commute L q) ∧ Λ * q - q * Λ = -I • p' ∧ Λ * p - p * Λ = I • q' ∧
    ∀ u, ‖(d + d') u‖ ^ 2 = ‖d u‖ ^ 2 + ‖d' u‖ ^ 2 ∧ ‖(q + q') u‖ ^ 2 = ‖q u‖ ^ 2 + ‖q' u‖ ^ 2 ∧
      ‖(p + p') u‖ ^ 2 = ‖p u‖ ^ 2 + ‖p' u‖ ^ 2 ∧ ‖(d + d') u‖ ^ 2 = 2 * ‖(q + q') u‖ ^ 2 ∧ ‖(p + p') u‖ = ‖(q + q') u‖ := by
  obtain ⟨⟨pp, qq, qp, e⟩, r⟩ := nilpotent_decomposition commutator_eq_h commute_p_n_p_l commute_p_lambda sq unique_min_weight_coeff hd hc is_constructible_curve hp hq
  obtain ⟨nat_index_eq, pair_two_eq_add⟩ := F_a_relation commutator_eq_h hΛ commute_p_lambda r.2.2.2.2.1 r.2.2.1 r.1 sl hT rfl
  obtain ⟨pair_three_eq_mul, pair_four_eq_neg⟩ := F_a_relation commutator_eq_h hΛ commute_p_lambda r.2.2.2.2.2 r.2.2.2.1 r.2.1 sl hT rfl
  rw [one_add_one_eq_two] at nat_index_eq
  rw [sub_self, zero_smul, sub_eq_zero] at pair_two_eq_add
  rw [neg_add_cancel, zero_smul, sub_eq_zero] at pair_three_eq_mul
  rw [show (-1 - 1 : ℂ) = -2 by norm_num] at pair_four_eq_neg
  have a : Λ * q - q * Λ = -I • p' := hp' ▸ conjugation_y_formula s (s0 _ pair_three_eq_mul) (s2 _ pair_four_eq_neg)
  have b : Λ * p - p * Λ = I • q' := hq' ▸ involution_determines_Y s (s1 _ nat_index_eq) (s0 _ pair_two_eq_add)
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure, pointwise_has_witness⟩ := nilpotent_anticommutation_closure pp qq qp s hp' hq' a b
  have e' : d' = p' + q' := by rw [hd', hp', hq', e]; noncomm_ring
  have ad : auxiliary_data_transcendence_bounded_freeness d d' := fun u v => by
    have z := st u (σ v)
    rw [← Module.End.mul_apply σ σ, s, Module.End.one_apply] at z
    rw [z, hd', LinearMap.neg_apply, inner_neg_right, Module.End.mul_apply, Module.End.mul_apply]
  have sigma_commutes_n : σ * N = N * σ := s0 N (hT ▸ ((Commute.refl N).add_right ((commute_p_n_p_l.sub_right commute_p_lambda).smul_right I)).symm.eq)
  have ac : auxiliary_data_transcendence_bounded_freeness c (σ * c * σ) := by
    have z := adjoint_sub (adjoint_mul_anti linear_factor_bound_expression_positivity ad) (adjoint_mul_anti ad linear_factor_bound_expression_positivity)
    have y : d' * N - N * d' = σ * c * σ := by
      rw [hd', hc]; linear_combination (norm := noncomm_ring) -(σ * d * sigma_commutes_n) - sigma_commutes_n * d * σ
    rwa [← hc, y] at z
  have pair_of_fin2 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by simp
  have ap : auxiliary_data_transcendence_bounded_freeness p p' := by
    have z := adjoint_smul_real (1 / 2) (adjoint_add ad ac)
    have y : (1 / 2 : ℂ) • (d' + σ * c * σ) = p' := by
      rw [hd', hp', hq]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [pair_of_fin2, ← hp, y] at z
  have val_in_ring_of_int : auxiliary_data_transcendence_bounded_freeness q q' := by
    have z := adjoint_smul_real (1 / 2) (adjoint_sub ad ac)
    have y : (1 / 2 : ℂ) • (d' - σ * c * σ) = q' := by
      rw [hd', hq', hp]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [pair_of_fin2, ← hq, y] at z
  have l1 : (p + p') * (p + p') = (q + q') * (q + q') := by
    linear_combination (norm := noncomm_ring) pp + existence_of_t_and_pi - qq - field_extension_valuation_closure + pointwise_has_witness
  have sum_type_cardinality_bound : (d + d') * (d + d') = (q + q') * (q + q') + (q + q') * (q + q') := by
    rw [e', e]; linear_combination (norm := noncomm_ring) l1 + qp + ev_negation_identity + existence_of_z_v_t_pi + field_extension_rational_function_closure
  refine ⟨⟨⟨val_in_ring_of_int, qq, ap, pp, field_extension_valuation_closure, existence_of_t_and_pi, qp, ev_negation_identity, existence_of_z_v_t_pi, field_extension_rational_function_closure, pointwise_has_witness⟩, e, e'⟩, r, a, b, fun u =>
    ⟨norm_squared_of_linear_combination ad sq u, norm_squared_of_linear_combination val_in_ring_of_int qq u, norm_squared_of_linear_combination ap pp u, ?_, ?_⟩⟩
  · have z := squared_norm_vector ad u
    rw [sum_type_cardinality_bound, LinearMap.add_apply (_ * _), inner_add_right, ← squared_norm_vector val_in_ring_of_int u, ← ofReal_add, ofReal_inj] at z
    rw [z, two_mul]
  · have z := squared_norm_vector ap u
    rw [l1, ← squared_norm_vector val_in_ring_of_int u, ofReal_inj] at z
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 z

end ideal_saturation_main_theorems.spectral_sl2_analytic.symmetry_condition
