import Proofs.sylvester_positive_definite
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.saturation_subalgebra
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
open scoped ComplexOrder
variable {g G : ℕ} {E : Matrix (Fin G) (Fin g) ℂ} {T T' X : triplet_structure G}

theorem to_nat_primrec (choice_H_plus_one_le_2_b : block_matrix_decomposition_2) {τ s : triplet_structure g} (h : τ ∈ symm_implies g) (hs : s ∈ p_adic_norm_bound τ) {x : triplet_structure g} (e : x = s * (τ - monotone_sub τ)) :
    ∃ k : triplet_structure g, k.PosDef ∧ ((1 - monotone_sub x * x) * k).PosDef ∧ ((1 - x * monotone_sub x) * k).PosDef := by
  have z := ((choice_H_plus_one_le_2_b g τ h).1 τ h).1.2
  have p := hs.2
  rw [(choice_H_plus_one_le_2_b g τ h).2.2.1, Matrix.mul_zero, sub_zero] at z
  have a : (τ.map im).map ofReal * (τ.map im)⁻¹.map ofReal = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans (by
    rw [mul_nonsing_inv _ h.2.det_pos.ne'.isUnit]; exact Matrix.map_one _ rfl rfl)
  have b : τ - monotone_sub τ = (2 * I) • (τ.map im).map ofReal := by ext i j; simp [Complex.sub_conj]; ring
  have c : monotone_sub ((1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal) = (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal := by ext i j; simp [map_ofNat]
  have d : (1 - monotone_sub x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal =
      (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal - sᴴ * (τ.map im).map ofReal * s := by
    rw [sub_mul, one_mul, e, map_mul, map_sub, conj_transpose_involutive, ← neg_sub τ, b, show monotone_sub s = sᴴ from congrArg monotone_sub hs.1.symm]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, mul_one, smul_neg, smul_smul, ← neg_smul]
    rw [show -(1 / 4 * (2 * (I * (2 * I)))) = 1 by linear_combination (-1 : ℂ) * I_mul_I, one_smul]
  rw [← d] at p
  have q : (monotone_sub ((1 - monotone_sub x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal)).PosDef := p.conjTranspose.transpose
  rw [map_mul, map_sub, map_mul, map_one, conj_transpose_involutive, c] at q
  exact ⟨_, z, p, q⟩
theorem unit_determinant_of_difference_in_set (choice_H_plus_one_le_2_b : block_matrix_decomposition_2) {τ τ' : triplet_structure g} (h : τ ∈ symm_implies g) (h' : τ' ∈ symm_implies g) : IsUnit (τ' - monotone_sub τ).det := by
  have := ((choice_H_plus_one_le_2_b g τ h).2.1 _ ((choice_H_plus_one_le_2_b g τ h).1 τ' h').1).2.2
  rw [co, add_sub_cancel] at this
  exact isUnit_nonsing_inv_det_iff.1 this.isUnit
theorem affine_substitution {n : ℕ} (A : triplet_structure G) (L : (Fin n → ℂ) →ₗ[ℂ] triplet_structure G) (s : Set (Fin n → ℂ)) :
    matrix_analytic_on ℂ (fun w => A + L w) s ∧ ∀ w y, matrix_fderiv ℂ (fun w => A + L w) w y = L y :=
  ⟨fun i j w _ => analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).analyticAt w),
    fun w y => Matrix.ext fun i j => congrArg (· y)
      ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).hasFDerivAt.const_add (A i j)).fderiv⟩
theorem finite_dimensional_join {n : ℕ} {Φ : (Fin n → ℂ) → triplet_structure G} {w : Fin n → ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (y : Fin n → ℂ) :
    of (fderiv ℂ (fun w i j => Φ w i j) w y) = matrix_fderiv ℂ Φ w y :=
  congrArg (fun f => of (f y)) (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (h i j).differentiableAt.hasFDerivAt).fderiv

def algebraic_structure_data_centralizer_adjoin_approximation (E : Matrix (Fin G) (Fin g) ℂ) : Set (triplet_structure G) := {T | T.IsSymm ∧ Eᵀ * T * E ∈ symm_implies g}
abbrev ceil_t_pow (E : Matrix (Fin G) (Fin g) ℂ) (T' T : triplet_structure G) : triplet_structure G := 1 - E * Eᵀ - (T' - monotone_sub T) * (E * Eᵀ)
def conjugation_linear_map_matrix_conjugation_and_sylvester_2 (E : Matrix (Fin G) (Fin g) ℂ) (y : triplet_structure g) : triplet_structure G →ₗ[ℂ] triplet_structure g :=
  ⟨⟨fun X => Eᵀ * X * E * y⁻¹, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def hypothesis_structure_nonzero_weights (H : matrix_over G ℂ) (W : Submodule ℂ (matrix_over G ℂ)) : Prop :=
  (∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) ∧ (∀ A ∈ W, monotone_sub A ∈ W) ∧ ∀ A ∈ W, H * A - A * H ∈ W
variable (choice_H_plus_one_le_2_b : block_matrix_decomposition_2) (hE : Eᵀ * E = 1) (hc : E.map (starRingEnd ℂ) = E)
section
include hc
theorem conj_commutes_with_conjugation (A : triplet_structure G) : monotone_sub (Eᵀ * A * E) = Eᵀ * monotone_sub A * E := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]
theorem expanded_congruence_difference : Eᵀ * (T' - monotone_sub T) * E = Eᵀ * T' * E - monotone_sub (Eᵀ * T * E) := by rw [conj_commutes_with_conjugation hc, Matrix.mul_sub, Matrix.sub_mul]
include hE
theorem transition_matrix_conjugated_identity : Eᵀ * ceil_t_pow E T' T = -((Eᵀ * T' * E - monotone_sub (Eᵀ * T * E)) * Eᵀ) := by
  simp only [← expanded_congruence_difference hc, Matrix.mul_sub _ (_ - _), Matrix.mul_sub _ 1, ← Matrix.mul_assoc, hE, Matrix.one_mul, Matrix.mul_one,
    sub_self, zero_sub]
theorem conjugated_transition_equation (rel : (T' - T) * (1 + E * Eᵀ * X) = ceil_t_pow E T T * X) :
    (Eᵀ * T' * E - monotone_sub (Eᵀ * T * E)) * (1 + Eᵀ * X * E) = Eᵀ * T * E - monotone_sub (Eᵀ * T * E) := by
  have := congrArg (Eᵀ * · * E) rel
  simp only [← Matrix.mul_assoc _ (ceil_t_pow E T T), transition_matrix_conjugated_identity hE hc] at this
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_assoc] at this ⊢
  linear_combination (norm := abel) this
include choice_H_plus_one_le_2_b
theorem transition_matrix_is_unit_matrix_conjugation_and_sylvester (h : T ∈ algebraic_structure_data_centralizer_adjoin_approximation E) (h' : T' ∈ algebraic_structure_data_centralizer_adjoin_approximation E) : IsUnit (ceil_t_pow E T' T) := by
  have n : -(E * (Eᵀ * T' * E - monotone_sub (Eᵀ * T * E))⁻¹ * Eᵀ) * ceil_t_pow E T' T = E * Eᵀ := by
    rw [neg_mul, Matrix.mul_assoc, transition_matrix_conjugated_identity hE hc, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ (unit_determinant_of_difference_in_set choice_H_plus_one_le_2_b h.2 h'.2)]
  generalize -(E * (Eᵀ * T' * E - monotone_sub (Eᵀ * T * E))⁻¹ * Eᵀ) = N at n
  exact IsUnit.of_mul_eq_one_right (N + 1 + (T' - monotone_sub T) * N) (by
    rw [add_mul, add_mul, mul_assoc, n, one_mul, ceil_t_pow]; abel)
theorem symmetry_preserved_under_linear_map (h : T ∈ algebraic_structure_data_centralizer_adjoin_approximation E) (witt_trunc_lift : (ceil_t_pow E T T * X).IsSymm) : (conjugation_linear_map_matrix_conjugation_and_sylvester_2 E (Eᵀ * T * E - monotone_sub (Eᵀ * T * E)) X).IsSymm := by
  have y : (Eᵀ * T * E - monotone_sub (Eᵀ * T * E))⁻¹.IsSymm := (h.2.1.sub (h.2.1.map (starRingEnd ℂ))).inv
  have : conjugation_linear_map_matrix_conjugation_and_sylvester_2 E (Eᵀ * T * E - monotone_sub (Eᵀ * T * E)) X = -((Eᵀ * T * E - monotone_sub (Eᵀ * T * E))⁻¹ * (Eᵀ * (ceil_t_pow E T T * X) * E) *
      (Eᵀ * T * E - monotone_sub (Eᵀ * T * E))⁻¹) := by
    rw [← Matrix.mul_assoc Eᵀ, transition_matrix_conjugated_identity hE hc, Matrix.neg_mul, Matrix.neg_mul, mul_neg, neg_mul, neg_neg, Matrix.mul_assoc _ Eᵀ,
      Matrix.mul_assoc _ (Eᵀ * X), nonsing_inv_mul_cancel_left _ _ (unit_determinant_of_difference_in_set choice_H_plus_one_le_2_b h.2 h.2)]; rfl
  rw [this]
  refine IsSymm.neg ?_
  rw [IsSymm, transpose_mul, transpose_mul, y.eq, transpose_mul, transpose_mul, witt_trunc_lift.eq, transpose_transpose]
  simp only [Matrix.mul_assoc]
theorem pointwise_algebraic_independence_and_height_bound (h : T ∈ algebraic_structure_data_centralizer_adjoin_approximation E) (witt_trunc_lift : (ceil_t_pow E T T * X).IsSymm) (hs : conjugation_linear_map_matrix_conjugation_and_sylvester_2 E (Eᵀ * T * E - monotone_sub (Eᵀ * T * E)) X ∈ p_adic_norm_bound (Eᵀ * T * E)) :
    IsUnit (1 + E * Eᵀ * X).det ∧ ∀ T', (T' - T) * (1 + E * Eᵀ * X) = ceil_t_pow E T T * X → T' ∈ algebraic_structure_data_centralizer_adjoin_approximation E := by
  have u := unit_determinant_of_difference_in_set choice_H_plus_one_le_2_b h.2 h.2
  obtain ⟨a, -, b⟩ := (choice_H_plus_one_le_2_b g _ h.2).2.1 _ hs
  have x : 1 + Eᵀ * X * E = ((Eᵀ * T * E - monotone_sub (Eᵀ * T * E))⁻¹ + conjugation_linear_map_matrix_conjugation_and_sylvester_2 E _ X) * (Eᵀ * T * E - monotone_sub (Eᵀ * T * E)) :=
    (congrArg₂ (· + ·) (nonsing_inv_mul _ u).symm (nonsing_inv_mul_cancel_right _ _ u).symm).trans (add_mul _ _ _).symm
  have k : IsUnit (1 + E * Eᵀ * X).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, x, det_mul]; exact b.isUnit.mul u
  refine ⟨k, fun T' rel => ⟨?_, ?_⟩⟩
  · have k' := (isUnit_iff_isUnit_det _).2 k
    have etale_and_subring : (E * Eᵀ)ᵀ = E * Eᵀ := transpose_mul _ _
    have r := congrArg transpose rel
    have s := witt_trunc_lift.eq
    rw [s] at r
    simp only [transpose_mul (_ - _), transpose_mul _ X, transpose_sub, transpose_add, transpose_one, etale_and_subring, h.1.eq,
      show (monotone_sub T)ᵀ = monotone_sub T from (h.1.map _).eq] at r s
    refine k'.mul_left_injective (((isUnit_transpose _).2 k').mul_right_injective ?_)
    simp only [transpose_add, transpose_mul _ X, transpose_one, etale_and_subring, ceil_t_pow] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) r * (1 + e * X) - (1 + Xᵀ * e) * rel - s * e * X
  · have r := conjugated_transition_equation hE hc rel
    rw [x, ← mul_assoc, ((isUnit_iff_isUnit_det _).2 u).mul_eq_right] at r
    exact (sub_eq_iff_eq_add'.1 (inv_eq_left_inv r).symm).symm.subst (motive := (· ∈ symm_implies g)) a
theorem exists_tau_matching_JQ (h : T ∈ algebraic_structure_data_centralizer_adjoin_approximation E) (h' : T' ∈ algebraic_structure_data_centralizer_adjoin_approximation E) : ∃ X, (T' - T) * (1 + E * Eᵀ * X) = ceil_t_pow E T T * X ∧
    conjugation_linear_map_matrix_conjugation_and_sylvester_2 E (Eᵀ * T * E - monotone_sub (Eᵀ * T * E)) X ∈ p_adic_norm_bound (Eᵀ * T * E) := by
  obtain ⟨X, e⟩ : ∃ X, ceil_t_pow E T' T * X = T' - T :=
    ⟨_, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (transition_matrix_is_unit_matrix_conjugation_and_sylvester choice_H_plus_one_le_2_b hE hc h h'))⟩
  have rel : (T' - T) * (1 + E * Eᵀ * X) = ceil_t_pow E T T * X := by
    simp only [ceil_t_pow] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) -e
  have r := congrArg (· * (Eᵀ * T * E - monotone_sub (Eᵀ * T * E))⁻¹) (conjugated_transition_equation hE hc rel)
  simp only [mul_nonsing_inv _ (unit_determinant_of_difference_in_set choice_H_plus_one_le_2_b h.2 h.2), mul_assoc (_ - _), add_mul, one_mul] at r
  exact ⟨X, rel, (sub_eq_iff_eq_add'.2 (inv_eq_right_inv r)).subst (motive := (· ∈ p_adic_norm_bound _)) ((choice_H_plus_one_le_2_b g _ h.2).1 _ h'.2).1⟩

theorem p_adic_lift_bound (u1 : beta_representation_prop) (double_submodule_via_product : derivation_integrality) {H : triplet_structure G → matrix_over G ℂ}
    (hH : ∀ T ∈ algebraic_structure_data_centralizer_adjoin_approximation E, IsUnit (apply_group_element_at_index (E * Eᵀ) T).det ∧ H T * apply_group_element_at_index (E * Eᵀ) T = apply_group_element_at_index (E * Eᵀ) T * quotient_ker_one_minus_sigma_mod_range) (h : T ∈ algebraic_structure_data_centralizer_adjoin_approximation E)
    {W : Submodule ℂ (matrix_over G ℂ)} (h_mu_property : hypothesis_structure_nonzero_weights (H T) W) (witt_trunc_lift : ∀ Z ∈ W.map (ev T), Z.IsSymm) {n : ℕ}
    (hn : n = Module.finrank ℂ (W.map (ev T))) : ∃ (D : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → triplet_structure G) (Ξ : Fin n → triplet_structure G),
    (IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = {T' ∈ algebraic_structure_data_centralizer_adjoin_approximation E | H T' - H T ∈ W}) ∧ matrix_analytic_on ℂ Φ D ∧ LinearIndependent ℂ Ξ ∧
    (∀ w ∈ D, ∃ k : triplet_structure G, k.det ≠ 0 ∧ extract_row_from_torus (Φ w) * k = apply_group_element_at_index (E * Eᵀ) T * fromRows (1 : triplet_structure G) (∑ i, w i • Ξ i)) ∧
    (∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
      ∀ Z, Z ∈ W.map (ev (Φ w)) ↔ ∃ y, Z = of (fderiv ℂ (fun w i j => Φ w i j) w y)) ∧
    ∀ W', hypothesis_structure_nonzero_weights (H T) W' → ∃ U : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ U = Module.finrank ℂ ((W ⊓ W').map (ev T)) ∧
      (∀ w ∈ D, Φ w ∈ {T' ∈ algebraic_structure_data_centralizer_adjoin_approximation E | H T' - H T ∈ W'} ↔ w ∈ U) ∧
      ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ W'.map (ev T) ↔ y ∈ U := by
  obtain ⟨u, hT⟩ := hH T h
  have K := transition_matrix_is_unit_matrix_conjugation_and_sylvester choice_H_plus_one_le_2_b hE hc h h
  have K' := (isUnit_iff_isUnit_det _).1 K
  have e0 : ∀ W, hypothesis_structure_nonzero_weights (H T) W → ∀ X, ceil_t_pow E T T * X ∈ W.map (ev T) ↔ matrix_conjugate (apply_group_element_at_index (E * Eᵀ) T) (lo G X) ∈ W := fun W g X => by
    rw [eigenvalue_iff_charpoly_root u (X := 0) (by simp) g.1 hT g.2.2 (by simp) (by simp), mul_zero, add_zero, mul_one]
    exact ⟨fun ⟨ζ, a, b⟩ => K.mul_right_injective b ▸ a, fun a => ⟨X, a, rfl⟩⟩
  have ln : ∀ W, hypothesis_structure_nonzero_weights (H T) W → ∀ T' ∈ algebraic_structure_data_centralizer_adjoin_approximation E, ∀ X, (T' - T) * (1 + E * Eᵀ * X) = ceil_t_pow E T T * X → conjugation_linear_map_matrix_conjugation_and_sylvester_2 E _ X ∈ p_adic_norm_bound (Eᵀ * T * E) →
      (H T' - H T ∈ W ↔ matrix_conjugate (apply_group_element_at_index (E * Eᵀ) T) (lo G X) ∈ W) := fun W g T' a X rel s =>
    (to_nat_primrec choice_H_plus_one_le_2_b h.2 s (nonsing_inv_mul_cancel_right _ (Eᵀ * X * E) (unit_determinant_of_difference_in_set choice_H_plus_one_le_2_b h.2 h.2)).symm).elim fun k ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ =>
      linear_combination_of_evaluations u rel g.1 hT g.2.2 (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul])
        (by simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]) g.2.1 (hH T' a).2 fun ζ z =>
          generalized_sylvester_positive_definite_trivial matrix_right_inverse matrix_left_inverse unit_shift_lemma (by rw [conj_commutes_with_conjugation hc]; simpa only [Matrix.mul_assoc] using z)
  obtain ⟨L, L1, L2⟩ : ∃ L : (Fin n → ℂ) →ₗ[ℂ] triplet_structure G, Function.Injective L ∧
      LinearMap.range (LinearMap.mulLeft ℂ (ceil_t_pow E T T) ∘ₗ L) = W.map (ev T) := by
    let b := (Module.finBasisOfFinrankEq ℂ _ hn.symm).equivFun.symm
    refine ⟨LinearMap.mulLeft ℂ (ceil_t_pow E T T)⁻¹ ∘ₗ (Submodule.subtype _ ∘ₗ b.toLinearMap), ((isUnit_nonsing_inv_iff.2 K).mul_right_injective.comp
      (Subtype.val_injective.comp b.injective) :), ?_⟩
    rw [← LinearMap.comp_assoc, ← LinearMap.mulLeft_mul, mul_nonsing_inv _ K', LinearMap.mulLeft_one, LinearMap.id_comp,
      LinearMap.range_comp_of_range_eq_top _ b.range, Submodule.range_subtype]
  have pade_approximation_main : ∀ w, ceil_t_pow E T T * L w ∈ W.map (ev T) := fun w => L2.le ⟨w, rfl⟩
  have analytic_coordinate_subalgebra : ∀ X, matrix_conjugate (apply_group_element_at_index (E * Eᵀ) T) (lo G X) ∈ W → ∃ w, L w = X := fun X a =>
    (L2.ge ((e0 W h_mu_property X).2 a)).imp fun w b => K.mul_right_injective b
  obtain ⟨-, -, c0, matrix_map_subtype, ⟨O, one_le_I_one, one_le_two_pow_nat⟩, -⟩ := choice_H_plus_one_le_2_b g _ h.2
  let S := conjugation_linear_map_matrix_conjugation_and_sylvester_2 E (Eᵀ * T * E - monotone_sub (Eᵀ * T * E)) ∘ₗ L
  have P := fun w (a : w ∈ S ⁻¹' p_adic_norm_bound (Eᵀ * T * E)) => pointwise_algebraic_independence_and_height_bound choice_H_plus_one_le_2_b hE hc h (witt_trunc_lift _ (pade_approximation_main w)) a
  have z : 0 ∈ S ⁻¹' p_adic_norm_bound (Eᵀ * T * E) := (c0.trans S.map_zero.symm).subst (motive := (· ∈ p_adic_norm_bound _)) ((choice_H_plus_one_le_2_b g _ h.2).1 _ h.2).1
  have a1 := affine_substitution T (LinearMap.mulLeft ℂ (monotone_sub T * (E * Eᵀ) + (1 - E * Eᵀ)) ∘ₗ L)
  have a2 := affine_substitution 1 (LinearMap.mulLeft ℂ (E * Eᵀ) ∘ₗ L)
  obtain ⟨analytic, good_dim⟩ := (u1 ℂ _ _).1 _ _ _ _ _ (a1 _).1 (((u1 ℂ _ _).2.2 _ _ (a2 _).1).2.2 fun w a => (P w a).1.ne_zero)
  simp only [(a1 ∅).2] at good_dim
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → ℂ) → triplet_structure G, Φ = fun w => (T + (monotone_sub T * (E * Eᵀ) + (1 - E * Eᵀ)) * L w) * (1 + E * Eᵀ * L w)⁻¹ :=
    ⟨_, rfl⟩
  replace analytic : matrix_analytic_on ℂ Φ _ := hΦ ▸ analytic
  have rel : ∀ w ∈ S ⁻¹' p_adic_norm_bound (Eᵀ * T * E), (Φ w - T) * (1 + E * Eᵀ * L w) = ceil_t_pow E T T * L w := fun w a => by
    rw [sub_mul, hΦ, nonsing_inv_mul_cancel_right _ _ (P w a).1, ceil_t_pow]
    generalize E * Eᵀ = e
    noncomm_ring
  have d : ∀ w ∈ S ⁻¹' p_adic_norm_bound (Eᵀ * T * E), ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) w y) * (1 + E * Eᵀ * L w) =
      ceil_t_pow E (Φ w) T * L y := fun w a y => by
    rw [finite_dimensional_join fun i j => analytic i j w a, hΦ]
    refine (congrArg (· * _) (good_dim w a y)).trans ?_
    rw [(double_submodule_via_product ℂ _ _ _ w y (a2 _).1 (P w a).1.ne_zero).1, (a2 ∅).2]
    have := nonsing_inv_mul _ (P w a).1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ceil_t_pow]
    generalize E * Eᵀ = e at this ⊢
    generalize (1 + e * L w)⁻¹ = k at this ⊢
    linear_combination (norm := noncomm_ring)
      ((monotone_sub T * e + (1 - e)) * L y - (T + (monotone_sub T * e + (1 - e)) * L w) * (k * (e * L y))) * this
  have k : ∀ w ∈ S ⁻¹' p_adic_norm_bound (Eᵀ * T * E), IsUnit (1 + E * Eᵀ * L w) := fun w a => (isUnit_iff_isUnit_det _).2 (P w a).1
  have m := fun w a => (P w a).2 _ (rel w a)
  have p0 : Φ 0 = T := by simp [hΦ]
  refine ⟨_, Φ, L ∘ Pi.basisFun ℂ _, ⟨?_, matrix_map_subtype.linear_preimage (S.restrictScalars ℝ), z, p0, ?_⟩, analytic,
    (Pi.basisFun ℂ _).linearIndependent.map' L (LinearMap.ker_eq_bot.2 L1), fun w a => ⟨_, (P w a).1.ne_zero, ?_⟩,
    fun w a => ⟨fun y y' e => L1 ((transition_matrix_is_unit_matrix_conjugation_and_sylvester choice_H_plus_one_le_2_b hE hc h (m w a)).mul_right_injective
      ((d w a y).symm.trans ((congrArg (of · * _) e).trans (d w a y')))), fun Z => ?_⟩, fun W' g' =>
    ⟨(W'.map (ev T)).comap (LinearMap.mulLeft ℂ (ceil_t_pow E T T) ∘ₗ L), ?_, fun w a =>
      (and_iff_right (m w a)).trans ((ln W' g' _ (m w a) _ (rel w a) a).trans (e0 W' g' _).symm), fun y => ?_⟩⟩
  · convert one_le_I_one.preimage S.continuous_of_finiteDimensional using 1
    exact Set.ext fun w => by rw [one_le_two_pow_nat]; exact and_iff_left (symmetry_preserved_under_linear_map choice_H_plus_one_le_2_b hE hc h (witt_trunc_lift _ (pade_approximation_main w)))
  · refine Set.ext fun T' => ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro ⟨w, a, rfl⟩
      exact ⟨m w a, (ln W h_mu_property _ (m w a) _ (rel w a) a).2 ((e0 W h_mu_property _).1 (pade_approximation_main w))⟩
    · obtain ⟨X, r, s⟩ := exists_tau_matching_JQ choice_H_plus_one_le_2_b hE hc h a
      obtain ⟨w, rfl⟩ := analytic_coordinate_subalgebra X ((ln W h_mu_property _ a X r s).1 b)
      exact ⟨w, s, sub_left_injective ((k w s).mul_left_injective ((rel w s).trans r.symm))⟩
  · simp only [Function.comp, ← map_smul, ← map_sum]
    exact (factorization_identity_matrix_conjugation_and_sylvester (rel w a)).trans (congrArg (fun y => _ * fromRows (1 : triplet_structure G) (L y)) ((Pi.basisFun ℂ _).sum_repr w).symm)
  · rw [eigenvalue_iff_charpoly_root u (rel w a) h_mu_property.1 hT h_mu_property.2.2 ((e0 W h_mu_property _).1 (pade_approximation_main w)) (k w a)]
    exact ⟨fun ⟨ζ, b, c⟩ => (analytic_coordinate_subalgebra ζ b).imp fun y (e : L y = ζ) => (k w a).mul_left_injective (c.trans (e ▸ (d w a y).symm)),
      fun ⟨y, e⟩ => ⟨L y, (e0 W h_mu_property _).1 (pade_approximation_main y), e ▸ d w a y⟩⟩
  · rw [(Submodule.equivMapOfInjective _ (show Function.Injective (LinearMap.mulLeft ℂ (ceil_t_pow E T T) ∘ₗ L) from
      K.mul_right_injective.comp L1) _).finrank_eq, Submodule.map_comap_eq, L2]
    refine congrArg (fun U : Submodule ℂ (triplet_structure G) => Module.finrank ℂ U) (le_antisymm (fun Z ⟨a, b⟩ => ?_) (Submodule.map_inf_le _))
    obtain ⟨X, rfl⟩ : ∃ X, Z = ceil_t_pow E T T * X := ⟨_, (mul_nonsing_inv_cancel_left _ _ K').symm⟩
    have := ev_conj_map_identity u (X := 0) (T' := T) (by simp) 0 0 X 0
    simp only [mul_zero, add_zero, mul_one, sub_zero] at this
    exact ⟨_, ⟨(e0 W h_mu_property X).1 a, (e0 W' g' X).1 b⟩, this⟩
  · have := d 0 z y
    rw [map_zero, mul_zero, add_zero, mul_one, p0] at this
    exact this ▸ Iff.rfl
end

end theta_series_lie_algebra.saturation_subalgebra
