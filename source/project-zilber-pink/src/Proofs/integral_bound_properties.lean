module

public import Proofs.valuation_approximation_functional

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weighted_sum_splitting.mirror_pair_structure
open main_implication_framework

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : mirror_pair_structure P Z Ω) {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

def integral_bound_exists_valuation_approximation_2 (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type)
    (_ : ∀ v, Fintype (Y' v)) (T : (∀ v, Y' v) → ℚ),
    Integral B ∧ B ≠ 0 ∧ sign_type_approximation_property D.O (proj_second_component (push Sum.inl B) U) T ∧ D.has_integral_bound T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem integral_bound_exists_valuation_approximation_2.mono (h : D.integral_bound_exists_valuation_approximation_2 U r) (hr : r ≤ r') : D.integral_bound_exists_valuation_approximation_2 U r' := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0, hT, hP.mono (by nlinarith [D.phi_positive B])⟩

omit [∀ v, Fintype (Y v)] in
theorem integral_bound_exists_valuation_approximation_2.s_nonneg (h : D.integral_bound_exists_valuation_approximation_2 U r) : 0 ≤ r := by
  obtain ⟨X, _, B, Y', _, T, -, -, -, hP⟩ := h
  exact (mul_nonneg_iff_of_pos_right (D.phi_positive B)).1 hP.s_nonneg

variable [Nonempty P]

theorem integral_bound_exists_valuation_approximation_2.lift_zmod_equidistribution_approximation {W : (∀ v, Y' v) → ℚ} (h : D.integral_bound_exists_valuation_approximation_2 U r) (hW : approximation_data_structure_inner_product_convergence W U) : D.integral_bound_exists_valuation_approximation_2 W r := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0,
    sign_type_approximation_property.dominates_add_le hP.filtration_element_integral ((approximation_data_structure_inner_product_convergence.identity_2 _).proj_second_component hW) hT, hP⟩

theorem exists_integral_equivalent_valuation_approximation_2_3 {V : Type} {A : V → Type} [Fintype V] [DecidableEq V]
    [Nonempty V] [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) :
    ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ approximation_data_structure_inner_product_convergence T T' ∧ approximation_data_structure_inner_product_convergence T' T := by
  obtain ⟨q, hq, hT⟩ := exists_positive_scalar_integral T
  refine ⟨_, hT, ?_, approximation_data_structure_inner_product_convergence.smul _ T⟩
  simpa [hq.ne'] using approximation_data_structure_inner_product_convergence.smul (q : ℚ)⁻¹ ((q : ℚ) • T)

theorem integral_bound_exists_valuation_approximation_2.self (U : (∀ v, Y v) → ℚ) : D.integral_bound_exists_valuation_approximation_2 U (D.u U) := by
  obtain ⟨U', hU', h, h'⟩ := exists_integral_equivalent_valuation_approximation_2_3 U
  have hB : Integral (1 : (P → Unit) → ℚ) := fun _ => ⟨1, by simp⟩
  have hI := (hB.push Sum.inl).proj_second_component hU'
  refine ⟨fun _ => Unit, inferInstance, 1, _, _, _, hB, one_ne_zero,
    sign_type_approximation_property.existence_from_fintype_bound hI ((approximation_data_structure_inner_product_convergence.identity_2 _).proj_second_component h),
    (has_integral_bound.self hI).mono (le_of_eq ?_)⟩
  rw [D.u_multiplicative, D.u_push_eq_phi_valuation_approximation_2_3 one_ne_zero, (D.u_monotone_valuation_approximation_2_3 h').antisymm (D.u_monotone_valuation_approximation_2_3 h), mul_comm]

theorem integral_bound_exists_valuation_approximation_2.add (h : D.integral_bound_exists_valuation_approximation_2 U r) (h' : D.integral_bound_exists_valuation_approximation_2 U' r') : D.integral_bound_exists_valuation_approximation_2 (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.s_nonneg)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.s_nonneg)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', k_nonneg, hT', hP'⟩ := h'
  have valuation_subring_integral : T ≠ 0 := fun e => mul_ne_zero_2 (push_nonzero_2 h0 _) hU (vanishing_of_zero_pairing (e ▸ hT))
  have log_lower_bound : T' ≠ 0 := fun e => mul_ne_zero_2 (push_nonzero_2 k_nonneg _) hU' (vanishing_of_zero_pairing (e ▸ hT'))
  obtain ⟨V, hV, prime_lift⟩ := (hP.proj_second_component (hB'.push Sum.inl)).exists_sum_bound (hP'.proj_second_component (hB.push Sum.inl))
    (mul_ne_zero_2 valuation_subring_integral (push_nonzero_2 k_nonneg _)) (mul_ne_zero_2 log_lower_bound (push_nonzero_2 h0 _))
    (S := proj_second_component (push Sum.inl (proj_second_component B B')) U) (S' := proj_second_component (push Sum.inl (proj_second_component B B')) U')
    (sign_type_approximation_property.dominates_add_le (hP.filtration_element_integral.proj_second_component (hB'.push _)) (approximation_data_structure_inner_product_convergence.sub'
      (fun _ z => ((fun p => (z.1 p).1, z.2), fun p => (z.1 p).2)) fun _ => mul_right_comm _ _ _)
      (hT.proj_second_component _ (hB'.push Sum.inl)))
    (sign_type_approximation_property.dominates_add_le (hP'.filtration_element_integral.proj_second_component (hB.push _)) (approximation_data_structure_inner_product_convergence.sub'
      (fun _ z => ((fun p => (z.1 p).2, z.2), fun p => (z.1 p).1)) fun _ => mul_rotate _ _ _)
      (hT'.proj_second_component _ (hB.push Sum.inl)))
  refine ⟨fun p => X p × X' p, inferInstance, proj_second_component B B', _, inferInstance, V, hB.proj_second_component hB',
    mul_ne_zero_2 h0 k_nonneg, ?_, prime_lift.mono (le_of_eq ?_)⟩
  · convert hV using 1; ext; simp [proj_second_component, mul_add]
  · rw [D.u_push_eq_phi_valuation_approximation_2_3 h0, D.u_push_eq_phi_valuation_approximation_2_3 k_nonneg, D.phi_multiplicative_valuation_approximation_2 h0 k_nonneg]; ring

theorem integral_bound_exists_valuation_approximation_2.integral_map_bound (h : D.integral_bound_exists_valuation_approximation_2 U r) (W : (∀ v, Y' v) → ℚ) :
    D.integral_bound_exists_valuation_approximation_2 (proj_second_component W U) (D.u W * r) := by
  obtain ⟨W', hW', hWW', h_structure_equiv⟩ := exists_integral_equivalent_valuation_approximation_2_3 W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine ⟨X, inferInstance, B, _, inferInstance, _, hB, h0,
    sign_type_approximation_property.dominates_add_le (hP.filtration_element_integral.proj_second_component hW') ((approximation_data_structure_inner_product_convergence.sub'
    (fun _ z => ((z.1, z.2.2), z.2.1)) fun _ => by unfold proj_second_component; ring).trans
    ((approximation_data_structure_inner_product_convergence.identity_2 _).proj_second_component hWW')) (hT.proj_second_component _ hW'), (hP.proj_second_component hW').mono (le_of_eq ?_)⟩
  rw [(D.u_monotone_valuation_approximation_2_3 h_structure_equiv).antisymm (D.u_monotone_valuation_approximation_2_3 hWW')]; ring

theorem integral_bound_exists_valuation_approximation_2.integral_injective_bound {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0)
    (h : D.integral_bound_exists_valuation_approximation_2 (proj_second_component (push Sum.inl T) U) r) : D.integral_bound_exists_valuation_approximation_2 U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', hTT', h_mul_eq_smul⟩ := exists_integral_equivalent_valuation_approximation_2_3 T
  obtain ⟨X₁, _, B, Y₁, _, S, hB, hB0, hS, hP⟩ := h
  have k_nonneg : T' ≠ 0 := hTT'.equiv_nonzero_T h0
  have hφ : D.φ T' = D.φ T := by
    rw [← D.u_push_eq_phi_valuation_approximation_2_3 k_nonneg, ← D.u_push_eq_phi_valuation_approximation_2_3 h0,
      (D.u_monotone_valuation_approximation_2_3 (h_mul_eq_smul.push _)).antisymm (D.u_monotone_valuation_approximation_2_3 (hTT'.push _))]
  refine ⟨fun p => X₁ p × X p, inferInstance, proj_second_component B T', _, inferInstance, S, hB.proj_second_component hT',
    mul_ne_zero_2 hB0 k_nonneg, sign_type_approximation_property.dominates_add_le hP.filtration_element_integral
    ((approximation_data_structure_inner_product_convergence.sub' (fun _ z => (fun p => (z.1 p).1, (fun p => (z.1 p).2, z.2)))
    fun _ => mul_assoc _ _ _).trans ((approximation_data_structure_inner_product_convergence.identity_2 _).proj_second_component ((h_mul_eq_smul.push _).proj_second_component (approximation_data_structure_inner_product_convergence.identity_2 _)))) hS,
    hP.mono (le_of_eq ?_)⟩
  rw [D.phi_multiplicative_valuation_approximation_2 hB0 k_nonneg, hφ]; field_simp [(D.phi_positive T).ne']

theorem integral_bound_exists_valuation_approximation_2.integral_domination_bound {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : sign_type_approximation_property D.O S T)
    (h : D.integral_bound_exists_valuation_approximation_2 (proj_second_component T U) r) : D.integral_bound_exists_valuation_approximation_2 (proj_second_component S U) r := by
  obtain ⟨U₁, hU₁, valuation_approx, h_map_le_map2⟩ := exists_integral_equivalent_valuation_approximation_2_3 U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hR, hP⟩ := h
  have h2 := sign_type_approximation_property.dominates_add_le hP.filtration_element_integral (((approximation_data_structure_inner_product_convergence.identity_2 T).proj_second_component ((approximation_data_structure_inner_product_convergence.identity_2 _).proj_second_component h_map_le_map2)).trans
    (approximation_data_structure_inner_product_convergence.sub' (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _)) hR
  refine ⟨X, inferInstance, B, _, inferInstance, R, hB, h0, sign_type_approximation_property.dominates_add_le hP.filtration_element_integral ((approximation_data_structure_inner_product_convergence.sub'
    (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _).trans
    ((approximation_data_structure_inner_product_convergence.identity_2 S).proj_second_component ((approximation_data_structure_inner_product_convergence.identity_2 _).proj_second_component valuation_approx)))
    ((hST.proj_second_component _ ((hB.push Sum.inl).proj_second_component hU₁)).trans hP.filtration_element_integral h2), hP⟩

theorem integral_bound_exists_valuation_approximation_2.lam_ge_1 (h : D.integral_bound_exists_valuation_approximation_2 (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine (le_mul_iff_one_le_left (D.phi_positive B)).1 (hP.le h0 (sign_type_approximation_property.dominates_add_le hP.filtration_element_integral
    (approximation_data_structure_inner_product_convergence.sub' (fun _ x => (x, ())) fun _ => (mul_one _).symm) hT))

variable (D)

noncomputable def ν (U : cone_color_count.indexed_function ℚ (P ⊕ Z)) : ℝ := sInf {r | D.integral_bound_exists_valuation_approximation_2 U.f r}

variable {D} {A A' : cone_color_count.indexed_function ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem nu_upper_from_bound (h : D.integral_bound_exists_valuation_approximation_2 A.f r) : D.ν A ≤ r :=
  csInf_le ⟨0, fun _ hr => integral_bound_exists_valuation_approximation_2.s_nonneg hr⟩ h

theorem nu_lower_from_all_bounds (h : ∀ r', D.integral_bound_exists_valuation_approximation_2 A.f r' → r ≤ r') : r ≤ D.ν A :=
  le_csInf ⟨_, integral_bound_exists_valuation_approximation_2.self A.f⟩ h

theorem nu_scaled_bound {c : ℝ} (hc : 0 < c) (h : ∀ r, D.integral_bound_exists_valuation_approximation_2 A.f r → D.integral_bound_exists_valuation_approximation_2 A'.f (c * r)) :
    D.ν A' ≤ c * D.ν A :=
  (div_le_iff₀' hc).1 (nu_lower_from_all_bounds fun r hr => (div_le_iff₀' hc).2 (nu_upper_from_bound (h r hr)))

theorem order_dual_integral_bound : cone_color_count.subadditive_monotone_functional D.ν where
  mono S T H := nu_lower_from_all_bounds fun r hr => nu_upper_from_bound (hr.lift_zmod_equidistribution_approximation H)
  add X _ F G := sub_le_iff_le_add.1 (nu_lower_from_all_bounds fun r hr =>
    sub_le_comm.1 (nu_lower_from_all_bounds fun r' hr' => sub_le_iff_le_add'.2 (nu_upper_from_bound (hr.add hr'))))
  zero X _ := le_antisymm (nu_upper_from_bound ((integral_bound_exists_valuation_approximation_2.self 0).mono D.transfer_u_zero.le)) (nu_lower_from_all_bounds fun _ hr => hr.s_nonneg)

theorem nu_of_one_eq_one : D.ν 1 = 1 := by
  have hu : D.u (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = 1 := by
    rw [D.u_nonzero_formula (by exact one_ne_zero), of_constant_one_weighted_entropy_extension]; simp
  exact le_antisymm (nu_upper_from_bound (hu ▸ integral_bound_exists_valuation_approximation_2.self _)) (nu_lower_from_all_bounds fun _ hr => hr.lam_ge_1)

end entropy_decomposition_determinant.weighted_sum_splitting.mirror_pair_structure
