module

public import Proofs.valuation_approx_bound

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weighted_sum_splitting_2.mirror_pair_structure
open main_implication_framework

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : mirror_pair_structure P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def def_approximation_property_valuation_approximation_2 (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ subexponential_approximation D.O (kronecker_2 (push Sum.inl B) U) T ∧ D.integral_approximation_valuation_approximation_2 T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem def_approximation_property_valuation_approximation_2.mono (h : D.def_approximation_property_valuation_approximation_2 U r) (hr : r ≤ r') : D.def_approximation_property_valuation_approximation_2 U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.phi_positivity B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem def_approximation_property_valuation_approximation_2.nonneg_s (h : D.def_approximation_property_valuation_approximation_2 U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.nonneg_s (D.phi_positivity B)

variable [Nonempty P]

theorem def_approximation_property_valuation_approximation_2.project_x {W : (∀ v, Y' v) → ℚ} (h : D.def_approximation_property_valuation_approximation_2 U r) (hW : approximation_data_structure_inner_product_convergence W U) : D.def_approximation_property_valuation_approximation_2 W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.approx_le_add_right hT.to_function_integral ((approximation_data_structure_inner_product_convergence.Le_refl _).kronecker_2 hW), hT⟩

theorem exists_integral_equivalent_valuation_approximation_2_2 {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ approximation_data_structure_inner_product_convergence T T' ∧ approximation_data_structure_inner_product_convergence T' T := by
  obtain ⟨q, hq, hT⟩ := exists_positive_scalar_integral T
  have := approximation_data_structure_inner_product_convergence.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, approximation_data_structure_inner_product_convergence.smul _ T⟩

theorem def_approximation_property_valuation_approximation_2.self (U : (∀ v, Y v) → ℚ) : D.def_approximation_property_valuation_approximation_2 U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := exists_integral_equivalent_valuation_approximation_2_2 U
  refine ⟨fun _ => Unit, inferInstance, constant_on_finset_indicator univ, Y, inferInstance, T, basis_element_integral _, basis_element_nonzero_entropy_decomposition_determinant _,
    subexponential_approximation.integral_subrelation_of_dominates hT (approximation_data_structure_inner_product_convergence.trans ?_ h₁), (integral_approximation_valuation_approximation_2.self hT).mono ?_⟩
  · exact approximation_data_structure_inner_product_convergence.sub' (fun _ => Prod.snd) fun x => by simp [kronecker_2, push, constant_on_finset_indicator]
  · rw [φ, D.F.mem_and_inv_mem_implies_reduction_nonzero]
    simpa using D.u_monotone_valuation_approximation_2_2 h₂

theorem def_approximation_property_valuation_approximation_2.add (h : D.def_approximation_property_valuation_approximation_2 U r) (h' : D.def_approximation_property_valuation_approximation_2 U' r') : D.def_approximation_property_valuation_approximation_2 (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.nonneg_s)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.nonneg_s)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', k_nonneg_2, hle', hT'⟩ := h'
  have kernel_nonzero : T ≠ 0 := fun e => mul_ne_zero_2 (push_nonzero h0 _) hU (subexponential_approximation_vanishing_implies_zero (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => mul_ne_zero_2 (push_nonzero k_nonneg_2 _) hU' (subexponential_approximation_vanishing_implies_zero (e ▸ hle'))
  have p₁ := hT.kronecker_2 (hB'.push Sum.inl)
  have p₂ := hT'.kronecker_2 (hB.push Sum.inl)
  have l₁ : subexponential_approximation D.O (kronecker_2 (push Sum.inl (kronecker_2 B B')) U) (kronecker_2 T (push Sum.inl B')) :=
    (hle.kronecker_2 _ (hB'.push _)).approx_le_add_right p₁.to_function_integral <| approximation_data_structure_inner_product_convergence.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : subexponential_approximation D.O (kronecker_2 (push Sum.inl (kronecker_2 B B')) U') (kronecker_2 T' (push Sum.inl B)) :=
    (hle'.kronecker_2 _ (hB.push _)).approx_le_add_right p₂.to_function_integral <| approximation_data_structure_inner_product_convergence.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [kronecker_2, push]; ring
  obtain ⟨R, hR, growth_bound_extraction⟩ := p₁.order_add_fibered_T p₂ (mul_ne_zero_2 kernel_nonzero (push_nonzero k_nonneg_2 _)) (mul_ne_zero_2 hne' (push_nonzero h0 _)) l₁ l₂
  refine ⟨_, inferInstance, kronecker_2 B B', _, inferInstance, R, hB.kronecker_2 hB', mul_ne_zero_2 h0 k_nonneg_2, ?_, growth_bound_extraction.mono (le_of_eq ?_)⟩
  · rwa [show kronecker_2 (push Sum.inl (kronecker_2 B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.u_push_eq_phi_valuation_approximation_2_2 h0, D.u_push_eq_phi_valuation_approximation_2_2 k_nonneg_2, D.phi_multiplicativity h0 k_nonneg_2]
    ring

theorem def_approximation_property_valuation_approximation_2.comp_smul_2 (h : D.def_approximation_property_valuation_approximation_2 U r) (W : (∀ v, Y' v) → ℚ) : D.def_approximation_property_valuation_approximation_2 (kronecker_2 W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := exists_integral_equivalent_valuation_approximation_2_2 W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.kronecker_2 hW
  refine def_approximation_property_valuation_approximation_2.project_x (U := kronecker_2 W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.kronecker_2 _ hW).approx_le_add_right p.to_function_integral ?_, p.mono ?_⟩ (h₁.kronecker_2 (approximation_data_structure_inner_product_convergence.Le_refl U))
  · exact approximation_data_structure_inner_product_convergence.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [kronecker_2]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.u_monotone_valuation_approximation_2_2 h₂) hT.nonneg_s
      _ = _ := by ring

theorem def_approximation_property_valuation_approximation_2.inv_phi_mul {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.def_approximation_property_valuation_approximation_2 (kronecker_2 (push Sum.inl T) U) r) :
    D.def_approximation_property_valuation_approximation_2 U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := exists_integral_equivalent_valuation_approximation_2_2 T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.project_x ((h₂.push Sum.inl).kronecker_2 (approximation_data_structure_inner_product_convergence.Le_refl U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.project_x h₂ id) (D.F.project_x h₁ id)]
  refine ⟨_, inferInstance, kronecker_2 B T', Y₁, _, R, hB.kronecker_2 hT', mul_ne_zero_2 hB0 (h₁.ne_zero_of_equiv h0),
    hle.approx_le_add_right hR.to_function_integral ?_, hR.mono (le_of_eq ?_)⟩
  · exact approximation_data_structure_inner_product_convergence.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.phi_multiplicativity hB0 (h₁.ne_zero_of_equiv h0), hφ]
    field_simp [(D.phi_positivity T).ne']

theorem def_approximation_property_valuation_approximation_2.equivalence_preserves_valuation_approximation_2 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : subexponential_approximation D.O S T) (h : D.def_approximation_property_valuation_approximation_2 (kronecker_2 T U) r) :
    D.def_approximation_property_valuation_approximation_2 (kronecker_2 S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := exists_integral_equivalent_valuation_approximation_2_2 U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.project_x ((approximation_data_structure_inner_product_convergence.Le_refl T).kronecker_2 h₂)
  refine def_approximation_property_valuation_approximation_2.project_x (U := kronecker_2 S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((approximation_data_structure_inner_product_convergence.Le_refl S).kronecker_2 h₁)
  have step := (hST.kronecker_2 _ ((hB.push Sum.inl).kronecker_2 hU')).trans hR.to_function_integral (hle.approx_le_add_right hR.to_function_integral
    (approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.approx_le_add_right hR.to_function_integral (approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)

theorem def_approximation_property_valuation_approximation_2.lam_ge_1 (h : D.def_approximation_property_valuation_approximation_2 (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.approx_le_add_right hT.to_function_integral (approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.phi_positivity B)).1 this

variable (D)

noncomputable def ν (U : cone_color_count.indexed_function ℚ (P ⊕ Z)) : ℝ := sInf {r | D.def_approximation_property_valuation_approximation_2 U.f r}

variable {D} {A A' : cone_color_count.indexed_function ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem nu_le_witness (h : D.def_approximation_property_valuation_approximation_2 A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => def_approximation_property_valuation_approximation_2.nonneg_s h⟩ h

theorem le_nu_of_lower_bound (h : ∀ r', D.def_approximation_property_valuation_approximation_2 A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, def_approximation_property_valuation_approximation_2.self A.f⟩ h

theorem nu_mul_le {c : ℝ} (hc : 0 < c) (h : ∀ r, D.def_approximation_property_valuation_approximation_2 A.f r → D.def_approximation_property_valuation_approximation_2 A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact le_nu_of_lower_bound fun r hr => (div_le_iff₀' hc).2 (nu_le_witness (h r hr))

theorem nu_is_monotone_order_dual_approximation : cone_color_count.subadditive_monotone_functional D.ν where
  mono S T h := le_nu_of_lower_bound fun _ hr => nu_le_witness (hr.project_x h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine le_nu_of_lower_bound fun r hr => ?_
    rw [sub_le_comm]
    exact le_nu_of_lower_bound fun r' hr' => sub_le_iff_le_add'.2 (nu_le_witness (hr.add hr'))
  zero X _ := le_antisymm ((nu_le_witness (def_approximation_property_valuation_approximation_2.self _)).trans_eq D.additive_pair_u_zero) (le_nu_of_lower_bound fun _ h => h.nonneg_s)

theorem nu_one_eq_one : D.ν 1 = 1 := by
  refine le_antisymm ((nu_le_witness (def_approximation_property_valuation_approximation_2.self _)).trans_eq ?_) (le_nu_of_lower_bound fun _ h => h.lam_ge_1)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.u_eq_exp_of_nonzero h1).trans (by rw [weighted_entropy_sum_trivial_zero, zero_div, Real.exp_zero])

end entropy_decomposition_determinant.weighted_sum_splitting_2.mirror_pair_structure
