module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace eisenstein_series_bounds

open EisensteinSeries Filter Topology Matrix

abbrev unit_vector_mod_M (M : ℕ) : Type :=
  {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}

theorem mod_M_iff_zmod_eq (M : ℕ) (x : ℤ) :
    (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) ↔ ((x : ZMod M) = 1 ∨ (x : ZMod M) = -1) := by
  simp [← ZMod.intCast_eq_intCast_iff]

theorem eisenstein_series_divisor_decomposition (M : ℕ) (σ : SL(2, ℤ)) (τ : ℍ) :
    (weight4_eisenstein_series M ∣[(4 : ℤ)] σ) τ = ∑' v : unit_vector_mod_M M, eisSummand 4 (v.1 ᵥ* σ) τ := by
  rw [ModularForm.SL_slash_apply, weight4_eisenstein_series, ← tsum_mul_right]
  congr 1
  ext v
  have h := zpow_ne_zero (4 : ℤ) (denom_ne_zero σ τ)
  rw [eisSummand_SL2_apply, mul_comm _ (eisSummand 4 _ τ), mul_assoc, ← zpow_add₀ (denom_ne_zero σ τ)]
  simp

def imaginary_axis_point (n : ℕ) : ℍ :=
  UpperHalfPlane.mk (((n : ℂ) + 1) * Complex.I) (by simp; positivity)

theorem eisSummand4_norm_formula (w : Fin 2 → ℤ) (τ : ℍ) :
    ‖eisSummand 4 w τ‖ = (Complex.normSq ((w 0 : ℂ) * τ + w 1) ^ 2)⁻¹ := by
  rw [eisSummand, norm_zpow, Complex.normSq_eq_norm_sq, _root_.zpow_neg]
  congr 1
  norm_cast
  ring

theorem normSq_at_imaginary_axis (w : Fin 2 → ℤ) (n : ℕ) :
    Complex.normSq ((w 0 : ℂ) * imaginary_axis_point n + w 1) = (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
  simp [imaginary_axis_point, Complex.normSq_apply]
  ring

theorem eisSummand4_max_at_n0 (w : Fin 2 → ℤ) (n : ℕ) :
    ‖eisSummand 4 w (imaginary_axis_point n)‖ ≤ ‖eisSummand 4 w (imaginary_axis_point 0)‖ := by
  rw [eisSummand4_norm_formula, eisSummand4_norm_formula, normSq_at_imaginary_axis, normSq_at_imaginary_axis]
  simp only [Nat.cast_zero, zero_add, mul_one]
  by_cases h : w = 0
  · simp [h]
  have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hw
    exact h (funext fun i => by fin_cases i <;> simp [hw.1, hw.2])
  have hpos : 0 < (w 1 : ℝ) ^ 2 + (w 0 : ℝ) ^ 2 := by
    rcases hw with hw | hw
    · have : (0 : ℝ) < (w 0 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 1 : ℝ)]
    · have : (0 : ℝ) < (w 1 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 0 : ℝ)]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ hpos.le
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  nlinarith [sq_nonneg (w 0 : ℝ), mul_le_mul_of_nonneg_left this (sq_nonneg (w 0 : ℝ))]

noncomputable def eisSummand4_limit_value (w : Fin 2 → ℤ) : ℝ :=
  if w 0 = 0 then ((w 1 : ℝ) ^ 4)⁻¹ else 0

theorem eisSummand4_tendsto_limit (w : Fin 2 → ℤ) :
    Tendsto (fun n => eisSummand 4 w (imaginary_axis_point n)) atTop (𝓝 (eisSummand4_limit_value w : ℂ)) := by
  by_cases h : w 0 = 0
  · simp [eisSummand, eisSummand4_limit_value, h, _root_.zpow_neg]
  simp only [eisSummand4_limit_value, h, ↓reduceIte, Complex.ofReal_zero]
  apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [eisSummand4_norm_formula, normSq_at_imaginary_axis]
  have h1 : (1 : ℝ) ≤ (w 0 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ w 0 ^ 2 := by nlinarith [Int.one_le_abs h, sq_abs (w 0)]
    exact_mod_cast this
  have h2 : (n : ℝ) + 1 ≤ (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [sq_nonneg (w 1 : ℝ), mul_le_mul_of_nonneg_right h1 (sq_nonneg ((n : ℝ) + 1))]
  rw [one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg ((w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2)]

theorem sl2_action_injective_eisenstein_series_bounds_3 (σ : SL(2, ℤ)) :
    Function.Injective fun w : Fin 2 → ℤ => w ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro a b h
  have := congrArg (fun w => w ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  simp only [Matrix.vecMul_vecMul] at this
  rwa [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one, Matrix.vecMul_one] at this

theorem eisSummand4_summable (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : unit_vector_mod_M M => ‖eisSummand 4 (v.1 ᵥ* σ) (imaginary_axis_point 0)‖ :=
  (summable_norm_eisSummand (k := 4) (by norm_num) (imaginary_axis_point 0)).comp_injective
    ((sl2_action_injective_eisenstein_series_bounds_3 σ).comp Subtype.val_injective)

theorem eis_summand_lower_bound (w : Fin 2 → ℤ) : eisSummand4_limit_value w ≤ ‖eisSummand 4 w (imaginary_axis_point 0)‖ := by
  rw [eisSummand4_limit_value]
  split_ifs with h
  · rw [eisSummand4_norm_formula, normSq_at_imaginary_axis, h]
    apply le_of_eq
    push_cast
    ring
  · exact norm_nonneg _

theorem nonneg_eisenstein_series_bounds_3 (w : Fin 2 → ℤ) : 0 ≤ eisSummand4_limit_value w := by
  rw [eisSummand4_limit_value]
  split_ifs <;> positivity

noncomputable def Eisenstein_series_sum (M : ℕ) (σ : SL(2, ℤ)) : ℝ :=
  ∑' v : unit_vector_mod_M M, eisSummand4_limit_value (v.1 ᵥ* σ)

theorem Eisenstein_series_summable (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : unit_vector_mod_M M => eisSummand4_limit_value (v.1 ᵥ* σ) :=
  (eisSummand4_summable M σ).of_nonneg_of_le (fun _ => nonneg_eisenstein_series_bounds_3 _) (fun _ => eis_summand_lower_bound _)

theorem Eisenstein_series_limit (M : ℕ) (σ : SL(2, ℤ)) :
    Tendsto (fun n => (weight4_eisenstein_series M ∣[(4 : ℤ)] σ) (imaginary_axis_point n)) atTop
      (𝓝 (Eisenstein_series_sum M σ : ℂ)) := by
  simp_rw [eisenstein_series_divisor_decomposition, Eisenstein_series_sum, Complex.ofReal_tsum]
  exact tendsto_tsum_of_dominated_convergence (eisSummand4_summable M σ)
    (fun v => eisSummand4_tendsto_limit _)
    (Eventually.of_forall fun n v => eisSummand4_max_at_n0 _ n)


theorem SL2Z_determinant_eq_one (σ : SL(2, ℤ)) : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
  have := σ.2
  rwa [Matrix.det_fin_two] at this

theorem neg_mod_equiv_iff (M : ℕ) (x : ℤ) :
    (-x ≡ 1 [ZMOD M] ∨ -x ≡ -1 [ZMOD M]) ↔ (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) := by
  rw [mod_M_iff_zmod_eq, mod_M_iff_zmod_eq]
  push_cast
  rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]

def orthogonal_vector_to_row (σ : SL(2, ℤ)) : Fin 2 → ℤ := ![-σ 1 0, σ 0 0]

theorem orthogonal_vector_times_matrix (σ : SL(2, ℤ)) (t : ℤ) :
    (t • orthogonal_vector_to_row σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, t] := by
  ext i
  fin_cases i
  · simp [orthogonal_vector_to_row, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  · simp [orthogonal_vector_to_row, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination t * SL2Z_determinant_eq_one σ

theorem at_zero_t (t : ℤ) : eisSummand4_limit_value ![0, t] = ((t : ℝ) ^ 4)⁻¹ := by
  simp [eisSummand4_limit_value]

theorem kernel_vector_decomposition_eisenstein_series_bounds_3 (σ : SL(2, ℤ)) (v : Fin 2 → ℤ)
    (h : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0) :
    v = (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 1 • orthogonal_vector_to_row σ := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h ⊢
  have det_bound_divisibility := SL2Z_determinant_eq_one σ
  ext i
  fin_cases i
  · simp [orthogonal_vector_to_row]
    linear_combination σ 1 1 * h - v 0 * det_bound_divisibility
  · simp [orthogonal_vector_to_row]
    linear_combination -(σ 0 1) * h - v 1 * det_bound_divisibility

theorem Eisenstein_series_ge_two (M : ℕ) (σ : SL(2, ℤ)) (h : σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M]) :
    2 ≤ Eisenstein_series_sum M σ := by
  have hu : orthogonal_vector_to_row σ 0 ≡ 1 [ZMOD M] ∨ orthogonal_vector_to_row σ 0 ≡ -1 [ZMOD M] := by
    rw [show orthogonal_vector_to_row σ 0 = -σ 1 0 from rfl, neg_mod_equiv_iff]
    exact h
  have boolean_component_weight : (-orthogonal_vector_to_row σ) 0 ≡ 1 [ZMOD M] ∨ (-orthogonal_vector_to_row σ) 0 ≡ -1 [ZMOD M] := by
    rw [show (-orthogonal_vector_to_row σ) 0 = σ 1 0 by simp [orthogonal_vector_to_row]]
    exact h
  have hpq : (⟨orthogonal_vector_to_row σ, hu⟩ : unit_vector_mod_M M) ≠ ⟨-orthogonal_vector_to_row σ, boolean_component_weight⟩ := by
    intro hpq
    have h0 := congrArg (fun x : unit_vector_mod_M M => x.1 0) hpq
    have h1 := congrArg (fun x : unit_vector_mod_M M => x.1 1) hpq
    simp only [orthogonal_vector_to_row, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have eval_sum_result : σ 1 0 = 0 := by omega
    have h_val_bound_6 : σ 0 0 = 0 := by omega
    have := SL2Z_determinant_eq_one σ
    rw [eval_sum_result, h_val_bound_6] at this
    simp at this
  have hsum := (Eisenstein_series_summable M σ).sum_le_tsum {⟨orthogonal_vector_to_row σ, hu⟩, ⟨-orthogonal_vector_to_row σ, boolean_component_weight⟩}
    (fun _ _ => nonneg_eisenstein_series_bounds_3 _)
  rw [Finset.sum_pair hpq] at hsum
  have e1 : orthogonal_vector_to_row σ ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, 1] := by
    simpa using orthogonal_vector_times_matrix σ 1
  have e2 : (-orthogonal_vector_to_row σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, -1] := by
    simpa using orthogonal_vector_times_matrix σ (-1)
  simp only [e1, e2, at_zero_t] at hsum
  norm_num at hsum
  exact hsum

theorem zeta_four_value :
    HasSum (fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) (π ^ 4 / 45) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have h' : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹) (π ^ 4 / 90) := by
    convert h using 1
    · funext n
      push_cast
      rw [one_div]
    · simp
  have cast_pow_inv_eq : (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) = fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    ring
  have neg_inv_fourth_eq : (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) =
      fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    congr 1
    ring
  have hpos : HasSum (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [cast_pow_inv_eq]
    exact h'
  have hneg : HasSum (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [neg_inv_fourth_eq]
    exact h'
  convert HasSum.of_add_one_of_neg_add_one (f := fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) hpos hneg using 1
  simp
  ring

theorem Eisenstein_series_lt_two (M : ℕ) (σ : SL(2, ℤ))
    (h : ¬(σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M])) : Eisenstein_series_sum M σ < 2 := by
  set F : (Fin 2 → ℤ) → ℝ := {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}.indicator
    (fun v => eisSummand4_limit_value (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ))) with hF
  have h1 : Eisenstein_series_sum M σ = ∑' v, F v :=
    tsum_subtype {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}
      (fun v => eisSummand4_limit_value (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)))
  have hu0 : orthogonal_vector_to_row σ ≠ 0 := by
    intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [orthogonal_vector_to_row, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    have := SL2Z_determinant_eq_one σ
    rw [h0, h1] at this
    simp at this
  have hinj : Function.Injective fun t : ℤ => t • orthogonal_vector_to_row σ := smul_left_injective ℤ hu0
  have hsupp : Function.support F ⊆ Set.range fun t : ℤ => t • orthogonal_vector_to_row σ := by
    intro v boolean_component_weight
    rw [Function.mem_support, hF, Set.indicator_apply] at boolean_component_weight
    split_ifs at boolean_component_weight with hmem
    · have h0 : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0 := by
        by_contra h0
        exact boolean_component_weight (by simp [eisSummand4_limit_value, h0])
      exact ⟨_, (kernel_vector_decomposition_eisenstein_series_bounds_3 σ v h0).symm⟩
    · exact absurd rfl boolean_component_weight
  have h2 : ∑' v, F v = ∑' t : ℤ, F (t • orthogonal_vector_to_row σ) := (hinj.tsum_eq hsupp).symm
  set k : ℤ → ℝ := fun t => ((t : ℝ) ^ 4)⁻¹ with hk
  have homomorphism_lift_via_surjection : Summable k := zeta_four_value.summable
  set ceiling_quotient_formula : ℤ → ℝ := fun t => if t = 1 then 0 else k t with from_membership
  set degree_formula_local_embedding_approximation : ℤ → ℝ := fun t => if t = -1 then 0 else ceiling_quotient_formula t with transfer_prop_a
  have h_summable : Summable ceiling_quotient_formula := homomorphism_lift_via_surjection.of_nonneg_of_le (fun t => by simp only [from_membership, hk]; split_ifs <;> positivity)
    (fun t => by simp only [from_membership, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have h_summable_2 : Summable degree_formula_local_embedding_approximation := h_summable.of_nonneg_of_le
    (fun t => by simp only [transfer_prop_a, from_membership, hk]; split_ifs <;> positivity)
    (fun t => by simp only [transfer_prop_a, from_membership, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have log_height_bound : ∀ t : ℤ, F (t • orthogonal_vector_to_row σ) ≤ degree_formula_local_embedding_approximation t := by
    intro t
    rw [hF, Set.indicator_apply]
    split_ifs with hmem
    · rw [orthogonal_vector_times_matrix, at_zero_t]
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, orthogonal_vector_to_row, Matrix.cons_val_zero,
        smul_eq_mul] at hmem
      simp only [transfer_prop_a, from_membership, hk]
      split_ifs with height_eq_one_when_in_ring height_of_pair_u_one
      · subst height_eq_one_when_in_ring
        rw [neg_one_mul, neg_neg] at hmem
        exact absurd hmem h
      · subst height_of_pair_u_one
        rw [one_mul, neg_mod_equiv_iff] at hmem
        exact absurd hmem h
      · exact le_rfl
    · simp only [transfer_prop_a, from_membership, hk]
      split_ifs <;> positivity
  have hFs : Summable fun t : ℤ => F (t • orthogonal_vector_to_row σ) := h_summable_2.of_nonneg_of_le
    (fun t => Set.indicator_nonneg (fun _ _ => nonneg_eisenstein_series_bounds_3 _) _) log_height_bound
  have hle : Eisenstein_series_sum M σ ≤ ∑' t, degree_formula_local_embedding_approximation t := by
    rw [h1, h2]
    exact hFs.tsum_le_tsum log_height_bound h_summable_2
  have e1 := homomorphism_lift_via_surjection.tsum_eq_add_tsum_ite 1
  have e2 := h_summable.tsum_eq_add_tsum_ite (-1)
  have h_k_one : k 1 = 1 := by simp [hk]
  have ceiling_quotient_eq_2 : ceiling_quotient_formula (-1) = 1 := by norm_num [from_membership, hk]
  have ceiling_quotient_eq : (fun n => if n = (1 : ℤ) then 0 else k n) = ceiling_quotient_formula := rfl
  have degree_formula_eq : (fun n => if n = (-1 : ℤ) then 0 else ceiling_quotient_formula n) = degree_formula_local_embedding_approximation := rfl
  rw [ceiling_quotient_eq] at e1
  rw [degree_formula_eq] at e2
  rw [zeta_four_value.tsum_eq, h_k_one] at e1
  rw [ceiling_quotient_eq_2] at e2
  have hpi : π ^ 4 < 3.15 ^ 4 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  norm_num at hpi
  linarith

theorem Gamma1_preserves_congruence (M : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) {v : Fin 2 → ℤ}
    (boolean_component_weight : v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]) :
    (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ 1 [ZMOD M] ∨
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ -1 [ZMOD M] := by
  rw [mod_M_iff_zmod_eq] at boolean_component_weight ⊢
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  rcases hγ with hγ | hγ
  · rw [Gamma1_mem] at hγ
    rw [hγ.1, hγ.2.2]
    simpa using boolean_component_weight
  · rw [Gamma1_mem] at hγ
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at hγ
    have h0 : (γ 0 0 : ZMod M) = -1 := by linear_combination -hγ.1
    have h1 : (γ 1 0 : ZMod M) = 0 := by linear_combination -hγ.2.2
    rw [h0, h1]
    rcases boolean_component_weight with boolean_component_weight | boolean_component_weight <;> simp [boolean_component_weight]

theorem Gamma1_inverse_closure {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    γ⁻¹ ∈ Gamma1 M ∨ -γ⁻¹ ∈ Gamma1 M :=
  hγ.imp (Subgroup.inv_mem _) fun h => by
    rw [neg_inv]
    exact Subgroup.inv_mem _ h

def gamma1_equiv_self (M : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    unit_vector_mod_M M ≃ unit_vector_mod_M M where
  toFun v := ⟨v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ), Gamma1_preserves_congruence M hγ v.2⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), Gamma1_preserves_congruence M (Gamma1_inverse_closure hγ) v.2⟩
  left_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]
  right_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]

end eisenstein_series_bounds

open eisenstein_series_bounds in
theorem gamma1_equiv_instance : eisenstein_series_bounds := by
  intro M hM γ
  constructor
  · intro hγ
    have key : ∀ σ : SL(2, ℤ), Eisenstein_series_sum M (γ * σ) = Eisenstein_series_sum M σ := fun σ => by
      have h1 := Eisenstein_series_limit M (γ * σ)
      rw [SlashAction.slash_mul, hγ] at h1
      exact_mod_cast tendsto_nhds_unique h1 (Eisenstein_series_limit M σ)
    have height_bound_bilinear : ∀ d : ℤ,
        γ 1 0 * d + γ 1 1 ≡ 1 [ZMOD M] ∨ γ 1 0 * d + γ 1 1 ≡ -1 [ZMOD M] := by
      intro d
      let σ : SL(2, ℤ) := ⟨!![d, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
      have hσ : σ 1 0 = 1 := by simp [σ]
      have h2 : 2 ≤ Eisenstein_series_sum M σ := Eisenstein_series_ge_two M σ (Or.inl (by rw [hσ]))
      have algebra_map_comp_eq : (γ * σ) 1 0 = γ 1 0 * d + γ 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [σ, Matrix.mul_apply, Fin.sum_univ_two]
      by_contra kernel_nonzero
      rw [← algebra_map_comp_eq] at kernel_nonzero
      have := Eisenstein_series_lt_two M (γ * σ) kernel_nonzero
      rw [key] at this
      linarith
    have hA := height_bound_bilinear 0
    have hB := height_bound_bilinear 1
    have hC := height_bound_bilinear 2
    rw [mod_M_iff_zmod_eq] at hA hB hC
    push_cast at hA hB hC
    simp only [mul_zero, zero_add, mul_one] at hA hB
    have det_bound_divisibility := congrArg (Int.cast : ℤ → ZMod M) (SL2Z_determinant_eq_one γ)
    push_cast at det_bound_divisibility
    have h2 : (2 : ZMod M) ≠ 0 := by
      have : ((2 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    have h4 : (4 : ZMod M) ≠ 0 := by
      have : ((4 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    rw [Gamma1_mem, Gamma1_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC
    all_goals first
      | exact (h2 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h2 (by linear_combination -(hC - 2 * hB + hA))).elim
      | exact (h4 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h4 (by linear_combination -(hC - 2 * hB + hA))).elim
      | skip
    all_goals
      have hc : (γ 1 0 : ZMod M) = 0 := by linear_combination hB - hA
    · exact Or.inl ⟨by linear_combination det_bound_divisibility - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        hA, hc⟩
    · exact Or.inr ⟨by linear_combination det_bound_divisibility - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        by linear_combination -hA, by linear_combination -hc⟩
  · intro hγ
    funext τ
    rw [eisenstein_series_divisor_decomposition, weight4_eisenstein_series]
    exact (gamma1_equiv_self M γ hγ).tsum_eq (fun v => EisensteinSeries.eisSummand 4 v.1 τ)

end valuation_height_bounds_4
