import Proofs.diophantine_size_bounds
import Proofs.size_tower_growth_bounds

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_3
open diophantine_approximation_height_bounds NumberField Module bounded_height_framework.V bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.distance_completeness

namespace norm_ring_hom_bounds

theorem valuation_preserves_power {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {x : K} (hx : x ∈ z.A) (n : ℕ) :
    z.val (x ^ n) = z.val x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, height_bound_roth_theorem.valuation_one_is_one_height_bound_algebraic_independence]
  | succ n ih => rw [pow_succ, pow_succ, height_bound_roth_theorem.valuation_val_mul z (pow_mem hx n) hx, ih]

theorem val_inverse {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := height_bound_roth_theorem.valuation_val_mul z hx hx'
  rw [mul_inv_cancel₀ h0, height_bound_roth_theorem.valuation_one_is_one_height_bound_algebraic_independence] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

section Norms
variable (hPL : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F)
include hPL

theorem weight_norm_one : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

theorem pow_norm_eq_list_norm (x : F) (n : ℕ) : w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, weight_norm_one hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

theorem sum_le_norm_bound {ι : Type} (x : ι → F) : archimedean_correction_term w x ≤ w.local_height_weight := by
  unfold archimedean_correction_term
  split_ifs
  · exact le_rfl
  · exact ((hPL F).2.1 w 1 1).2.2.1

end Norms

theorem log_inequality_from_product_bound_norm_ring_hom_bounds {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have H_product_rule : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have j_squared_eq_neg_one : 0 < J := by
    rcases left_kernel_of_one_minus_eps.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at H_product_rule
      exact absurd H_product_rule (lt_irrefl 0)
  have h_scaled_bound_8 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at H_product_rule
      exact absurd H_product_rule (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have nonvanishing_log_representation := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' H_product_rule.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) h_scaled_bound_8.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at nonvanishing_log_representation
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at h_scaled_bound_8
          exact absurd h_scaled_bound_8 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log kernel_preservation_bounded_height_polynomials_and_eigenform_exi hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have moller_character_formula : (0 : ℝ) < den := by linarith
  have valuation_bound_6 : 0 ≤ Real.log B := Real.log_nonneg hB
  have d_le_b : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have log_bound : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right moller_character_formula).1 log_bound
  linarith

end norm_ring_hom_bounds

open norm_ring_hom_bounds in
theorem germ_bound_implication_diophantine_height_bounds_5_3 : norm_ring_hom_bounds := by
  intro hPL hr_applied wronskian_vanishing_membership F _ _ 𝒢 a L s r Φ t φ κ c h j w N h_val_compat_2 hfin hcard hreg ht hφ hκ h_coeff_vanishes h_analytic_cond hw
  classical
  obtain ⟨hm, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have analyticity_hyp : ∀ f, 𝒢.constrained_simplex 2 L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.constrained_simplex 2 (L + 1) f⁻¹ := fun f hf =>
    (hr_applied F 𝒢 a 2 L).2.2.2.2.1 f h_val_compat_2 hf
  obtain ⟨⟨l₀, hl₀⟩, h_intro_var_32⟩ := h_analytic_cond
  have : Nonempty (Fin r) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (𝒢.z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have h_norm_pos : 0 < w.norm (𝒢.z.val (j l₀)) := hpos _ ((analyticity_hyp _ (hreg _ (h_coeff_vanishes l₀).2)).1 hl₀)
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, height_bound_roth_theorem.valuation_zero_is_zero_height_bound_algebraic_independence, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  have h_sup_norm_eq : (⨆ l', w.norm (𝒢.z.val (j l'))) = w.norm (𝒢.z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (𝒢.z.val (j l'))) (Set.finite_range _).bddAbove l)
  let β := {x : 𝒢.K // x ∈ Φ ∧ ∃ (u : Fin 𝒢.s → 𝒢.K) (i : Fin r),
    x = (κ / (φ * j l)) ^ c.den * h i ^ c.num * wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ^ c.den ∧ (∀ e, u e ∈ Φ) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ∈ Φ}
  haveI := hfin.to_subtype
  have hinj : Function.Injective fun x : β => (⟨x.1, x.2.1⟩ : Φ) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun p : Φ => (p : 𝒢.K)) hxy
    simpa using this
  haveI : Finite β := Finite.of_injective _ hinj
  letI : Fintype β := Fintype.ofFinite β
  have hβ : Fintype.card β ≤ Φ.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective _ hinj
  obtain ⟨⟨bv, bounded_height_struct, u, i, rfl, bound_component, h_phi_eq_2⟩, corollary_Q, hle⟩ := wronskian_vanishing_membership F (Fin s) β 𝒢 a L t (fun x : β => x.1) h_val_compat_2
    (by rw [Fintype.card_fin]; omega) (fun i => hreg _ (ht i)) (fun x => hreg _ x.2.1)
    (fun O hO => by
      obtain ⟨u, i, hu, left_kernel_of_one_minus_eps, hb, boolean_component_weight⟩ := h_intro_var_32 l hjl O hO
      exact ⟨⟨_, hb, u, i, rfl, hu, left_kernel_of_one_minus_eps⟩, boolean_component_weight⟩) w N hw
  have hden := c.den_pos
  have j_squared_eq_neg_one : wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ≠ 0 := fun h0 => corollary_Q (by simp only; rw [h0, zero_pow hden.ne', mul_zero])
  have phi_bound : φ ≠ 0 := fun h0 => corollary_Q (by simp only; rw [h0, zero_mul, div_zero, zero_pow hden.ne', zero_mul, zero_mul])
  have h_nonneg_expression : κ ≠ 0 := fun h0 => corollary_Q (by simp only; rw [h0, zero_div, zero_pow hden.ne', zero_mul, zero_mul])
  have hA : ∀ f ∈ Φ, f ∈ 𝒢.z.A := fun f hf => (hreg f hf).1
  have h_phi : φ⁻¹ ∈ 𝒢.z.A := ((analyticity_hyp φ (hreg φ hφ)).2).1
  have hji : (j l)⁻¹ ∈ 𝒢.z.A := ((analyticity_hyp _ (hreg _ (h_coeff_vanishes l).2)).2).1
  have h_kappa := hA κ hκ
  have hφA := hA φ hφ
  have h_is_integral_4 := hA _ (h_coeff_vanishes l).2
  have x_minus_base := hA _ (h_coeff_vanishes i).1
  have comap_eq_p := hA _ h_phi_eq_2
  have hq : κ / (φ * j l) = κ * φ⁻¹ * (j l)⁻¹ := by rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
  have h_coeff_bounded : κ * φ⁻¹ * (j l)⁻¹ ∈ 𝒢.z.A := mul_mem (mul_mem h_kappa h_phi) hji
  have hbv : 𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ^ c.den) =
      (𝒢.z.val κ / 𝒢.z.val φ * (𝒢.z.val (j l))⁻¹) ^ c.den * 𝒢.z.val (h i) ^ c.num *
        𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u) ^ c.den := by
    rw [hq, height_bound_roth_theorem.valuation_val_mul _ (mul_mem (pow_mem h_coeff_bounded _) (pow_mem x_minus_base _)) (pow_mem comap_eq_p _),
      height_bound_roth_theorem.valuation_val_mul _ (pow_mem h_coeff_bounded _) (pow_mem x_minus_base _), norm_ring_hom_bounds.valuation_preserves_power _ h_coeff_bounded,
      norm_ring_hom_bounds.valuation_preserves_power _ x_minus_base, norm_ring_hom_bounds.valuation_preserves_power _ comap_eq_p,
      height_bound_roth_theorem.valuation_val_mul _ (mul_mem h_kappa h_phi) hji, height_bound_roth_theorem.valuation_val_mul _ h_kappa h_phi,
      norm_ring_hom_bounds.val_inverse _ hφA h_phi phi_bound, norm_ring_hom_bounds.val_inverse _ h_is_integral_4 hji hjl, div_eq_mul_inv]
  have number_field_height_bound_main : w.norm (𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ^ c.den)) =
      (w.norm (𝒢.z.val κ / 𝒢.z.val φ) * (w.norm (𝒢.z.val (j l)))⁻¹) ^ c.den * w.norm (𝒢.z.val (h i)) ^ c.num *
        w.norm (𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u)) ^ c.den := by
    rw [hbv, (hm w _ _).1, (hm w _ _).1, norm_ring_hom_bounds.pow_norm_eq_list_norm hPL, norm_ring_hom_bounds.pow_norm_eq_list_norm hPL,
      norm_ring_hom_bounds.pow_norm_eq_list_norm hPL, (hm w _ _).1,
      (hm w (𝒢.z.val (j l)) (𝒢.z.val (j l))).2.1]
  have hle' := hle
  simp only at hle'
  rw [number_field_height_bound_main] at hle'
  have h_extra_bound_4 := (analyticity_hyp κ (hreg κ hκ)).1 h_nonneg_expression
  have h_phi_eq_sum := (analyticity_hyp φ (hreg φ hφ)).1 phi_bound
  have index_bound := (analyticity_hyp _ (hreg _ (h_coeff_vanishes l).2)).1 hjl
  have hH : w.norm (𝒢.z.val (h i)) ≤ ⨆ i', w.norm (𝒢.z.val (h i')) :=
    le_ciSup (f := fun i' => w.norm (𝒢.z.val (h i'))) (Set.finite_range _).bddAbove i
  have key := norm_ring_hom_bounds.log_inequality_from_product_bound_norm_ring_hom_bounds (hpos _ (div_ne_zero h_extra_bound_4 h_phi_eq_sum)) (hpos _ index_bound) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure w _ 1).1 hden hle'
  have hch := norm_ring_hom_bounds.sum_le_norm_bound hPL w (𝒢.z.val ∘ u)
  refine ⟨u, bound_component, j_squared_eq_neg_one, ?_⟩
  rw [h_sup_norm_eq, NNRat.cast_def]
  linarith

end bounded_height_framework.diophantine_height_bounds_3
