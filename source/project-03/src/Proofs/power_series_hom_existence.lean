module
public import Proofs.multi_derivation_kernel
public import Proofs.valuation_power_series_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
open NumberField IsDedekindDomain
open scoped Nat

theorem power_series_ring_homomorphism_existence_holds : power_series_ring_homomorphism_existence := by
  intro L K _ _ _ _ g l E w R u D ev hl h_log_height_7 hR homogeneous_form_eval_diophantine_approximation_main_2 h_dual_deriv_2 hstab
  classical
  have hmem := multi_derivation_preserves_subring R D hstab
  let f_derivation : (Fin g →₀ ℕ) → R → R := fun α r => ⟨prod_derivation_powers D α r, hmem α r r.2⟩
  have h_derivation_powers_eq : ∀ α r, (f_derivation α r : K) = prod_derivation_powers D α r := fun _ _ => rfl
  let fac : (Fin g →₀ ℕ) → L := fun α => (l : L) ^ (2 * α.degree) / ∏ j, ((α j)! : L)
  have h_factorial_ne_zero_2 : ∀ α : Fin g →₀ ℕ, (∏ j, ((α j)! : L)) ≠ 0 := fun α =>
    Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_fac_zero : fac 0 = 1 := by simp [fac]
  have h_antidiagonal : ∀ (α : Fin g →₀ ℕ) (p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)), p ∈ Finset.antidiagonal α →
      ((∏ j, (α j).choose (p.1 j) : ℕ) : L) * fac α = fac p.1 * fac p.2 := by
    intro α p hp
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    have key : ∀ j, ((p.1 j + p.2 j).choose (p.1 j) : L) * (((p.1 j)! : L) * ((p.2 j)! : L)) =
        ((p.1 j + p.2 j)! : L) := by
      intro j
      rw [← mul_assoc]
      have := Nat.add_choose_mul_factorial_mul_factorial (p.1 j) (p.2 j)
      rw [← Nat.choose_symm_add] at this
      exact_mod_cast this
    have H_product_rule : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) * ((∏ j, ((p.1 j)! : L)) * ∏ j, ((p.2 j)! : L)) =
        ∏ j, ((p.1 j + p.2 j)! : L) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => key j
    have hc0 : (∏ j, ((p.1 j + p.2 j).choose (p.1 j) : L)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
    have h1 := h_factorial_ne_zero_2 p.1
    have h2 := h_factorial_ne_zero_2 p.2
    simp only [fac, Finsupp.coe_add, Pi.add_apply, map_add, Nat.cast_prod]
    rw [← H_product_rule, mul_add, pow_add]
    field_simp
  let power_series_map : R → MvPowerSeries (Fin g) L := fun r => fun α => ev (f_derivation α r) * fac α
  have h_third_component_5 : ∀ r α, MvPowerSeries.coeff α (power_series_map r) = ev (f_derivation α r) * fac α := fun _ _ => rfl
  let τ : R →+* MvPowerSeries (Fin g) L :=
    { toFun := power_series_map
      map_one' := by
        refine MvPowerSeries.ext fun α => ?_
        rw [MvPowerSeries.coeff_one, h_third_component_5]
        split_ifs with h0
        · subst h0
          have : f_derivation 0 1 = 1 := Subtype.ext (by simp [h_derivation_powers_eq, iterated_derivation_zero_is_id])
          rw [this, map_one, h_fac_zero, mul_one]
        · have : f_derivation α 1 = 0 :=
            Subtype.ext (by simpa [h_derivation_powers_eq] using multi_derivation_killed_on_joint_kernel D (fun j => (D j).map_one_eq_zero) h0)
          rw [this, map_zero, zero_mul]
      map_mul' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (power_series_map (r * s)) = MvPowerSeries.coeff α (power_series_map r * power_series_map s)
        rw [MvPowerSeries.coeff_mul, h_third_component_5]
        simp only [h_third_component_5]
        have hL : f_derivation α (r * s) = ∑ p ∈ Finset.antidiagonal α,
            ((∏ j, (α j).choose (p.1 j) : ℕ) : R) * (f_derivation p.1 r * f_derivation p.2 s) := by
          apply Subtype.ext
          push_cast
          simpa [h_derivation_powers_eq] using derivation_lemma_instance L K g D α (r : K) (s : K)
        rw [hL, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [map_mul, map_mul, map_natCast]
        linear_combination (ev (f_derivation p.1 r) * ev (f_derivation p.2 s)) * h_antidiagonal α p hp
      map_zero' := by
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (power_series_map 0) = _
        rw [h_third_component_5]
        have : f_derivation α 0 = 0 := Subtype.ext (by simp [h_derivation_powers_eq])
        rw [this, map_zero, zero_mul, map_zero]
      map_add' := by
        intro r s
        refine MvPowerSeries.ext fun α => ?_
        show MvPowerSeries.coeff α (power_series_map (r + s)) = MvPowerSeries.coeff α (power_series_map r + power_series_map s)
        rw [map_add, h_third_component_5, h_third_component_5, h_third_component_5]
        have : f_derivation α (r + s) = f_derivation α r + f_derivation α s := Subtype.ext (by simp [h_derivation_powers_eq])
        rw [this, map_add, add_mul] }
  have hcoeff : ∀ r α, MvPowerSeries.coeff α (τ r) = ev (f_derivation α r) * fac α := fun _ _ => rfl
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro c h hc
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, MvPowerSeries.coeff_C]
    split_ifs with h0
    · subst h0
      have : f_derivation 0 ⟨_, h⟩ = ⟨_, h⟩ := Subtype.ext (by simp [h_derivation_powers_eq, iterated_derivation_zero_is_id])
      obtain ⟨h', eval_diophantine_fn⟩ := hR c hc
      rw [this, h_fac_zero, mul_one]
      exact eval_diophantine_fn
    · have : f_derivation α ⟨_, h⟩ = 0 := Subtype.ext (by
        simpa [h_derivation_powers_eq] using multi_derivation_killed_on_joint_kernel D (fun j => (D j).map_algebraMap c) h0)
      rw [this, map_zero, zero_mul]
  · intro i
    have hx : ∀ j k, D k (D j (u i : K)) = 0 := by
      intro j k
      rw [h_dual_deriv_2]
      split_ifs <;> simp [Derivation.leibniz_pow, Derivation.map_natCast]
    have hsne : ∀ j : Fin g, (Finsupp.single j 1 : Fin g →₀ ℕ) ≠ 0 := fun j =>
      Finsupp.single_ne_zero.2 one_ne_zero
    refine MvPowerSeries.ext fun α => ?_
    rw [hcoeff, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    by_cases h0 : α = 0
    · subst h0
      have : f_derivation 0 (u i) = u i := Subtype.ext (by simp [h_derivation_powers_eq, iterated_derivation_zero_is_id])
      rw [this, h_fac_zero, if_pos rfl, if_neg (hsne i).symm]
      ring
    by_cases h1 : α.degree = 1
    · obtain ⟨j, rfl⟩ := degree_one_implies_single h1
      have h_prod_sq_eq_one : (∏ k, (((Finsupp.single j 1 : Fin g →₀ ℕ) k)! : L)) = 1 :=
        Finset.prod_eq_one fun k _ => by
          rw [Finsupp.single_apply]
          split_ifs <;> simp
      have bilinear_form_sub_left : fac (Finsupp.single j 1) = (l : L) ^ 2 := by
        simp only [fac, h_prod_sq_eq_one, Finsupp.degree_single, div_one, mul_one]
      have is_match_at : f_derivation (Finsupp.single j 1) (u i) = if i = j then (l : R) ^ E else 0 := by
        apply Subtype.ext
        rw [h_derivation_powers_eq, single_index_derivation_equals_component, h_dual_deriv_2]
        split_ifs <;> simp
      rw [is_match_at, bilinear_form_sub_left, if_neg h0]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, map_pow, map_natCast]
        ring
      · rw [if_neg hij, if_neg (fun h => hij ((Finsupp.single_left_inj one_ne_zero).1 h).symm), map_zero]
        ring
    · have h2 : 2 ≤ α.degree := by
        have : α.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff _).1 h)
        omega
      have : f_derivation α (u i) = 0 := Subtype.ext (by
        simpa [h_derivation_powers_eq] using second_order_vanishing_on_kernel D hx h2)
      have kernel_nonzero : α ≠ Finsupp.single i 1 := fun h => h1 (by rw [h, Finsupp.degree_single])
      rw [this, map_zero, zero_mul, if_neg h0, if_neg kernel_nonzero]
      ring
  · intro r α
    rw [hcoeff, map_mul]
    have hpos : 0 < w.valuation L (∏ j, ((α j)! : L)) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h_factorial_ne_zero_2 α))
    calc w.valuation L (ev (f_derivation α r)) * w.valuation L (fac α) ≤ 1 * w.valuation L (l : L) ^ α.degree := by
          refine mul_le_mul' (homogeneous_form_eval_diophantine_approximation_main_2 _) ?_
          simp only [fac, map_div₀]
          exact (div_le_iff₀ hpos).2 (is_valuation_power_series_derivations L g l w hl h_log_height_7 α)
      _ = _ := one_mul _

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
