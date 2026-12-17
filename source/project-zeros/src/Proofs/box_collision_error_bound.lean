module
public import Proofs.multidim_sieve_data
public import Proofs.entropy_sqrt_inequalities
public import Proofs.weighted_integral_cone
public import Proofs.modular_shift_approximation
public import Proofs.event_probability_bounds
public import Proofs.zmod_encode_decode

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_cardinality_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem box_collision_bound {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
    {N Q Q₂ : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] (u : ℤ) {t : ℝ}
    (ht : 0 ≤ t) (hN : ∀ α, (N α : ℝ) ≤ t * Q α) (hQ : ∀ α, (Q α : ℝ) ≤ t * Q₂ α)
    (sieve_nonzero_cond : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π))
    {B' : product_finite_type → Box Q} {Z : product_finite_type → Box N} {D : product_finite_type → Box Q₂} (hU : uniform_random_variable fun o => (B' o, Z o, D o)) (α : σ) :
    probability_x (fun o => lift_vec_to_O (shift_label (fun o => e.rel_update u (D o) α) (lift_vec_to_O fun o => e.rel_update u (zmod_shift_add (B' o) (Z o)) α)) o ≠
      lift_vec_to_O (fun o => e.rel_update u (zmod_shift_add (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α) o) ≤ 4 * t := by
  classical
  have h_not_up_2 : ∀ π, ¬ e.is_up (e.lo π) := by
    rintro π ⟨π', h⟩
    have := e.injective h
    simp at this
  by_cases hα : e.is_up α
  · obtain ⟨π, rfl⟩ := hα
    have hab : e.up π ≠ e.lo π := by
      intro h
      have := e.injective h
      simp at this
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q₂ (e.lo π)) × ZMod (Q (e.up π)) × ZMod (Q (e.lo π)) ×
        ZMod (N (e.lo π)) × ZMod (N (e.up π)) :=
      { toFun := fun p => (p.2.2 (e.lo π), p.1 (e.up π), p.1 (e.lo π), p.2.1 (e.lo π), p.2.1 (e.up π))
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨d, a, b, y, z⟩
      refine ⟨(Pi.single (e.up π) a + Pi.single (e.lo π) b, Pi.single (e.lo π) y + Pi.single (e.up π) z,
        Pi.single (e.lo π) d), ?_⟩
      simp [g, hab, hab.symm]
    have u_le_u_sq : uniform_random_variable (shifted_pair (fun o => D o (e.lo π)) (shifted_pair (fun o => B' o (e.up π))
        (shifted_pair (fun o => B' o (e.lo π)) (shifted_pair (fun o => Z o (e.lo π)) (fun o => Z o (e.up π)))))) :=
      hU.comp (surjective_add_hom_is_measurable g hg)
    obtain ⟨hd, h1, h_d_in_ideal⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u_le_u_sq
    obtain ⟨ha, h2, haI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h1
    obtain ⟨hb, h3, h_b_in_ideal⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h2
    set w_zmod_map : product_finite_type → ZMod (Q (e.lo π)) := fun o =>
      B' o (e.lo π) + (((Z o (e.lo π)).val : ℕ) : ZMod (Q (e.lo π))) with term_vdaxts
    set V : product_finite_type → ℤ := fun o => ((Z o (e.up π)).val : ℤ) + u * ((w_zmod_map o).val : ℤ) with hV
    have log_q_upper_bound_2 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hq_bound : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have q_two_exists : (0 : ℝ) < Q₂ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : probability_x (fun o => (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ≤ t := by
      refine (modular_update_probability.exceptional_set_degree_bound hb (h_b_in_ideal.mono (fun _ _ h => h) ?_) (b := N (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [shifted_pair, Prod.mk.injEq] at h
        simp [h.1]
      · intro o
        have := ZMod.val_lt (Z o (e.lo π))
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ hq_bound]; linarith [hN (e.lo π)]
    have pa : probability_x (fun o => (((D o (e.lo π) + ((((w_zmod_map o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((w_zmod_map o).val : ℤ))) ≤ t := by
      refine (modular_update_probability.exceptional_set_degree_bound hd (h_d_in_ideal.mono (fun _ _ h => h) ?_) (b := Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [shifted_pair, Prod.mk.injEq] at h
        simp [term_vdaxts, h.2.1, h.2.2.1]
      · intro o
        have := ZMod.val_lt (w_zmod_map o)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ q_two_exists]; linarith [hQ (e.lo π)]
    have pc : probability_x (fun o => (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠
        ((B' o (e.up π)).val : ℤ) + V o)) ≤ 2 * t := by
      refine (modular_update_probability.exceptional_set_degree_bound ha (haI.mono (fun _ _ h => h) ?_) (b := N (e.up π) + |(u : ℝ)| * Q (e.lo π)) ?_).trans ?_
      · intro o o' h
        simp only [shifted_pair, Prod.mk.injEq] at h
        simp [hV, term_vdaxts, h.1, h.2.1, h.2.2]
      · intro o
        have hz := ZMod.val_lt (Z o (e.up π))
        have hx := ZMod.val_lt (w_zmod_map o)
        have hz' : ((Z o (e.up π)).val : ℝ) ≤ N (e.up π) := by exact_mod_cast hz.le
        have hx' : ((w_zmod_map o).val : ℝ) ≤ Q (e.lo π) := by exact_mod_cast hx.le
        simp only [hV]
        push_cast
        calc |((Z o (e.up π)).val : ℝ) + (u : ℝ) * ((w_zmod_map o).val : ℝ)|
            ≤ |((Z o (e.up π)).val : ℝ)| + |(u : ℝ) * ((w_zmod_map o).val : ℝ)| := abs_add_le _ _
          _ ≤ N (e.up π) + |(u : ℝ)| * Q (e.lo π) := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Z o (e.up π)).val : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((w_zmod_map o).val : ℝ))]
            exact add_le_add hz' (mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
      · rw [div_le_iff₀ log_q_upper_bound_2]; linarith [hN (e.up π), sieve_nonzero_cond π]
    refine le_trans (modular_update_probability.entropy_monotone_in_event (B := fun o =>
      ((((D o (e.lo π) + ((((w_zmod_map o).val : ℤ)) : ZMod (Q₂ (e.lo π)))).val : ℤ) ≠
        ((D o (e.lo π)).val : ℤ) + ((w_zmod_map o).val : ℤ)) ∨
      (((B' o (e.lo π) + ((((Z o (e.lo π)).val : ℤ)) : ZMod (Q (e.lo π)))).val : ℤ) ≠
        ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ))) ∨
      (((B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π)))).val : ℤ) ≠ ((B' o (e.up π)).val : ℤ) + V o)) ?_) ?_
    · intro o kernel_nonzero_2
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨⟨idempotent_commutes_with_a, matrix_dim⟩, e_map_i_idempotent⟩ := hcon
      apply kernel_nonzero_2
      have hX1 : e.rel_update u (zmod_shift_add (B' o) (Z o)) (e.up π) =
          B' o (e.up π) + ((V o : ℤ) : ZMod (Q (e.up π))) := by
        rw [root_continuity_and_factorization.box_translation_upper_bound_shift]
        simp only [zmod_shift_add, hV, term_vdaxts]
        push_cast
        ring
      have h_upper_unipotent_eq_2 : (((e.rel_update u (zmod_shift_add (B' o) (Z o)) (e.up π)).val : ℤ)) = ((B' o (e.up π)).val : ℤ) + V o := by
        rw [hX1]; exact e_map_i_idempotent
      have h_val_decompose : ((w_zmod_map o).val : ℤ) = ((B' o (e.lo π)).val : ℤ) + ((Z o (e.lo π)).val : ℤ) := by
        have := matrix_dim
        simp only [Int.cast_natCast] at this
        exact this
      have h_beta_sq_le_lo : (zmod_shift_add (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.lo π) =
          D o (e.lo π) + ((((w_zmod_map o).val : ℤ)) : ZMod (Q₂ (e.lo π))) := by
        simp only [zmod_shift_add, Pi.add_apply]
        rw [h_val_decompose]
        push_cast
        ring
      have hR : e.rel_update u (zmod_shift_add (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) (e.up π) =
          e.rel_update u (D o) (e.up π) + ((((B' o (e.up π)).val : ℤ) + V o : ℤ) : ZMod (Q₂ (e.up π))) := by
        rw [root_continuity_and_factorization.box_translation_upper_bound_shift, root_continuity_and_factorization.box_translation_upper_bound_shift, h_beta_sq_le_lo, idempotent_commutes_with_a]
        simp only [zmod_shift_add, Pi.add_apply, hV]
        push_cast
        ring
      simp only [lift_vec_to_O, shift_label]
      rw [h_upper_unipotent_eq_2, hR]
    · refine (additive_combinatorics_sieve.zmod_encode_decode.density_subadditive_union _ _).trans ?_
      refine (add_le_add (additive_combinatorics_sieve.zmod_encode_decode.density_subadditive_union _ _) pc).trans ?_
      linarith
  · have hX1 : ∀ o, e.rel_update u (zmod_shift_add (B' o) (Z o)) α =
        B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α)) := by
      intro o
      rw [e.box_translation_fixes_unconstrained u _ α hα]
      simp [zmod_shift_add]
    have hDs : ∀ o, e.rel_update u (D o) α = D o α := fun o => e.box_translation_fixes_unconstrained u _ α hα
    have hX2 : ∀ o, e.rel_update u (zmod_shift_add (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o)) α =
        D o α + ((B' o α).val : ZMod (Q₂ α)) + ((Z o α).val : ZMod (Q₂ α)) := by
      intro o
      rw [e.box_translation_fixes_unconstrained u _ α hα]
      rfl
    let g : Box Q × Box N × Box Q₂ →+ ZMod (Q α) × ZMod (N α) :=
      { toFun := fun p => (p.1 α, p.2.1 α)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg : Function.Surjective g := by
      rintro ⟨a, z⟩
      exact ⟨(Pi.single α a, Pi.single α z, 0), by simp [g]⟩
    have u_le_u_sq : uniform_random_variable (shifted_pair (fun o => B' o α) (fun o => Z o α)) := hU.comp (surjective_add_hom_is_measurable g hg)
    obtain ⟨hb, -, h_b_in_ideal⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u_le_u_sq
    have coeff_eq_one : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have pb : probability_x (fun o => (((B' o α + ((((Z o α).val : ℤ)) : ZMod (Q α))).val : ℤ) ≠
        ((B' o α).val : ℤ) + ((Z o α).val : ℤ))) ≤ t := by
      refine (modular_update_probability.exceptional_set_degree_bound hb (h_b_in_ideal.mono (fun _ _ h => h) (fun o o' h => by simp [h])) (b := N α) ?_).trans ?_
      · intro o
        have := ZMod.val_lt (Z o α)
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le
      · rw [div_le_iff₀ coeff_eq_one]; linarith [hN α]
    refine le_trans (modular_update_probability.entropy_monotone_in_event ?_) (pb.trans (by linarith))
    intro o kernel_nonzero_2
    by_contra hcon
    apply kernel_nonzero_2
    have boolean_component_weight := hcon
    simp only [lift_vec_to_O, shift_label]
    rw [hX1, boolean_component_weight, hDs, hX2]
    congr 1
    push_cast
    ring_nf


theorem sqrt_M_error_term_bound {T T₃ M e₂ τ : ℝ} (c c₂ c' : ℕ) (hc : 8 * c₂ + 40 ≤ c) (hc' : 8 * c₂ + 40 ≤ c')
    (hT : 100 ≤ T) (h_t3_nonneg : 0 ≤ T₃) (hT₃ : T₃ ≤ 2 * T) (hM : M ≤ T) (he0 : 0 ≤ e₂)
    (he : e₂ ≤ (T ^ c')⁻¹) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ (T ^ c)⁻¹) :
    √M * (50 * e₂ + 4 * entropy_growth_bound ((T ^ c)⁻¹ + τ) T₃) +
      M * (20 * e₂ + 20 * entropy_growth_bound (2 * (4 * (T ^ c)⁻¹) + 2 * τ) T₃) ≤ (T ^ c₂)⁻¹ := by
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  have bilinear_form_neg_left : ∀ a b : ℝ, 0 ≤ entropy_growth_bound a b := fun a b => Real.sqrt_nonneg _
  set P : ℝ := T ^ (c₂ + 3) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ analytic_approx
  have hP0 : 0 < P := by linarith
  set s : ℝ := P⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hP0
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hP1
  set y : ℝ := (T ^ c)⁻¹ with hy
  have hy0 : 0 ≤ y := by positivity
  have h_continuous_3 : P ^ 4 * T ^ 28 ≤ T ^ c := by
    rw [hP, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ analytic_approx (by omega)
  have h_t_bound_7 : (405:ℝ) ≤ T ^ 28 := by
    calc (405:ℝ) ≤ 100 ^ 28 := by norm_num
      _ ≤ T ^ 28 := pow_le_pow_left₀ (by norm_num) hT 28
  have h_t_pow_le_3 : 40 * T ^ 2 ≤ T ^ c := by
    have h3 : 40 * T ^ 2 ≤ T ^ 3 := by nlinarith [pow_pos valuation_subring_integral 2]
    exact h3.trans (pow_le_pow_right₀ analytic_approx (by omega))
  have h_y_exists_4 : 10 * y ≤ 2 * (s / 3) ^ 4 := by
    have h1 : y ≤ (P ^ 4 * T ^ 28)⁻¹ := inv_anti₀ (by positivity) h_continuous_3
    have h2 : 10 * (P ^ 4 * T ^ 28)⁻¹ ≤ 2 * (s / 3) ^ 4 := by
      have ha : 0 < (P ^ 4)⁻¹ := by positivity
      have hb : (T ^ 28)⁻¹ ≤ 1 / 405 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_t_bound_7
      have e1 : (P ^ 4 * T ^ 28)⁻¹ = (P ^ 4)⁻¹ * (T ^ 28)⁻¹ := mul_inv _ _
      have e2 : (s / 3) ^ 4 = (P ^ 4)⁻¹ / 81 := by rw [hs, div_pow, inv_pow]; norm_num
      rw [e1, e2]
      nlinarith
    linarith
  have hyT : 10 * y * T₃ ^ 2 ≤ 1 := by
    have h1 : y ≤ (40 * T ^ 2)⁻¹ := inv_anti₀ (by positivity) h_t_pow_le_3
    have h2 : T₃ ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have h3 : y * (40 * T ^ 2) ≤ 1 := by
      calc y * (40 * T ^ 2) ≤ (40 * T ^ 2)⁻¹ * (40 * T ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 10 * y → entropy_growth_bound x T₃ ≤ s := by
    intro x hx0 hx
    have h4 : x ≤ 2 * (s / 3) ^ 4 := hx.trans h_y_exists_4
    have hxh : x ≤ 1 / 2 := by
      have : (s / 3) ^ 4 ≤ (1 / 3) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      norm_num at this
      linarith
    have h_prod_ne_zero : x * T₃ ≤ √x := by
      have hx2 : x * T₃ ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hx (sq_nonneg T₃)).trans hyT
      have hsq : √x * T₃ ≤ 1 := by
        have e : √x * T₃ = √(x * T₃ ^ 2) := by rw [Real.sqrt_mul hx0, Real.sqrt_sq h_t3_nonneg]
        rw [e]
        calc √(x * T₃ ^ 2) ≤ √1 := Real.sqrt_le_sqrt hx2
          _ = 1 := Real.sqrt_one
      calc x * T₃ = √x * (√x * T₃) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √x * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = √x := mul_one _
    have := additive_combinatorics_sieve.entropy_linear_bound_under_constraints hx0 (by positivity : 0 ≤ s / 3) hxh h4 h_prod_ne_zero
    linarith
  have hf1 := key (y + τ) (by positivity) (by linarith)
  have hf2 := key (2 * (4 * y) + 2 * τ) (by positivity) (by linarith)
  have transcendence_linear_dependence_from_unique_derivation : e₂ ≤ s := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  have b_mem_m : √M ≤ T := by
    calc √M ≤ √T := Real.sqrt_le_sqrt hM
      _ ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq valuation_subring_integral.le
  have hA : 0 ≤ 50 * e₂ + 4 * entropy_growth_bound (y + τ) T₃ := by have := bilinear_form_neg_left (y + τ) T₃; positivity
  have hB : 0 ≤ 20 * e₂ + 20 * entropy_growth_bound (2 * (4 * y) + 2 * τ) T₃ := by
    have := bilinear_form_neg_left (2 * (4 * y) + 2 * τ) T₃; positivity
  have hP' : P = T ^ c₂ * T ^ 3 := by rw [hP, pow_add]
  have implies_chain_step : 94 * T ≤ T ^ 3 := by nlinarith [pow_pos valuation_subring_integral 2]
  have hc0 : 0 < (T ^ c₂)⁻¹ := by positivity
  have hfin : 94 * (T * s) ≤ (T ^ c₂)⁻¹ := by
    rw [hs, hP', mul_inv]
    have h1 : 94 * (T * (T ^ 3)⁻¹) ≤ 1 := by
      rw [← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]; exact implies_chain_step
    calc 94 * (T * ((T ^ c₂)⁻¹ * (T ^ 3)⁻¹)) = (T ^ c₂)⁻¹ * (94 * (T * (T ^ 3)⁻¹)) := by ring
      _ ≤ (T ^ c₂)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = (T ^ c₂)⁻¹ := mul_one _
  calc √M * (50 * e₂ + 4 * entropy_growth_bound (y + τ) T₃) + M * (20 * e₂ + 20 * entropy_growth_bound (2 * (4 * y) + 2 * τ) T₃)
      ≤ T * (50 * s + 4 * s) + T * (20 * s + 20 * s) :=
        add_le_add (mul_le_mul b_mem_m (by linarith) hA valuation_subring_integral.le) (mul_le_mul hM (by linarith) hB valuation_subring_integral.le)
    _ = 94 * (T * s) := by ring
    _ ≤ (T ^ c₂)⁻¹ := hfin


end spectral_character_approximation.zmod_cardinality_bounds
