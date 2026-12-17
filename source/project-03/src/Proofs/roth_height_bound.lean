module
public import Proofs.polynomial_weight_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup
open bounded_height_framework.V.height_bound_roth_theorem.recurrence_cost_and_monotonicity
open Fintype (card)

namespace weight_valuation_wronskian

private lemma sieve_condition_implies_bound (hPL : modular_forms_eisenstein_galois.is_valuation_ring) {ι A : Type} [Fintype A] (x : ι → ℚ)
    (V : Matrix A ι ℚ) (U₁ : Matrix Unit ι ℚ) (theta_eq_t : ℚ) (Λ : ℝ) (h_obtained_6 : theta_eq_t ≠ 0)
    (hS : linear_form_smallness x (fromRows V U₁) (Real.exp (-Λ)) (Sum.elim 0 fun _ => theta_eq_t)) : witt_vector_bound x V U₁ Λ := by
  classical
  have habs : ∀ w t, weighted_norm_adelic_transcendence_setup w t = modular_forms_eisenstein_galois.inject_fin_six w t := fun w t => (hPL.1 w t).symm
  have hfin := (hPL.2.2 theta_eq_t h_obtained_6).1
  have h_frobenius_2 : (Function.support fun w : Option Nat.Primes => w.elim Λ fun _ => (0 : ℝ)).Finite :=
    (Set.finite_singleton none).subset fun w hw => by cases w <;> simp_all
  refine ⟨fun w => Real.log (weighted_norm_adelic_transcendence_setup w theta_eq_t) + w.elim Λ fun _ => 0, ?_, ?_, ?_⟩
  · refine (hfin.union h_frobenius_2).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hw (show Real.log (weighted_norm_adelic_transcendence_setup w theta_eq_t) + _ = 0 by rw [hc.1, hc.2, add_zero])
  · rw [finsum_add_distrib hfin h_frobenius_2, (hPL.2.2 theta_eq_t h_obtained_6).2.1,
      finsum_eq_single _ none fun w hw => by cases w <;> simp_all]
    simp
  · intro w C' C hball
    have boolean_component_weight : Sum.elim (C' ()) (fun _ => C () ()) ᵥ* fromRows V U₁ = (C' * V + C * U₁) () := by
      funext l
      simp [vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
    have hS' := hS w _ (by rw [boolean_component_weight]; exact hball ())
    have psi_single_dot_v_eq_psi_v : Sum.elim (C' ()) (fun _ => C () ()) ⬝ᵥ Sum.elim (0 : A → ℚ) (fun _ : Unit => theta_eq_t) =
        C () () * theta_eq_t := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [psi_single_dot_v_eq_psi_v, habs, map_mul, ← habs, ← habs] at hS'
    have hpos : 0 < weighted_norm_adelic_transcendence_setup w theta_eq_t := by rw [habs]; exact (modular_forms_eisenstein_galois.inject_fin_six w).pos h_obtained_6
    have exp_nilpotent_intertiner : Real.exp (-(Real.log (weighted_norm_adelic_transcendence_setup w theta_eq_t) + w.elim Λ fun _ => 0)) =
        Real.exp (-(w.elim Λ fun _ => 0)) / weighted_norm_adelic_transcendence_setup w theta_eq_t := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, div_eq_mul_inv,
        mul_comm]
    rw [det_unique, exp_nilpotent_intertiner, le_div_iff₀ hpos]
    refine hS'.trans (le_of_eq ?_)
    cases w <;> simp

private lemma commutator_bound_weight_valuation_wronskian (effective_transfer_property_holds : commutator_log_deriv_identity) (hPL : modular_forms_eisenstein_galois.is_valuation_ring) (hR : germ_closure_properties_height_bound_roth_theorem_2)
    (h_lin_form_bound : rational_linear_form_bound) {𝒢 : Germ ℚ} {a X L R r c : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → 𝒢.K} {f₀ g₀ : κ → 𝒢.K}
    {b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K} {ϑ : ℚ} {Λ : ℝ} {S : Finset Nat.Primes}
    (hsa : 𝒢.s ≤ a) (h_a_le_l : a ≤ L) (hX : 2 ≤ X) (imaginary_part_inequality : 1 ≤ a) (l_pos : 𝒢.valuation_compatibility_state_machine_expansion a X L 0)
    (complexification_tensor_lift : 𝒢.valuation_compatibility_state_machine_expansion a X (L + 1 + threshold_power a 1) 2) (hU : 𝒢.galois_divisor_group a X L f) (h_indep_pair_7 : 𝒢.independent_pair_structure X L b)
    (h_last_component_8 : derivation_rank_kernel_structure f₀ g₀ b) (r_nonneg : 0 < R) (w : Option Nat.Primes) (I : κ → ι) (γ : κ → 𝒢.K)
    (gamma_factorization : ∀ x, log_deriv_pairing (f ∘ I) γ (b x) = log_deriv_pairing f₀ g₀ (b x)) (pred_trace : bounded_ratio_condition_height_bound_roth_theorem R f γ)
    (hγ : ∀ i, 𝒢.constrained_simplex X L (γ i) ∧ (weighted_norm_adelic_transcendence_setup w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R)
    (e e' : Fin r ⊕ Fin c → ℚ)
    (hu : witt_coefficient_filter_condition w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e x • b (.inl x)) (f l)))
    (hu' : witt_coefficient_filter_condition w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e' x • b (.inl x)) (f l))) :
    weighted_norm_adelic_transcendence_setup w (ϑ * 𝒢.z.val (log_deriv_pairing f₀ g₀ ⁅∑ x, e x • b (.inl x), ∑ x, e' x • b (.inl x)⁆)) ≤
      Real.exp (w.elim (-Λ + Real.log (2 * card κ))
        fun q => if q ∈ S then Real.log (q : ℕ) else 0) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have habs : ∀ w t, weighted_norm_adelic_transcendence_setup w t = modular_forms_eisenstein_galois.inject_fin_six w t := fun w t => (hPL.1 w t).symm
  have hL2 : 𝒢.valuation_compatibility_state_machine_expansion a X L 2 := germ_monotone complexification_tensor_lift h_a_le_l (by omega)
  have h_ball_bound_2 : ∀ x j, 𝒢.constrained_simplex X L (b x (𝒢.T j)) := h_indep_pair_7.2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hU.2 l).1.1
  have rational_in_zmultiples_implies_zero : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hU.2 l).2
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => inv_mem_val_ring (hfA l) (rational_in_zmultiples_implies_zero l)
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (size_bound_derivation hR hL2 (hU.2 l).1 (h_ball_bound_2 x)).1
  set D := ∑ x, e x • b (.inl x) with hD
  set D' := ∑ x, e' x • b (.inl x) with hD'
  have h_c_in_span : ∀ e : Fin r ⊕ Fin c → ℚ,
      ∑ x, e x • b (.inl x) ∈ Submodule.span 𝒢.K (Set.range b) := fun e =>
    Submodule.sum_mem _ fun x _ => by
      rw [rat_smul_derivation_eq_K_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_log_deriv_zero_2 : ∀ e : Fin r ⊕ Fin c → ℚ, log_deriv_pairing f₀ g₀ (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [derivation_pair_finset_sum]
    exact Finset.sum_eq_zero fun x _ => by rw [derivation_pair_rat_smul, h_last_component_8.kernel, mul_zero]
  have h_log_deriv_ne_zero : log_deriv_pairing (f ∘ I) γ (b (.inr ())) ≠ 0 := by rw [gamma_factorization]; exact h_last_component_8.ne_zero
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_log_deriv_ne_zero
  have card_bound_6 : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1.1
  have hv1 : 𝒢.z.val (γ i₁) ≠ 0 := val_ne_zero_x hR l_pos (hγ i₁).1 (left_ne_zero_of_mul hi₁)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => weighted_norm_adelic_transcendence_setup w (𝒢.z.val (γ i)))
    ⟨i₁, Finset.mem_univ _⟩
  have h_norm_positive : 0 < weighted_norm_adelic_transcendence_setup w (𝒢.z.val (γ l)) :=
    (show 0 < weighted_norm_adelic_transcendence_setup w (𝒢.z.val (γ i₁)) by rw [habs]; exact (modular_forms_eisenstein_galois.inject_fin_six w).pos hv1).trans_le
      (hl i₁ (Finset.mem_univ _))
  have v_eval_ratio_eq : 𝒢.z.val (γ l) ≠ 0 := fun h => by
    rw [h, habs, map_zero] at h_norm_positive
    exact lt_irrefl _ h_norm_positive
  have gamma_locally_integrable : γ l ≠ 0 := fun h => v_eval_ratio_eq (by rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations])
  have inv_in_g : (γ l)⁻¹ ∈ 𝒢.z.A := inv_mem_val_ring (card_bound_6 l) v_eval_ratio_eq
  set g' : κ → 𝒢.K := fun i => γ i / γ l with hg'
  have h_valuation_cond_5 : ∀ i, 𝒢.constrained_simplex X (L + 1 + threshold_power a 1) (g' i) := fun i => by
    simp only [g', div_eq_mul_inv]
    exact size_bound_mul hR hsa (by omega) hX imaginary_part_inequality (germ_monotone_in_L hX1 le_rfl (by omega) (hγ i).1)
      (size_bound_inv hR l_pos (hγ l).1)
  have g_prime_in_set : ∀ i, g' i ∈ 𝒢.z.A := fun i => (h_valuation_cond_5 i).1
  have h_mem_group : ∀ x i, b x (g' i) ∈ 𝒢.z.A := fun x i =>
    (size_bound_derivation hR complexification_tensor_lift (h_valuation_cond_5 i) fun j => germ_monotone_in_L hX1 le_rfl (by omega) (h_ball_bound_2 x j)).1
  have h_z_val_ratio : ∀ i, 𝒢.z.val (g' i) = 𝒢.z.val (γ i) / 𝒢.z.val (γ l) := fun i => by
    simp only [g', div_eq_mul_inv]
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations (card_bound_6 i) inv_in_g, val_inverse (card_bound_6 l) inv_in_g]
  have h_valuation_bound_6 : ∀ (e : Fin r ⊕ Fin c → ℚ) i, (∑ x, e x • b (.inl x)) (g' i) ∈ 𝒢.z.A := fun e i =>
    (derivation_linear_combination_val e (fun x => b (.inl x)) fun x => h_mem_group _ i).1
  have hDf : ∀ (e : Fin r ⊕ Fin c → ℚ) l, (∑ x, e x • b (.inl x)) (f l) ∈ 𝒢.z.A := fun e l =>
    (derivation_linear_combination_val e (fun x => b (.inl x)) fun x => hbf _ l).1
  have h_deformation : ∀ d ∈ Submodule.span 𝒢.K (Set.range b), log_deriv_pairing (f ∘ I) γ d = log_deriv_pairing f₀ g₀ d :=
    fun d hd => wronskian_span_extension _ _ _ _ b gamma_factorization hd
  have existence_of_differentiable_determinant_function : ∀ e : Fin r ⊕ Fin c → ℚ, log_deriv_pairing (f ∘ I) g' (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [wronskian_divide_scalar, h_deformation _ (h_c_in_span e), h_log_deriv_zero_2, mul_zero]
  have v_le_bound_expr : log_deriv_pairing f₀ g₀ ⁅D, D'⁆ = γ l * commutator_pairing (f ∘ I) g' D D' := by
    rw [← effective_transfer_property_holds 𝒢.K κ (f ∘ I) g' D D' (existence_of_differentiable_determinant_function _) (existence_of_differentiable_determinant_function _), wronskian_divide_scalar,
      h_deformation _ (h_last_component_8.lie_subalgebra_setup D (h_c_in_span _) D' (h_c_in_span _)), ← mul_assoc, mul_inv_cancel₀ gamma_locally_integrable,
      one_mul]
  obtain ⟨h_wronskian_eq, h_wronskian_eq_2⟩ := commutator_wronskian_val_formula (f ∘ I) g' D D' (h_valuation_bound_6 _) (h_valuation_bound_6 _) (fun i => hDf _ _)
    (fun i => hDf _ _) (fun i => hfA _) (fun i => hfi _)
  have h_valuation_bound_2 : ∀ i, weighted_norm_adelic_transcendence_setup w (𝒢.z.val (g' i)) ≤ 1 := fun i => by
    rw [h_z_val_ratio, habs, map_div₀, ← habs, ← habs]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) h_norm_positive.le
  have hk : ∀ e : Fin r ⊕ Fin c → ℚ, ∑ i, 𝒢.z.val (g' i) *
      (𝒢.z.val ((∑ x, e x • b (.inl x)) (f (I i))) / 𝒢.z.val (f (I i))) = 0 := fun e => by
    have := wronskian_val_formula (f ∘ I) g' _ g_prime_in_set (fun i => hDf e _) (fun i => hfA _) (fun i => hfi _)
    rw [existence_of_differentiable_determinant_function, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at this
    exact this.symm
  have integrality_under_hasse_derivative_property : ∀ n : κ → ℤ,
      𝒢.z.val (∑ i, (n i : 𝒢.K) * g' i) = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) := fun n => by
    rw [(valuation_preserves_finite_sum Finset.univ fun i => (int_mul_valuation_ring (n i) (g_prime_in_set i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (int_mul_valuation_ring (n i) (g_prime_in_set i)).2
  have forall_n_e : ∀ (n : κ → ℤ) (e : Fin r ⊕ Fin c → ℚ),
      𝒢.z.val ((∑ x, e x • b (.inl x)) (∑ i, (n i : 𝒢.K) * g' i)) =
      ∑ i, (n i : ℚ) * 𝒢.z.val ((∑ x, e x • b (.inl x)) (g' i)) := fun n e => by
    rw [map_sum]
    simp only [derivation_int_smul]
    rw [(valuation_preserves_finite_sum Finset.univ fun i => (int_mul_valuation_ring (n i) (h_valuation_bound_6 e i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (int_mul_valuation_ring (n i) (h_valuation_bound_6 e i)).2
  have poly_approx_dist_bound : ∀ n : κ → ℤ, (∀ i, |n i| ≤ R) →
      (∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) = 0 ∧ ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) = 0) ∨
        ∃ l', (𝒢.z.val ∘ f) l' = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) ∧
          𝒢.z.val (D (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) ∧
          𝒢.z.val (D' (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) := fun n hn => by
    rcases pred_trace l n hn with h0 | ⟨l', hl'⟩
    · have k_nonneg : ∑ i, (n i : 𝒢.K) * g' i = 0 := h0
      left
      refine ⟨?_, ?_⟩
      · rw [← forall_n_e n e, k_nonneg, map_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
      · rw [← forall_n_e n e', k_nonneg, map_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
    · have linear_indep : f l' = ∑ i, (n i : 𝒢.K) * g' i := hl'
      right
      exact ⟨l', by simp only [Function.comp_apply]; rw [linear_indep, integrality_under_hasse_derivative_property], by rw [linear_indep, forall_n_e],
        by rw [linear_indep, forall_n_e]⟩
  have h_place_height_2 := h_lin_form_bound ι κ w R (𝒢.z.val ∘ f) _ _ I (fun i => 𝒢.z.val (g' i))
    (fun i => 𝒢.z.val (D (g' i))) (fun i => 𝒢.z.val (D' (g' i))) r_nonneg rational_in_zmultiples_implies_zero hu hu' h_valuation_bound_2
    (hk e) (hk e') poly_approx_dist_bound
  rw [v_le_bound_expr, valuation_preserves_multiplication_valuation_ring_hom_and_derivations (card_bound_6 l) h_wronskian_eq, h_wronskian_eq_2, ← mul_assoc, habs, map_mul, ← habs, ← habs]
  have h1 := (hγ l).2.1
  have hn1 : 0 ≤ weighted_norm_adelic_transcendence_setup w (ϑ * 𝒢.z.val (γ l)) := by rw [habs]; exact (modular_forms_eisenstein_galois.inject_fin_six w).nonneg _
  have hn2 : 0 ≤ weighted_norm_adelic_transcendence_setup w (∑ i,
      (𝒢.z.val (D' (g' i)) * (𝒢.z.val (D ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)) -
      𝒢.z.val (D (g' i)) * (𝒢.z.val (D' ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)))) := by
    rw [habs]; exact (modular_forms_eisenstein_galois.inject_fin_six w).nonneg _
  cases w with
  | none =>
    have h_nonneg_expression : (0 : ℝ) < 2 * card κ := by
      have : 0 < card κ := Fintype.card_pos_iff.mpr ⟨l⟩
      positivity
    refine (mul_le_mul h1 h_place_height_2 hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Option.elim]
    rw [Real.exp_add, Real.exp_log h_nonneg_expression]
  | some q =>
    refine (mul_le_mul h1 h_place_height_2 hn2 zero_le_one).trans ?_
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
    simp only [Option.elim, one_mul]
    by_cases q_in_set : q ∈ S
    · simp only [q_in_set, ite_true, Real.exp_log (show (0 : ℝ) < ((q : ℕ) : ℝ) by positivity)]
      split_ifs
      · exact integral_valued_implies_bounded_denominator
      · exact le_rfl
    · simp only [q_in_set, ite_false, Real.exp_zero]
      split_ifs with hc
      · exact le_rfl
      · exact absurd (fun i => (hγ i).2.2 q q_in_set) hc

private lemma poly_exp_bound_208_2000 (a r c k : ℕ) (Λ T : ℝ) (hk : k ≤ a) (h_k_pos : 0 < k)
    (hrc : r + c + 1 ≤ a) :
    ((c : ℝ) / 2 + 1) * Λ - c / 2 * T - 9 * ((a : ℝ) + 1) ^ 2 ≤
      Λ + (-((c : ℝ) / 2 * (-Λ + Real.log (2 * (k : ℝ)) + T)) - (c : ℝ) ^ 2) -
        4 * ((r + c + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ a := by exact_mod_cast hk
  have r_c_one_le_a : (r : ℝ) + c + 1 ≤ a := by exact_mod_cast hrc
  have hkp : (0 : ℝ) < k := by exact_mod_cast h_k_pos
  have nonvanishing_log_representation : Real.log (2 * k) ≤ 2 * k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : (c : ℝ) / 2 * Real.log (2 * k) ≤ c * a :=
    calc (c : ℝ) / 2 * Real.log (2 * k)
        ≤ c / 2 * (2 * k) := mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
      _ = c * k := by ring
      _ ≤ c * a := mul_le_mul_of_nonneg_left hk' hc0
  have e2 : (c : ℝ) * a ≤ (a + 1) ^ 2 := by nlinarith
  have eval_rename_sum_inr_eq_aeval_map : (c : ℝ) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  have bounded_rational_projection_from_linear_map : ((r : ℝ) + c + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  push_cast
  nlinarith [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]

end weight_valuation_wronskian

open weight_valuation_wronskian in
theorem main_result_height_bound_roth_theorem_2 : weight_valuation_wronskian := by
  intro effective_transfer_property_holds hPL h_ga_le_as h_bound_ge hR h_reg_cond h_lin_form_bound 𝒢 a X L R r c ι κ _ _ f f₀ g₀ b ϑ Λ S h_index_var hU hU₀ hg₀ h_indep_pair_7
    h_l_exists h_last_component_8 h_threshold_pos r_nonneg h_transfer_property_2 h_main_7
  classical
  obtain ⟨hsa, h_a_le_l, hX, -⟩ := id h_index_var
  have top_nonneg : log_deriv_pairing f₀ g₀ (b (.inr ())) ≠ 0 := h_last_component_8.ne_zero
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero top_nonneg
  have hκ : card κ ≤ a := hU₀.1
  have kappa_pos : 0 < card κ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have imaginary_part_inequality : 1 ≤ a := by omega
  have hc1 : 1000 ≤ threshold_power a 1 := by simp only [threshold_power, pow_one]; omega
  have norm_inv_two_complex_le_one : threshold_power a 2 = threshold_power a 1 * threshold_power a 1 := by simp [threshold_power]; ring
  have h_c_sq_bound : threshold_power a 4 = threshold_power a 1 * threshold_power a 1 * (threshold_power a 1 * threshold_power a 1) := by simp [threshold_power]; ring
  have hc0 : threshold_power a 0 = 1 := tower_base_zero a
  have h_has_fderiv : ∀ M k, a ≤ M → M + threshold_power a k ≤ L + threshold_power a 4 → 𝒢.valuation_compatibility_state_machine_expansion a X M k := fun M k ha hle =>
    germ_monotone h_index_var ha hle
  have h_det_norm_lower_bound : threshold_power a 1 * threshold_power a 1 * 4 ≤ threshold_power a 1 * threshold_power a 1 * (threshold_power a 1 * threshold_power a 1) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have cost_le_sq : threshold_power a 1 ≤ threshold_power a 1 * threshold_power a 1 := Nat.le_mul_of_pos_left _ (by omega)
  set N := L + threshold_power a 2 + 4 * threshold_power a 1 with hN
  have hN2 : 𝒢.valuation_compatibility_state_machine_expansion a X N 2 := h_has_fderiv N 2 (by omega) (by rw [hN, norm_inv_two_complex_le_one, h_c_sq_bound]; nlinarith)
  have h_n_pos : 𝒢.valuation_compatibility_state_machine_expansion a X (N + threshold_power a 2) 0 :=
    h_has_fderiv _ 0 (by omega) (by rw [hN, hc0, norm_inv_two_complex_le_one, h_c_sq_bound]; nlinarith)
  have valuation_bound_submodule_2 : 𝒢.valuation_compatibility_state_machine_expansion a X N 0 := h_has_fderiv _ 0 (by omega) (by rw [hN, hc0, norm_inv_two_complex_le_one, h_c_sq_bound]; nlinarith)
  have hL2 : 𝒢.valuation_compatibility_state_machine_expansion a X L 2 := h_has_fderiv L 2 h_a_le_l (by rw [norm_inv_two_complex_le_one, h_c_sq_bound]; nlinarith)
  have l_pos : 𝒢.valuation_compatibility_state_machine_expansion a X L 0 := h_has_fderiv L 0 h_a_le_l (by rw [hc0, h_c_sq_bound]; nlinarith)
  have complexification_tensor_lift : 𝒢.valuation_compatibility_state_machine_expansion a X (L + 1 + threshold_power a 1) 2 := h_has_fderiv _ 2 (by omega) (by rw [norm_inv_two_complex_le_one, h_c_sq_bound]; nlinarith)
  have h_ball_bound_2 : ∀ x j, 𝒢.constrained_simplex X L (b x (𝒢.T j)) := h_indep_pair_7.2
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (size_bound_derivation hR hL2 (hU.2 l).1 (h_ball_bound_2 x)).1
  have h_valuation_cond_4 : ∀ i, 𝒢.constrained_simplex X L (f₀ i) := fun i => (hU₀.2 i).1
  have hcard : r + c + 1 ≤ a := by
    have := h_l_exists.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at this
    exact this.trans hU.1
  set x : ι → ℚ := 𝒢.z.val ∘ f with hx
  set V := 𝒢.prodLift_x (b ∘ .inl ∘ .inl) f with hV
  set W := 𝒢.prodLift_x (b ∘ .inl ∘ .inr) f with hW
  set U₁ := 𝒢.prodLift_x (b ∘ .inr) f with hU₁
  have hrows : 𝒢.prodLift_x b f = fromRows (fromRows V W) U₁ := by
    ext ((j | j) | j) l <;> rfl
  have htarget : 𝒢.prodLift_x (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f = fromRows W U₁ := by
    ext (j | j) l <;> rfl
  have coeff_even_zero : 𝒢.constrained_simplex X N (log_deriv_pairing f₀ g₀ (b (.inr ()))) :=
    wronskian_height_bound_single hR hsa h_a_le_l hX imaginary_part_inequality hκ hL2 h_valuation_cond_4 hg₀ (h_ball_bound_2 _)
  have h_nonzero_10 : ϑ * 𝒢.z.val (log_deriv_pairing f₀ g₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero h_threshold_pos (val_ne_zero_x hR valuation_bound_submodule_2 coeff_even_zero top_nonneg)
  have witt_vector_bound_goal : witt_vector_bound x (fromRows V W) U₁ Λ := by
    refine sieve_condition_implies_bound hPL x _ U₁ _ Λ h_nonzero_10 ?_
    have hθ : (fun x => ϑ * 𝒢.z.val (log_deriv_pairing f₀ g₀ (b x))) =
        Sum.elim (0 : Fin r ⊕ Fin c → ℚ) fun _ => ϑ * 𝒢.z.val (log_deriv_pairing f₀ g₀ (b (.inr ()))) := by
      funext y
      rcases y with y | y
      · simp [h_last_component_8.kernel, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
      · rfl
    rw [← hrows, ← hθ]
    exact h_transfer_property_2
  obtain ⟨omega_construction, m_eq_n_mul_two_t⟩ : ∃ omega_construction : Matrix (Fin c) (Fin c) 𝒢.K,
      omega_construction = Matrix.of fun i j => log_deriv_pairing f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := ⟨_, rfl⟩
  have h_valuation_cond_12 : ∀ i j, 𝒢.constrained_simplex X N (omega_construction i j) := fun i j => by
    rw [m_eq_n_mul_two_t, of_apply, effective_transfer_property_holds 𝒢.K κ f₀ g₀ _ _ (h_last_component_8.kernel _) (h_last_component_8.kernel _)]
    exact commutator_wronskian_height_bound hR hsa h_a_le_l hX imaginary_part_inequality hκ hL2 h_valuation_cond_4 hg₀ (h_ball_bound_2 _) (h_ball_bound_2 _)
  have h_involution_in_set : ∀ i j, omega_construction i j ∈ 𝒢.z.A := fun i j => (h_valuation_cond_12 i j).1
  have h_det_eq_one := ((h_reg_cond ℚ 𝒢 a X N hN2).2.1 (Fin c) omega_construction (by simp only [Fintype.card_fin]; omega) h_valuation_cond_12).1
  have h_det_ne_zero_9 : 𝒢.z.val omega_construction.det ≠ 0 := val_ne_zero_x hR h_n_pos h_det_eq_one (by rw [m_eq_n_mul_two_t]; exact h_last_component_8.det_ne_zero_2)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin c) (Fin c) ℚ, B = Matrix.of fun i j => ϑ * 𝒢.z.val (omega_construction i j) :=
    ⟨_, rfl⟩
  have c_pow_le_det : B.det ≠ 0 := by
    have : B = ϑ • omega_construction.map 𝒢.z.val := by ext i j; simp [hB]
    rw [this, det_smul, ← val_determinant omega_construction h_involution_in_set]
    exact mul_ne_zero (pow_ne_zero _ h_threshold_pos) h_det_ne_zero_9
  have discrete_gaussian_lattice : ∀ (curry_pair : Fin r → ℚ) (y : Fin c → ℚ),
      curry_pair ᵥ* V + y ᵥ* W = fun l => 𝒢.z.val ((∑ x, Sum.elim curry_pair y x • b (.inl x)) (f l)) := by
    intro curry_pair y
    funext l
    rw [(derivation_linear_combination_val (Sum.elim curry_pair y) (fun x => b (.inl x)) fun x => hbf _ l).2]
    simp [hV, hW, Germ.prodLift_x, vecMul, dotProduct, Fintype.sum_sum_type]
  have b_witness : ∀ (curry_pair h_indexed_function : Fin r → ℚ) (y y' : Fin c → ℚ), y ⬝ᵥ B *ᵥ y' =
      ϑ * 𝒢.z.val (log_deriv_pairing f₀ g₀
        ⁅∑ x, Sum.elim curry_pair y x • b (.inl x), ∑ x, Sum.elim h_indexed_function y' x • b (.inl x)⁆) := by
    intro curry_pair h_indexed_function y y'
    have h1 : ∀ i, (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * omega_construction i j)) ∈ 𝒢.z.A ∧
        𝒢.z.val (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * omega_construction i j)) =
          ∑ j, y i * (y' j * 𝒢.z.val (omega_construction i j)) := fun i => by
      obtain ⟨hm, boolean_component_weight⟩ := valuation_preserves_finite_sum Finset.univ fun j =>
        (rat_mul_mem_val_ring (y i) (rat_mul_mem_val_ring (y' j) (h_involution_in_set i j)).1).1
      refine ⟨hm, boolean_component_weight.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [(rat_mul_mem_val_ring _ (rat_mul_mem_val_ring (y' j) (h_involution_in_set i j)).1).2,
        (rat_mul_mem_val_ring _ (h_involution_in_set i j)).2]
    have hM : ∀ i j, omega_construction i j = log_deriv_pairing f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := fun i j => by
      rw [m_eq_n_mul_two_t, of_apply]
    rw [lie_bracket_wronskian_expansion f₀ g₀ b h_last_component_8.radical]
    simp only [← hM]
    rw [(valuation_preserves_finite_sum Finset.univ fun i => (h1 i).1).2, Finset.sum_congr rfl fun i _ => (h1 i).2, hB]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set monomial_power_basis : Option Nat.Primes → ℝ := fun w =>
    w.elim (-Λ + Real.log (2 * card κ)) fun q => if q ∈ S then Real.log (q : ℕ) else 0 with h_elim
  have support_finite_6 : (Function.support (monomial_power_basis ∘ some)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [h_elim, h'])
  have b_finite : (Function.support monomial_power_basis).Finite := by
    refine ((support_finite_6.image some).union (Set.finite_singleton none)).subset fun w hw => ?_
    cases w with
    | none => right; rfl
    | some q => left; exact ⟨q, hw, rfl⟩
  have h_sum_monomial_eq : ∑ᶠ w, monomial_power_basis w = -Λ + Real.log (2 * card κ) + ∑ q ∈ S, Real.log (q : ℕ) := by
    rw [finsum_option support_finite_6, finsum_eq_sum_of_support_subset _ (s := S) fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [h_elim, h'])]
    simp only [h_elim, Option.elim]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  have hbound : ∀ w (curry_pair h_indexed_function : Fin r → ℚ) (y y' : Fin c → ℚ), witt_coefficient_filter_condition w 1 x (curry_pair ᵥ* V + y ᵥ* W) →
      witt_coefficient_filter_condition w 1 x (h_indexed_function ᵥ* V + y' ᵥ* W) → weighted_norm_adelic_transcendence_setup w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (monomial_power_basis w) := by
    intro w curry_pair h_indexed_function y y' hu hu'
    obtain ⟨I, γ, gamma_factorization, pred_trace, hγ⟩ := h_main_7 w
    rw [discrete_gaussian_lattice] at hu hu'
    rw [b_witness curry_pair h_indexed_function y y']
    exact commutator_bound_weight_valuation_wronskian effective_transfer_property_holds hPL hR h_lin_form_bound hsa h_a_le_l hX imaginary_part_inequality l_pos complexification_tensor_lift hU h_indep_pair_7 h_last_component_8 r_nonneg w I γ gamma_factorization pred_trace hγ _ _
      hu hu'
  have h_monomial_power_basis := h_bound_ge ι (Fin r) (Fin c) x V W B monomial_power_basis c_pow_le_det b_finite hbound
  have bound_add_diophantine_approximation_bounds_7 := h_ga_le_as ι (Fin r) (Fin c) Unit x V W U₁ Λ _ (fun l => (hU.2 l).2)
    (by rw [← hrows]; exact h_l_exists) witt_vector_bound_goal h_monomial_power_basis
  rw [htarget]
  refine germ_bound_monotone_decreasing bound_add_diophantine_approximation_bounds_7 ?_
  rw [h_sum_monomial_eq]
  simp only [Fintype.card_fin, Fintype.card_unit]
  exact poly_exp_bound_208_2000 a r c (card κ) Λ _ hκ kappa_pos hcard

end bounded_height_framework.V.height_bound_roth_theorem
