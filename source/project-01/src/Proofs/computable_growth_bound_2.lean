module
public import Proofs.height_discriminant_bounds_3

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Height Module

private lemma nat_close_to_nat_is_equal {a b : ℕ} (h : |(a : ℝ) - b| < 1) : a = b := by
  by_contra kernel_nonzero
  rw [abs_lt] at h
  rcases Nat.lt_or_gt_of_ne kernel_nonzero with hl | hl
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hl
    linarith [h.1]
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hl
    linarith [h.2]

private lemma small_linear_combination_count_bound {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (z : ι → ℂ) (δ : ℝ)
    (f₀ : ι) (hf₀ : δ ≤ ‖z f₀‖) (hδ : 0 < δ) :
    (Finset.univ.filter fun c : ι → Fin (d + 1) => ‖∑ f, ((c f : ℕ) : ℂ) * z f‖ < δ / 2).card ≤
      (d + 1) ^ (Fintype.card ι - 1) := by
  have hinj : Set.InjOn (fun (c : ι → Fin (d + 1)) (f : {f // f ≠ f₀}) => c f)
      (Finset.univ.filter fun c : ι → Fin (d + 1) => ‖∑ f, ((c f : ℕ) : ℂ) * z f‖ < δ / 2) := by
    intro c hc c' hc' hcc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    have hoff : ∀ f, f ≠ f₀ → c f = c' f := fun f hf => congrFun hcc ⟨f, hf⟩
    have hdiff : ∑ f, ((c f : ℕ) : ℂ) * z f - ∑ f, ((c' f : ℕ) : ℂ) * z f =
        (((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ)) * z f₀ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single f₀]
      · ring
      · intro f _ hf
        rw [hoff f hf]
        ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hlt : ‖((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ)‖ * ‖z f₀‖ < ‖z f₀‖ := by
      rw [← norm_mul, ← hdiff]
      calc _ ≤ ‖∑ f, ((c f : ℕ) : ℂ) * z f‖ + ‖∑ f, ((c' f : ℕ) : ℂ) * z f‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hc hc'
        _ = δ := by ring
        _ ≤ _ := hf₀
    have hpos : 0 < ‖z f₀‖ := lt_of_lt_of_le hδ hf₀
    have h1 : ‖((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ)‖ < 1 := by
      by_contra h
      push Not at h
      nlinarith
    have hasFDeriv_re_of_hasDerivAt : ((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ) =
        ((((c f₀ : ℕ) : ℝ) - ((c' f₀ : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hasFDeriv_re_of_hasDerivAt, Complex.norm_real, Real.norm_eq_abs] at h1
    have h0 : c f₀ = c' f₀ := Fin.ext (nat_close_to_nat_is_equal h1)
    funext f
    by_cases hf : f = f₀
    · subst hf
      exact h0
    · exact hoff f hf
  calc _ ≤ (Finset.univ : Finset ({f // f ≠ f₀} → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => by simp) hinj
    _ = (d + 1) ^ (Fintype.card ι - 1) := by
        simp [Finset.card_univ, Fintype.card_subtype_compl]

private lemma exists_large_linear_combination {E ι : Type} [Fintype E] [Fintype ι] (d : ℕ)
    (hE : Fintype.card E ≤ d) (z : E → ι → ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : ∀ e, ∃ f, δ ≤ ‖z e f‖) :
    ∃ c : ι → Fin (d + 1), ∀ e, δ / 2 ≤ ‖∑ f, ((c f : ℕ) : ℂ) * z e f‖ := by
  classical
  rcases isEmpty_or_nonempty E with h_e_eq_zero | ⟨⟨e₀⟩⟩
  · exact ⟨fun _ => 0, fun e => isEmptyElim e⟩
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨(hz e₀).choose⟩
  let option_condition : E → Finset (ι → Fin (d + 1)) := fun e =>
    Finset.univ.filter fun c => ‖∑ f, ((c f : ℕ) : ℂ) * z e f‖ < δ / 2
  have hcard : ∀ e, (option_condition e).card ≤ (d + 1) ^ (Fintype.card ι - 1) := fun e =>
    small_linear_combination_count_bound d (z e) δ (hz e).choose (hz e).choose_spec hδ
  have hlt : (Finset.univ.biUnion option_condition).card < (Finset.univ : Finset (ι → Fin (d + 1))).card := by
    calc _ ≤ ∑ e, (option_condition e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e : E, (d + 1) ^ (Fintype.card ι - 1) := Finset.sum_le_sum fun e _ => hcard e
      _ = Fintype.card E * (d + 1) ^ (Fintype.card ι - 1) := by simp
      _ ≤ d * (d + 1) ^ (Fintype.card ι - 1) := Nat.mul_le_mul_right _ hE
      _ < (d + 1) * (d + 1) ^ (Fintype.card ι - 1) :=
          Nat.mul_lt_mul_of_pos_right (lt_add_one d) (by positivity)
      _ = (d + 1) ^ Fintype.card ι := by
          rw [← pow_succ']
          congr 1
          omega
      _ = _ := by simp
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, fun e => ?_⟩
  by_contra h
  push Not at h
  exact hc (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)

private lemma log_height_natural_number_bound {L : Type} [Field L] [NumberField L] (k : ℕ) :
    logHeight₁ (k : L) ≤ finrank ℚ L * Real.log k := by
  have h := logHeight₁_sum_le (K := L) (Finset.range k) (fun _ => (1 : L))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
    smul_zero, add_zero] at h
  rwa [totalWeight_eq_finrank L] at h

private lemma logHeight_pair_eq_logHeightOne_gaussian_theta_transformations {L : Type} [Field L] [NumberField L] (x : L) :
    logHeight ![(1 : L), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

private lemma auxiliary_bounded_combination_lemma (d g : ℕ) (ι : Type) [Fintype ι] (L : Type) [Field L]
    [NumberField L] (hd : finrank ℚ L ≤ d) (ω : ι → L) (B : ℝ)
    (ideal_restriction_norm_bound : ∀ φ : L →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖)
    (entropy_upper : ∀ (φ : L →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) :
    ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
      (∀ (φ : L →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp ((g + d + Real.log (Fintype.card ι) +
        Fintype.card ι * d + Real.log (2 * d + 1)) * (B + 1))) ∧
      ∀ f, logHeight ![(1 : L), A f] ≤ (g + d + Real.log (Fintype.card ι) +
        Fintype.card ι * d + Real.log (2 * d + 1)) * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (B + 1)) := by
  classical
  set n := Fintype.card ι
  set C : ℝ := g + d + Real.log n + n * d + Real.log (2 * d + 1) with hC
  have log_le_log_height : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h_log_nonneg_8 : 0 ≤ Real.log (2 * d + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have h_card_embeddings : Fintype.card (L →+* ℂ) = finrank ℚ L := NumberField.Embeddings.card L ℂ
  have hEpos : 0 < Fintype.card (L →+* ℂ) := by rw [h_card_embeddings]; exact Module.finrank_pos
  obtain ⟨φ₀⟩ := Fintype.card_pos_iff.1 hEpos
  have hB : 0 ≤ B := by
    obtain ⟨f, hf⟩ := ideal_restriction_norm_bound φ₀
    have := (hf.trans (entropy_upper φ₀ f))
    rw [Real.exp_le_exp] at this
    linarith
  set δ : ℝ := Real.exp (-B) ^ g with h_det_eq_10
  have hδ : 0 < δ := by positivity
  obtain ⟨c, hc⟩ := exists_large_linear_combination (E := L →+* ℂ) d (h_card_embeddings.le.trans hd)
    (fun φ f => φ (ω f) ^ g) δ hδ (fun φ => by
      obtain ⟨f, hf⟩ := ideal_restriction_norm_bound φ
      exact ⟨f, by rw [norm_pow]; exact pow_le_pow_left₀ (Real.exp_pos _).le hf g⟩)
  set Q : L := ∑ f, ((c f : ℕ) : L) * ω f ^ g with hQ
  have phi_property_2 : ∀ φ : L →+* ℂ, φ Q = ∑ f, ((c f : ℕ) : ℂ) * φ (ω f) ^ g := by
    intro φ
    simp [hQ, map_sum, map_mul, map_pow, map_natCast]
  have h_phi_q_bound : ∀ φ : L →+* ℂ, δ / 2 ≤ ‖φ Q‖ := fun φ => by rw [phi_property_2]; exact hc φ
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h
    have := h_phi_q_bound φ₀
    rw [h, map_zero, norm_zero] at this
    linarith
  have strong_kernel_prop : (g : ℝ) ≤ C := by
    rw [hC]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  refine ⟨fun f => ((c f : ℕ) : L) * Q⁻¹, ?_, ?_, ?_⟩
  · calc ∑ f, ((c f : ℕ) : L) * Q⁻¹ * ω f ^ g = (∑ f, ((c f : ℕ) : L) * ω f ^ g) * Q⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => by ring
      _ = 1 := by rw [← hQ]; exact mul_inv_cancel₀ h_log_height_nonneg_2
  · intro φ f
    have hcf : ((c f : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (c f).isLt
    have hpos : 0 < ‖φ Q‖ := lt_of_lt_of_le (by positivity) (h_phi_q_bound φ)
    simp only
    rw [map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ((c f : ℕ) : ℝ) * ‖φ Q‖⁻¹ ≤ d * (δ / 2)⁻¹ := by
      gcongr
      exact h_phi_q_bound φ
    have h2 : (d : ℝ) * (δ / 2)⁻¹ ≤ (2 * d + 1) * Real.exp (g * B) := by
      have h_exp_eq_2 : δ * Real.exp (g * B) = 1 := by
        rw [h_det_eq_10, ← Real.exp_nat_mul, ← Real.exp_add]
        simp
      have : (δ / 2)⁻¹ = 2 * Real.exp (g * B) := by
        field_simp
        linarith [h_exp_eq_2]
      rw [this]
      nlinarith [Real.exp_pos (g * B)]
    have h3 : (2 * d + 1) * Real.exp (g * B) ≤ Real.exp (C * (B + 1)) := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 * d + 1 by positivity), ← Real.exp_add,
        Real.exp_le_exp]
      have : Real.log (2 * d + 1) ≤ C := by
        rw [hC]
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), (Nat.cast_nonneg g : (0 : ℝ) ≤ g),
          mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      nlinarith
    linarith
  · intro f
    set W : ℝ := (finrank ℚ L : ℝ) with hW
    have h_w_nonneg : 0 ≤ W := Nat.cast_nonneg _
    have logHeight_nat_bound : ∀ f, logHeight₁ ((c f : ℕ) : L) ≤ W * d := by
      intro f
      have hcf : ((c f : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (c f).isLt
      calc _ ≤ W * Real.log (c f : ℕ) := log_height_natural_number_bound _
        _ ≤ W * d := by
          gcongr
          exact (Real.log_le_self (Nat.cast_nonneg _)).trans hcf
    have log_height_bound_5 : logHeight₁ Q ≤ W * Real.log n + ∑ f, (W * d + g * logHeight₁ (ω f)) := by
      calc logHeight₁ Q ≤ totalWeight L * Real.log (Finset.univ : Finset ι).card +
            ∑ f, logHeight₁ (((c f : ℕ) : L) * ω f ^ g) := logHeight₁_sum_le _ _
        _ ≤ W * Real.log n + ∑ f, (W * d + g * logHeight₁ (ω f)) := by
          rw [totalWeight_eq_finrank L, Finset.card_univ]
          gcongr with f
          calc _ ≤ logHeight₁ ((c f : ℕ) : L) + logHeight₁ (ω f ^ g) := logHeight₁_mul_le _ _
            _ ≤ _ := by rw [logHeight₁_pow]; linarith [logHeight_nat_bound f]
    have hS : ∑ f, (W * d + g * logHeight₁ (ω f)) =
        n * (W * d) + g * ∑ f', logHeight ![(1 : L), ω f'] := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.mul_sum]
      simp only [logHeight_pair_eq_logHeightOne_gaussian_theta_transformations]
      rfl
    have log_height_sum_nonneg : 0 ≤ ∑ f', logHeight ![(1 : L), ω f'] :=
      Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hD : 0 ≤ Real.log |(discr L : ℝ)| := by
      apply Real.log_nonneg
      have h := NumberField.discr_ne_zero L
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
    rw [logHeight_pair_eq_logHeightOne_gaussian_theta_transformations]
    have hA : logHeight₁ (((c f : ℕ) : L) * Q⁻¹) ≤
        W * d + W * Real.log n + n * (W * d) + g * ∑ f', logHeight ![(1 : L), ω f'] := by
      calc _ ≤ logHeight₁ ((c f : ℕ) : L) + logHeight₁ Q⁻¹ := logHeight₁_mul_le _ _
        _ ≤ _ := by rw [logHeight₁_inv]; linarith [logHeight_nat_bound f, log_height_bound_5, hS]
    refine hA.trans ?_
    set S := ∑ f', logHeight ![(1 : L), ω f']
    have h_extend_w : (d : ℝ) + Real.log n + n * d ≤ C := by
      rw [hC]
      nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    have valuation_compat_3 : 0 ≤ C := le_trans (Nat.cast_nonneg g) strong_kernel_prop
    have e1 : (g : ℝ) * S ≤ C * S := mul_le_mul_of_nonneg_right strong_kernel_prop log_height_sum_nonneg
    have e2 : W * (d + Real.log n + n * d) ≤ W * C := mul_le_mul_of_nonneg_left h_extend_w h_w_nonneg
    have phi_preserves_sum_condition : W * C ≤ C * (W * (B + 1)) := by nlinarith [mul_nonneg valuation_compat_3 h_w_nonneg]
    have bounded_rational_projection_from_linear_map : 0 ≤ C * Real.log |(discr L : ℝ)| := mul_nonneg valuation_compat_3 hD
    nlinarith

private lemma polynomial_bound_in_N (N d g n : ℕ) (hd : d ≤ N) (hg : g ≤ N) (hn : n ≤ N) :
    (g + d + Real.log n + n * d + Real.log (2 * d + 1) : ℝ) ≤ ((N * N + 5 * N : ℕ) : ℝ) := by
  have hd' : (d : ℝ) ≤ N := by exact_mod_cast hd
  have hg' : (g : ℝ) ≤ N := by exact_mod_cast hg
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h1 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have h2 : Real.log (2 * d + 1) ≤ 2 * d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * d + 1 by positivity)
    linarith
  have h3 : (n : ℝ) * d ≤ N * N := mul_le_mul hn' hd' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  push_cast
  linarith

public theorem computable_growth_auxiliary_bound_public : exists_computable_growth_auxiliary_bound := by
  refine ⟨fun N => N * N + 5 * N, ?_, ?_⟩
  · exact (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id Primrec.id)
      (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)).to_comp
  intro N d g ι _ term_cwfaqo h_g_le_n hnN L _ _ hd ω B ideal_restriction_norm_bound entropy_upper
  obtain ⟨A, hsum, gauss_theta_result, h_approx_bound_13⟩ := auxiliary_bounded_combination_lemma d g ι L hd ω B ideal_restriction_norm_bound entropy_upper
  have hCF := polynomial_bound_in_N N d g (Fintype.card ι) term_cwfaqo h_g_le_n hnN
  have hEpos : 0 < Fintype.card (L →+* ℂ) := by
    rw [NumberField.Embeddings.card L ℂ]
    exact Module.finrank_pos
  obtain ⟨φ₀⟩ := Fintype.card_pos_iff.1 hEpos
  have hB : 0 ≤ B := by
    obtain ⟨f, hf⟩ := ideal_restriction_norm_bound φ₀
    have := hf.trans (entropy_upper φ₀ f)
    rw [Real.exp_le_exp] at this
    linarith
  have log_height_sum_nonneg : 0 ≤ ∑ f', logHeight ![(1 : L), ω f'] :=
    Finset.sum_nonneg fun _ _ => logHeight_nonneg _
  have hD : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have h := NumberField.discr_ne_zero L
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  have hW : 0 ≤ (finrank ℚ L : ℝ) * (B + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  refine ⟨A, hsum, fun φ f => (gauss_theta_result φ f).trans ?_, fun f => (h_approx_bound_13 f).trans ?_⟩
  · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCF (by linarith))
  · exact mul_le_mul_of_nonneg_right hCF (by linarith)

end bounded_height_framework_2.gaussian_theta_transformations
