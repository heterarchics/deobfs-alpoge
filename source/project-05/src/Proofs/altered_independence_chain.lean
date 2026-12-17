module
public import Proofs.valuation_approximation_bounds_3
public import Proofs.degree_bound_monotonicity_4
public import Proofs.log_height_norm_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open diophantine_approximation_height_bounds NumberField Module Height bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.distance_completeness.lift_preserves_property_5

private theorem altered_independence_weakening {e e' : ℕ} {ι R : Type} [CommRing R] {x : ι → R} (hx : bounded_algebraic_dependence e' x)
    (h : e' ≤ e) : bounded_algebraic_dependence e x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, boolean_component_weight⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, boolean_component_weight⟩

private theorem bounding_inequality_chain {H h Λ B C d m L K : ℝ} (hB : H ≤ B * (d + h)) (h₁ : h ≤ m * Λ + 2 * d * L)
    (h₂ : -(2 * d * L) ≤ m * Λ) (hB₀ : 0 ≤ B) (hd : 0 ≤ d) (hm : 1 ≤ m) (hL : 0 ≤ L) (hLK : L ≤ K)
    (b_le_approximation : B * m ≤ C) (hBK : B * (K + K + 1) ≤ C) (hKC : K + K + 1 ≤ C) : H ≤ C * (Λ + d * C) := by
  have hH : H ≤ B * d * (1 + 2 * L) + B * (m * Λ) := by nlinarith [mul_le_mul_of_nonneg_left h₁ hB₀]
  have h_alg_indep_basis : B * (1 + 2 * L) ≤ C :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * L ≤ K + K + 1) hB₀) hBK
  have hC : 1 ≤ C := by linarith
  have e₁ : B * d * (1 + 2 * L) ≤ d * C := by nlinarith [mul_le_mul_of_nonneg_left h_alg_indep_basis hd]
  rcases le_or_gt 0 Λ with hΛ | hΛ
  · have e₂ : B * (m * Λ) ≤ C * Λ := by nlinarith [mul_le_mul_of_nonneg_right b_le_approximation hΛ]
    have e₃ : d * C ≤ d * C * C := by nlinarith [mul_le_mul_of_nonneg_left hC (mul_nonneg hd (by linarith : (0 : ℝ) ≤ C))]
    nlinarith
  · have e₂ : B * (m * Λ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB₀ (by nlinarith)
    have e₄ : m * Λ ≤ Λ := by nlinarith
    have e₅ : 2 * d * L ≤ d * (C - 1) := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 2 * L ≤ C - 1) hd]
    have e₆ : 0 ≤ C * (Λ + d * C - d) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

theorem main_prop_implication_f : lift_preserves_property_5 := by
  intro hl G G' hL hS hT hH g P T q s m t a σ hP hs hm₀ filter_eval_clear_denominator ht ha hσ h₀ hind cone_witt_cond F _ _ z hz
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have le' : ∀ {i x : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hL.le hx hi
  have h₈ : G^[8] g ≤ G' g := le' le_rfl (by norm_num)
  have exponent_bound_3 : exponent_bound_membership (G^[8] g) (P.x ∘ T) z := fun f hf => valuation_domain_membership z hz h₈ hf
  rcases schmidt_subspace_main_bound_valuation_approximation_height_bounds hG hS hH hP hσ h₀ hind z exponent_bound_3 with hE | hB
  · exact Or.inl (altered_independence_weakening hE h₈)
  refine Or.inr fun c hc => ?_
  have hg₁ : g + 1 ≤ G^[1] g := hG.lower_tail_sup g
  have hN₃ : G (G (g + 1)) ≤ G^[3] g := hG.iterate_bound_apply_g (hG.iterate_bound_apply_g hg₁)
  have h_kappa_in_set : exponent_bound_membership (G (G (g + 1))) (P.x ∘ T) z :=
    fun f hf => valuation_domain_membership z hz (le' hN₃ (by norm_num)) hf
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hg' : g ≤ G' g := le' (hG.le_iterate_self 0 g) (by norm_num)
  have h_thousand_le : G g ≤ G' g := le' (i := 1) le_rfl (by norm_num)
  have mem : ∀ {x : P.K}, bounded_dependence_with_constant g (P.x ∘ T) x → x ∈ z.A := fun hx => valuation_domain_membership z hz hg' hx
  have h_inv_in_za : ∀ {x : P.K}, bounded_dependence_with_constant g (P.x ∘ T) x → x⁻¹ ∈ z.A :=
    fun hx => valuation_domain_membership z hz h_thousand_le (hS.1 E g _ _ hx hx).2.2.2.1
  have hb : ∀ (w : theory_with_continuous_lub F) l, w.norm ((z.val ∘ σ) l * (fun i => z.val (a i)) (c w) ^ m) ≤
      w.bound (bound_factorial (G (G (g + 1)))) := fun w l => by
    have h := norm_bound_iterated_growth hl hG hS hT hP hs filter_eval_clear_denominator ht (fun i => (ha i).2) hσ cone_witt_cond z h_kappa_in_set w (c w) (hc w) l
    rwa [valuation_preserves_multiplication_algebraic_independence_derivations_2 z (mem (hσ l)) (pow_mem (mem (ha _).2) m), valuation_preserves_power z (mem (ha _).2)] at h
  have h_convolution : z.val (σ 0) ≠ 0 := (val_inverse_on_A z (mem (hσ 0)) (h_inv_in_za (hσ 0)) h₀).2
  have hβ : ∀ i, z.val (a i) ≠ 0 := fun i => (val_inverse_on_A z (mem (ha i).2) (h_inv_in_za (ha i).2) (ha i).1).2
  obtain ⟨h₁, h₂⟩ := log_height_bound_via_norms hl (z.val ∘ σ) (fun i => z.val (a i)) c _ h_convolution hβ hb
  have noetherian_factorization : (G (G (g + 1))).factorial ≤ G^[4] g := hG.factorial_leq_growth hN₃
  have hLK : Real.log ((bound_factorial (G (G (g + 1))) : ℕ) : ℝ) ≤ (G^[4] g : ℕ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast noetherian_factorization)
  have hK₁ : G^[4] g + G^[4] g + 1 ≤ G^[6] g :=
    hG.c_plus_8_le_C (hG.c_plus_8_le_C le_rfl le_rfl) (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 5 g; omega)
  have hKC : G^[4] g + G^[4] g + 1 ≤ G' g := le' hK₁ (by norm_num)
  have hBK : G^[8] g * (G^[4] g + G^[4] g + 1) ≤ G' g :=
    le' (hG.entropy_subadditive le_rfl (hG.up hK₁ (by norm_num))) (by norm_num)
  have b_le_approximation : G^[8] g * m ≤ G' g :=
    le' (hG.entropy_subadditive le_rfl (hG.up (filter_eval_clear_denominator.trans (hG.le_iterate_self 0 g)) (by norm_num))) (by norm_num)
  exact bounding_inequality_chain hB h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hm₀)
    (Real.log_natCast_nonneg _) hLK (by exact_mod_cast b_le_approximation) (by exact_mod_cast hBK) (by exact_mod_cast hKC)

end bounded_height_framework.distance_completeness
