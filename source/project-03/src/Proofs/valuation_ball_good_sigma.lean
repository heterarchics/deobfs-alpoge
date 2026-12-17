module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma valuation_triangle_inequality_entropy_axioms_and_sumset_bounds {q : HeightOneSpectrum (𝓞 K)} {n : ℤ} {x y z : K} (hxz : x ≠ z)
    (h₁ : n ≤ valuation_log_val q (x - y)) (h₂ : n ≤ valuation_log_val q (y - z)) : n ≤ valuation_log_val q (x - z) := by
  by_cases hxy : x - y = 0
  · rwa [sub_eq_zero.1 hxy]
  by_cases hyz : y - z = 0
  · rwa [← sub_eq_zero.1 hyz]
  have h_bound_27 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have boolean_component_weight : ∀ t : K, t ≠ 0 → q.valuation K t ≠ 0 := fun t ht => (Valuation.ne_zero_iff _).2 ht
  have hsum : x - z = (x - y) + (y - z) := by ring
  have hle := (q.valuation K).map_add (x - y) (y - z)
  rw [← hsum] at hle
  unfold valuation_log_val at h₁ h₂ ⊢
  rcases le_max_iff.1 hle with h | h
  · have := (WithZero.log_le_log (boolean_component_weight _ h_bound_27) (boolean_component_weight _ hxy)).2 h
    omega
  · have := (WithZero.log_le_log (boolean_component_weight _ h_bound_27) (boolean_component_weight _ hyz)).2 h
    omega

private lemma valuation_ball_subset {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ} {x x' : K}
    (h : ∀ q, n q ≤ valuation_log_val q (x - x') ∧ n q ≤ valuation_log_val q (x' - x)) (q : HeightOneSpectrum (𝓞 K)) :
    reduce_element P n x q ⊆ reduce_element P n x' q := by
  unfold reduce_element
  split_ifs
  · rintro y (rfl | hy)
    · exact Or.inr (h q).1
    · by_cases hyx : y = x'
      · exact Or.inl hyx
      · exact Or.inr (valuation_triangle_inequality_entropy_axioms_and_sumset_bounds hyx hy (h q).1)
  · exact subset_rfl

private lemma valuation_ball_equality {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ}
    {x x' : K} (h : ∀ q, n q ≤ valuation_log_val q (x - x') ∧ n q ≤ valuation_log_val q (x' - x)) : reduce_element P n x = reduce_element P n x' :=
  funext fun q => (valuation_ball_subset h q).antisymm (valuation_ball_subset (fun q => (h q).symm) q)

private lemma eval_sum_abs_diff_constant_on_finset (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) {a a' : K} (ha : a ∈ A)
    (ha' : a' ∈ A) :
    reduce_element P (fun q => -∑ p ∈ A ×ˢ A, |valuation_log_val q (p.1 - p.2)|) a =
      reduce_element P (fun q => -∑ p ∈ A ×ˢ A, |valuation_log_val q (p.1 - p.2)|) a' := by
  refine valuation_ball_equality fun q => ?_
  have key : ∀ p ∈ A ×ˢ A, -∑ p ∈ A ×ˢ A, |valuation_log_val q (p.1 - p.2)| ≤ valuation_log_val q (p.1 - p.2) := fun p hp =>
    (neg_le_neg (single_le_sum (f := fun p : K × K => |valuation_log_val q (p.1 - p.2)|) (fun _ _ => abs_nonneg _) hp)).trans
      (neg_abs_le _)
  exact ⟨key (a, a') (mem_product.2 ⟨ha, ha'⟩), key (a', a) (mem_product.2 ⟨ha', ha⟩)⟩

private lemma some_property_of_construction (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (hA : A.Nonempty)
    (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (h_setoid : Setoid K) : (galois_descent_data_galois_descent_heights.sup_exponential_weight A n₀ h_setoid).valid_basis_conditions P A C :=
  ⟨subset_rfl, hA, fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ c _ _ => h_setoid.iseqv.refl c⟩

theorem main_result_29 : existence_of_good_sigma := by
  intro h_intro_var_45 h_intro_assumption_2 h_param_6 η κ R₀ K _ _ P A B C N h_setoid hη eta_le_one_2 hκ h_softplus_cont_diff hR₀ hA hB hC h_poly_coeff_nonneg valuation_compat_3 hAN hBN h_c0_le_n hP _
    h_log_pow_eq log_bound_2 hstart hAB hAC
  obtain ⟨L, hL, hdisj, hcover, h_sq_bound_3⟩ := h_intro_assumption_2 h_intro_var_45 (η / 70) κ R₀ K P A B C
    (galois_descent_data_galois_descent_heights.sup_exponential_weight A (fun q => -∑ p ∈ A ×ˢ A, |valuation_log_val q (p.1 - p.2)|) h_setoid) (by positivity) hκ h_softplus_cont_diff hB hC hP
    (some_property_of_construction P A C hA _ h_setoid)
  by_contra hno
  push Not at hno
  exact h_param_6 h_intro_var_45 η κ R₀ K P A B C N _ h_setoid L hη eta_le_one_2 hκ h_softplus_cont_diff hR₀ hA hB hC h_poly_coeff_nonneg valuation_compat_3 hAN hBN h_c0_le_n h_log_pow_eq log_bound_2
    hstart hAB hAC (fun a ha a' ha' => eval_sum_abs_diff_constant_on_finset P A ha ha')
    (fun τ hτ => ⟨(hL τ hτ).1, (hL τ hτ).2.2.2.1, ((hL τ hτ).2.2.2.2.2).resolve_left (hno τ (hL τ hτ).2.2.2.1)⟩)
    hdisj hcover h_sq_bound_3

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
