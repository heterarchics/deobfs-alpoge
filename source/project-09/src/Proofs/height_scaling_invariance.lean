import Proofs.height_bound_growth
import Proofs.monomial_product_homogeneity

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open elimination_height_bounds NumberField Height MvPolynomial Module V V.height_bound_system V.height_bound_system.monomial_product_weighted_homogeneity

namespace scaled_height_invariance

theorem log_discriminant_nonneg_field_lift_inequalities (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem witt_pairing_nonneg {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ defect_sum_over_finite_places β Λ x := by
  unfold defect_sum_over_finite_places
  refine finsum_nonneg fun w => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem scaled_sum_invariance {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) {c : B → F}
    (hc : ∀ b, c b ≠ 0) : defect_sum_over_finite_places β Λ (fun l => c (β l) * x l) = defect_sum_over_finite_places β Λ x := by
  have key : ∀ (w : FinitePlace F) (l l' : ι), β l' = β l →
      (w (c (β l) * x l) < w (c (β l') * x l') ↔ w (x l) < w (x l')) := by
    intro w l l' h
    rw [h, map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left (FinitePlace.pos_iff.mpr (hc _))
  classical
  unfold defect_sum_over_finite_places
  refine finsum_congr fun w => if_congr ?_ rfl rfl
  exact exists_congr fun l => and_congr_right fun _ => exists_congr fun l' => and_congr_right fun h => key w l l' h

theorem scaled_componentwise_invariance (S : System) {F : Type} [Field F] [NumberField F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (b : S.B) : log_height_by_label S.β (fun l => c (S.β l) * x l) b = log_height_by_label S.β x b := by
  simp only [log_height_by_label]
  rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
    funext fun l => by simp [l.2]]
  exact logHeight_smul_eq_logHeight _ (hc b)

theorem scaled_bilinear_form_invariance (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) {I J : S.σ → S.σ ⊕ S.ν}
    (hI : S.β ∘ I = S.β ∘ Sum.inl) (left_kernel_of_one_minus_eps : S.β ∘ J = S.β ∘ Sum.inl) :
    weighted_minor_determinant Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) I J =
      weighted_minor_determinant Λ x v I J := by
  have det_bound_divisibility : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)).det =
      (Matrix.of fun s t => v s (I t)).det := by
    have hM : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)) =
        Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I t)) *
          Matrix.diagonal (fun t => c (S.β (.inl t))) := by
      ext s t
      have h_index_2 : S.β (I t) = S.β (.inl t) := congrFun hI t
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, h_index_2]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    simp [hc]
  simp only [weighted_minor_determinant]
  rw [det_bound_divisibility]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · have h_index_2 : S.β (I t) = S.β (.inl t) := congrFun hI t
    have hJt : S.β (J t) = S.β (.inl t) := congrFun left_kernel_of_one_minus_eps t
    rw [h_index_2, hJt, mul_div_mul_left _ _ (hc _)]
  · rfl

theorem scaled_system_expression_invariance (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] {c : S.B → F}
    (hc : ∀ b, c b ≠ 0) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) :
    log_height_of_weighted_minor S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
      log_height_of_weighted_minor S Λ x v := by
  unfold log_height_of_weighted_minor
  congr 1
  funext p
  exact scaled_bilinear_form_invariance S Λ hc x v p.2.1 p.2.2

theorem scaled_predicate_preservation (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.valid_induction_hypothesis x v) :
    S.valid_induction_hypothesis (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
  choose k hk using S.homogeneous
  have homogeneous_poly_deriv_at_zero : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (monomial_product_monomial_product_weighted_homogeneity c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (aeval_pderiv_weighted_homogeneous_scaling (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [aeval_weighted_homogeneous (hk i), h1, mul_zero]
  · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
        Matrix.diagonal (fun i => monomial_product_monomial_product_weighted_homogeneity c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
          Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, homogeneous_poly_deriv_at_zero]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => nonzero_monomial_product_weighted_homogeneity hc _) h2)
      (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
  · beta_reduce
    rw [h3]
    split_ifs with h
    · subst h
      simp [hc]
    · simp
  · beta_reduce
    have log_height_bound : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
        ((c (S.β (.inl s)))⁻¹ * monomial_product_monomial_product_weighted_homogeneity c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
      rw [homogeneous_poly_deriv_at_zero]
      have := hc (S.β l)
      field_simp
    rw [Finset.sum_congr rfl fun l _ => log_height_bound l, ← Finset.mul_sum, h4, mul_zero]

theorem scaled_degree_bound_transfer (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {e e' : ℕ}
    (he : e ≤ e') {x : S.σ ⊕ S.ν → F} (h : S.has_small_degree_annihilator e (fun l => c (S.β l) * x l)) : S.has_small_degree_annihilator e' x := by
  obtain ⟨H, h_alg_indep_apply, hHs, h_coeff_degree_2⟩ := h
  refine ⟨H, h_alg_indep_apply, bound_a_ratio_and_inverse_power_probabilistic_independence_bounds_2 he hHs, ?_⟩
  obtain ⟨scaled_k_pow8, scaled_k_pow8_eq⟩ := hHs.1
  have hs := aeval_weighted_homogeneous (β := S.β ∘ Sum.inl) scaled_k_pow8_eq c (x ∘ Sum.inl)
  have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = monomial_product_monomial_product_weighted_homogeneity c scaled_k_pow8 * aeval (x ∘ Sum.inl) H := hs
  rw [h_coeff_degree_2] at hs'
  exact (mul_eq_zero.mp hs'.symm).resolve_left (nonzero_monomial_product_weighted_homogeneity hc _)

end scaled_height_invariance

open scaled_height_invariance

theorem namespace_height_bound_growth_functions : scaled_height_invariance := by
  intro S Λ 𝒟 a b ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ _ _ _ => Or.inr ?_⟩
    have : Subsingleton {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) //
        S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} :=
      ⟨fun p q => Subtype.ext (Prod.ext (funext fun s => (hσ.false s).elim) (funext fun s => (hσ.false s).elim))⟩
    rw [log_height_of_weighted_minor, logHeight_eq_zero_of_subsingleton]
    have h1 := witt_pairing_nonneg S.β Λ x
    have h2 : 0 ≤ (a : ℝ) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) (log_discriminant_nonneg_field_lift_inequalities F)
    have h3 : 0 ≤ ε * ∑ k, log_height_by_label S.β x k := mul_nonneg hε.le (Finset.sum_nonneg fun k _ => logHeight_nonneg _)
    have h4 : 0 ≤ ∑ s, log_height_by_label S.β x (S.β (.inl s)) := Finset.sum_nonneg fun s _ => logHeight_nonneg _
    simp only [zero_mul, add_zero]
    linarith
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ k, ∃ s, (∃ t, S.β (.inl t) = k) → S.β (.inl s) = k := fun k => by
    by_cases h : ∃ t, S.β (.inl t) = k
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.lead_is_section lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hd hΛ hx _ => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, X_s _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun k => (x (.inl (lead k)))⁻¹ with h_c_def
  have hc : ∀ k, c k ≠ 0 := fun k => inv_ne_zero (hz _)
  have h_valuation_norm : S.is_normalized_x lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_c_def]
    exact inv_mul_cancel₀ (hz _)
  have h_lambda_nonneg : ∀ l ∈ Λ, c (S.β l) * x l ≠ 0 := fun l hl => mul_ne_zero (hc _) (hΛ l hl)
  rcases hB F _ _ hd h_lambda_nonneg (scaled_predicate_preservation S hc hx) h_valuation_norm with hE | hle
  · exact Or.inl (scaled_degree_bound_transfer S hc (le_max_left e 1) hE)
  · right
    simp only [scaled_system_expression_invariance S Λ hc x v, scaled_componentwise_invariance S hc x, scaled_sum_invariance S.β Λ x hc] at hle
    exact hle

end bounded_height_framework.decomposition_data_divisor_weight_renamings
