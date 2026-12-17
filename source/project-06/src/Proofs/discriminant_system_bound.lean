module
public import Proofs.height_bound_conjecture_2
public import Proofs.monomial_product_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.height_bound_system bounded_height_framework.V.height_bound_system.monomial_product_weighted_homogeneity

namespace system_uniform_bound

theorem discriminant_log_bound_field_degree_monotonicity_and_bounds (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem empty_system_trivial_bound (S : System) [IsEmpty S.σ] {ε : ℝ} (hε : 0 < ε) (e : ℕ) {C : ℕ → ℝ}
    (hC : ∀ d, 0 ≤ C d) : S.height_bounded_by ε e C := by
  intro F _ _ x v _
  right
  have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
    ⟨fun a b => Subtype.ext (funext fun s => isEmptyElim s)⟩
  rw [logHeight_eq_zero_of_subsingleton]
  simp only [System.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
  exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _))
    (mul_nonneg (hC _) (discriminant_log_bound_field_degree_monotonicity_and_bounds F))

end system_uniform_bound

open system_uniform_bound

theorem alias_height_bound_implication_chain : system_uniform_bound := by
  intro S ε e C hε he hC hN
  by_cases hσ : IsEmpty S.σ
  · exact empty_system_trivial_bound S hε e hC
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.lead_is_section lead := fun s => hlead _ ⟨s, rfl⟩
  have hB := hN lead hL
  intro F _ _ x v hx
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, X_s _ he s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_c_def_2
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have homogeneous_poly_deriv_at_zero : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (monomial_product_monomial_product_weighted_homogeneity c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (aeval_pderiv_weighted_homogeneous_scaling (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have valuation_quadratic_bounds : S.wellformedness_conditions (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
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
      have log_height_bound_2 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * monomial_product_monomial_product_weighted_homogeneity c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [homogeneous_poly_deriv_at_zero]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => log_height_bound_2 l, ← Finset.mul_sum, h4, mul_zero]
  have h_valuation_norm : S.is_normalized_x lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_c_def_2]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F _ _ valuation_quadratic_bounds h_valuation_norm with hE | hle
  ·
    obtain ⟨H, h_alg_indep_apply, hHs, h_coeff_degree_2⟩ := hE
    refine Or.inl ⟨H, h_alg_indep_apply, hHs, ?_⟩
    obtain ⟨scaled_k_pow8, scaled_k_pow8_eq⟩ := hHs.1
    have hs := aeval_weighted_homogeneous (β := S.β ∘ Sum.inl) scaled_k_pow8_eq c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = monomial_product_monomial_product_weighted_homogeneity c scaled_k_pow8 * aeval (x ∘ Sum.inl) H := hs
    rw [h_coeff_degree_2] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (nonzero_monomial_product_weighted_homogeneity hc _)
  · right
    have hP : S.tangent_determinant (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.tangent_determinant v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.tangent_determinant]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, log_height_by_label S.β (fun l => c (S.β l) * x l) b = log_height_by_label S.β x b := fun b => by
      simp only [log_height_by_label]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : S.rhs ε C (fun l => c (S.β l) * x l) = S.rhs ε C x := by
      simp only [System.rhs, hH]
    rw [← hP, ← hR]
    exact hle

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
