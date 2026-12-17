module
public import Proofs.smallness_dual_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

namespace prop_lift_preservation_f

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

theorem scaled_matrix_vector_product_identity (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (c : κ → ℚ) (b : κ) :
    (c ᵥ* scaled_submatrix x V I) b = (c ᵥ* V) (I b) / x (I b) := by
  simp [scaled_submatrix, vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem inverse_matrix_expansion (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (h : (scaled_submatrix x V I).det ≠ 0) (c : κ → ℚ)
    (l : ι) : (c ᵥ* V) l / x l = ∑ b, (c ᵥ* scaled_submatrix x V I) b * (((scaled_submatrix x V I)⁻¹ * V) b l / x l) := by
  have e : (c ᵥ* scaled_submatrix x V I) ᵥ* ((scaled_submatrix x V I)⁻¹ * V) = c ᵥ* V := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  rw [← e]
  simp [vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem dot_product_via_invertible_matrix (L : Matrix κ κ ℚ) (h : L.det ≠ 0) (c θ : κ → ℚ) :
    c ⬝ᵥ θ = ∑ b, (c ᵥ* L) b * (θ ᵥ* (Lᵀ)⁻¹) b := by
  have e : θ ᵥ* (Lᵀ)⁻¹ = L⁻¹ *ᵥ θ := by rw [← transpose_nonsing_inv, vecMul_transpose]
  rw [e]
  change c ⬝ᵥ θ = (c ᵥ* L) ⬝ᵥ (L⁻¹ *ᵥ θ)
  rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem transpose_matrix_product_entry (L e : Matrix κ κ ℚ) (a b : κ) : (Lᵀ * e) a b = ((fun k => e k b) ᵥ* L) a := by
  simp [mul_apply, vecMul, dotProduct, mul_comm]

theorem transpose_matrix_vector_product (e : Matrix κ κ ℚ) (V : Matrix κ ι ℚ) (b : κ) : (eᵀ * V) b = (fun k => e k b) ᵥ* V := by
  ext l
  simp [mul_apply, vecMul, dotProduct]

theorem padicNorm_sum_le (q : Nat.Primes) (y z : κ → ℚ) (hy : ∀ b, padicNorm q (y b) ≤ 1)
    (hz : ∀ b, padicNorm q (z b) ≤ 1) : padicNorm q (∑ b, y b * z b) ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine padicNorm.sum_le' (fun b _ => ?_) zero_le_one
  rw [padicNorm.mul]
  exact (mul_le_mul (hy b) (hz b) (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem abs_sum_mul_le_card_mul (y z : κ → ℚ) {R S : ℝ} (hR : 0 ≤ R) (hy : ∀ b, |(y b : ℝ)| ≤ R) (hz : ∀ b, |(z b : ℝ)| ≤ S) :
    |((∑ b, y b * z b : ℚ) : ℝ)| ≤ card κ * (R * S) := by
  push_cast
  calc |∑ b, (y b : ℝ) * z b| ≤ ∑ b, |(y b : ℝ) * z b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : κ, R * S := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul (hy b) (hz b) (abs_nonneg _) hR
    _ = card κ * (R * S) := by simp [Finset.card_univ]

theorem eq_padic_norm (q : Nat.Primes) (z : ℚ) : weighted_norm_adelic_transcendence_setup (some q) z = (padicNorm q z : ℝ) := rfl

theorem padic_norm_le_one_iff_some_prime (q : Nat.Primes) (z : ℚ) : weighted_norm_adelic_transcendence_setup (some q) z ≤ 1 ↔ padicNorm q z ≤ 1 := by
  rw [eq_padic_norm, ← Rat.cast_one, Rat.cast_le]

theorem padic_norm_eq_none_is_abs (z : ℚ) : weighted_norm_adelic_transcendence_setup none z = |(z : ℝ)| := rfl

theorem linear_indep_mul_invertible_matrix {V : Matrix κ ι ℚ} [Fintype ι] [DecidableEq ι] (hV : LinearIndependent ℚ V.row)
    {M : Matrix ι ι ℚ} (hM : M.det ≠ 0) : LinearIndependent ℚ (V * M).row := by
  have hinj : Function.Injective fun v : ι → ℚ => v ᵥ* M :=
    vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  have e : (V * M).row = vecMulLinear M ∘ V.row := by
    funext a l
    change (V * M) a l = (V a ᵥ* M) l
    simp [mul_apply, vecMul, dotProduct]
  rw [e]
  exact hV.map' (vecMulLinear M) (LinearMap.ker_eq_bot.mpr hinj)

theorem card_le_two_pow_card : (card κ : ℝ) ≤ 2 ^ card κ := by exact_mod_cast Nat.lt_two_pow_self.le

end prop_lift_preservation_f

open prop_lift_preservation_f in
theorem dichotomy_conjecture_preserved_under_lift : prop_lift_preservation_f := by
  intro nonempty_extension_existence_valuation_ideal_multiplicative_properties short h_short uniform_valuation_bound_valuation_bound_construction ι κ _ _ _ x V ε hx hV hε
  classical
  obtain ⟨⟨M, h_finite, hM⟩, -⟩ := h_short ι x hx
  have intertwining_structured_decomposition_partition_3 : ∀ w (z : ℚ), modular_forms_eisenstein_galois.var_selector w z = weighted_norm_adelic_transcendence_setup w z := nonempty_extension_existence_valuation_ideal_multiplicative_properties.1
  choose I hI pairing_le_b using fun q : Nat.Primes => uniform_valuation_bound_valuation_bound_construction ℚ ι κ (modular_forms_eisenstein_galois.var_selector (some q)) (fun _ => (1 : ℚ))
    (V * M (some q)) (fun _ => one_ne_zero) (linear_indep_mul_invertible_matrix hV (hM (some q)).1)
  obtain ⟨I₀, hI₀, valuation_bound_result⟩ := uniform_valuation_bound_valuation_bound_construction ℚ ι κ (modular_forms_eisenstein_galois.var_selector none) x V hx hV
  set L : Nat.Primes → Matrix κ κ ℚ := fun q => scaled_submatrix (fun _ => (1 : ℚ)) (V * M (some q)) (I q) with hL
  set L₀ := scaled_submatrix x V I₀ with l_nonneg
  have hball : ∀ (q : Nat.Primes) (c : κ → ℚ), witt_coefficient_filter_condition (some q) 1 x (c ᵥ* V) ↔ ∀ b, padicNorm q ((c ᵥ* L q) b) ≤ 1 := by
    intro q c
    rw [(hM (some q)).2 (c ᵥ* V)]
    simp only [padic_norm_le_one_iff_some_prime, vecMul_vecMul]
    constructor
    · intro h b
      rw [hL, scaled_matrix_vector_product_identity, div_one]
      exact h _
    · intro h l
      rw [← div_one ((c ᵥ* (V * M (some q))) l), inverse_matrix_expansion _ _ _ (hI q)]
      refine padicNorm_sum_le q _ _ h fun b => ?_
      have := pairing_le_b q b l
      rwa [intertwining_structured_decomposition_partition_3, padic_norm_le_one_iff_some_prime] at this
  have hfin : (Set.range fun q => (L q)ᵀ).Finite :=
    ((h_finite.prod (Set.finite_univ (α := κ → ι))).image
      fun p => (scaled_submatrix (fun _ => (1 : ℚ)) (V * p.1) p.2)ᵀ).subset (by
        rintro _ ⟨q, rfl⟩
        exact ⟨(M (some q), I q), ⟨⟨some q, rfl⟩, trivial⟩, rfl⟩)
  have hε' : 0 < ε / 2 ^ card κ := by positivity
  rcases short κ (fun q => (L q)ᵀ) L₀ᵀ (ε / 2 ^ card κ) hfin (fun q => by simpa using hI q) (by simpa using hI₀) hε'
    with ⟨θ, h_siegel_exists, h_theta_5, h_theta_eq⟩ | ⟨e, he0, heq, positive_definite_lattice_reduction_holds⟩
  · left
    refine ⟨θ, h_siegel_exists, fun w c hc => ?_⟩
    rcases w with _ | q
    · rw [dot_product_via_invertible_matrix L₀ hI₀, padic_norm_eq_none_is_abs]
      have hc' : ∀ b, |((c ᵥ* L₀) b : ℝ)| ≤ 1 := fun b => by
        rw [l_nonneg, scaled_matrix_vector_product_identity]
        exact hc (I₀ b)
      refine (abs_sum_mul_le_card_mul _ _ zero_le_one hc' h_theta_eq).trans ?_
      calc (card κ : ℝ) * (1 * (ε / 2 ^ card κ)) ≤ 2 ^ card κ * (ε / 2 ^ card κ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right card_le_two_pow_card hε'.le
        _ = ε := by field_simp
    · show weighted_norm_adelic_transcendence_setup (some q) (c ⬝ᵥ θ) ≤ 1
      rw [dot_product_via_invertible_matrix (L q) (hI q), padic_norm_le_one_iff_some_prime]
      exact padicNorm_sum_le q _ _ ((hball q c).1 hc) (h_theta_5 q)
  · right
    refine ⟨eᵀ, by simpa using he0, fun w b => ?_⟩
    rw [transpose_matrix_vector_product]
    rcases w with _ | q
    · intro l
      rw [padic_norm_eq_none_is_abs, inverse_matrix_expansion x V I₀ hI₀]
      have hc' : ∀ k, |(((fun k' => e k' b) ᵥ* L₀) k : ℝ)| ≤ 3 ^ card κ / (ε / 2 ^ card κ) := fun k => by
        rw [← transpose_matrix_product_entry]; exact positive_definite_lattice_reduction_holds k b
      have hT : ∀ k, |(((L₀⁻¹ * V) k l / x l : ℚ) : ℝ)| ≤ 1 := fun k => by
        have := valuation_bound_result k l
        rwa [intertwining_structured_decomposition_partition_3, padic_norm_eq_none_is_abs] at this
      refine (abs_sum_mul_le_card_mul _ _ (by positivity) hc' hT).trans ?_
      have h12 : (12 : ℝ) ^ card κ = 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (card κ : ℝ) * (3 ^ card κ / (ε / 2 ^ card κ) * 1)
          = card κ * (3 ^ card κ * 2 ^ card κ) / ε := by field_simp
        _ ≤ 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) / ε := by
            gcongr; exact card_le_two_pow_card
        _ = 12 ^ card κ / ε := by rw [h12]
    · show witt_coefficient_filter_condition (some q) 1 x _
      rw [hball]
      intro k
      rw [← transpose_matrix_product_entry]
      exact heq q k b

end bounded_height_framework.V.height_bound_roth_theorem
