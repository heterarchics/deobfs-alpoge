module
public import Proofs.frame_coefficient_extraction
public import Proofs.factorial_scaled_frame_membership
public import Proofs.frame_height_bounds

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace frame_indexing_data

variable {S : frame_indexing_data F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F}
  {n D B k m N₀ : ℕ}
  {b : Fin m → K}

private theorem valuation_of_nat_coe_le_one (N : ℕ) : l.valuation F (N : F) ≤ 1 := by
  simpa using l.valuation_le_one (N : 𝓞 F)

theorem scaled_element_in_lattice_schneider_lakserman_estimate (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D) {s : K} (hs : s ∈ E) {N : ℕ}
    (h : ∀ c j i, j < n →
      l.valuation F (N * ((S.frame c).trace_polynomial ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ 1) :
    ((n.factorial * N : ℕ) : F) • s ∈ S.valuation_ideal_span E k l := by
  refine local_integrality_iff.2 ⟨E.smul_mem _ hs, fun c _ => ?_⟩
  have hu := (hE.isBounded c s hs).1
  have hf : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [map_smul]
  refine Frame.factorial_scaled_power_membership (IsIntegral.smul _ hu) (hE.degree_le c) fun j hj i => ?_
  have key : ∀ x : F, (n.factorial : F)⁻¹ * (((n.factorial * N : ℕ) : F) ^ (j + 1) * x) =
      ((n.factorial * N : ℕ) : F) ^ j * (N * x) := fun x => by push_cast; field_simp; ring
  rw [_root_.smul_pow, Frame.poly_map_smul (hu.pow _), coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul, key,
    map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (valuation_of_nat_coe_le_one _) _) (h c j i (hj.trans_le (hE.degree_le c)))

theorem norm_bound_by_coefficients [Finite Φ] (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D) {s : K} (hs : s ∈ E) {A : ℝ}
    (h : ∀ c j i, j < n → v (((S.frame c).trace_polynomial ((S.frame c).triv k s ^ (j + 1))).coeff i) ≤ A) :
    S.norm B k v s ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨c, hc, heq⟩ := norm_equals_frame_triv_valuation (S := S) (B := B) (k := k) (v := v) s
  rw [heq]
  exact Frame.frame_height_upper_bound (hE.isBounded c s hs) (hE.degree_le c)
    fun j hj i => h c j i (hj.trans_le (hE.degree_le c))

theorem valuation_of_frame_product_le_one {N : ℕ} (hb : ∀ a, (N : F) • b a ∈ S.valuation_ideal_span E k l) {c : Φ}
    (hc : c ∈ S.spectrum_to_set l) {s : K} (hs : s ∈ S.valuation_ideal_span E k l) (hN : N ≠ 0) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n)
    (i : ℕ) : l.valuation F ((N : F) ^ (n - 1) * (S.frame c).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k b γ i s) ≤ 1 := by
  classical
  have eval2_homogeneous_scaling_compatible_embedding_lifting := (local_integrality_iff.1 hs).2 c hc
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hy : ∀ a, (N : F) • (S.frame c).triv k (b a) ∈ (S.frame c).padic_integral_closure l := fun a => by
    rw [← map_smul]; exact (local_integrality_iff.1 (hb a)).2 c hc
  have hxi : (S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a ∈ (S.frame c).padic_integral_closure l :=
    mul_mem eval2_homogeneous_scaling_compatible_embedding_lifting (prod_mem fun a _ => pow_mem (hy a) _)
  have hxw : (S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a =
      ((N : F) ^ ∑ a, γ a)⁻¹ • ((S.frame c).triv k s * ∏ a, ((N : F) • (S.frame c).triv k (b a)) ^ γ a) := by
    rw [eq_inv_smul_iff₀ (pow_ne_zero _ hN')]
    simp only [Algebra.smul_def, map_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  rw [Frame.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds, hxw, Frame.poly_map_smul (Frame.integral_extension_element_satisfies_bounded_holomorphic hxi), coeff_smul, smul_eq_mul,
    ← mul_assoc, ← pow_sub₀ _ hN' (by omega : ∑ a, γ a ≤ n - 1), map_mul, map_pow]
  exact mul_le_one' (pow_le_one' (valuation_of_nat_coe_le_one _) _) (Frame.integral_extension_minpoly_integral_coeff hxi i)

theorem frame_coefficient_norm_bound [Finite Φ] (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D) (hB : n * D ≤ B) (h_b_le_e : ∀ a, b a ∈ E) {A : ℝ}
    (hA : 1 ≤ A) (hb : ∀ a, S.norm B k v (b a) ≤ A) {c : Φ} (hc : c ∈ S.place_to_set v) {s : K} (hs : s ∈ E)
    {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) (i : ℕ) :
    v ((S.frame c).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k b γ i s) ≤ lagrange_coeff_norm_sum B * n * A ^ (n - 1) * S.norm B k v s := by
  classical
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ a, (S.frame c).frame_condition_D D ((S.frame c).triv k (b a)) := fun a => hE.isBounded c _ (h_b_le_e a)
  have hu : (S.frame c).frame_condition_D B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) :=
    ((hE.isBounded c s hs).mul (Frame.valuation_fintype_prod_pow homogeneous_poly_eval_bound_galois_valuation_analytic_structure γ)).mono
      (by nlinarith [Nat.mul_le_mul_right D (show ∑ a, γ a + 1 ≤ n by omega)])
  have H_product_rule : (S.frame c).matrix_max_abs_entry v B (∏ a, (S.frame c).triv k (b a) ^ γ a) ≤ A ^ (n - 1) := by
    refine (Frame.valuation_submultiplicative_finset_prod _ _).trans ?_
    calc ∏ a, (S.frame c).matrix_max_abs_entry v B ((S.frame c).triv k (b a) ^ γ a) ≤ ∏ a, A ^ γ a := by
          refine Finset.prod_le_prod₀ (fun a _ => Frame.frame_sup_norm_nonneg _) fun a _ => ?_
          rw [Frame.valuation_pow_eq_pow_Frame]
          exact pow_le_pow_left₀ (Frame.frame_sup_norm_nonneg _) ((frame_triv_valuation_le_norm hc _).trans (hb a)) _
      _ = A ^ ∑ a, γ a := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ A ^ (n - 1) := pow_le_pow_right₀ hA (by omega)
  have hsup : (S.frame c).matrix_max_abs_entry v B ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a) ≤
      S.norm B k v s * A ^ (n - 1) :=
    (Frame.valuation_submultiplicative_Frame _ _).trans
      (mul_le_mul (frame_triv_valuation_le_norm hc s) H_product_rule (Frame.frame_sup_norm_nonneg _) (norm_nonneg_schneider_lakserman_estimate s))
  have h0 : 0 ≤ lagrange_coeff_norm_sum B := zero_le_one.trans (lagrange_coeff_norm_sum_ge_one B)
  have total_coeff_degree : ((S.frame c).intermediate_bound : ℝ) ≤ n := by exact_mod_cast hE.degree_le c
  refine (hu.coeff_bound_single_level i).trans ?_
  calc lagrange_coeff_norm_sum B * (S.frame c).intermediate_bound * (S.frame c).matrix_max_abs_entry v B
        ((S.frame c).triv k s * ∏ a, (S.frame c).triv k (b a) ^ γ a)
      ≤ lagrange_coeff_norm_sum B * n * (S.norm B k v s * A ^ (n - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left total_coeff_degree h0) hsup (Frame.frame_sup_norm_nonneg _)
          (mul_nonneg h0 (Nat.cast_nonneg _))
    _ = _ := by ring

end frame_indexing_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
