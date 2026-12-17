module
public import Proofs.squarefree_density_bound_3

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial residue_field_derivations Finset

open scoped Classical in
private lemma count_integer_roots_lower_bound (f : ℤ[X]) {M N : ℕ} (hMN : 2 * M ≤ N) :
    count_kth_power_divisor_interval f 2 M M ≤
      ((Finset.Icc 1 N).filter fun n : ℕ => k_th_power_free 2 (f.eval (n : ℤ))).card := by
  unfold count_kth_power_divisor_interval
  refine card_le_card_of_injOn Int.toNat ?_ ?_
  · intro m hm
    rw [mem_coe, mem_filter, mem_Ioc] at hm
    rw [mem_coe, mem_filter, mem_Icc]
    have h0 : 0 ≤ m := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg h0]
    exact hm.2
  · intro a ha b hb hab
    rw [mem_coe, mem_filter, mem_Ioc] at ha hb
    omega

private lemma real_inequality_bound_valuation_height_bounds_5_3 {t c M N x : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hc : 1 / (2 * t) ≤ c) (hN : N ≤ 4 * M) (hx : c * M - M / (4 * t + 1) ≤ x) :
    N / (16 * t) ≤ x := by
  have h1 : M / (4 * t + 1) ≤ M / (4 * t) :=
    div_le_div_of_nonneg_left hM (by positivity) (by linarith)
  have h2 : 1 / (2 * t) * M ≤ c * M := mul_le_mul_of_nonneg_right hc hM
  have h3 : 1 / (2 * t) * M - M / (4 * t) = M / (4 * t) := by
    field_simp
    ring
  have h4 : N / (16 * t) ≤ M / (4 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

open scoped Classical in
theorem hypothesis_squarefree_density_holds : squarefree_density_property_with_bounds := by
  intro K hI hD f hf H hH hfix N hN
  unfold threshold_n0_def at hN
  have hG : aux_with_k_parameter K f.natDegree H 2 0
      (4 * 4 ^ (2 * shifted_dimension_bound f.natDegree H)) ≤ N / 2 := by
    have : specialized_bound_at_zero K f.natDegree H 2 = aux_with_k_parameter K f.natDegree H 2 0
        (4 * 4 ^ (2 * shifted_dimension_bound f.natDegree H)) := rfl
    omega
  have h_factorization_7 := hI f hf H hH 2 le_rfl 0 _ (N / 2) (N / 2) hG (by simp) le_rfl
  have hc := hD f hf H hH 2 le_rfl hfix
  have hle := count_integer_roots_lower_bound f (M := N / 2) (N := N) (by omega)
  have h4 : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N / 2))
  unfold epsilon_bound_local_density_root_counting at hc
  unfold denominator_bound_formula
  generalize N / 2 = M at h_factorization_7 hle h4
  generalize shifted_dimension_bound f.natDegree H = B at h_factorization_7 hc ⊢
  have hle' : (count_kth_power_divisor_interval f 2 M M : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n : ℕ => k_th_power_free 2 (f.eval (n : ℤ))).card : ℝ) := by
    exact_mod_cast hle
  push_cast at h_factorization_7 ⊢
  have hx := (abs_le.mp h_factorization_7).1
  refine le_trans (real_inequality_bound_valuation_height_bounds_5_3 (t := (4 : ℝ) ^ (2 * B)) (M := (M : ℝ))
    (by positivity) (by positivity) hc h4 ?_) hle'
  linarith

end valuation_height_bounds_4
