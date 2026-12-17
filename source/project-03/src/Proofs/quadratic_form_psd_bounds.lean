module
public import Proofs.theta_transformation_psd

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Finset

variable {g : ℕ}

private def quadratic_form_eval_gaussian_theta_transformations (T : upper_triangle_indices g → ℤ) (x : Fin g → ℝ) : ℝ :=
  ∑ p : upper_triangle_indices g, (T p : ℝ) * x p.1.1 * x p.1.2

private def diagonal_index_gaussian_theta_transformations (j : Fin g) : upper_triangle_indices g := ⟨(j, j), le_rfl⟩

private lemma positive_def_diagonal_nonneg {T : upper_triangle_indices g → ℤ} (hT : psd_quadratic_form T) (j : Fin g) :
    0 ≤ T (diagonal_index_gaussian_theta_transformations j) := by
  have h : 0 ≤ quadratic_form_eval_gaussian_theta_transformations T (Pi.single j 1) := hT _
  unfold quadratic_form_eval_gaussian_theta_transformations at h
  rw [Finset.sum_eq_single (diagonal_index_gaussian_theta_transformations j)] at h
  · simpa [diagonal_index_gaussian_theta_transformations] using h
  · intro p _ hp
    by_cases h1 : p.1.1 = j
    · by_cases h2 : p.1.2 = j
      · exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
      · simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

private lemma quadratic_form_single_pair_eval (T : upper_triangle_indices g → ℤ) (p : upper_triangle_indices g) (hp : p.1.1 < p.1.2)
    (s : ℝ) : quadratic_form_eval_gaussian_theta_transformations T (Pi.single p.1.1 1 + Pi.single p.1.2 s) =
      T (diagonal_index_gaussian_theta_transformations p.1.1) + T (diagonal_index_gaussian_theta_transformations p.1.2) * s ^ 2 + T p * s := by
  classical
  have kernel_nonzero : p.1.1 ≠ p.1.2 := hp.ne
  have h12 : diagonal_index_gaussian_theta_transformations p.1.1 ≠ diagonal_index_gaussian_theta_transformations p.1.2 := by
    intro h; exact kernel_nonzero (congrArg (fun q : upper_triangle_indices g => q.1.1) h)
  have h_diag_neq_p : diagonal_index_gaussian_theta_transformations p.1.1 ≠ p := by
    intro h; exact kernel_nonzero (congrArg (fun q : upper_triangle_indices g => q.1.2) h)
  have h2p : diagonal_index_gaussian_theta_transformations p.1.2 ≠ p := by
    intro h; exact kernel_nonzero (congrArg (fun q : upper_triangle_indices g => q.1.1) h).symm
  unfold quadratic_form_eval_gaussian_theta_transformations
  rw [← Finset.sum_subset (Finset.subset_univ {diagonal_index_gaussian_theta_transformations p.1.1, diagonal_index_gaussian_theta_transformations p.1.2, p})]
  · rw [Finset.sum_insert (by simp [h12, h_diag_neq_p]), Finset.sum_insert (by simp [h2p]),
      Finset.sum_singleton]
    simp [diagonal_index_gaussian_theta_transformations, kernel_nonzero, kernel_nonzero.symm]
    ring
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := hq
    have key : (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.1 = 0 ∨
        (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.2 = 0 := by
      by_cases a1 : q.1.1 = p.1.1
      · by_cases exponential_size_bound : q.1.2 = p.1.1
        · exact absurd (Subtype.ext (Prod.ext a1 exponential_size_bound : q.1 = (diagonal_index_gaussian_theta_transformations p.1.1).1)) integral_valued_implies_bounded_denominator
        · by_cases product_le_exponential : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a1 product_le_exponential : q.1 = p.1)) hq3
          · right; simp [exponential_size_bound, product_le_exponential]
      · by_cases a2 : q.1.1 = p.1.2
        · by_cases product_le_exponential : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a2 product_le_exponential : q.1 = (diagonal_index_gaussian_theta_transformations p.1.2).1)) norm_inv_two_rat_le_one
          · by_cases exponential_size_bound : q.1.2 = p.1.1
            · exfalso
              have := q.2
              rw [a2, exponential_size_bound] at this
              exact absurd this (not_le.mpr hp)
            · right; simp [exponential_size_bound, product_le_exponential]
        · left; simp [a1, a2]
    rcases key with h | h <;> simp [h]

private lemma positive_def_offdiag_bound {T : upper_triangle_indices g → ℤ}
    (hT : psd_quadratic_form T) (p : upper_triangle_indices g) (hp : p.1.1 < p.1.2) :
    |T p| ≤ T (diagonal_index_gaussian_theta_transformations p.1.1) + T (diagonal_index_gaussian_theta_transformations p.1.2) := by
  have h1 : 0 ≤ quadratic_form_eval_gaussian_theta_transformations T (Pi.single p.1.1 1 + Pi.single p.1.2 1) := hT _
  have h2 : 0 ≤ quadratic_form_eval_gaussian_theta_transformations T (Pi.single p.1.1 1 + Pi.single p.1.2 (-1)) := hT _
  rw [quadratic_form_single_pair_eval T p hp] at h1 h2
  have h_coeff_eq_9 : (0 : ℝ) ≤ T (diagonal_index_gaussian_theta_transformations p.1.1) + T (diagonal_index_gaussian_theta_transformations p.1.2) + T p := by nlinarith
  have h2' : (0 : ℝ) ≤ T (diagonal_index_gaussian_theta_transformations p.1.1) + T (diagonal_index_gaussian_theta_transformations p.1.2) - T p := by nlinarith
  have choice_I2_lower_bound : 0 ≤ T (diagonal_index_gaussian_theta_transformations p.1.1) + T (diagonal_index_gaussian_theta_transformations p.1.2) + T p := by exact_mod_cast h_coeff_eq_9
  have choice_alpha_exponential_bound : 0 ≤ T (diagonal_index_gaussian_theta_transformations p.1.1) + T (diagonal_index_gaussian_theta_transformations p.1.2) - T p := by exact_mod_cast h2'
  rw [abs_le]
  constructor <;> linarith

private lemma coeff_bound_by_total {T : upper_triangle_indices g → ℤ} (hT : psd_quadratic_form T) (p : upper_triangle_indices g) :
    |T p| ≤ diagonal_sum_gaussian_theta_transformations_2 T := by
  classical
  have hnn := positive_def_diagonal_nonneg hT
  have pred_trace : diagonal_sum_gaussian_theta_transformations_2 T = ∑ j, T (diagonal_index_gaussian_theta_transformations j) := rfl
  rw [pred_trace]
  rcases lt_or_eq_of_le p.2 with hp | hp
  · have kernel_nonzero : p.1.1 ≠ p.1.2 := hp.ne
    calc |T p| ≤ T (diagonal_index_gaussian_theta_transformations p.1.1) + T (diagonal_index_gaussian_theta_transformations p.1.2) := positive_def_offdiag_bound hT p hp
      _ = ∑ j ∈ {p.1.1, p.1.2}, T (diagonal_index_gaussian_theta_transformations j) := by rw [Finset.sum_pair kernel_nonzero]
      _ ≤ ∑ j, T (diagonal_index_gaussian_theta_transformations j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)
  · have hpd : p = diagonal_index_gaussian_theta_transformations p.1.1 := Subtype.ext (Prod.ext rfl hp.symm)
    rw [hpd, abs_of_nonneg (hnn _)]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)

private lemma box_mem_iff {T : upper_triangle_indices g → ℤ} (hT : psd_quadratic_form T) {X : ℤ}
    (hX : diagonal_sum_gaussian_theta_transformations_2 T ≤ X) :
    T ∈ Fintype.piFinset fun _ : upper_triangle_indices g => Finset.Icc (-X) X := by
  rw [Fintype.mem_piFinset]
  intro p
  rw [Finset.mem_Icc]
  exact abs_le.mp ((coeff_bound_by_total hT p).trans hX)

private lemma card_symm_pairs (g : ℕ) : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (n - i) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : ∑ i ∈ Finset.range n, (n + 1 - i) = ∑ i ∈ Finset.range n, ((n - i) + 1) :=
        Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.mp hi; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        show n + 1 - n = 1 by omega]
      nlinarith [ih]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  simp only [Finset.filter_le_eq_Ici, Fin.card_Ici]
  rw [Fin.sum_univ_eq_sum_range (fun i => g - i)]
  have := hsum g
  omega

public theorem psd_matrix_counting_polynomial_bound : psd_matrix_counting_bound := by
  intro g
  refine ⟨2, fun X hX => ⟨Fintype.piFinset fun _ : upper_triangle_indices g => Finset.Icc (-⌊X⌋) ⌊X⌋,
    fun T hT mul_support_subset => box_mem_iff hT (Int.le_floor.mpr mul_support_subset), ?_⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_symm_pairs, Int.card_Icc]
  have h0 : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX
  have h1 : ((⌊X⌋ + 1 - -⌊X⌋).toNat : ℝ) ≤ 2 * X + 1 := by
    rw [show ⌊X⌋ + 1 - -⌊X⌋ = 2 * ⌊X⌋ + 1 by ring]
    have : ((2 * ⌊X⌋ + 1).toNat : ℤ) = 2 * ⌊X⌋ + 1 := Int.toNat_of_nonneg (by omega)
    have h2 : ((2 * ⌊X⌋ + 1).toNat : ℝ) = ((2 * ⌊X⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast this
    rw [h2]
    push_cast
    linarith [Int.floor_le X]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h1 _

end bounded_height_framework.gaussian_theta_transformations
