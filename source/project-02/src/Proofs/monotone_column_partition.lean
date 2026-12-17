import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.monotone_column_partition

open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy Complex

open Classical in
private def count_complexes_with_real_part_below {d : ℕ} (c : Fin d → ℂ) (a : ℂ) : ℕ :=
  ((Finset.univ.filter fun k => (c k).re < a.re).image c).card

private lemma count_monotone_in_threshold {d : ℕ} (c : Fin d → ℂ) {a b : ℂ} (h : a.re ≤ b.re) :
    count_complexes_with_real_part_below c a ≤ count_complexes_with_real_part_below c b := by
  classical
  unfold count_complexes_with_real_part_below
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk h

private lemma count_strict_increase_at_member {d : ℕ} (c : Fin d → ℂ) (k : Fin d) {b : ℂ} (h : (c k).re < b.re) :
    count_complexes_with_real_part_below c (c k) < count_complexes_with_real_part_below c b := by
  classical
  unfold count_complexes_with_real_part_below
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨c k, Finset.mem_image.mpr ⟨k, by simp [h], rfl⟩, ?_⟩
    intro hk
    obtain ⟨k', hk', he⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    rw [he] at hk'
    exact lt_irrefl _ hk'
  · apply Finset.image_subset_image
    intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    exact lt_trans hk' h

private lemma real_part_norm_bound (w c : ℂ) : c.re - ‖w - c‖ ≤ w.re ∧ w.re ≤ c.re + ‖w - c‖ := by
  have h := Complex.abs_re_le_norm (w - c)
  rw [Complex.sub_re] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

private lemma y_values_real_part_monotone {d : ℕ} (R : braid_monodromy_data d) (b : finite_dg_structure d) {p q : Fin d} (h : p ≤ q) :
    (R.y b p).re ≤ (R.y b q).re := by
  have h' := (R.sorted b).monotone h
  rcases Prod.Lex.toLex_le_toLex.mp h' with h'' | ⟨h'', -⟩
  exacts [h''.le, h''.le]

theorem existence_of_monotone_column_partition (hB : monodromy_column_factorization) {d : ℕ} (R : braid_monodromy_data d) (x : ℝ → finite_dg_structure d)
    (z c : Fin d → ℂ) (m : ℕ) (g : MulAut (Order.involution_group d)) (hx : Continuous x) (hz : Function.Injective z)
    (hsep : ∀ i j, c i ≠ c j → (c i).re + ‖z i - c i‖ < (c j).re - ‖z j - c j‖ ∨
      (c j).re + ‖z j - c j‖ < (c i).re - ‖z i - c i‖)
    (linear_term_eq : ∀ θ : ℝ, pad_with_N (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (z i - c i))))
    (hg : monodromy_around_circle R.K x g) : ∃ col : Fin d → ℕ, Monotone col ∧ smooth_bump_function col m g ∧
      ∀ p q i j, R.y (x 0) p = z i → R.y (x 0) q = z j → (col p = col q ↔ c i = c j) := by
  classical
  have h0 : pad_with_N (x 0).1 = ∏ i, (X - C (z i)) := by
    rw [linear_term_eq 0]
    simp
  have hmem : ∀ p, ∃ i, z i = R.y (x 0) p := by
    intro p
    have homogeneous_form_eval_diophantine_approximation_main_2 : (pad_with_N (x 0).1).eval (R.y (x 0) p) = 0 := by
      rw [R.prod (x 0), Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp)
    rw [h0, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at homogeneous_form_eval_diophantine_approximation_main_2
    obtain ⟨i, -, hi⟩ := homogeneous_form_eval_diophantine_approximation_main_2
    refine ⟨i, ?_⟩
    simp only [eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm
  choose σ hσ using hmem
  have h_trivial_ns : Function.Injective σ := by
    intro p q h
    apply (R.sorted (x 0)).injective
    show toLex ((R.y (x 0) p).re, (R.y (x 0) p).im) = toLex ((R.y (x 0) q).re, (R.y (x 0) q).im)
    rw [← hσ p, ← hσ q, h]
  have sigma_bijective : Function.Bijective σ := Finite.injective_iff_bijective.mp h_trivial_ns
  have hstrict : ∀ i j, c i ≠ c j → (c i).re < (c j).re ∨ (c j).re < (c i).re := by
    intro i j hij
    rcases hsep i j hij with h | h
    · left; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
    · right; linarith [norm_nonneg (z i - c i), norm_nonneg (z j - c j)]
  have injective_count : ∀ p q, count_complexes_with_real_part_below c (c (σ p)) = count_complexes_with_real_part_below c (c (σ q)) → c (σ p) = c (σ q) := by
    intro p q h
    by_contra kernel_nonzero
    rcases hstrict _ _ kernel_nonzero with hl | hl
    · exact (count_strict_increase_at_member c _ hl).ne h
    · exact (count_strict_increase_at_member c _ hl).ne' h
  have hmono : Monotone fun p => count_complexes_with_real_part_below c (c (σ p)) := by
    intro p q hpq
    apply count_monotone_in_threshold
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have kernel_nonzero : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have h_place_attained := y_values_real_part_monotone R (x 0) hpq
    rw [← hσ p, ← hσ q] at h_place_attained
    have bp := real_part_norm_bound (z (σ p)) (c (σ p))
    have geometric_sum_def := real_part_norm_bound (z (σ q)) (c (σ q))
    rcases hsep _ _ kernel_nonzero with h | h
    · linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
    · linarith
  have count_lt : ∀ p q, count_complexes_with_real_part_below c (c (σ p)) < count_complexes_with_real_part_below c (c (σ q)) →
      (c (σ p)).re + ‖R.y (x 0) p - c (σ p)‖ < (c (σ q)).re - ‖R.y (x 0) q - c (σ q)‖ := by
    intro p q hpq
    have kernel_nonzero : c (σ p) ≠ c (σ q) := fun h => by rw [h] at hpq; exact lt_irrefl _ hpq
    rw [← hσ p, ← hσ q]
    rcases hsep _ _ kernel_nonzero with h | h
    · exact h
    · exfalso
      have hasFDeriv_re_of_hasDerivAt : (c (σ q)).re < (c (σ p)).re := by
        linarith [norm_nonneg (z (σ p) - c (σ p)), norm_nonneg (z (σ q) - c (σ q))]
      exact absurd (count_strict_increase_at_member c _ hasFDeriv_re_of_hasDerivAt) (not_lt.mpr hpq.le)
  have H_product_rule : ∀ θ : ℝ, pad_with_N (x θ).1 =
      ∏ p, (X - C (c (σ p) + exp (m * θ * I) * (R.y (x 0) p - c (σ p)))) := by
    intro θ
    rw [linear_term_eq θ]
    exact (Fintype.prod_bijective σ sigma_bijective _ _ (fun p => by rw [← hσ p])).symm
  refine ⟨fun p => count_complexes_with_real_part_below c (c (σ p)), hmono,
    hB d R x (fun p => count_complexes_with_real_part_below c (c (σ p))) (fun p => c (σ p)) m g hx hmono injective_count count_lt H_product_rule hg, ?_⟩
  intro p q i j hp hq
  have hi : i = σ p := hz (hp.symm.trans (hσ p).symm)
  have hj : j = σ q := hz (hq.symm.trans (hσ q).symm)
  subst hi hj
  exact ⟨injective_count p q, fun h => by simp only [h]⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.monotone_column_partition
