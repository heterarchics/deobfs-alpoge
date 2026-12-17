module
public import Proofs.iterated_growth_bounds
public import Proofs.bounded_place_transfer

@[expose] public section

noncomputable section

open NumberField diophantine_approximation_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem linear_combination_height_bound_linear_recurrence_and_polynomial_bounds {m n : ℕ} {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {α : Type} {f : Fin n → K} {P : α → Fin n → F} {B : ℝ} (hB : 0 ≤ B)
    (h : bounded_generation_property F m f B) (hP : ∀ i a, ht (P i a) ≤ B) :
    bounded_generation_property F m (fun i => ∑ a, P i a • f a)
      ((Real.log ((n : ℝ) ^ m) + (n : ℝ) ^ m * (m + 1)) * (B + 1)) := by
  have hl : 0 ≤ Real.log ((n : ℝ) ^ m) := by exact_mod_cast Real.log_natCast_nonneg (n ^ m)
  obtain ⟨M, b, hb, hT⟩ := h
  choose T h_equivariant_perm h_one_le_t_pow using hT
  refine ⟨M, b, hb, fun τ => ⟨fun j => ∑ σ : Fin m → Fin n, (∏ i, P (τ i) (σ i)) * T σ j, fun j => ?_, ?_⟩⟩
  · refine (height_sum_bound_height_bounds_and_ax_schwarz_zilber _ _).trans ?_
    have hσ : ∀ σ : Fin m → Fin n, ht ((∏ i, P (τ i) (σ i)) * T σ j) ≤ (m + 1) * B := by
      intro σ
      have := (height_finset_prod_le_linear_recurrence_and_polynomial_bounds Finset.univ fun i => P (τ i) (σ i)).trans
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hP (τ i) (σ i))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith [height_mul_le_add_height_bound_algebraic_independence (∏ i, P (τ i) (σ i)) (T σ j), h_equivariant_perm σ j]
    have := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hσ σ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow] at this ⊢
    have h0 : 0 ≤ (n : ℝ) ^ m * (m + 1) := by positivity
    nlinarith [mul_nonneg hl hB, mul_nonneg h0 hB]
  · have hs : ∀ σ : Fin m → Fin n,
        ∏ i, P (τ i) (σ i) • f (σ i) = (∏ i, P (τ i) (σ i)) • ∏ i, f (σ i) := by
      intro σ
      simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
    simp only [Finset.prod_univ_sum, Fintype.piFinset_univ, hs, h_one_le_t_pow, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    exact Finset.sum_comm

private theorem height_bound_dominated_by_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b m n : ℕ} (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b) :
    Real.log ((n : ℝ) ^ m) + (n : ℝ) ^ m * (m + 1) ≤ (G^[i + 5] b : ℕ) := by
  have h1 : n ^ m ≤ G^[i + 2] b := hG.up (hG.two_pow_q_le_C hn hm) (by omega)
  have h2 : m + 2 ≤ G^[i + 2] b := hG.iterate_succ_strict_growth (hG.iterate_succ_strict_growth hm)
  have h3 : n ^ m * (m + 2) ≤ G^[i + 5] b := hG.up (hG.entropy_subadditive h1 h2) (by omega)
  have h4 : ((n ^ m * (m + 2) : ℕ) : ℝ) ≤ (G^[i + 5] b : ℕ) := by exact_mod_cast h3
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ m := by positivity
  have nonvanishing_log_representation : Real.log ((n : ℝ) ^ m) ≤ (n : ℝ) ^ m := Real.log_le_self hpos
  push_cast at h4
  nlinarith

theorem bounded_generation_property.comp_size_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b m n : ℕ} {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {α : Type} {f : Fin n → K} {P : α → Fin n → F} {B : ℝ} (h : bounded_generation_property F m f B) (hm : m ≤ G^[i] b)
    (hn : n ≤ G^[i] b) (hB : 0 ≤ B) (hP : ∀ j a, ht (P j a) ≤ B) :
    bounded_generation_property F m (fun j => ∑ a, P j a • f a) ((G^[i + 5] b : ℕ) * (B + 1)) :=
  (linear_combination_height_bound_linear_recurrence_and_polynomial_bounds hB h hP).mono
    (mul_le_mul_of_nonneg_right (height_bound_dominated_by_iterate hG hm hn) (by linarith))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
