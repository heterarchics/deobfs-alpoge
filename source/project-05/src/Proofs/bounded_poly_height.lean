module
public import Proofs.resultant_height_bounds_3

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

private theorem bounded_integer_poly_set_finite (e H : ℕ) :
    {f : ℤ[X] | f.natDegree ≤ e ∧ ∀ i, |f.coeff i| ≤ (H : ℤ)}.Finite := by
  refine Set.Finite.of_injOn (f := fun f : ℤ[X] => fun i : Fin (e + 1) => f.coeff i)
    (t := Set.pi Set.univ fun _ => Set.Icc (-(H : ℤ)) H) ?_ ?_ (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · intro f hf i _
    exact abs_le.mp (hf.2 i)
  · intro f hf g hg hfg
    ext i
    by_cases hi : i ≤ e
    · exact congrFun hfg ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf.1 (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg.1 (by omega))]

private theorem bounded_poly_function_bounded (g : ℤ[X] → ℕ) (e H : ℕ) :
    ∃ M : ℕ, ∀ f : ℤ[X], f.natDegree ≤ e → (∀ i, |f.coeff i| ≤ (H : ℤ)) → g f ≤ M := by
  obtain ⟨M, hM⟩ := ((bounded_integer_poly_set_finite e H).image g).bddAbove
  exact ⟨M, fun f he hH => hM ⟨f, ⟨he, hH⟩, rfl⟩⟩

private theorem ceil_inverse_bound_valuation_height_bounds_5 {c X R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (h : c * X ≤ R) :
    X ≤ (⌈1 / c⌉₊ : ℝ) * R := by
  calc X = 1 / c * (c * X) := by field_simp
    _ ≤ 1 / c * R := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (⌈1 / c⌉₊ : ℝ) * R := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hR

private theorem monotone_scalar_bound {X R : ℝ} {k K : ℕ} (hR : 0 ≤ R) (h_log_le_sub_one_2 : k ≤ K) (h : X ≤ (k : ℝ) * R) :
    X ≤ (K : ℝ) * R :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_log_le_sub_one_2) hR)

theorem existence_of_resultant_height_bound_function (h : three_ideal_height_bound) : ∃ K : ℕ → ℕ → ℕ → ℕ, resultant_height_bound_general K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ a b : ℤ, IsCoprime a b → b * homogenized_polynomial_value f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
          (k : ℝ) * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ a b hab h0 =>
        ceil_inverse_bound_valuation_height_bounds_5 hc (Nat.cast_nonneg _) (hC a b hab h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => bounded_poly_function_bounded (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH a b hab h0 => monotone_scalar_bound (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep a b hab h0)⟩

theorem exists_bound_function_for_coprime_lower_bound (h : coprime_value_lower_bound) :
    ∃ K : ℕ → ℕ → ℕ → ℕ, resultant_height_bound_variant K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ a b : ℤ, IsCoprime a b → homogenized_polynomial_value f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
          (k : ℝ) * (radical_diophantine_approximation_height_bounds (homogenized_polynomial_value f a b).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ a b hab h0 =>
        ceil_inverse_bound_valuation_height_bounds_5 hc (Nat.cast_nonneg _) (hC a b hab h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => bounded_poly_function_bounded (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH a b hab h0 => monotone_scalar_bound (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep a b hab h0)⟩

theorem exists_bound_function_for_polynomial_value_lower_bound (h : polynomial_value_lower_bound) :
    ∃ K : ℕ → ℕ → ℕ → ℕ, eval_height_bound_valuation_height_bounds_5_3 K := by
  have hf : ∀ (f : ℤ[X]) (n : ℕ), ∃ k : ℕ, (f.map (Int.castRingHom ℚ)).Separable →
      ∀ m : ℤ, m ≠ 0 → f.eval m ≠ 0 →
        |(m : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ (k : ℝ) * (radical_diophantine_approximation_height_bounds (f.eval m).natAbs : ℝ) := by
    intro f n
    by_cases hsep : (f.map (Int.castRingHom ℚ)).Separable
    · obtain ⟨c, hc, hC⟩ := h f hsep (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⌈1 / c⌉₊, fun _ m hm h0 =>
        ceil_inverse_bound_valuation_height_bounds_5 hc (Nat.cast_nonneg _) (hC m hm h0)⟩
    · exact ⟨0, fun h' => absurd h' hsep⟩
  choose k hk using hf
  choose K hK using fun e H n => bounded_poly_function_bounded (fun f => k f n) e H
  exact ⟨K, fun f hsep H n hH m hm h0 => monotone_scalar_bound (Nat.cast_nonneg _)
    (hK f.natDegree H n f le_rfl hH) (hk f n hsep m hm h0)⟩

end valuation_height_bounds_4
