import Proofs.dual_number_product_coeff

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
namespace integer_combination_bound

theorem unique_small_approximation_index {F : Type} [Field F] {w : AbsoluteValue F ℝ} {B : ℕ} {θ : ℝ}
    (hw : vandermonde_main_results.chain_and_tails_property w B θ) {n : ℕ}
    (hn : n + 1 ≤ B) (a b : F) {l l' : ℕ} (hl : l ≤ n) (hl' : l' ≤ n)
    (h : w (a + l * b) < θ ^ 3 * max (w a) (w b))
        (h' : w (a + l' * b) < θ ^ 3 * max (w a) (w b)) : l = l' := by
  wlog hlt : l' < l generalizing l l'
  · rcases lt_trichotomy l l' with h₁ | h₁ | h₁
    · exact (this hl' hl h' h h₁).symm
    · exact h₁
    · exact absurd h₁ hlt
  exfalso
  set M := max (w a) (w b) with hM
  have hθ := hw.pos
  have hθ₁ := hw.le_one
  set x := max (w (a + l * b)) (w (a + l' * b)) with hx
  have h_extra_12 : x < θ ^ 3 * M := max_lt h h'
  have hdiff : θ * w (((l - l' : ℕ) : F) * b) ≤ x := by
    have key := hw.sum (Fin 2) Finset.univ ![a + l * b, -(a + l' * b)] x (by simp; omega)
      (le_trans (AbsoluteValue.nonneg _ _) (le_max_left _ _))
      (by
        intro i _
        fin_cases i
        · simp [hx]
        · show w (-(a + l' * b)) ≤ x
          rw [AbsoluteValue.map_neg]
          exact le_max_right _ _)
    have hs : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ![a + l * b, -(a + l' * b)] i =
        ((l - l' : ℕ) : F) * b := by
      rw [Fin.sum_univ_two, Nat.cast_sub hlt.le]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rwa [hs] at key
  have logHeight_nat_bound : θ ≤ w ((l - l' : ℕ) : F) := hw.nat _ (by omega) (by omega)
  have hb : w b < θ * M := by
    have h1 : θ * (θ * w b) ≤ θ * w (((l - l' : ℕ) : F) * b) := by
      rw [AbsoluteValue.map_mul]
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right logHeight_nat_bound (AbsoluteValue.nonneg _ _)) hθ.le
    have h2 : θ * (θ * w b) < θ * (θ * (θ * M)) := by
      calc θ * (θ * w b) ≤ x := h1.trans hdiff
        _ < θ ^ 3 * M := h_extra_12
        _ = θ * (θ * (θ * M)) := by ring
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h2 hθ.le) hθ.le
  have omega1_relation : 0 ≤ M := le_trans (AbsoluteValue.nonneg _ _) (le_max_left _ _)
  have h_last_5 : θ ^ 3 * M ≤ θ * M := by
    apply mul_le_mul_of_nonneg_right _ omega1_relation
    calc θ ^ 3 = θ * θ ^ 2 := by ring
      _ ≤ θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁) hθ.le
      _ = θ := mul_one θ
  set y := max x (w b) with hy
  have is_step_fn : y < θ * M := max_lt (lt_of_lt_of_le h_extra_12 h_last_5) hb
  have ha : θ * w a ≤ y := by
    have key := hw.sum (Option (Fin l)) Finset.univ (fun o => o.elim (a + l * b) fun _ => -b) y
      (by simp; omega) (le_trans (AbsoluteValue.nonneg _ _) (le_max_right _ _))
      (by
        intro o _
        cases o with
        | none => exact (le_max_left _ _).trans (le_max_left _ _)
        | some _ => simp [hy])
    have hs : ∑ o ∈ (Finset.univ : Finset (Option (Fin l))),
        (o.elim (a + l * b) fun _ => -b) = a := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rwa [hs] at key
  have ha' : w a < M := lt_of_mul_lt_mul_left (ha.trans_lt is_step_fn) hθ.le
  have hb' : w b < M := lt_of_lt_of_le hb (by nlinarith)
  exact lt_irrefl M (lt_of_le_of_lt (le_of_eq hM) (max_lt ha' hb'))

theorem exists_bounded_integer_combination {F S P : Type} [Field F] [Fintype S] [Fintype P] [Nonempty P]
    {w : AbsoluteValue F ℝ}
    {B : ℕ} {θ : ℝ} (c : S → P → F) (hw : vandermonde_main_results.chain_and_tails_property w B θ) (hB : Fintype.card S + 1 ≤ B)
        (T : Finset S) :
    ∃ t : P → ℕ, (∀ p, t p ≤ T.card * Fintype.card S) ∧
      ∀ s ∈ T, ∀ p, θ ^ (3 * T.card) * w (c s p) ≤ w (∑ r, (t r : F) * c s r) := by
  classical
  set n := Fintype.card S
  have hθ := hw.pos
  have hθ₁ := hw.le_one
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert s' T hs' ih =>
    obtain ⟨t, ht, hT⟩ := ih
    obtain ⟨p', hp'⟩ := Finite.exists_max fun p => w (c s' p)
    have hcard : (insert s' T).card ≤ n := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hs'] at hcard ⊢
    let option_condition : S → Finset ℕ := fun s => (Finset.range (n + 1)).filter fun l =>
      w (∑ r, (t r : F) * c s r + l * c s p') <
        θ ^ 3 * max (w (∑ r, (t r : F) * c s r)) (w (c s p'))
    have ht_result : ∀ s, (option_condition s).card ≤ 1 := by
      intro s
      rw [Finset.card_le_one]
      intro l hl l' hl'
      simp only [option_condition, Finset.mem_filter, Finset.mem_range] at hl hl'
      exact unique_small_approximation_index hw hB _ _ (by omega) (by omega) hl.2 hl'.2
    have hlt : ((insert s' T).biUnion option_condition).card < (Finset.range (n + 1)).card := by
      calc ((insert s' T).biUnion option_condition).card ≤ ∑ s ∈ insert s' T, (option_condition s).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ insert s' T, 1 := Finset.sum_le_sum fun s _ => ht_result s
        _ = T.card + 1 := by rw
                               [Finset.sum_const, smul_eq_mul, mul_one,
                               Finset.card_insert_of_notMem hs']
        _ < n + 1 := by omega
        _ = (Finset.range (n + 1)).card := (Finset.card_range _).symm
    obtain ⟨l, hl, exists_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hl' : l ≤ n := by rw [Finset.mem_range] at hl; omega
    have good : ∀ s ∈ insert s' T, θ ^ 3 * max (w (∑ r, (t r : F) * c s r)) (w (c s p')) ≤
        w (∑ r, (t r : F) * c s r + l * c s p') := by
      intro s hs
      by_contra hcon
      exact exists_not_mem (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hl, lt_of_not_ge hcon⟩⟩)
    refine ⟨fun r => t r + if r = p' then l else 0, ?_, ?_⟩
    · intro p
      have := ht p
      show t p + (if p = p' then l else 0) ≤ (T.card + 1) * n
      split_ifs <;> nlinarith
    · intro s hs p
      have hsum : ∑ r, (((t r + if r = p' then l else 0 : ℕ) : F)) * c s r =
          ∑ r, (t r : F) * c s r + l * c s p' := by
        simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, ite_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      have house_pow_le_pow_house : θ ^ (3 * (T.card + 1)) = θ ^ 3 * θ ^ (3 * T.card) := by rw [← pow_add]; ring_nf
      have h_last_5 : 0 ≤ θ ^ 3 := pow_nonneg hθ.le 3
      refine le_trans ?_ (good s hs)
      rw [house_pow_le_pow_house, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ h_last_5
      rcases Finset.mem_insert.mp hs with rfl | h_mul_le_9
      · calc θ ^ (3 * T.card) * w (c s p) ≤ 1 * w (c s p) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hθ.le hθ₁) (AbsoluteValue.nonneg _ _)
          _ = w (c s p) := one_mul _
          _ ≤ w (c s p') := hp' p
          _ ≤ _ := le_max_right _ _
      · exact (hT s h_mul_le_9 p).trans (le_max_left _ _)

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results.integer_combination_bound

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results

theorem integer_combination_bound_result : vandermonde_main_results.integer_combination_bound := by
  intro F S P _ _ _ w B θ c hw hB
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨0, fun p => isEmptyElim p, fun _ p => isEmptyElim p⟩
  obtain ⟨t, ht, hT⟩ := integer_combination_bound.exists_bounded_integer_combination c hw (by omega) Finset.univ
  refine ⟨t, fun p => ?_, fun s p => ?_⟩
  · have := ht p
    rw [Finset.card_univ] at this
    simpa [sq] using this
  · have := hT s (Finset.mem_univ s) p
    rwa [Finset.card_univ] at this

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
