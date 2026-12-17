module
public import Proofs.density_bound_content_one

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Finset

private theorem fin_succ_map_int_to_rat_commutes {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.finSuccEquiv ℚ n (f.map (Int.castRingHom ℚ)) =
      (MvPolynomial.finSuccEquiv ℤ n f).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
  ext i m
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map,
    MvPolynomial.coeff_map]

private theorem fin_succ_equiv_on_constant {n : ℕ} (q : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.finSuccEquiv ℚ n (MvPolynomial.rename Fin.succ q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

private theorem is_unit_rename_succ {n : ℕ} (q : MvPolynomial (Fin n) ℚ)
    (h : IsUnit (MvPolynomial.rename Fin.succ q)) : IsUnit q := by
  have h' := h.map (MvPolynomial.aeval
    (Fin.cons 0 MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℚ))
  have hcomp : (Fin.cons 0 MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℚ) ∘ Fin.succ =
      MvPolynomial.X := funext fun j => Fin.cons_succ _ _ _
  rwa [MvPolynomial.aeval_rename, hcomp, MvPolynomial.aeval_X_left_apply] at h'

private theorem card_Icc_fin_succ_mul {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  rfl

private theorem card_Icc_filter_tail_bound {n : ℕ} (a b : Fin (n + 1) → ℤ)
    (P : (Fin n → ℤ) → Prop) [DecidablePred P] :
    #{x ∈ Icc a b | P (Fin.tail x)} ≤
      #(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | P y} := by
  rw [← card_product]
  refine le_trans (card_le_card ?_)
    (card_image_le (f := fun q : ℤ × (Fin n → ℤ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℤ)))
  intro x hx
  rw [mem_filter, mem_Icc] at hx
  rw [mem_image]
  refine ⟨(x 0, Fin.tail x), ?_, Fin.cons_self_tail x⟩
  simp only [mem_product, mem_Icc, mem_filter]
  exact ⟨⟨hx.1.1 0, hx.1.2 0⟩, ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩, hx.2⟩

private theorem coeff_family_preserves_content_one_property {n s d : ℕ} (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ)
    (hG : content_one_polynomials G)
    (hd : ∀ i, (MvPolynomial.finSuccEquiv ℤ n (G i)).natDegree ≤ d) :
    content_one_polynomials (fun k : Fin (s * (d + 1)) =>
      (MvPolynomial.finSuccEquiv ℤ n (G (finProdFinEquiv.symm k).1)).coeff
        (finProdFinEquiv.symm k).2) := by
  intro q hq
  refine is_unit_rename_succ q (hG _ fun i => ?_)
  have hC : Polynomial.C q ∣
      (MvPolynomial.finSuccEquiv ℤ n (G i)).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.coeff_map]
    by_cases hj : j ≤ d
    · simpa using hq (finProdFinEquiv (i, ⟨j, Nat.lt_succ_of_le hj⟩))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hd i) (not_le.1 hj)),
        map_zero]
      exact dvd_zero _
  rw [← fin_succ_map_int_to_rat_commutes, ← fin_succ_equiv_on_constant] at hC
  exact (map_dvd_iff (MvPolynomial.finSuccEquiv ℚ n)).1 hC

open scoped Classical in
theorem lifting_mixed_implies_induction_step : lifting_mixed_implies_induction := by
  intro h_e_three prime_factors_finset n h_bounded_growth_3 s G hG η hη
  obtain ⟨u, R, hR, hsum⟩ := h_e_three n s G hG
  set d := univ.sup fun i => (MvPolynomial.finSuccEquiv ℤ n (G i)).natDegree
  have hd : ∀ i, (MvPolynomial.finSuccEquiv ℤ n (G i)).natDegree ≤ d := fun i =>
    le_sup (f := fun i => (MvPolynomial.finSuccEquiv ℤ n (G i)).natDegree) (mem_univ i)
  set c : Fin (s * (d + 1)) → MvPolynomial (Fin n) ℤ := fun k =>
    (MvPolynomial.finSuccEquiv ℤ n (G (finProdFinEquiv.symm k).1)).coeff
      (finProdFinEquiv.symm k).2
  obtain ⟨C₁, hC₁⟩ := h_bounded_growth_3 _ c (coeff_family_preserves_content_one_property G hG hd) η hη
  choose C₂ hC₂ using fun i => prime_factors_finset n R (G i) hR η hη
  refine ⟨C₁ + ∑ i, C₂ i, fun z hz => ?_⟩
  obtain ⟨X₁, hX₁⟩ := hC₁ z hz
  choose X₂ hX₂ using fun i => hC₂ i z hz
  refine ⟨max X₁ (∑ i, |X₂ i|), fun X hX a b hab => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : ∀ i, X₂ i ≤ X := fun i =>
    le_trans (le_abs_self _) (le_trans (single_le_sum (fun j _ => abs_nonneg (X₂ j))
      (mem_univ i)) (le_trans (le_max_right _ _) hX))
  have hab' : box_symmetric_with_width X η (Fin.tail a) (Fin.tail b) := fun i => hab i.succ
  set A := {x ∈ Icc a b | (fun y : Fin n → ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧
    ∀ k, (p : ℤ) ∣ MvPolynomial.eval y (c k)) (Fin.tail x)}
  set B : Fin s → Finset (Fin (n + 1) → ℤ) := fun i => {x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
    (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
    (∃ j, ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n (G i)).coeff j)) ∧
    (p : ℤ) ∣ MvPolynomial.eval x (G i)}
  have hcover : {x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)} ⊆ A ∪ univ.biUnion B := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hxB, p, hp, h_z_pow_eq, log_height_division_bound⟩ := hx
    by_cases cubic_diophantine_bound_for_helper_fn : ∀ k, (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) (c k)
    · exact mem_union_left _ (mem_filter.2 ⟨hxB, p, hp, h_z_pow_eq, cubic_diophantine_bound_for_helper_fn⟩)
    · obtain ⟨k, hk⟩ := not_forall.1 cubic_diophantine_bound_for_helper_fn
      have h_config_exists : MvPolynomial.eval x (MvPolynomial.rename Fin.succ R) =
          MvPolynomial.eval (Fin.tail x) R := by
        rw [MvPolynomial.eval_rename]
        rfl
      have h_dvd_eval : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R := by
        rw [← h_config_exists, ← hsum, map_sum]
        exact dvd_sum fun i _ => by
          rw [map_mul]
          exact dvd_mul_of_dvd_right (log_height_division_bound i) _
      refine mem_union_right _ (mem_biUnion.2 ⟨(finProdFinEquiv.symm k).1, mem_univ _, ?_⟩)
      exact mem_filter.2 ⟨hxB, p, hp, h_z_pow_eq, h_dvd_eval, ⟨_, hk⟩, log_height_division_bound _⟩
  have hA : (#A : ℝ) ≤ #(Icc (a 0) (b 0)) * (C₁ / z * #(Icc (Fin.tail a) (Fin.tail b))) := by
    have h1 := card_Icc_filter_tail_bound a b (fun y : Fin n → ℤ => ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ k, (p : ℤ) ∣ MvPolynomial.eval y (c k))
    have h2 := hX₁ X hX1 _ _ hab'
    unfold count_large_prime_divisors at h2
    calc (#A : ℝ) ≤ (#(Icc (a 0) (b 0)) : ℝ) *
          (#{y ∈ Icc (Fin.tail a) (Fin.tail b) | ∃ p : ℕ, p.Prime ∧ z < p ∧
            ∀ k, (p : ℤ) ∣ MvPolynomial.eval y (c k)} : ℕ) := by exact_mod_cast h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hB : ∀ i, (#(B i) : ℝ) ≤ C₂ i / z * #(Icc a b) := fun i => hX₂ i X (hX2 i) a b hab
  unfold count_large_prime_divisors
  have hcard : (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)} : ℝ) ≤ #A + ∑ i, (#(B i) : ℝ) := by
    have := (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    exact_mod_cast this
  have height_product_bound_height_invariance_and_dependence : (#(Icc a b) : ℝ) =
      #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
    rw [card_Icc_fin_succ_mul]
    push_cast
    ring
  calc _ ≤ (#A : ℝ) + ∑ i, (#(B i) : ℝ) := hcard
    _ ≤ C₁ / z * #(Icc a b) + ∑ i, C₂ i / z * #(Icc a b) := by
        refine add_le_add (hA.trans (le_of_eq ?_)) (sum_le_sum fun i _ => hB i)
        rw [height_product_bound_height_invariance_and_dependence]
        ring
    _ = (C₁ + ∑ i, C₂ i) / z * #(Icc a b) := by
        rw [add_div, add_mul, sum_div, sum_mul]

end valuation_height_bounds_4
