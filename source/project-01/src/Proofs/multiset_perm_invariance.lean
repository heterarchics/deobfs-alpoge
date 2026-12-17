module

public import Proofs.fiber_count_weighted

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem log_monotone_nat_entropy_determinant_bounds {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

omit [Fintype A] in
theorem multiset_eq_implies_perm {a b : Fin n → A} (h : homogeneous_independent_count_bound (fun x => x) a = homogeneous_independent_count_bound (fun x => x) b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, a (σ k) = b k := by
  classical
  have hc (l : A) : Fintype.card {k // b k = l} = Fintype.card {k // a k = l} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    convert (congrFun h l).symm using 1 <;> simp only [homogeneous_independent_count_bound]
  exact ⟨Equiv.ofFiberEquiv fun l => Fintype.equivOfCardEq (hc l), fun k => Equiv.ofFiberEquiv_map _ k⟩

omit [Fintype A] [Fintype B] in
theorem multiset_eq_under_morphism {L L' : Type} {c : A → L} {c' : B → L'} {a : Fin n → A} {b : Fin n → B} {l : L} {l' : L'}
    (h : ∀ k, c (a k) = l ↔ c' (b k) = l') : homogeneous_independent_count_bound c a l = homogeneous_independent_count_bound c' b l' := by
  classical
  exact card_equiv (Equiv.refl _) (by simpa using h)

omit [Fintype A] in
theorem multiset_perm_invariant_entropy_determinant_bounds_2 {L : Type} (c : A → L) (a : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    homogeneous_independent_count_bound c (fun k => a (σ k)) = homogeneous_independent_count_bound c a := by
  classical
  funext l
  exact card_equiv σ (by simp)

theorem multiset_card_eq_n (a : Fin n → A) : ∑ l, homogeneous_independent_count_bound (fun x => x) a l = n := by
  have h := fiber_count_sum_decomposition (fun x => x) a fun _ => 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at h
  exact_mod_cast h.symm

def encoding_function (r : Fin n → A) (i : Fin n → B) (a : A) (b : B) : ℕ := homogeneous_independent_count_bound (fun x => x) (fun k => (r k, i k)) (a, b)

theorem sum_decomposition_via_indicator (r : Fin n → A) (i : Fin n → B) (f : A → B → ℝ) :
    ∑ k, f (r k) (i k) = ∑ a, ∑ b, f a b * encoding_function r i a b := by
  rw [fiber_count_sum_decomposition (fun x => x) (fun k => (r k, i k)) fun p => f p.1 p.2, Fintype.sum_prod_type]
  rfl

omit [Fintype A] [Fintype B] in
theorem indicator_weight_zero_iff {r : Fin n → A} {i : Fin n → B} {a : A} {b : B} :
    encoding_function r i a b = 0 ↔ ∀ k, r k = a → i k ≠ b := by
  simp [encoding_function, homogeneous_independent_count_bound]

omit [Fintype A] in
theorem sum_indicator_over_b_equals_count (r : Fin n → A) (i : Fin n → B) (a : A) : ∑ b, encoding_function r i a b = homogeneous_independent_count_bound (fun x => x) r a := by
  classical
  rw [homogeneous_independent_count_bound, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => ?_
  rw [encoding_function, homogeneous_independent_count_bound]
  congr 1
  ext k
  simp

omit [Fintype B] in
theorem sum_indicator_over_a_equals_count (r : Fin n → A) (i : Fin n → B) (b : B) : ∑ a, encoding_function r i a b = homogeneous_independent_count_bound (fun x => x) i b := by
  classical
  rw [homogeneous_independent_count_bound, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun a _ => ?_
  rw [encoding_function, homogeneous_independent_count_bound]
  congr 1
  ext k
  simp [and_comm]

omit [Fintype A] in
theorem product_bound_by_one (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) (h1 : ∀ a, ∑ b, p a b ≤ 1) (r : Fin n → A)
    (W : Finset (Fin n → B)) : ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ 1 := by
  classical
  calc ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ ∑ i : Fin n → B, ∏ k, p (r k) (i k) :=
        sum_le_univ_sum_of_nonneg fun i => prod_nonneg fun k _ => hp _ _
    _ = ∏ k, ∑ b, p (r k) b := (Fintype.prod_sum fun k b => p (r k) b).symm
    _ ≤ 1 := prod_le_one₀ (fun k _ => sum_nonneg fun b _ => hp _ _) fun k _ => h1 _

def conditional_mutual_info_like (w : A → B → ℝ) (n : ℕ) (π : A → B → ℕ) : ℝ :=
  n * (∑ a, ∑ b, (π a b / n * Real.log (w a b) + Real.negMulLog (π a b / n)) -
    ∑ a, Real.negMulLog ((∑ b, π a b : ℕ) / n))

theorem conditional_mutual_info_expanded (w : A → B → ℝ) (hn : 0 < n) (π : A → B → ℕ) : conditional_mutual_info_like w n π =
    ∑ a, ∑ b, Real.log (w a b) * π a b - ∑ a, ∑ b, Real.log (π a b / (∑ b, π a b : ℕ)) * π a b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [conditional_mutual_info_like, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  set m : ℕ := ∑ b, π a b with hm
  have height_bound_bilinear : n * Real.negMulLog (m / n) = ∑ b, -(Real.log (m / n) * π a b) := by
    rw [sum_neg_distrib, ← mul_sum, ← Nat.cast_sum, ← hm, Real.negMulLog]
    field_simp
  rw [mul_sub, height_bound_bilinear, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases eq_or_ne (π a b) 0 with h0 | h0
  · simp [h0]
  have hp : (π a b : ℝ) ≠ 0 := by exact_mod_cast h0
  have hm0 : (m : ℝ) ≠ 0 := by
    have : π a b ≤ m := single_le_sum (f := π a) (fun _ _ => Nat.zero_le _) (mem_univ b)
    exact_mod_cast (by omega : m ≠ 0)
  rw [Real.negMulLog, Real.log_div hp hn', Real.log_div hp hm0, Real.log_div hm0 hn']
  field_simp
  ring

theorem product_sum_exp_bound_entropy_determinant_bounds_2 (w : A → B → ℝ) (hn : 0 < n) (r : Fin n → A) (π : A → B → ℕ) (W : Finset (Fin n → B))
    (hπ : ∀ i ∈ W, encoding_function r i = π) (hw : ∀ i ∈ W, ∀ k, 0 < w (r k) (i k)) :
    ∑ i ∈ W, ∏ k, w (r k) (i k) ≤ Real.exp (conditional_mutual_info_like w n π) := by
  set p : A → B → ℝ := fun a b => π a b / (∑ b, π a b : ℕ) with hp
  have log_height_bound_2 : ∀ i ∈ W, ∏ k, w (r k) (i k) = Real.exp (conditional_mutual_info_like w n π) * ∏ k, p (r k) (i k) := fun i hi => by
    have hpos (k : Fin n) : 0 < p (r k) (i k) := by
      have h0 : π (r k) (i k) ≠ 0 := fun h => indicator_weight_zero_iff.1 (hπ i hi ▸ h) k rfl rfl
      have h1 : π (r k) (i k) ≤ ∑ b, π (r k) b :=
        single_le_sum (f := π (r k)) (fun _ _ => Nat.zero_le _) (mem_univ _)
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast (by omega : 0 < ∑ b, π (r k) b))
    have hsum : ∑ k, Real.log (w (r k) (i k)) = conditional_mutual_info_like w n π + ∑ k, Real.log (p (r k) (i k)) := by
      rw [sum_decomposition_via_indicator r i fun a b => Real.log (w a b), sum_decomposition_via_indicator r i fun a b => Real.log (p a b),
        hπ i hi, conditional_mutual_info_expanded w hn, sub_add_cancel]
    rw [← prod_congr rfl fun k _ => Real.exp_log (hw i hi k), ← prod_congr rfl fun k _ => Real.exp_log (hpos k),
      ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, hsum]
  rw [sum_congr rfl log_height_bound_2, ← mul_sum]
  refine mul_le_of_le_one_right (Real.exp_pos _).le (product_bound_by_one p (fun _ _ => by positivity) (fun a => ?_) r W)
  rw [← sum_div, ← Nat.cast_sum]
  exact div_self_le_one _

theorem cardinality_exp_entropy_bound (hn : 0 < n) (ν : B → ℕ) (W : Finset (Fin n → B)) (hν : ∀ u ∈ W, homogeneous_independent_count_bound (fun x => x) u = ν) :
    (#W : ℝ) ≤ Real.exp (n * ∑ b, Real.negMulLog (ν b / n)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨u₀, h_u0_le_u⟩
  · simpa using (Real.exp_pos _).le
  have hsum : ∑ b, ν b = n := hν u₀ h_u0_le_u ▸ multiset_card_eq_n u₀
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := product_sum_exp_bound_entropy_determinant_bounds_2 (fun (_ : Unit) (_ : B) => 1) hn (fun _ => ()) (fun _ => ν) W
    (fun u hu => funext fun a => funext fun b => by rw [← hν u hu, ← sum_indicator_over_a_equals_count fun _ => ()]; simp)
    fun _ _ _ => one_pos
  simpa [conditional_mutual_info_like, hsum, hn'] using h

theorem fiber_sum_polynomial_bound (r : Fin n → A) (W : Finset (Fin n → B)) (f : (Fin n → B) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ W, open Classical in ∑ i' ∈ W with encoding_function r i' = encoding_function r i, f i' ≤ M) :
    ∑ i ∈ W, f i ≤ (n + 1) ^ (Fintype.card A * Fintype.card B) * M := by
  classical
  let cl : (Fin n → B) → A → B → Fin (n + 1) := fun i a b => ⟨encoding_function r i a b, fiber_count_lt_succ_indexed_norm_entropy_fiber_2 ..⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (i i' : Fin n → B) : cl i = cl i' ↔ encoding_function r i = encoding_function r i' := by simp only [cl, funext_iff, Fin.ext_iff]
  rw [← sum_fiberwise W cl]
  refine (sum_le_card_nsmul _ _ M fun π _ => ?_).trans_eq ?_
  · rcases (W.filter fun i => cl i = π).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · simpa [h0] using hM
    · obtain ⟨h_mem_filter_11, rfl⟩ := mem_filter.1 hi
      simpa only [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat] using h i h_mem_filter_11
  · simp [← pow_mul, mul_comm]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
