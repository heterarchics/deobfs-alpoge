module

public import Proofs.entropy_decomposition_determinant_2

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weighted_sum_splitting

variable {V ι K M : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]

def product_eval (S : ι → (∀ v, Y v) → ℚ) (u : K → ι) : (∀ v, K → Y v) → ℚ :=
  indexed_mul (X := fun _ => Y) fun k => S (u k)

omit [∀ v, Fintype (X v)] in
theorem zero_dominates [Nonempty V] (T : (∀ v, Y v) → ℚ) : integer_factorizable (0 : (∀ v, X v) → ℚ) T := by
  obtain ⟨w⟩ := ‹Nonempty V›
  exact ⟨fun _ _ _ => 0, fun x => by simp [factor_sum_product, prod_eq_zero (mem_univ w)]⟩

omit [DecidableEq K] [DecidableEq M] in
theorem injective_mapping_from_fiber_dominance [DecidableEq ι] {u : K → ι} {l : M → ι}
    (h : ∀ j, #{k | u k = j} ≤ #{m | l m = j}) :
    ∃ e : K → M, Function.Injective e ∧ ∀ k, l (e k) = u k := by
  have f : ∀ j, {k // u k = j} ↪ {m // l m = j} := fun j =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype] using h j)).some
  exact ⟨_, (((Equiv.sigmaFiberEquiv u).symm.toEmbedding.trans (.sigmaMap (.refl _) f)).trans
    (Equiv.sigmaFiberEquiv l).toEmbedding).injective, fun k => (f _ ⟨k, rfl⟩).2⟩

theorem scaled_product_divisibility [Nonempty V] [DecidableEq ι] {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v}
    {t : ι → ℤ} (ht : ∀ j, S j (y j) = t j) {u : K → ι} {l : M → ι}
    (h : ∀ j, #{k | u k = j} ≤ #{m | l m = j}) :
    integer_factorizable ((((∏ m, t (l m)).natAbs : ℕ) : ℚ) • product_eval S u) (product_eval S l) := by
  obtain ⟨e, he, slope_eq_lambda⟩ := injective_mapping_from_fiber_dominance h
  obtain ⟨c, hc⟩ : (∏ m ∈ (univ.image e)ᶜ, t (l m)) ∣ ((∏ m, t (l m)).natAbs : ℤ) :=
    Int.dvd_natAbs.2 (prod_dvd_prod_of_subset _ _ _ (subset_univ _))
  have h1 : integer_factorizable (((∏ m ∈ (univ.image e)ᶜ, t (l m) : ℤ) : ℚ) • product_eval S u) (product_eval S l) := by
    refine integer_factorizable.sub' (fun v x => Function.extend e x fun m => y (l m) v) fun x => ?_
    simp only [product_eval, indexed_mul, Pi.smul_apply, smul_eq_mul]
    rw [← prod_compl_mul_prod (univ.image e), prod_image fun a _ b _ hab => he hab]
    push_cast
    congr 1
    · refine prod_congr rfl fun m hm => ?_
      have hm' : ¬∃ a, e a = m := by simpa using hm
      simp only [Function.extend_apply' _ _ _ hm', ht]
    · exact prod_congr rfl fun k _ => by simp only [he.extend_apply, slope_eq_lambda]
  rw [show ((∏ m, t (l m)).natAbs : ℚ) = (c : ℚ) * ((∏ m ∈ (univ.image e)ᶜ, t (l m) : ℤ) : ℚ) by
    rw [← Int.cast_mul, mul_comm c, ← hc, Int.cast_natCast], mul_smul]
  exact (integer_factorizable.scalar_mul_relation c _).trans h1

def term {n L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (u : Fin n × Fin L → ι)
    (z : ∀ v, Fin n → Fin L → Y v) : ℚ :=
  product_eval S u fun v k => z v k.1 k.2

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] in
theorem iterated_sum_equals_term_sum [Fintype ι] (S : ι → (∀ v, Y v) → ℚ) (n L : ℕ) :
    nat_poly_bound_growth_bound_predicates n (nat_poly_bound_growth_bound_predicates L (∑ j, S j)) = ∑ u : Fin n × Fin L → ι, term S u := by
  funext z
  simp only [nat_poly_bound_growth_bound_predicates, term, product_eval, indexed_mul, Finset.sum_apply]
  rw [← Fintype.prod_prod_type', Fintype.prod_sum]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] in
theorem term_absolute_value_bound {n L : ℕ} {S : ι → (∀ v, Y v) → ℚ} {t : ℝ} (ht : ∀ j y, |(S j y : ℝ)| ≤ t)
    (u : Fin n × Fin L → ι) (z) : |(term S u z : ℝ)| ≤ (t ^ L) ^ n := by
  simp only [term, product_eval, indexed_mul]
  push_cast
  rw [abs_prod]
  calc _ ≤ ∏ _k : Fin n × Fin L, t := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => ht _ _
    _ = (t ^ L) ^ n := by
      simp [pow_mul']

def fiber_index [DecidableEq ι] {n L : ℕ} (u : Fin n × Fin L → ι) (j : ι) : Fin (L + 1) :=
  ⟨#{k | u k = j} / n,
    Nat.lt_succ_of_le (Nat.div_le_of_le_mul ((card_le_univ _).trans_eq (by simp)))⟩

abbrev extract_fin_option [Fintype ι] [DecidableEq ι] {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (b : ι → Fin (L + 1)) :
    (∀ v, (Σ j, Fin (b j + 1)) → Y v) → ℚ :=
  product_eval S (Sigma.fst : (Σ j, Fin (b j + 1)) → ι)

theorem scaled_term_divisibility [Nonempty V] [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, Y v) → ℚ}
    {y : ι → ∀ v, Y v} {t : ι → ℤ} (ht : ∀ j, S j (y j) = t j) {n L : ℕ} (hn : 0 < n)
    (u : Fin n × Fin L → ι) :
    integer_factorizable ((((∏ m : Σ j, Fin (fiber_index u j + 1), t m.1).natAbs ^ n : ℕ) : ℚ) • term S u)
      (nat_poly_bound_growth_bound_predicates n (extract_fin_option S (fiber_index u))) := by
  have hw := scaled_product_divisibility (l := fun p : Fin n × (Σ j, Fin (fiber_index u j + 1)) => p.2.1) ht (u := u)
    fun j => calc #{k | u k = j} ≤ n * (#{k | u k = j} / n + 1) := (Nat.lt_mul_div_succ _ hn).le
      _ = #(univ : Finset (Fin n × Fin (fiber_index u j + 1))) := by
        rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; rfl
      _ ≤ _ := card_le_card_of_injOn (fun q => (q.1, ⟨j, q.2⟩)) (by intro q _; simp)
        (by rintro ⟨i, r⟩ - ⟨i', r'⟩ - h; simp_all [Prod.ext_iff])
  simp only [Fintype.prod_prod_type, Fin.prod_const, Int.natAbs_pow] at hw
  refine (integer_factorizable.sub' (S := _ • term S u) (fun _ z k => z k.1 k.2) fun _ => rfl).trans
    (hw.trans (integer_factorizable.sub' (fun v w i m => w (i, m)) fun w => ?_))
  simp only [product_eval, indexed_mul, nat_poly_bound_growth_bound_predicates]
  rw [Fintype.prod_prod_type]

theorem card_coloring_bound [Fintype ι] [DecidableEq ι] {c : ι → ℝ} (hc : ∀ j, 1 ≤ c j) (n L : ℕ)
    (b : ι → Fin (L + 1)) :
    (Fintype.card {u : Fin n × Fin L → ι // fiber_index u = b} : ℝ) ≤
      ((∑ j, c j) ^ L / ∏ j, c j ^ (b j : ℕ)) ^ n := by
  have hc0 : ∀ j, 0 < c j := fun j => one_pos.trans_le (hc j)
  have key : ∀ u : Fin n × Fin L → ι, fiber_index u = b → (∏ j, c j ^ (b j : ℕ)) ^ n ≤ ∏ k, c (u k) := by
    intro u hu
    subst hu
    rw [← prod_pow, ← prod_fiberwise' univ u c]
    refine prod_le_prod₀ (fun j _ => pow_nonneg (pow_nonneg (hc0 j).le _) _) fun j _ => ?_
    rw [prod_const, ← pow_mul]
    exact pow_le_pow_right₀ (hc j) (Nat.div_mul_le_self _ _)
  rw [div_pow, le_div_iff₀ (pow_pos (prod_pos fun j _ => pow_pos (hc0 j) _) n),
    Fintype.card_subtype, ← nsmul_eq_mul]
  calc _ ≤ ∑ u ∈ {u | fiber_index u = b}, ∏ k, c (u k) :=
      card_nsmul_le_sum _ _ _ fun u hu => key u (mem_filter.1 hu).2
    _ ≤ ∑ u : Fin n × Fin L → ι, ∏ k, c (u k) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ =>
        prod_nonneg fun k _ => (hc0 _).le
    _ = _ := by rw [← Fintype.prod_sum fun (_ : Fin n × Fin L) j => c j]; simp [pow_mul']

variable {P Z : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] {A : P → Type}
  {A' : P ⊕ Z → Type}

def ev (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) (x : ∀ p, A p) : ∀ v, A' v
  | .inl p => e p (x p)
  | .inr z => a₀ (.inr z)

theorem eval_push_sum_compat [∀ p, Fintype (A p)] [∀ v, Fintype (A' v)] (a₀ : ∀ v, A' v)
    (e : ∀ p, A p → A' (.inl p)) (s : Z → P) (R : (∀ v, A' v) → ℚ) :
    integer_factorizable (fun x => R (ev a₀ e x)) (push (Sum.elim id s) R) := by
  refine integer_factorizable.sub' (fun p a => Function.update a₀ (.inl p) (e p a)) fun x => ?_
  simp only [push]
  congr 1
  funext v
  cases v <;> simp [ev, Function.update_apply]

end entropy_decomposition_determinant.weighted_sum_splitting
