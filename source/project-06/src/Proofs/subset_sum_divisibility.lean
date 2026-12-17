module
public import Proofs.resultant_separation_bounds

@[expose] public section

namespace bounded_height_framework.V.height_bound_roth_theorem

open Finset

private theorem subset_sum_divisibility_bound {n l : ℕ} (u : Fin n → ℕ) {m : Fin n} (hm : 0 < u m)
    (hml : u m < l) :
    2 * (univ.filter fun A : Finset (Fin n) => l ∣ ∑ i ∈ A, u i).card ≤ 2 ^ n := by
  classical
  set H := univ.filter fun A : Finset (Fin n) => l ∣ ∑ i ∈ A, u i with hH
  let f : Finset (Fin n) → Finset (Fin n) := fun A => if m ∈ A then A.erase m else insert m A
  have hsum : ∀ A, (∑ i ∈ A, u i = u m + ∑ i ∈ f A, u i) ∨
      (∑ i ∈ f A, u i = u m + ∑ i ∈ A, u i) := by
    intro A
    by_cases h : m ∈ A
    · left
      simp only [f, h, ↓reduceIte]
      exact (add_sum_erase A u h).symm
    · right
      simp only [f, h, ↓reduceIte]
      exact sum_insert h
  have product_rule_arg : ¬ l ∣ u m := fun h => absurd (Nat.le_of_dvd hm h) (not_le.mpr hml)
  have hinv : ∀ A, f (f A) = A := by
    intro A
    by_cases h : m ∈ A
    · simp [f, h, insert_erase h]
    · simp [f, h, erase_insert h]
  have hcard : H.card ≤ (univ \ H).card := by
    refine card_le_card_of_injOn f (fun A hA => ?_) (fun A _ B _ h => ?_)
    · simp only [hH, mem_coe, mem_sdiff, mem_univ, mem_filter, true_and] at hA ⊢
      intro hfA
      rcases hsum A with h | h
      · rw [h] at hA
        exact product_rule_arg ((Nat.dvd_add_left hfA).mp hA)
      · rw [h] at hfA
        exact product_rule_arg ((Nat.dvd_add_left hA).mp hfA)
    · rw [← hinv A, ← hinv B, h]
  have h1 := card_univ_sdiff H
  have h2 := card_le_univ H
  rw [Fintype.card_finset, Fintype.card_fin] at h1 h2
  omega

private theorem c_tuple_subset_sum_divisibility_bound {n l c : ℕ} (u : Fin n → ℕ) {m : Fin n} (hm : 0 < u m)
    (hml : u m < l) :
    2 ^ c * (univ.filter fun T : Fin c → Finset (Fin n) => ∀ j, l ∣ ∑ i ∈ T j, u i).card ≤
      (2 ^ n) ^ c := by
  classical
  have heq : (univ.filter fun T : Fin c → Finset (Fin n) => ∀ j, l ∣ ∑ i ∈ T j, u i) =
      Fintype.piFinset fun _ => univ.filter fun A : Finset (Fin n) => l ∣ ∑ i ∈ A, u i := by
    ext T
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow]
  exact Nat.pow_le_pow_left (subset_sum_divisibility_bound u hm hml) c

private def bad_tuple_filter_set (n c : ℕ) (h : Fin n × Fin n → ℕ × (Fin n → ℕ)) :
    Finset (Fin c → Finset (Fin n)) :=
  univ.filter fun T => ∀ p, (∃ m, 0 < (h p).2 m ∧ (h p).2 m < (h p).1) →
    ∃ j, ¬ (h p).1 ∣ ∑ i ∈ T j, (h p).2 i

private theorem card_bound_via_bad_tuples {n c : ℕ} (hc : 2 * (n * n) ≤ 2 ^ c)
    (h : Fin n × Fin n → ℕ × (Fin n → ℕ)) :
    Fintype.card (Fin c → Finset (Fin n)) ≤ 2 * (bad_tuple_filter_set n c h).card := by
  classical
  let option_condition : Fin n × Fin n → Finset (Fin c → Finset (Fin n)) := fun p =>
    if ∃ m, 0 < (h p).2 m ∧ (h p).2 m < (h p).1 then
      univ.filter fun T : Fin c → Finset (Fin n) => ∀ j, (h p).1 ∣ ∑ i ∈ T j, (h p).2 i
    else ∅
  have ht_result : ∀ p, 2 ^ c * (option_condition p).card ≤ (2 ^ n) ^ c := by
    intro p
    by_cases boolean_component_weight : ∃ m, 0 < (h p).2 m ∧ (h p).2 m < (h p).1
    · obtain ⟨m, hm, hml⟩ := boolean_component_weight
      simp only [option_condition, (⟨m, hm, hml⟩ : ∃ m, 0 < (h p).2 m ∧ (h p).2 m < (h p).1), ↓reduceIte]
      exact c_tuple_subset_sum_divisibility_bound _ hm hml
    · simp [option_condition, boolean_component_weight]
  have hcover : (univ : Finset (Fin c → Finset (Fin n))) ⊆ bad_tuple_filter_set n c h ∪ univ.biUnion option_condition := by
    intro T _
    by_cases hT : T ∈ bad_tuple_filter_set n c h
    · exact mem_union_left _ hT
    · apply mem_union_right
      simp only [bad_tuple_filter_set, mem_filter, mem_univ, true_and, not_forall, not_exists,
        not_not] at hT
      obtain ⟨p, boolean_component_weight, hp⟩ := hT
      refine mem_biUnion.mpr ⟨p, mem_univ _, ?_⟩
      simp only [option_condition, boolean_component_weight, ↓reduceIte, mem_filter, mem_univ, true_and]
      exact hp
  have hsum : 2 ^ c * (univ.biUnion option_condition).card ≤ n * n * (2 ^ n) ^ c := by
    calc 2 ^ c * (univ.biUnion option_condition).card ≤ 2 ^ c * ∑ p, (option_condition p).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p, 2 ^ c * (option_condition p).card := by rw [mul_sum]
      _ ≤ ∑ _p : Fin n × Fin n, (2 ^ n) ^ c := sum_le_sum fun p _ => ht_result p
      _ = n * n * (2 ^ n) ^ c := by simp [card_univ, Fintype.card_prod, Fintype.card_fin]
  have hα : Fintype.card (Fin c → Finset (Fin n)) = (2 ^ n) ^ c := by
    simp [Fintype.card_finset]
  have hle : Fintype.card (Fin c → Finset (Fin n)) ≤
      (bad_tuple_filter_set n c h).card + (univ.biUnion option_condition).card := by
    rw [← card_univ]
    exact (card_le_card hcover).trans (card_union_le _ _)
  have half_r_s_eq : 2 * (univ.biUnion option_condition).card ≤ (2 ^ n) ^ c := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos c)
    calc 2 ^ c * (2 * (univ.biUnion option_condition).card) = 2 * (2 ^ c * (univ.biUnion option_condition).card) := by ring
      _ ≤ 2 * (n * n * (2 ^ n) ^ c) := Nat.mul_le_mul_left 2 hsum
      _ = 2 * (n * n) * (2 ^ n) ^ c := by ring
      _ ≤ 2 ^ c * (2 ^ n) ^ c := Nat.mul_le_mul_right _ hc
  omega

private theorem two_n_sq_le_two_pow_log (n : ℕ) : 2 * (n * n) ≤ 2 ^ (2 * Nat.log 2 n + 3) := by
  have h : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  calc 2 * (n * n) ≤ 2 * (2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h)
    _ = 2 ^ (2 * Nat.log 2 n + 3) := by ring

private theorem card_pair_function_bound (n : ℕ) :
    Fintype.card (Fin n × Fin n → Fin (n.factorial + 2) × (Fin n → Fin (n.factorial + 2))) <
      2 ^ (n + 1) ^ 6 := by
  have hB : n.factorial + 2 ≤ 2 ^ (n * n + 2) := by
    have h1 : n.factorial ≤ 2 ^ (n * n) :=
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
    have h2 : 1 ≤ 2 ^ (n * n) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have hK : (n * n + 2) * ((n + 1) * (n * n)) < (n + 1) ^ 6 := by
    have h : (n + 1) ^ 6 = (n * n + 2) * ((n + 1) * (n * n)) +
        (n ^ 6 + 5 * n ^ 5 + 14 * n ^ 4 + 18 * n ^ 3 + 13 * n ^ 2 + 6 * n + 1) := by ring
    rw [h]
    exact Nat.lt_add_of_pos_right (by positivity)
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  calc ((n.factorial + 2) * (n.factorial + 2) ^ n) ^ (n * n)
        = (n.factorial + 2) ^ ((n + 1) * (n * n)) := by rw [← pow_succ', ← pow_mul]
    _ ≤ (2 ^ (n * n + 2)) ^ ((n + 1) * (n * n)) := Nat.pow_le_pow_left hB _
    _ = 2 ^ ((n * n + 2) * ((n + 1) * (n * n))) := (pow_mul _ _ _).symm
    _ < 2 ^ (n + 1) ^ 6 := Nat.pow_lt_pow_right (by norm_num) hK

private theorem product_to_sum_divisibility (polynomial_evaluation_main_result : product_divisibility_condition) {R : Type} [CommRing R] [IsDomain R]
    {n : ℕ} (M : Finset (Fin n)) (y z : Fin n → R) (hy : ∀ m ∈ M, y m ≠ 0)
    (hz : ∀ m ∈ M, z m ≠ 0) (hyz : ∃ m ∈ M, y m ≠ z m) :
    ∃ (l : ℕ) (u : Fin n → ℕ), l ≤ n.factorial + 1 ∧ (∀ m, u m < l) ∧ (∃ m, 0 < u m) ∧
      ∀ T : Finset (Fin n), ∏ m ∈ T ∩ M, y m = ∏ m ∈ T ∩ M, z m → l ∣ ∑ m ∈ T, u m := by
  classical
  have hy' : ∀ m, (if m ∈ M then y m else 1) ≠ 0 := by
    intro m
    by_cases h : m ∈ M
    · simp [h, hy m h]
    · simp [h]
  have hz' : ∀ m, (if m ∈ M then z m else 1) ≠ 0 := by
    intro m
    by_cases h : m ∈ M
    · simp [h, hz m h]
    · simp [h]
  have kernel_nonzero : (fun m => if m ∈ M then y m else 1) ≠ fun m => if m ∈ M then z m else 1 := by
    intro h
    obtain ⟨m, hm, h_eq_bound⟩ := hyz
    exact h_eq_bound (by simpa [hm] using congrFun h m)
  obtain ⟨l, u, hl, hu, hu0, hT⟩ := polynomial_evaluation_main_result R (Fin n) _ _ hy' hz' kernel_nonzero
  refine ⟨l, u, by simpa using hl, hu, ?_, fun T alt_path_symplectic => hT T ?_⟩
  · by_contra h0
    exact hu0 (funext fun m => Nat.eq_zero_of_not_pos fun hm => h0 ⟨m, hm⟩)
  · rw [prod_ite_mem, prod_ite_mem]
    exact alt_path_symplectic

theorem main_implication_chain_result_height_bound_roth_theorem : first_implication_chain_height_bound_roth_theorem := by
  intro polynomial_evaluation_main_result n_var n M
  classical
  obtain ⟨covering_set, hcard, hcov⟩ := n_var (Fin (2 * Nat.log 2 n + 3) → Finset (Fin n))
    (Fin n × Fin n → Fin (n.factorial + 2) × (Fin n → Fin (n.factorial + 2))) ((n + 1) ^ 6) univ
    (fun d => bad_tuple_filter_set n _ fun p => (((d p).1 : ℕ), fun i => ((d p).2 i : ℕ)))
    (by rw [card_univ]; exact card_pair_function_bound n)
    (fun d _ => card_bound_via_bad_tuples (two_n_sq_le_two_pow_log n) _)
  refine ⟨covering_set.image fun T j => T j ∩ M, card_image_le.trans hcard, ?_, ?_⟩
  · intro T hT j
    obtain ⟨T₀, -, rfl⟩ := mem_image.mp hT
    exact inter_subset_right
  · intro R _ _ x S hx
    have hrel : ∀ p : Fin n × Fin n, ∃ q : Fin (n.factorial + 2) × (Fin n → Fin (n.factorial + 2)),
        (p.1 ∈ S ∧ p.2 ∈ S ∧ ∃ m ∈ M, x p.1 m ≠ x p.2 m) →
        (∃ m, 0 < (q.2 m : ℕ) ∧ (q.2 m : ℕ) < q.1) ∧ ∀ T : Finset (Fin n),
          ∏ m ∈ T ∩ M, x p.1 m = ∏ m ∈ T ∩ M, x p.2 m → (q.1 : ℕ) ∣ ∑ m ∈ T, (q.2 m : ℕ) := by
      intro p
      by_cases hp : p.1 ∈ S ∧ p.2 ∈ S ∧ ∃ m ∈ M, x p.1 m ≠ x p.2 m
      · obtain ⟨l, u, hl, hu, ⟨m, hm⟩, hT⟩ :=
          product_to_sum_divisibility polynomial_evaluation_main_result M (x p.1) (x p.2) (hx _ hp.1) (hx _ hp.2.1) hp.2.2
        exact ⟨(⟨l, by omega⟩, fun i => ⟨u i, by have := hu i; omega⟩),
          fun _ => ⟨⟨m, hm, hu m⟩, hT⟩⟩
      · exact ⟨(⟨0, by omega⟩, fun _ => ⟨0, by omega⟩), fun h => absurd h hp⟩
    choose d hd using hrel
    obtain ⟨T, h_cover, h_cov_bound⟩ := hcov d (mem_univ d)
    refine ⟨fun j => T j ∩ M, mem_image_of_mem _ h_cover, fun i hi k hk H_product_rule m hm => ?_⟩
    by_contra main_conjunction_third_group_holds
    obtain ⟨boolean_component_weight, hdvd⟩ := hd (i, k) ⟨hi, hk, m, hm, main_conjunction_third_group_holds⟩
    obtain ⟨j, hj⟩ := (mem_filter.mp h_cov_bound).2 (i, k) boolean_component_weight
    exact hj (hdvd (T j) (H_product_rule j))

end bounded_height_framework.V.height_bound_roth_theorem
