module

public import Proofs.uniform_cover

@[expose] public section

open Finset
open scoped Nat BigOperators
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.uniform_fiber_cardinality_2

variable {K A B : Type*} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [DecidableEq B]
  {k m : ℕ}

instance : DecidablePred (uniform_fiber_size k : (K → A) → Prop) := fun _ => Fintype.decidableForallFintype

def feasible_set_def (K A : Type*) [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] (k : ℕ) :
    Finset (K → A) :=
  {ω | uniform_fiber_size k ω}

theorem membership_in_functions_satisfying_property_k {ω : K → A} : ω ∈ feasible_set_def K A k ↔ uniform_fiber_size k ω := by
  simp [feasible_set_def]

theorem log_factorial_upper_bound_uniform_fiber_cardinality_3 (hm : m ≠ 0) : Real.log m ! ≤ m * Real.log m - m + (1 + Real.log m) := by
  have e : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)
  have h1 : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    simpa [e] using Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
  have h0 : 0 < Stirling.stirlingSeq m := by simpa [e] using Stirling.stirlingSeq'_pos (m - 1)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h2 := Real.log_le_log h0 h1
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one, Real.log_div (x := Real.exp 1)
    (by positivity) (by positivity), Real.log_sqrt (by norm_num),
    Real.log_mul (by norm_num) hm0.ne', Real.log_div hm0.ne' (by positivity), Real.log_exp] at h2
  linarith [Real.log_natCast_nonneg m]

theorem card_K_factorial_bound (hk : Fintype.card K = m * Fintype.card A) :
    (Fintype.card K)! ≤ m ! ^ Fintype.card A * #(feasible_set_def K A (Fintype.card K)) := by
  obtain ⟨ω, hω⟩ := uniform_cover_exists_when_divisible hk
  have last_component_7 (a : A) : Fintype.card {i // ω i = a} = m := by
    rw [Fintype.card_subtype]
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) (hk ▸ hω a)
  rw [← Fintype.card_perm, ← card_univ]
  refine card_le_mul_card_image_of_maps_to (f := fun g i => ω (g i))
    (fun g _ => membership_in_functions_satisfying_property_k.2 (hω.uniform_cover_invariant_under_domain_perm g)) _ fun ω' h_omega_ge_half => le_of_eq ?_
  obtain ⟨σ, hσ⟩ := hω.fin_perm_between_subsets (membership_in_functions_satisfying_property_k.1 h_omega_ge_half)
  rw [← Fintype.card_subtype, ← (by simp [DomMulAct.stabilizer_card ω, last_component_7] :
    Fintype.card {g : Equiv.Perm K // ω ∘ g = ω} = m ! ^ Fintype.card A)]
  refine Fintype.card_congr ((Equiv.mulRight σ⁻¹).subtypeEquiv fun g => ?_)
  simp only [funext_iff, Function.comp_apply, Equiv.coe_mulRight, Equiv.Perm.coe_mul, ← hσ]
  exact ⟨fun h j => by simpa using h (σ⁻¹ j), fun h i => by simpa using h (σ i)⟩

theorem log_card_functions_lower_bound [Nonempty A] (hm : m ≠ 0) (hk : Fintype.card K = m * Fintype.card A) :
    Fintype.card K * Real.log (Fintype.card A) - Fintype.card A * (1 + Real.log m) ≤
      Real.log #(feasible_set_def K A (Fintype.card K)) := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hW : (0 : ℝ) < #(feasible_set_def K A (Fintype.card K)) :=
    Nat.cast_pos.2 (card_pos.2 ⟨_, membership_in_functions_satisfying_property_k.2 (uniform_cover_exists_when_divisible hk).choose_spec⟩)
  have h1 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 (card_K_factorial_bound hk))
  push_cast at h1
  rw [Real.log_mul (by positivity) hW.ne', Real.log_pow] at h1
  have h_k_le_d : (Fintype.card K : ℝ) = m * Fintype.card A := by exact_mod_cast hk
  have h2 := Stirling.le_log_factorial_stirling (n := Fintype.card K)
    (by rw [hk]; exact mul_ne_zero hm Fintype.card_ne_zero)
  have h4 : 0 ≤ Real.log (Fintype.card K) := Real.log_natCast_nonneg _
  rw [h_k_le_d, Real.log_mul (Nat.cast_ne_zero.2 hm) hA.ne'] at h2 h4
  have h3 := mul_le_mul_of_nonneg_left (log_factorial_upper_bound_uniform_fiber_cardinality_3 hm) hA.le
  have h5 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  rw [h_k_le_d]
  linarith

theorem fiber_cardinality_product_formula (c : A → B) {ω ω' : K → A} (h : uniform_fiber_size k ω) (h' : uniform_fiber_size k ω') :
    #{η : K → A | c ∘ η = c ∘ ω'} = ∏ i, #{b | c b = c (ω i)} := by
  obtain ⟨σ, hσ⟩ := h.fin_perm_between_subsets h'
  rw [show ({η : K → A | c ∘ η = c ∘ ω'} : Finset _) =
    Fintype.piFinset fun i => {b | c b = c (ω' i)} by ext; simp [funext_iff], Fintype.card_piFinset]
  simp_rw [← hσ]; exact Equiv.prod_comp σ fun i => #{b | c b = c (ω i)}

theorem card_functions_upper_bound_via_map (c : A → B) {ω : K → A} (h : uniform_fiber_size k ω) :
    #(feasible_set_def K A k) ≤ (∏ i, #{b | c b = c (ω i)}) * #((feasible_set_def K A k).image (c ∘ ·)) := by
  refine card_le_mul_card_image _ _ fun l hl => ?_
  obtain ⟨ω', h_omega_ge_half, rfl⟩ := mem_image.1 hl
  exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq
    (fiber_cardinality_product_formula c h (membership_in_functions_satisfying_property_k.1 h_omega_ge_half))

theorem card_q_auts_le_card_D (c : A → B) {ω : K → A} (h : uniform_fiber_size k ω) :
    (∏ i, #{b | c b = c (ω i)}) * #((feasible_set_def K A k).image (c ∘ ·)) ≤
      Fintype.card A ^ Fintype.card K := by
  calc _ = ∑ l ∈ (feasible_set_def K A k).image (c ∘ ·), #{η : K → A | c ∘ η = l} := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        refine sum_congr rfl fun l hl => ?_
        obtain ⟨ω', h_omega_ge_half, rfl⟩ := mem_image.1 hl
        exact (fiber_cardinality_product_formula c h (membership_in_functions_satisfying_property_k.1 h_omega_ge_half)).symm
    _ ≤ ∑ l ∈ univ.image (c ∘ ·), #{η ∈ univ | c ∘ η = l} :=
        sum_le_sum_of_subset (image_subset_image (subset_univ _))
    _ = Fintype.card A ^ Fintype.card K := by
        rw [← card_eq_sum_card_image, card_univ, Fintype.card_fun]

omit [DecidableEq K] in
theorem log_fiber_product_expectation_formula [Nonempty A] (c : A → B) {ω : K → A} (h : uniform_fiber_size k ω) :
    Real.log (∏ i, #{b | c b = c (ω i)} : ℕ) =
      k * (Real.log (Fintype.card A) - 𝔼 a, -Real.log (dens {b | c b = c a} : ℝ)) := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hpos (a : A) : (0 : ℝ) < #{b | c b = c a} := by exact_mod_cast card_pos.2 ⟨a, by simp⟩
  have hs := h.uniform_cover_sum_identity fun a => Real.log (#{b | c b = c a} : ℝ)
  rw [Nat.cast_prod, Real.log_prod fun i _ => (hpos _).ne']
  have hl (a : A) : Real.log ((#{b | c b = c a} : ℝ) / Fintype.card A) =
      Real.log #{b | c b = c a} - Real.log (Fintype.card A) := Real.log_div (hpos a).ne' hA.ne'
  simp only [Fintype.expect_eq_sum_div_card, nnratCast_dens, hl, neg_sub, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp
  linear_combination hs

theorem log_image_card_deviation_bound [Nonempty A] (hm : m ≠ 0) (hk : Fintype.card K = m * Fintype.card A)
    (c : A → B) :
    |Real.log #((feasible_set_def K A (Fintype.card K)).image (c ∘ ·)) -
      Fintype.card K * 𝔼 a, -Real.log (dens {b | c b = c a} : ℝ)| ≤
        Fintype.card A * (1 + Real.log m) := by
  obtain ⟨ω, hω⟩ := uniform_cover_exists_when_divisible hk
  have hW := card_functions_upper_bound_via_map c hω
  have hS := card_q_auts_le_card_D c hω
  have hn : (feasible_set_def K A (Fintype.card K)).Nonempty := ⟨ω, membership_in_functions_satisfying_property_k.2 hω⟩
  have hs0 := (hn.image (c ∘ ·)).card_pos
  have rational_in_zmultiples_implies_zero := Nat.pos_of_mul_pos_right (hn.card_pos.trans_le hW)
  have h1 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 hW)
  have h2 := Real.log_le_log (Nat.cast_pos.2 (Nat.mul_pos rational_in_zmultiples_implies_zero hs0)) (Nat.cast_le (α := ℝ).2 hS)
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 rational_in_zmultiples_implies_zero.ne') (Nat.cast_ne_zero.2 hs0.ne')] at h1 h2
  rw [Nat.cast_pow, Real.log_pow] at h2
  have h3 : 0 ≤ (Fintype.card A : ℝ) * (1 + Real.log m) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [Real.log_natCast_nonneg m])
  rw [abs_le]
  constructor <;> linarith [log_card_functions_lower_bound (K := K) hm hk, log_fiber_product_expectation_formula c hω]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.uniform_fiber_cardinality_2
