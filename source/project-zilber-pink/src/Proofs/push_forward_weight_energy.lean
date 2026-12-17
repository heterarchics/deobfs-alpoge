module
public import Proofs.weight_defect_density

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.frobenius_energy_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℝ≥0 :=
  ∑ i, if x i = v then w i else 0

def image_finset (x : ι → OnePoint (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image x

def energy_minus_max_def (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : ℝ :=
  (limiting_density (image_finset x) (push w x) : ℝ) ^ 2 - (max (weight_defect (image_finset x) (push w x)) 0) ^ 2

def weight_sum_excluding_index (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  stabilization_map_probabilistic_independence_bounds_3 Finset.univ fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0

def diophantine_triple_conditions (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : Prop :=
  ((Finset.univ.filter fun v => weight_sum_excluding_index w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
    weight_sum_excluding_index w x i (x i) = x i

variable (w : ι → ℝ≥0)

theorem invariant_nonneg (x : ι → OnePoint (ZMod p)) : 0 ≤ energy_minus_max_def w x := by
  unfold energy_minus_max_def
  have h1 := max_defect_zero_le_main (image_finset x) (push w x)
  have h0 : (0 : ℝ) ≤ max (weight_defect (image_finset x) (push w x)) 0 := le_max_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg h0 h0)]

theorem weight_sum_update_invariance (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    weight_sum_excluding_index w (Function.update x i v) i = weight_sum_excluding_index w x i := by
  unfold weight_sum_excluding_index
  congr 1
  funext u
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · rw [Function.update_of_ne hj]

theorem push_weight_sum_filter (x : ι → OnePoint (ZMod p)) (P : OnePoint (ZMod p) → Prop) :
    ∑ v ∈ image_finset x with P v, (push w x v : ℝ) = ∑ i, if P (x i) then (w i : ℝ) else 0 := by
  simp only [push, NNReal.coe_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : x i ∈ image_finset x := Finset.mem_image_of_mem x (Finset.mem_univ i)
  by_cases hP : P (x i)
  · rw [Finset.sum_eq_single (x i)]
    · simp [hP]
    · intro v _ boolean_component_weight
      simp [Ne.symm boolean_component_weight]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hx, hP⟩) h
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun v boolean_component_weight => ?_
    have hv' := (Finset.mem_filter.1 boolean_component_weight).2
    have : x i ≠ v := fun h => hP (h ▸ hv')
    simp [this]

theorem push_weight_total_sum (x : ι → OnePoint (ZMod p)) : ∑ v ∈ image_finset x, (push w x v : ℝ) = ∑ i, (w i : ℝ) := by
  have h := push_weight_sum_filter w x fun _ => True
  simpa using h

theorem push_weight_range_support (x : ι → OnePoint (ZMod p)) :
    (fun v => if v ∈ image_finset x then push w x v else 0) = push w x := by
  funext v
  by_cases boolean_component_weight : v ∈ image_finset x
  · simp [boolean_component_weight]
  · rw [if_neg boolean_component_weight]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x i ≠ v := fun h => boolean_component_weight (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    simp [this]

theorem push_minus_excluded_abs_sum (x : ι → OnePoint (ZMod p)) (i : ι) :
    ∑ v, |(push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ)| = w i := by
  have hd : ∀ v, (push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ) =
      if x i = v then (w i : ℝ) else 0 := by
    intro v
    simp only [push, NNReal.coe_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · by_cases h : x i = v <;> simp [h]
    · intro j _ hj
      by_cases h : x j = v <;> simp [h, hj]
    · simp
  simp_rw [hd]
  have ha : ∀ v, |(if x i = v then (w i : ℝ) else 0)| = if x i = v then (w i : ℝ) else 0 := by
    intro v
    split_ifs <;> simp
  simp_rw [ha]
  simp

theorem energy_upper_bound_frobenius_energy_measure {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (sym_implies : ∑ i, (w i : ℝ) ≤ 2 * p) (x : ι → OnePoint (ZMod p)) :
    energy_minus_max_def w x ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
      2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if diophantine_triple_conditions w x i then 1 else 0) := by
  have h_delta_nonneg_3 : (0 : ℝ) ≤ limiting_density (image_finset x) (push w x) := NNReal.coe_nonneg _
  have transition_matrix_existence : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / p := by positivity
  have hmax := max_defect_zero_le_main (image_finset x) (push w x)
  have h_omega_ne_zero : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) * (if diophantine_triple_conditions w x i then 1 else 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h_algebra_map_eq_2 : 0 ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if diophantine_triple_conditions w x i then 1 else 0) := by positivity
  have h_extra_36 : energy_minus_max_def w x ≤ (limiting_density (image_finset x) (push w x) : ℝ) ^ 2 := by
    unfold energy_minus_max_def
    nlinarith [sq_nonneg (max (weight_defect (image_finset x) (push w x)) 0)]
  by_cases hA : (limiting_density (image_finset x) (push w x) : ℝ) ≤ max a ((Fintype.card ι : ℝ) / p) ∨
      (limiting_density (image_finset x) (push w x) : ℝ) ≤ weight_defect (image_finset x) (push w x)
  · rcases hA with hA | hA
    · have hsq : (limiting_density (image_finset x) (push w x) : ℝ) ^ 2 ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 := by
        rcases le_total a ((Fintype.card ι : ℝ) / p) with h | h
        · rw [max_eq_right h] at hA
          nlinarith [mul_le_mul hA hA h_delta_nonneg_3 transition_matrix_existence, sq_nonneg a]
        · rw [max_eq_left h] at hA
          nlinarith [mul_le_mul hA hA h_delta_nonneg_3 (le_trans h_delta_nonneg_3 hA), sq_nonneg ((Fintype.card ι : ℝ) / p)]
      linarith
    · have h0 : energy_minus_max_def w x = 0 := by
        unfold energy_minus_max_def
        have : max (weight_defect (image_finset x) (push w x)) 0 = limiting_density (image_finset x) (push w x) :=
          le_antisymm hmax (le_max_of_le_left hA)
        rw [this]
        ring
      rw [h0]
      nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]
  push_neg at hA
  obtain ⟨hA1, hA2⟩ := hA
  set N := image_finset x with hN
  set ω := push w x with hω
  have h_omega_le_sn : ∑ v ∈ N, (ω v : ℝ) = ∑ i, (w i : ℝ) := push_weight_total_sum w x
  have h_card_bound_38 : (N.card : ℝ) ≤ Fintype.card ι := by
    have : N.card ≤ Fintype.card ι := (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
    exact_mod_cast this
  have h_cthickening_subset : (limiting_density N ω : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := density_upper_bound_probabilistic_independence_bounds N ω
    rw [← h_omega_le_sn]
    exact_mod_cast h
  have h_a_pos : 0 < a := by
    by_contra h
    push_neg at h
    have hw0 : ∑ i, (w i : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun i _ => (ha i).trans h
    have : (Fintype.card ι : ℝ) / p < limiting_density N ω := lt_of_le_of_lt (le_max_right _ _) hA1
    linarith
  have hfix := selected_card_bound N ω (by rw [h_omega_le_sn]; exact sym_implies) h_a_pos (by
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) hA1) (max_lt ?_ hA2)
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_max_right _ _) hA1)
    exact div_le_div_of_nonneg_right h_card_bound_38 (Nat.cast_nonneg _))
  have h_sum_bound_29 : ∑ i, (w i : ℝ) ≤ Fintype.card ι * a := by
    calc ∑ i, (w i : ℝ) ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => ha i
      _ = Fintype.card ι * a := by simp [Finset.sum_const, Finset.card_univ]
  have numerator_block_neg : ((Finset.univ.filter fun v => stabilization_map_probabilistic_independence_bounds_3 N ω v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 := by
    refine hfix.trans ?_
    have : (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * a) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity), h_omega_le_sn]
      calc (∑ i, (w i : ℝ)) * N.card ≤ (Fintype.card ι * a) * Fintype.card ι :=
            mul_le_mul h_sum_bound_29 h_card_bound_38 (Nat.cast_nonneg _) (by positivity)
        _ = (Fintype.card ι : ℝ) ^ 2 / 2 * (2 * a) := by ring
    linarith
  have h_limit_delta_pos : (0 : ℝ) < limiting_density N ω := lt_of_lt_of_le h_a_pos (le_max_left _ _) |>.trans hA1
  have h_delta : 0 < limiting_density N ω := by exact_mod_cast h_limit_delta_pos
  have hU := extend_weight_to_univ N ω
  rw [hN, hω, push_weight_range_support w x, ← hN, ← hω] at hU
  obtain ⟨pairwise_disjoint_x, hUp⟩ := hU
  have h_up_bound := hUp h_delta
  have hoff : ∀ i, weight_sum_excluding_index w x i = stabilization_map_probabilistic_independence_bounds_3 N ω := by
    intro i
    have hsum := push_minus_excluded_abs_sum w x i
    have hlip := density_lipschitz Finset.univ ω (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)
    rw [hsum, pairwise_disjoint_x] at hlip
    have hwa : (w i : ℝ) < limiting_density N ω := lt_of_le_of_lt (ha i) (lt_of_le_of_lt (le_max_left _ _) hA1)
    have h_small_denom : (0 : ℝ) < limiting_density Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      have := (abs_le.1 hlip).2
      linarith
    by_contra kernel_nonzero
    have hne' : stabilization_map_probabilistic_independence_bounds_3 Finset.univ ω ≠ stabilization_map_probabilistic_independence_bounds_3 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      rw [h_up_bound]
      exact fun h => kernel_nonzero h.symm
    rcases density_separation Finset.univ ω _ hne' with h | h
    · rw [pairwise_disjoint_x] at h
      have h2 : (0 : ℝ≥0) < min (limiting_density N ω)
          (limiting_density Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)) :=
        lt_min h_delta (by exact_mod_cast h_small_denom)
      rw [h] at h2
      exact lt_irrefl _ h2
    · rw [hsum, pairwise_disjoint_x] at h
      linarith
  have h_weight_le := total_weight_le_double_selected N ω h_delta
  rw [h_omega_le_sn, hN, hω, push_weight_sum_filter w x (fun v => stabilization_map_probabilistic_independence_bounds_3 (image_finset x) (push w x) v = v), ← hN, ← hω] at h_weight_le
  have ht_result : ∑ i, (if stabilization_map_probabilistic_independence_bounds_3 N ω (x i) = x i then (w i : ℝ) else 0) ≤
      ∑ i, (w i : ℝ) * (if diophantine_triple_conditions w x i then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : stabilization_map_probabilistic_independence_bounds_3 N ω (x i) = x i
    · have hb : diophantine_triple_conditions w x i := ⟨by rw [hoff i]; exact numerator_block_neg, by rw [hoff i]; exact h⟩
      simp [h, hb]
    · rw [if_neg h]
      exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h2 : ∑ i, (w i : ℝ) ≤ 2 * ∑ i, (w i : ℝ) * (if diophantine_triple_conditions w x i then 1 else 0) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 h_omega_ne_zero
  calc energy_minus_max_def w x ≤ (limiting_density N ω : ℝ) ^ 2 := h_extra_36
    _ ≤ (∑ i, (w i : ℝ)) ^ 2 := pow_le_pow_left₀ h_delta_nonneg_3 h_cthickening_subset 2
    _ ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if diophantine_triple_conditions w x i then 1 else 0) := by nlinarith [h3]
    _ ≤ _ := by nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

omit [Fact p.Prime] in
theorem product_update_factorization_frobenius_energy_measure (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fact p.Prime] in
theorem sum_product_update_swap (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
  let e : (∀ j, T j) × T i ≃ (∀ j, T j) × T i :=
    { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
      invFun := fun q => (Function.update q.1 i q.2, q.1 i)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hP : ∀ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = (π i (t i) : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
    intro t
    have h := product_update_factorization_frobenius_energy_measure π i t (t i)
    rwa [Function.update_eq_self] at h
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← e.sum_comp]
  refine Fintype.sum_congr _ _ fun q => ?_
  obtain ⟨t, s⟩ := q
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self, Function.update_self]
  rw [product_update_factorization_frobenius_energy_measure π i t s, hP t]
  ring

omit [Fact p.Prime] in
theorem product_prob_normalization (hπ : ∀ i, ∑ t, π i t = 1) : ∑ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = 1 := by
  rw [← Fintype.prod_sum (fun j (s : T j) => (π j s : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  exact_mod_cast hπ i

theorem good_index_prob_bound (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    (i : ι) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (if diophantine_triple_conditions w (fun j => cls j (t j)) i then 1 else 0) ≤
      ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
  have h_delta_bound_3 : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun t _ => by split_ifs <;> simp) (hρ i OnePoint.infty)
  have hπi : ∑ s, (π i s : ℝ) = 1 := by exact_mod_cast hπ i
  set G : (∀ j, T j) → ℝ := fun t => if diophantine_triple_conditions w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hinner : ∀ t : ∀ j, T j, ∑ s, (π i s : ℝ) * G (Function.update t i s) ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
    intro t
    set x : ι → OnePoint (ZMod p) := fun j => cls j (t j) with hx
    have h_update_col : ∀ s, (fun j => cls j (Function.update t i s j)) = Function.update x i (cls i s) := by
      intro s
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hx]
    have h_q_2 : ∀ s, G (Function.update t i s) =
        if ((Finset.univ.filter fun v => weight_sum_excluding_index w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
          weight_sum_excluding_index w x i (cls i s) = cls i s then 1 else 0 := by
      intro s
      simp only [hG, h_update_col s, diophantine_triple_conditions, weight_sum_update_invariance, Function.update_self]
    simp_rw [h_q_2]
    by_cases hC : ((Finset.univ.filter fun v => weight_sum_excluding_index w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1
    · have h1 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => weight_sum_excluding_index w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ weight_sum_excluding_index w x i (cls i s) = cls i s then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v => weight_sum_excluding_index w x i v = v), if cls i s = v then (π i s : ℝ) else 0 := by
        intro s
        rw [Finset.sum_ite_eq]
        simp [hC]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ v ∈ Finset.univ.filter (fun v => weight_sum_excluding_index w x i v = v), ∑ s, (if cls i s = v then (π i s : ℝ) else 0)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v => weight_sum_excluding_index w x i v = v), ρ := Finset.sum_le_sum fun v _ => hρ i v
        _ = ((Finset.univ.filter fun v => weight_sum_excluding_index w x i v = v).card : ℝ) * ρ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) * ρ := mul_le_mul_of_nonneg_right hC h_delta_bound_3
        _ = _ := by ring
    · have h0 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => weight_sum_excluding_index w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ weight_sum_excluding_index w x i (cls i s) = cls i s then 1 else 0) = 0 := by
        intro s
        simp [hC]
      simp_rw [h0]
      simp only [Finset.sum_const_zero]
      positivity
  calc ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * G t
      = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hπi]
        ring
    _ = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) :=
        (sum_product_update_swap π i G).symm
    _ = ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * ∑ s, (π i s : ℝ) * G (Function.update t i s) := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hinner t) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ = ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
        rw [← Finset.sum_mul, product_prob_normalization π hπ, one_mul]

theorem expected_energy_upper_bound_frobenius_energy_measure (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (sym_implies : ∑ i, (w i : ℝ) ≤ 2 * p) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * energy_minus_max_def w (fun j => cls j (t j)) ≤
      a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2 := by
  set A : ℝ := a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 with hA
  set Ω : ℝ := ∑ i, (w i : ℝ) with h_omega_3
  set P : (∀ j, T j) → ℝ := fun t => ∏ j, (π j (t j) : ℝ) with hP
  set G : ι → (∀ j, T j) → ℝ := fun i t => if diophantine_triple_conditions w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _
  have h_omega_ne_zero : 0 ≤ Ω := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have h_sum_bound_21 : ∑ t, P t = 1 := product_prob_normalization π hπ
  have ht_result : ∀ i, ∑ t, P t * G i t ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := fun i => good_index_prob_bound w cls π hπ hρ i
  have existence_special_eigenvector : ∀ t, energy_minus_max_def w (fun j => cls j (t j)) ≤ A + 2 * Ω * ∑ i, (w i : ℝ) * G i t :=
    fun t => energy_upper_bound_frobenius_energy_measure w ha sym_implies _
  have e1 : ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) = 2 * Ω * ∑ i, (w i : ℝ) * ∑ t, P t * G i t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have e2 : ∑ i, (w i : ℝ) * ∑ t, P t * G i t ≤ ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht_result i) (NNReal.coe_nonneg _)
  have g_inverse_lipschitz : ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) =
      Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) := by
    rw [← Finset.sum_mul]
  calc ∑ t, P t * energy_minus_max_def w (fun j => cls j (t j))
      ≤ ∑ t, P t * (A + 2 * Ω * ∑ i, (w i : ℝ) * G i t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (existence_special_eigenvector t) (hP0 t)
    _ = ∑ t, (A * P t + P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t)) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = A * ∑ t, P t + ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ A * 1 + 2 * Ω * (Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1))) := by
        rw [h_sum_bound_21, e1, ← g_inverse_lipschitz]
        have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * Ω)
        linarith
    _ = A + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * Ω ^ 2 := by ring

end additive_combinatorics_sieve.frobenius_energy_measure
