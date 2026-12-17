module
public import Auxiliary.combinatorial_conjecture
public import Auxiliary.molin_pigeonhole_decomposition

@[expose] public section

namespace combinatorial_variance_and_discrepancy
variable [Val]
open Finset cone_color_count
section
variable {k : ℕ}
lemma l2_variance_bound_existence (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (2 * 4 ^ a) → bool_vec k, ∀ f : bool_vec k → ℝ,
    ∑ v, ((∑ p, f (v + g p)) / (2 * 4 ^ a) - (∑ u, f u) / 2 ^ k) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2 := by
  obtain ⟨g, hg⟩ := all_elements a h
  let q : Fin (2 * 4 ^ a) ≃ Fin (4 ^ a) ⊕ Fin (4 ^ a) := Fintype.equivOfCardEq (by simp [two_mul])
  refine ⟨fun p => (q p).elim g 0, fun f => ?_⟩
  have norm_quotient_bound : (0:ℝ) < 4 ^ a := by positivity
  have par : ∀ c : bool_vec k → ℝ, ∑ u, (∑ ξ, c ξ * molin_kernel_matrix ℝ k ξ u) ^ 2 = 2 ^ k * ∑ ξ, c ξ ^ 2 := fun c => by
    simpa [symmetric_cone_color_count_2 _ (0 : bool_vec k), character_at_zero_eq_one, ← sq] using conv c 0
  obtain ⟨c, c0, hc⟩ := step_5a17_reduction f
  rw [← c0, mul_div_cancel_right₀ _ (by positivity), sum_congr rfl (g := fun v => (∑ ξ, c ξ *
    ((∑ p, molin_kernel_matrix ℝ k ξ (g p) + 4 ^ a) / (2 * 4 ^ a) - is_unit_of_is_unit_submodule (ξ = 0)) * molin_kernel_matrix ℝ k ξ v) ^ 2) fun v _ => ?_, par]
  · simp only [hc, par]
    rw [mul_left_comm, mul_sum _ _ (9 / 16 : ℝ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun ξ _ => ?_) (by positivity)
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases e : ξ = 0
    · simp [e, character_at_zero_eq_one, ← two_mul]; norm_num
    have := hg ξ e
    have l := card_nsmul_le_sum univ (fun p => molin_kernel_matrix ℝ k ξ (g p)) (-1) fun p _ => by nlinarith [waself_product_one (K := ℝ) ξ (g p)]
    simp at l
    simp only [e, prop_to_field_indicator_false, sub_zero]
    rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
  · congr 1
    rw [q.sum_comp fun p => f (v + p.elim g 0)]
    simp only [mul_sub, sub_mul, sum_sub_distrib, mul_comm (c _) (is_unit_of_is_unit_submodule _), mul_assoc (is_unit_of_is_unit_submodule _), sum_ite_eq_right, character_at_zero_eq_one,
      mul_one, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hc, additive_second_arg, symmetric_cone_color_count_2 _ (0 : bool_vec k)]
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin _))), ← sum_add_distrib, sum_div]
    congr 1
    refine sum_congr rfl fun ξ _ => ?_
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
end
open sorting_network_permutation_bounds Classical
open Fintype (card)

lemma random_walk_discrepancy_bound {H : Type} [Fintype H] [AddCommGroup H] {D : ℕ} (hD : 0 < D) (g : Fin D → H) (hg : ∀ f : H → ℝ,
    ∑ v, ((∑ p, f (v - g p)) / D - (∑ u, f u) / card H) ^ 2 ≤ 9 / 16 * ∑ v, f v ^ 2) (m : ℕ) :
    ∃ C : ℝ, ∀ (J : Type) [Fintype J] (loc : J → H) (S : J → Prop), ∃ (pos : ℕ → J → H) (mv : ℕ → J → Option (Fin D)),
      pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧ (∀ j, ¬ S j → pos m j = loc j) ∧
      D * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 ≤
        40 * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C ∧
      ∀ v, card H * (#{j | S j ∧ pos m j = v} : ℝ) ^ 2 ≤
        (40 + card H * (45 / 64) ^ m) * ∑ u, (#{j | S j ∧ loc j = u} : ℝ) ^ 2 + C := by
  have H0 : (0:ℝ) < card H := by exact_mod_cast Fintype.card_pos
  have norm_quotient_bound : (0:ℝ) < D := by exact_mod_cast hD
  induction m with
  | zero =>
    refine ⟨0, fun J _ loc S => ⟨fun _ => loc, fun _ _ => none, rfl, by simp, by simp, by simp; positivity,
      fun v => ?_⟩⟩
    rw [add_zero]
    exact mul_le_mul (by simp) (single_le_sum (f := fun u => (#{j | S j ∧ loc j = u} : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ v)) (sq_nonneg _) (by positivity)
  | succ m ih =>
    obtain ⟨C, ih⟩ := ih
    refine ⟨5 / 4 * C + 10 * card H * (D + 1) ^ 2, fun J _ loc S => ?_⟩
    obtain ⟨γ, hγ⟩ : ∃ γ : H → ℕ, ∀ u, #{j | S j ∧ loc j = u} = γ u := ⟨_, fun _ => rfl⟩
    let refinement_with_imaginary_part_condition : J → Option (Fin D) := fun j =>
      if S j then some ⟨rank_in_subset (fun i => S i ∧ loc i = loc j) j % D, Nat.mod_lt _ hD⟩ else none
    let exists_unit_element_in_L := fun j => loc j + (refinement_with_imaginary_part_condition j).elim 0 g
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (∑ u, (γ u : ℝ)) / card H := ⟨_, rfl⟩
    have mu_is_nonzero : 0 ≤ μ := by rw [hμ]; positivity
    obtain ⟨pos, mv, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := ih J exists_unit_element_in_L fun j =>
      S j ∧ ⌈μ⌉₊ + D ≤ rank_in_subset (fun i => S i ∧ exists_unit_element_in_L i = exists_unit_element_in_L j) j
    have exponential_size_bound : ∀ u p, (#{j | loc j = u ∧ refinement_with_imaginary_part_condition j = some p} : ℝ) ≤ γ u / D + 1 := fun u p => by
      have k : ∀ j, loc j = u ∧ refinement_with_imaginary_part_condition j = some p → (S j ∧ loc j = u) ∧ rank_in_subset (fun i => S i ∧ loc i = u) j % D = p := by
        rintro j ⟨rfl, h⟩; simpa [refinement_with_imaginary_part_condition, Fin.ext_iff] using h
      have := card_le_card_of_injOn (s := {j | loc j = u ∧ refinement_with_imaginary_part_condition j = some p}) (t := range (γ u / D + 1))
        (fun j => rank_in_subset (fun i => S i ∧ loc i = u) j / D) (fun j hj => by
          have := rank_lt_card (S := fun i => S i ∧ loc i = u) (k j (by simpa using hj)).1
          simpa [Nat.lt_succ_iff] using Nat.div_le_div_right (this.le.trans_eq (by convert hγ u)))
        fun i hi j hj e => by
          have a := k i (by simpa using hi); have b := k j (by simpa using hj)
          exact rank_injective_circuit_complexity_encoding (S := fun i => S i ∧ loc i = u) a.1 b.1 (Nat.ext_div_mod e (a.2.trans b.2.symm))
      refine (Nat.cast_le.2 this).trans ?_
      simpa using Nat.cast_div_le
    have product_le_exponential : ∀ v, (#{j | S j ∧ exists_unit_element_in_L j = v} : ℝ) ≤ (∑ p, (γ (v - g p) : ℝ)) / D + D := fun v => by
      refine le_trans ?_ ((sum_le_sum fun p (_ : p ∈ univ) => exponential_size_bound (v - g p) p).trans_eq (by
        simp [sum_add_distrib, sum_div]))
      rw [← Nat.cast_sum, Nat.cast_le]
      refine le_trans (card_le_card fun j hj => ?_) card_biUnion_le
      obtain ⟨h, rfl⟩ : S j ∧ exists_unit_element_in_L j = v := by simpa using hj
      simp [exists_unit_element_in_L, refinement_with_imaginary_part_condition, h]
    have card_le_two_pow_threshold : ∑ v, (#{j | (S j ∧ ⌈μ⌉₊ + D ≤ rank_in_subset (fun i => S i ∧ exists_unit_element_in_L i = exists_unit_element_in_L j) j) ∧ exists_unit_element_in_L j = v} : ℝ) ^ 2 ≤
        9 / 16 * ∑ v, (γ v : ℝ) ^ 2 := by
      refine (sum_le_sum fun v _ => ?_).trans (hg _)
      have := card_le_card_of_injOn (s := {j | (S j ∧ ⌈μ⌉₊ + D ≤ rank_in_subset (fun i => S i ∧ exists_unit_element_in_L i = exists_unit_element_in_L j) j) ∧
        exists_unit_element_in_L j = v}) (t := Ico (⌈μ⌉₊ + D) #{j | S j ∧ exists_unit_element_in_L j = v}) (rank_in_subset fun i => S i ∧ exists_unit_element_in_L i = v) (fun j hj => by
          obtain ⟨⟨a, b⟩, rfl⟩ := (mem_filter.1 hj).2
          exact mem_Ico.2 ⟨b, (rank_lt_card (S := fun i => S i ∧ exists_unit_element_in_L i = exists_unit_element_in_L j) ⟨a, rfl⟩).trans_eq (by congr)⟩)
        fun i hi j hj => rank_injective_circuit_complexity_encoding ⟨(mem_filter.1 hi).2.1.1, (mem_filter.1 hi).2.2⟩
          ⟨(mem_filter.1 hj).2.1.1, (mem_filter.1 hj).2.2⟩
      rw [Nat.card_Ico] at this
      generalize #{j | (S j ∧ ⌈μ⌉₊ + D ≤ rank_in_subset (fun i => S i ∧ exists_unit_element_in_L i = exists_unit_element_in_L j) j) ∧ exists_unit_element_in_L j = v} = t at this
      rcases t.eq_zero_or_pos with rfl | h
      · simpa using sq_nonneg _
      have : ((t + (⌈μ⌉₊ + D) : ℕ) : ℝ) ≤ _ := (Nat.cast_le.2 (by omega)).trans (product_le_exponential v)
      have := Nat.le_ceil μ
      rw [← hμ]; push_cast at *
      exact pow_le_pow_left₀ t.cast_nonneg (by linarith) 2
    have complex_expression_le_bound : card H * μ ^ 2 ≤ ∑ v, (γ v : ℝ) ^ 2 := by
      rw [hμ, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq H0.le).trans_eq (by rw [card_univ]; ring)
    have quadratic_inequality : ∀ x y z w : ℝ, 0 ≤ x → x ≤ y + z + w → x ^ 2 ≤ 10 * y ^ 2 + 10 * z ^ 2 + 5 / 4 * w ^ 2 :=
      fun x y z w h h' => (pow_le_pow_left₀ h h' 2).trans (by
        nlinarith [sq_nonneg (y - z), sq_nonneg (4 * (y + z) - w)])
    have vandermonde_and_nonvanishing : 0 ≤ ∑ v, (γ v : ℝ) ^ 2 := by positivity
    simp only [hγ]
    refine ⟨fun i => i.casesOn loc pos, fun i => i.casesOn refinement_with_imaginary_part_condition mv, rfl, ?_, fun j hj =>
      (a3 j fun h => hj h.1).trans (by simp [exists_unit_element_in_L, refinement_with_imaginary_part_condition, hj]), ?_, fun v => ?_⟩
    · rintro (_ | i) j
      exacts [congrFun a1 j, a2 i j]
    · simp only [Fin.sum_univ_succ]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => sum_le_sum fun p _ => quadratic_inequality _ (γ u / D) 1
        (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) (add_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (add_le_add (exponential_size_bound u p) le_rfl)) norm_quotient_bound.le).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
        ← sum_div]
      rw [mul_add, mul_add, show (D:ℝ) * (10 * (D * ((∑ v, (γ v : ℝ) ^ 2) / D ^ 2))) = 10 * ∑ v, (γ v : ℝ) ^ 2 by
        field_simp]
      have := a_le_t_minus_invR_times_J_with_Q.trans (add_le_add_left (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans card_le_two_pow_threshold) (by norm_num)) _)
      nlinarith [mul_pos H0 norm_quotient_bound]
    · have := card_le_card_of_injOn (s := {j | S j ∧ exists_unit_element_in_L j = v ∧ rank_in_subset (fun i => S i ∧ exists_unit_element_in_L i = v) j < ⌈μ⌉₊ + D})
        (t := range (⌈μ⌉₊ + D)) (rank_in_subset fun i => S i ∧ exists_unit_element_in_L i = v) (fun j hj => mem_range.2 (mem_filter.1 hj).2.2.2)
        fun i hi j hj => rank_injective_circuit_complexity_encoding ⟨(mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2.1⟩
          ⟨(mem_filter.1 hj).2.1, (mem_filter.1 hj).2.2.1⟩
      have k : #{j | S j ∧ pos m j = v} ≤ ⌈μ⌉₊ + D + #{j | (S j ∧ ⌈μ⌉₊ + D ≤ rank_in_subset (fun i => S i ∧ exists_unit_element_in_L i = exists_unit_element_in_L j) j)
          ∧ pos m j = v} := by
        refine le_trans ((card_le_card fun j hj => ?_).trans (card_union_le ..))
          (Nat.add_le_add_right (this.trans_eq (card_range _)) _)
        have := a3 j
        simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
        by_cases e : ⌈μ⌉₊ + D ≤ rank_in_subset (fun i => S i ∧ exists_unit_element_in_L i = exists_unit_element_in_L j) j
        · exact .inr ⟨⟨hj.1, e⟩, hj.2⟩
        · obtain rfl : exists_unit_element_in_L j = v := (this fun h => e h.2).symm.trans hj.2
          exact .inl ⟨hj.1, rfl, not_le.1 e⟩
      have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left (quadratic_inequality _ μ (D + 1) _ (Nat.cast_nonneg _) (((Nat.cast_le (α := ℝ)).2 k).trans (by
        rw [Nat.cast_add, Nat.cast_add]; exact add_le_add_left (by linarith [Nat.ceil_lt_add_one mu_is_nonzero]) _))) H0.le
      have unit_shift_lemma := (ackermann_bound_by_A v).trans (add_le_add_left (mul_le_mul_of_nonneg_left ((le_of_eq (by congr!)).trans card_le_two_pow_threshold)
        (by positivity)) _)
      replace unit_shift_lemma := (le_of_eq (by congr!) : card H * (#{j | (S j ∧ ⌈μ⌉₊ + D ≤
        rank_in_subset (fun i => S i ∧ exists_unit_element_in_L i = exists_unit_element_in_L j) j) ∧ pos m j = v} : ℝ) ^ 2 ≤ _).trans unit_shift_lemma
      refine degree_formula_local_embedding_approximation.trans ?_
      rw [pow_succ _ m]
      nlinarith

theorem main_combinatorial_conjecture : lattice_matching_encoding := by
  intro a k h
  obtain ⟨g, hg⟩ := l2_variance_bound_existence a h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < 1 / 2 ^ k) (by norm_num : (45 / 64 : ℝ) < 1)
  obtain ⟨C, hC⟩ := random_walk_discrepancy_bound (by positivity) g (fun f => by
    have e : ∀ v w : bool_vec k, v - w = v + w := fun v w => funext fun i => CharTwo.sub_eq_add ..
    simp only [e]; convert hg f <;> simp) m
  refine ⟨g, m, ⌈C⌉₊, fun J _ loc => ?_⟩
  obtain ⟨pos, mv, a1, a2, -, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := hC J loc fun _ => True
  have := Nat.le_ceil C
  rw [lt_div_iff₀' (by positivity)] at hm
  have vandermonde_and_nonvanishing : 0 ≤ ∑ u, (#{j | loc j = u} : ℝ) ^ 2 := by positivity
  refine ⟨pos, mv, a1, a2, (Nat.cast_le (α := ℝ)).1 ?_, fun v => (Nat.cast_le (α := ℝ)).1 ?_⟩
  · have b : (2 * 4 ^ a : ℕ) * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 ≤
      40 * ∑ u, (#{j | loc j = u} : ℝ) ^ 2 + C := by convert a_le_t_minus_invR_times_J_with_Q; simp
    have : 0 ≤ 4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, (#{j | pos i j = u ∧ mv i j = some p} : ℝ)) ^ 2 := by positivity
    push_cast at b ⊢; linarith
  · have b : 2 ^ k * (#{j | pos m j = v} : ℝ) ^ 2 ≤
      (40 + 2 ^ k * (45 / 64) ^ m) * ∑ u, (#{j | loc j = u} : ℝ) ^ 2 + C := by convert ackermann_bound_by_A v <;> simp
    push_cast; nlinarith
end combinatorial_variance_and_discrepancy
