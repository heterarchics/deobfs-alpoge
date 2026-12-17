import Proofs.valuation_subring_properties_4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open Finset

variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N n : ℕ} {π x y : Ω}
def LT_condition_structure (K : Subfield Ω) (w : ValuationSubring Ω) (c : ℕ → Ω) : Prop := ∀ i, c i ∈ K ∧ c i ∈ w
abbrev submatrix_2 (c : ℕ → Ω) (x : Ω) (n : ℕ) : Ω := ∑ i ∈ range n, c i * x ^ i
theorem LT_condition_structure.lift_zero_mem {c} (h : LT_condition_structure K w c) (hx : x ∈ w) (n : ℕ) : submatrix_2 c x n ∈ w := sum_mem fun i _ => mul_mem (h i).2 (pow_mem hx i)
theorem LT_condition_structure.shift_deriv {c} (h : LT_condition_structure K w c) : LT_condition_structure K w fun i => c (i + 1) * (i + 1 : ℕ) := fun i =>
  ⟨mul_mem (h _).1 (natCast_mem _ _), mul_mem (h _).2 (natCast_mem _ _)⟩

theorem iterate_R_ge_two (d : filtered_ring_structure_witt_verschiebung_filtration K L N) (w : ValuationSubring Ω) (hx : x ∈ L) (hy : y ∈ L) (h : N < n + n) : ∃ c c', LT_condition_structure K w c ∧ LT_condition_structure K w c' ∧
    (∃ i < n, w.valuation (c i) = 1 ∨ w.valuation (c' i) = 1) ∧ submatrix_2 c x n = -(submatrix_2 c' x n * y) := by
  obtain ⟨c, c1, ⟨i, c2, abs_le_one_cases⟩, main_result_step_three⟩ := exists_nonunit_linear_relation d w (fun i => if i < n then x ^ i else x ^ (i - n) * y)
    (fun i => ite_mem.2 ⟨fun _ => pow_mem hx i, fun _ => mul_mem (pow_mem hx _) hy⟩) h
  refine ⟨c, fun i => c (n + i), c1, fun i => c1 _, ?_, eq_neg_of_add_eq_zero_left (.trans ?_ main_result_step_three)⟩
  · obtain a | a := lt_or_ge i n
    · exact ⟨i, a, .inl abs_le_one_cases⟩
    · exact ⟨i - n, by omega, .inr (by simpa only [Nat.add_sub_cancel' a] using abs_le_one_cases)⟩
  rw [sum_range_add, sum_mul]
  exact congrArg₂ _ (sum_congr rfl fun i a => by rw [if_pos (mem_range.1 a)]) (sum_congr rfl fun i _ => by simp [mul_assoc])

theorem unique_power_series_lift {r : ℕ} (d : K ≤ L) (h : valuation_subring K w π) (hx : x ∈ L ∧ x ∈ w) (D : Fin r → Derivation ℤ Ω Ω)
    (h1 : ∀ i, D i π = 0 ∧ ∀ a ∈ K, a ∈ w → D i a ∈ w) {C : ℕ} (h2 : ∀ i, ∀ y ∈ L, y ∈ w → π ^ C * D i y ∈ w)
    (sp : ∀ y ∈ L, y ∈ w → ∃ c, LT_condition_structure K w c ∧ w.valuation (y - submatrix_2 c x (n + 1)) ≤ w.valuation π) :
    ∀ y ∈ L, y ∈ w → ∃ c, LT_condition_structure K w c ∧ ∀ i, D i y - submatrix_2 c x n * D i x ∈ w := fun y a b => by
  have k : ∀ M, ∃ c z, LT_condition_structure K w c ∧ z ∈ L ∧ z ∈ w ∧ y = submatrix_2 c x (n + 1) + π ^ M * z := fun M => by
    induction M with
    | zero => exact ⟨0, y, fun _ => ⟨zero_mem _, zero_mem _⟩, a, b, by simp [submatrix_2]⟩
    | succ M ih =>
      obtain ⟨c, z, c1, integer_matrix_one, total_scale, e⟩ := ih
      obtain ⟨c', c2, abs_le_one_cases⟩ := sp z integer_matrix_one total_scale
      refine ⟨fun i => c i + π ^ M * c' i, _, fun i => ⟨add_mem (c1 i).1 (mul_mem (pow_mem h.1 M) (c2 i).1), add_mem (c1 i).2
        (mul_mem (pow_mem (image_membership_equiv h.2.2.1) M) (c2 i).2)⟩, div_mem (sub_mem integer_matrix_one (sum_mem fun i _ => mul_mem (d (c2 i).1)
          (pow_mem hx.1 i))) (d h.1), dvd_map abs_le_one_cases, ?_⟩
      rw [e, pow_succ, mul_assoc, mul_div_cancel₀ _ h.2.1]
      simp only [submatrix_2, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      ring
  obtain ⟨c, z, c1, integer_matrix_one, total_scale, rfl⟩ := k C
  refine ⟨_, c1.shift_deriv, fun i => ?_⟩
  rw [map_add, derivation_of_polynomial_sum, Derivation.leibniz, Derivation.leibniz_pow, (h1 i).1, add_right_comm, add_sub_cancel_right]
  simpa using add_mem (sum_mem fun j _ => mul_mem ((h1 i).2 _ (c1 j).1 (c1 j).2) (pow_mem hx.2 j)) (h2 i z integer_matrix_one total_scale)

theorem bound {D : Derivation ℤ Ω Ω} {ρ v : Ω} {c} (hρ : ρ ∈ K) (h0 : D ρ = 0) (e : x ^ (n + 1) = ρ * v) (c1 : LT_condition_structure K w c)
    (c2 : D v - submatrix_2 c x n * D x ∈ w) (max_bound_bounded_arithmetic_instances_3_2 : ∀ c : ℕ → Ω, (∀ i, c i ∈ K) → w.valuation (c n * x ^ n) ≤ w.valuation (submatrix_2 c x (n + 1))) :
    w.valuation ((n + 1 : ℕ) * x ^ n * D x) ≤ w.valuation ρ := by
  have a := max_bound_bounded_arithmetic_instances_3_2 (fun i => if i = n then (n + 1 : ℕ) else -ρ * c i) fun i =>
    ite_mem.2 ⟨fun _ => natCast_mem _ _, fun _ => mul_mem (neg_mem hρ) (c1 i).1⟩
  rw [submatrix_2, sum_range_succ, sum_congr rfl fun i a => by rw [if_neg (mem_range.1 a).ne, mul_assoc], ← mul_sum, if_pos rfl] at a
  have b := congrArg D e
  simp only [Derivation.leibniz, Derivation.leibniz_pow, h0, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at b
  rw [map_mul]
  refine (mul_le_mul_left a _).trans ?_
  rw [← map_mul, show (-ρ * submatrix_2 c x n + (n + 1 : ℕ) * x ^ n) * D x = ρ * (D v - submatrix_2 c x n * D x) by linear_combination b, map_mul]
  exact mul_le_of_le_one_right' (r_le_f_r c2)

open Polynomial IsLocalRing in
theorem coefficients_small_mod_p {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ w) {a : Ω} (a1 : a ∈ K) (a2 : w.valuation (x ^ p - a) < 1)
    (a3 : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) {c} (c1 : LT_condition_structure K w c) (c2 : w.valuation (submatrix_2 c x p) < 1) : ∀ i < p, w.valuation (c i) < 1 := by
  have := Fact.mk hp
  have := residue_zero_iff_valuation_lt_one_etale_ring_hom hp h
  let F : Subfield (ResidueField w) := { (K.toSubring.comap w.subtype).map (residue w) with
    inv_mem' := by
      rintro _ ⟨b, bound_iterated, rfl⟩
      by_cases z : residue w b = 0
      · exact ⟨0, K.zero_mem, by rw [z, inv_zero]; exact map_zero _⟩
      obtain ⟨u0, -, u⟩ := unit_mul_mem_iff.1 ((r_le_f_r b.2).antisymm (not_lt.1 (mt (kernel_map_equality_iff b).2 z)))
      exact ⟨⟨_, u⟩, K.inv_mem bound_iterated, eq_inv_of_mul_eq_one_left (by
        rw [← map_mul, ← map_one (residue w)]; exact congrArg _ (Subtype.ext (inv_mul_cancel₀ u0)))⟩ }
  have alpha_mul_w_zero : a ∈ w := sub_sub_cancel (x ^ p) a ▸ sub_mem (pow_mem hx p) (image_membership_equiv a2)
  have e : residue w ⟨x, hx⟩ ^ p = residue w ⟨a, alpha_mul_w_zero⟩ := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, kernel_map_equality_iff]; exact a2
  have m := minpoly.eq_of_irreducible_of_monic (A := F) (x := residue w ⟨x, hx⟩) (X_pow_sub_C_irreducible_of_prime hp
    (a := ⟨_, ⟨a, alpha_mul_w_zero⟩, a1, rfl⟩) fun ⟨_, b, bound_iterated, rfl⟩ z => (a3 b bound_iterated).not_gt ((kernel_map_equality_iff (⟨x, hx⟩ - b)).1 (by
      rw [map_sub, sub_eq_zero]; exact frobenius_inj _ p (e.trans (congrArg Subtype.val z).symm))))
    (by simp only [map_sub, aeval_X_pow, aeval_C, sub_eq_zero]; exact e) (monic_X_pow_sub_C _ hp.ne_zero)
  have li := linearIndependent_pow (K := F) (residue w ⟨x, hx⟩)
  rw [← m, natDegree_X_pow_sub_C] at li
  refine fun i hi => (kernel_map_equality_iff ⟨_, (c1 i).2⟩).1 (congrArg Subtype.val (Fintype.linearIndependent_iff.1 li
    (fun i => ⟨_, ⟨c i, (c1 i).2⟩, (c1 i).1, rfl⟩) ?_ ⟨i, hi⟩))
  refine .trans ?_ ((kernel_map_equality_iff (∑ i : Fin p, ⟨c i, (c1 i).2⟩ * (⟨x, hx⟩ : w) ^ i.1)).2 (by simpa [submatrix_2, sum_range] using c2))
  simp only [map_sum, map_mul, map_pow]
  rfl

theorem main_conclusion_under_induction {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ w) {a : Ω} (a2 : w.valuation (x ^ p - a) < 1) {c}
    (c1 : LT_condition_structure K w c) (n : ℕ) : w.valuation (submatrix_2 c x n ^ p - submatrix_2 (c · ^ p) a n) < 1 := by
  have := Fact.mk hp
  have := residue_zero_iff_valuation_lt_one_etale_ring_hom hp h
  have alpha_mul_w_zero : a ∈ w := sub_sub_cancel (x ^ p) a ▸ sub_mem (pow_mem hx p) (image_membership_equiv a2)
  have e := (kernel_map_equality_iff ((⟨x, hx⟩ : w) ^ p - ⟨a, alpha_mul_w_zero⟩)).2 a2
  rw [map_sub, map_pow, sub_eq_zero] at e
  have := (kernel_map_equality_iff ((∑ i ∈ range n, ⟨c i, (c1 i).2⟩ * (⟨x, hx⟩ : w) ^ i) ^ p -
      ∑ i ∈ range n, (⟨c i, (c1 i).2⟩ : w) ^ p * (⟨a, alpha_mul_w_zero⟩ : w) ^ i)).1 (by
    simp only [map_sub, map_pow, map_sum, map_mul, sum_pow_char, mul_pow, ← e, ← pow_mul, mul_comm p, sub_self])
  simpa [submatrix_2] using this

theorem p_adic_norm_of_coprime_nat {p i : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (d : ¬ p ∣ i) : w.valuation i = 1 := by
  have := residue_zero_iff_valuation_lt_one_etale_ring_hom hp h
  exact by_contra fun n => d ((CharP.cast_eq_zero_iff _ p i).1 ((map_natCast (IsLocalRing.residue w) i).symm.trans
    ((kernel_map_equality_iff (w := w) i).2 (unit_p_adic_valuation_lt_one (natCast_mem w i) n))))

theorem auxiliary_schwarz_lemma {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (hy : y ∈ w) (n : ℕ) : n ≤ p + p → ∀ c, LT_condition_structure K w c →
    (∃ i < n, w.valuation (c i) = 1) → w.valuation (submatrix_2 c y n) < 1 → (∃ n c, LT_condition_structure K w c ∧ w.valuation (submatrix_2 c y (n + 1)) < 1 ∧
      w.valuation (submatrix_2 (fun i => c (i + 1) * (i + 1 : ℕ)) y n) = 1) ∨ ∃ a ∈ K, w.valuation (y ^ p - a) < 1 := by
  induction n with
  | zero => exact fun _ _ _ ⟨_, a, _⟩ => absurd a (by omega)
  | succ n ih =>
    rintro l c c1 ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ abs_le_one_cases
    refine or_iff_not_imp_left.2 fun H => by_contra fun H' => ?_
    have k : ∀ i < n + 1, i ≠ 0 → i ≠ p → w.valuation (c i) < 1 := fun i a b b' => unit_p_adic_valuation_lt_one (c1 i).2 fun e => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b
      refine (ih (by omega) _ c1.shift_deriv ⟨i, by omega, ?_⟩ (unit_p_adic_valuation_lt_one (c1.shift_deriv.lift_zero_mem hy n) fun e => H ⟨n, c, c1, abs_le_one_cases, e⟩)).elim H H'
      rw [map_mul, e, p_adic_norm_of_coprime_nat hp h fun d => b' (Nat.eq_of_dvd_of_lt_two_mul b d (by omega)), mul_one]
    have s : ∀ t ⊆ range (n + 1), (∀ i < n + 1, i ∉ t → w.valuation (c i) < 1) → w.valuation (∑ i ∈ t, c i * y ^ i) < 1 :=
      fun t a b => by
        rw [eq_sub_of_add_eq' (sum_sdiff (f := fun i => c i * y ^ i) a)]
        exact w.valuation.map_sub_lt abs_le_one_cases (w.valuation.map_sum_lt one_ne_zero fun i e =>
          small (b i (mem_range.1 (mem_sdiff.1 e).1) (mem_sdiff.1 e).2) (pow_mem hy i))
    by_cases u : p < n + 1 ∧ w.valuation (c p) = 1
    · have := s {0, p} (by simp [insert_subset_iff, u.1]) fun i a b => k i a (fun e => b (by simp [e])) fun e => b (by simp [e])
      obtain ⟨u0, -, u⟩ := unit_mul_mem_iff.1 u.2
      refine H' ⟨-c 0 / c p, div_mem (neg_mem (c1 0).1) (c1 p).1, .trans_eq' (small this u) (congrArg _ ?_)⟩
      rw [sum_pair hp.ne_zero.symm]
      field_simp
      ring
    have k' : ∀ i < n + 1, i ≠ 0 → w.valuation (c i) < 1 := fun i a b =>
      (eq_or_ne i p).elim (fun e => unit_p_adic_valuation_lt_one (c1 i).2 fun z => u (e ▸ ⟨a, z⟩)) (k i a b)
    have := s {0} (by simp) fun i a b => k' i a (mt mem_singleton.2 b)
    exact ((eq_or_ne j 0).elim (fun e => by simpa [e] using this) (k' j delta_x_expansion_sum)).ne delta_eq_difference

theorem lead (h : valuation_subring K w π) (hx : w.valuation x < 1) (e : w.valuation π = w.valuation x ^ n) :
    (∀ a ∈ K, ∀ b ∈ K, ∀ i < n, ∀ j < n, a ≠ 0 → w.valuation (a * x ^ i) = w.valuation (b * x ^ j) → i = j) ∧
    ∀ c : ℕ → Ω, (∀ i, c i ∈ K) → ∀ i < n, c i ≠ 0 → ∃ j < n, c j ≠ 0 ∧ w.valuation (c i * x ^ i) ≤ w.valuation (c j * x ^ j) ∧
      w.valuation (submatrix_2 c x n - c j * x ^ j) < w.valuation (c j * x ^ j) := by
  have x0 : ∀ i < n, 0 < w.valuation x := fun i a => zero_lt_iff.2 fun z => h.2.1 (by
    rwa [z, zero_pow (by omega), map_eq_zero] at e)
  have kappa_injective : ∀ a ∈ K, ∀ b ∈ K, ∀ i j, i < j → j < n → b ≠ 0 → w.valuation (a * x ^ i) ≠ w.valuation (b * x ^ j) :=
    fun a a1 b bound_iterated i j l l' index_three z => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt l
      rw [add_assoc, pow_add, mul_left_comm, mul_comm a, map_mul, map_mul, map_pow, mul_right_inj' (pow_pos (x0 _ l') i).ne',
        mul_comm b, map_mul, ← div_eq_iff (by simpa using index_three), ← map_div₀, map_pow] at z
      have := h.2.2.2.1 _ (div_mem a1 bound_iterated) (z ▸ pow_lt_one₀ zero_le hx (by omega))
      rw [z, e] at this
      exact this.not_gt (pow_lt_pow_right_of_lt_one₀ (x0 _ l') hx (by omega))
  have k : ∀ a ∈ K, ∀ b ∈ K, ∀ i < n, ∀ j < n, a ≠ 0 → w.valuation (a * x ^ i) = w.valuation (b * x ^ j) → i = j :=
    fun a a1 b bound_iterated i i_two_ge_one j delta_x_expansion_sum a0 z => (lt_trichotomy i j).elim (fun l => absurd z (kappa_injective a a1 b bound_iterated i j l delta_x_expansion_sum fun index_three => by
      simp [index_three, a0, (x0 i i_two_ge_one).ne'] at z)) fun l => l.elim id fun l => absurd z.symm (kappa_injective b bound_iterated a a1 j i l i_two_ge_one a0)
  refine ⟨k, fun c c1 i i_two_ge_one c0 => ?_⟩
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := exists_max_image (range n) (fun i => w.valuation (c i * x ^ i)) ⟨i, mem_range.2 i_two_ge_one⟩
  have p0 : w.valuation (c j * x ^ j) ≠ 0 := fun z => by simpa [z, c0, (x0 i i_two_ge_one).ne'] using delta_eq_difference i (mem_range.2 i_two_ge_one)
  have ring_int_embedding : c j ≠ 0 := fun z => p0 (by simp [z])
  refine ⟨j, mem_range.1 delta_x_expansion_sum, ring_int_embedding, delta_eq_difference i (mem_range.2 i_two_ge_one), ?_⟩
  rw [submatrix_2, ← sum_erase_eq_sub delta_x_expansion_sum]
  exact w.valuation.map_sum_lt p0 fun l a => (delta_eq_difference l (mem_of_mem_erase a)).lt_of_ne fun z =>
    (mem_erase.1 a).1 (k _ (c1 j) _ (c1 l) j (mem_range.1 delta_x_expansion_sum) l (mem_range.1 (mem_of_mem_erase a)) ring_int_embedding z.symm).symm

theorem valuation_bound_by_truncated_sum (hx : w.valuation x = 1) (I : ∀ c, LT_condition_structure K w c → w.valuation (submatrix_2 c x n) < 1 → ∀ i < n, w.valuation (c i) < 1)
    (c : ℕ → Ω) (c1 : ∀ i, c i ∈ K) (i : ℕ) (hi : i < n) : w.valuation (c i * x ^ i) ≤ w.valuation (submatrix_2 c x n) := by
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := exists_max_image (range n) (fun i => w.valuation (c i)) ⟨i, mem_range.2 hi⟩
  rw [map_mul, map_pow, hx, one_pow, mul_one]
  refine (delta_eq_difference i (mem_range.2 hi)).trans (not_lt.1 fun H => ?_)
  have ring_int_embedding := zero_le.trans_lt H
  refine (I (fun i => if i < n then c i / c j else 0) (fun i => ⟨ite_mem.2 ⟨fun _ => div_mem (c1 i) (c1 j), fun _ => zero_mem _⟩,
    ite_mem.2 ⟨fun a => dvd_map (delta_eq_difference i (mem_range.2 a)), fun _ => zero_mem _⟩⟩) ?_ j (mem_range.1 delta_x_expansion_sum)).ne ?_
  · rw [submatrix_2, sum_congr rfl fun i a => by rw [if_pos (mem_range.1 a), div_mul_eq_mul_div], ← sum_div, map_div₀, div_lt_one₀ ring_int_embedding]
    exact H
  · rw [if_pos (mem_range.1 delta_x_expansion_sum), map_div₀, div_self ring_int_embedding.ne']

theorem approximation_and_power_close_to_K (hp : (n + 1).Prime) (d : filtered_ring_structure_witt_verschiebung_filtration K L (n + 1 + 1)) (h : valuation_subring K w π) (boolean_component_weight : w.valuation (n + 1 : ℕ) < 1) (hx : x ∈ L ∧ x ∈ w)
    {a : Ω} (a1 : a ∈ K) (a2 : w.valuation (x ^ (n + 1) - a) < 1) (a3 : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) :
    (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧ ∀ y ∈ L, y ∈ w →
      (∃ a ∈ K, w.valuation (y ^ (n + 1) - a) < 1) ∧ ∃ c, LT_condition_structure K w c ∧ w.valuation (y - submatrix_2 c x (n + 1)) < 1 := by
  have I := fun c => coefficients_small_mod_p (c := c) hp boolean_component_weight hx.2 a1 a2 a3
  have alpha_mul_w_zero : a ∈ w := sub_sub_cancel (x ^ (n + 1)) a ▸ sub_mem (pow_mem hx.2 _) (image_membership_equiv a2)
  have k : ∀ y ∈ L, y ∈ w → ∃ c c', LT_condition_structure K w c ∧ LT_condition_structure K w c' ∧ w.valuation (submatrix_2 c' x (n + 1)) = 1 ∧
      submatrix_2 c x (n + 1) = submatrix_2 c' x (n + 1) * y := fun y b b' => by
    obtain ⟨c, c', c1, c2, ⟨i, abs_le_one_cases, main_result_step_three⟩, e⟩ := iterate_R_ge_two d w hx.1 (neg_mem b) (show _ < n + 1 + (n + 1) by have := hp.one_lt; omega)
    rw [mul_neg, neg_neg] at e
    exact ⟨c, c', c1, c2, by_contra fun z => main_result_step_three.elim (I c c1 (e ▸ small (unit_p_adic_valuation_lt_one (c2.lift_zero_mem hx.2 _) z) b') i abs_le_one_cases).ne
      (I c' c2 (unit_p_adic_valuation_lt_one (c2.lift_zero_mem hx.2 _) z) i abs_le_one_cases).ne, e⟩
  let S : Ω → Prop := fun y => ∃ c, LT_condition_structure K w c ∧ w.valuation (y - submatrix_2 c x (n + 1)) < 1
  have s1 : ∀ b ∈ K, b ∈ w → ∀ y, S y → S (b * y) := fun b bound_iterated k_leq_R_bound y ⟨c, c1, c2⟩ => ⟨fun i => b * c i, fun i =>
    ⟨mul_mem bound_iterated (c1 i).1, mul_mem k_leq_R_bound (c1 i).2⟩, by simpa only [submatrix_2, mul_comm _ b, mul_sub, mul_sum, mul_assoc] using small c2 k_leq_R_bound⟩
  have s2 : ∀ y, S y → S (x * y) := fun y ⟨c, c1, c2⟩ => ⟨fun i => i.casesOn (c n * a) c, fun i => i.casesOn
    ⟨mul_mem (c1 n).1 a1, mul_mem (c1 n).2 alpha_mul_w_zero⟩ c1, .trans_eq' (w.valuation.map_add_lt (small c2 hx.2) (small a2 (c1 n).2))
      (congrArg _ (by
        rw [submatrix_2, submatrix_2, sum_range_succ fun i => c i * x ^ i, sum_range_succ']
        simp only [pow_succ, ← mul_assoc, ← sum_mul, Nat.rec_zero]
        ring))⟩
  have cancellation_mod_three : ∀ c, LT_condition_structure K w c → ∀ y, S y → S (submatrix_2 c x (n + 1) * y) := fun c c1 y s => by
    rw [sum_mul]
    refine sum_induction _ S (fun y z ⟨c, c1, c2⟩ ⟨c', abs_le_one_cases, main_result_step_three⟩ => ⟨c + c', fun i => ⟨add_mem (c1 i).1 (abs_le_one_cases i).1,
      add_mem (c1 i).2 (abs_le_one_cases i).2⟩, ?_⟩) ⟨0, fun _ => ⟨zero_mem _, zero_mem _⟩, by simp [submatrix_2]⟩ fun i _ => ?_
    · simpa only [submatrix_2, Pi.add_apply, add_mul, sum_add_distrib, add_sub_add_comm] using w.valuation.map_add_lt c2 main_result_step_three
    · rw [mul_assoc]
      exact s1 _ (c1 i).1 (c1 i).2 _ (i.rec (by simpa) fun i ih => by rw [pow_succ', mul_assoc]; exact s2 _ ih)
  refine ⟨fun y b b' => ?_, fun y b b' => ?_⟩
  · obtain ⟨c, c', c1, c2, abs_le_one_cases, e⟩ := k y b (image_membership_equiv b')
    have v : w.valuation (submatrix_2 c x (n + 1)) = w.valuation y := by rw [e, map_mul, abs_le_one_cases, one_mul]
    exact v ▸ w.valuation.map_sum_le fun i hi => (map_mul _ _ _).trans_le ((mul_le_of_le_one_right' (r_le_f_r (pow_mem hx.2 i))).trans
      (h.2.2.2.1 _ (c1 i).1 (I c c1 (v ▸ b') i (mem_range.1 hi))))
  obtain ⟨c, c', c1, c2, abs_le_one_cases, e⟩ := k y b b'
  have f1 := main_conclusion_under_induction hp boolean_component_weight hx.2 a2 c1 (n + 1)
  have f2 := main_conclusion_under_induction hp boolean_component_weight hx.2 a2 c2 (n + 1)
  have m : ∀ {c}, LT_condition_structure K w c → submatrix_2 (c · ^ (n + 1)) a (n + 1) ∈ K := fun c1 => sum_mem fun i _ => mul_mem (pow_mem (c1 i).1 _) (pow_mem a1 i)
  obtain ⟨u0, -, u⟩ := unit_mul_mem_iff.1 (Z_satisfies_relation (by rw [map_pow, abs_le_one_cases, one_pow]) (w.valuation.map_sub_swap _ _ ▸ f2))
  obtain ⟨c'', d1, d2⟩ := s1 _ (inv_mem (m c2)) u _ (n.rec (motive := fun j => S (submatrix_2 c' x (n + 1) ^ j * submatrix_2 c x (n + 1)))
    ⟨c, c1, by simp⟩ fun j ih => by rw [pow_succ', mul_assoc]; exact cancellation_mod_three _ c2 _ ih)
  rw [e] at f1 d2
  refine ⟨⟨_, div_mem (m c1) (m c2), .trans_eq' (small (w.valuation.map_sub_lt f1 (small f2 (pow_mem b' (n + 1)))) u) (congrArg _ ?_)⟩,
    c'', d1, .trans_eq' (w.valuation.map_sub_lt d2 (small (small f2 u) b')) (congrArg _ ?_)⟩ <;> field_simp <;> ring

theorem derivation_extension_existence_derivations_and_valuations [CharZero Ω] {r : ℕ} (hp : (n + 1).Prime) (d : filtered_ring_structure_witt_verschiebung_filtration K L (n + 1 + 1)) (h : valuation_subring K w π) (boolean_component_weight : w.valuation (n + 1 : ℕ) < 1)
    (H : ∀ x ∈ L, x ∈ w → ∀ a ∈ K, w.valuation (x ^ (n + 1) - a) < 1 → ∃ b ∈ K, w.valuation (x - b) < 1) (D : Fin r → Derivation ℤ Ω Ω)
    (h1 : ∀ i, D i π = 0 ∧ ∀ a ∈ K, a ∈ w → D i a ∈ w) {C : ℕ} (h2 : ∀ i, ∀ y ∈ L, y ∈ w → π ^ C * D i y ∈ w) :
    ∃ x, ∃ q ∈ w, w.valuation (n + 1 : ℕ) < w.valuation q ∧ (∀ i, q * D i x ∈ w) ∧ ∀ y ∈ L, y ∈ w → ∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w := by
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, e, e1, e2⟩ := equiv_extension_preserves_injectivity d h
  have p1 := hp.one_lt
  have x0 : x ≠ 0 := fun z => h.2.1 (by simpa [z] using n0_times_c0_cubed_bound π (d.1 h.1) h.2.2.1)
  have v0 := w.valuation.pos_iff.2 x0
  have scaled_card_term := image_membership_equiv c0_prime_bound
  have st : ∀ y ∈ L, y ∈ w → ∃ z ∈ L, z ∈ w ∧ ∃ u ∈ w, ∀ i, D i y - u * (z * D i x + x * D i z) ∈ w := fun y a b => by
    obtain ⟨c, c1, c2, abs_le_one_cases⟩ := exists_nonunit_linear_relation d w (y ^ ·) (pow_mem a) (Nat.lt_succ_self _)
    obtain ⟨m, c, c1, c2, abs_le_one_cases⟩ := (auxiliary_schwarz_lemma hp boolean_component_weight b _ (by omega) c c1 c2 (by simp [submatrix_2, abs_le_one_cases])).elim id fun ⟨a', a1, a2⟩ =>
      (H y a b a' a1 a2).elim fun c c' => ⟨1, fun i => i.casesOn (-c) fun _ => 1, fun i => i.casesOn ⟨neg_mem c'.1, neg_mem
        (sub_sub_cancel y c ▸ sub_mem b (image_membership_equiv c'.2))⟩ fun _ => ⟨one_mem _, one_mem _⟩, by
          simpa [submatrix_2, sum_range_succ, neg_add_eq_sub] using c'.2, by simp [submatrix_2]⟩
    have m1 : submatrix_2 c y (m + 1) ∈ L := sum_mem fun i _ => mul_mem (d.1 (c1 i).1) (pow_mem a i)
    obtain ⟨u0, -, u⟩ := unit_mul_mem_iff.1 abs_le_one_cases
    refine ⟨_, div_mem m1 x1, dvd_map (n0_times_c0_cubed_bound _ m1 c2), _, u, fun i => ?_⟩
    rw [← smul_eq_mul _ (D i x), ← smul_eq_mul x, ← Derivation.leibniz, div_mul_cancel₀ _ x0, derivation_of_polynomial_sum, mul_add,
      inv_mul_cancel_left₀ u0, sub_add_cancel_right]
    exact neg_mem (mul_mem u (sum_mem fun j _ => mul_mem ((h1 i).2 _ (c1 j).1 (c1 j).2) (pow_mem b j)))
  have lin : ∀ y ∈ L, y ∈ w → ∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w := by
    have k : ∀ M, ∀ y ∈ L, y ∈ w → ∃ z ∈ L, z ∈ w ∧ ∃ c ∈ w, ∃ u ∈ w, ∀ i, D i y - c * D i x - u * (x ^ M * D i z) ∈ w := fun M y a b =>
      M.rec ⟨y, a, b, 0, zero_mem _, 1, one_mem _, by simp⟩ fun M ⟨z, integer_matrix_one, total_scale, c, c1, u, u1, ih⟩ => by
        obtain ⟨z', power_p_minus_one_in_closure, four_vector_interleave, u', double_submodule_via_product, f⟩ := st z integer_matrix_one total_scale
        refine ⟨z', power_p_minus_one_in_closure, four_vector_interleave, _, add_mem c1 (mul_mem (mul_mem u1 (pow_mem scaled_card_term M)) (mul_mem double_submodule_via_product four_vector_interleave)), _, mul_mem u1 double_submodule_via_product, fun i => ?_⟩
        convert add_mem (ih i) (mul_mem (mul_mem u1 (pow_mem scaled_card_term M)) (f i)) using 1
        rw [pow_succ]
        ring
    intro y a b
    obtain ⟨z, integer_matrix_one, total_scale, c, c1, u, u1, f⟩ := k (e * C) y a b
    refine ⟨c, c1, fun i => ?_⟩
    have : x ^ (e * C) * D i z ∈ w := (w.valuation_le_one_iff _).1 (le_of_eq_of_le (by
      simp only [map_mul, map_pow, e2, pow_mul]) (r_le_f_r (h2 i z integer_matrix_one total_scale)))
    simpa only [sub_add_cancel] using add_mem (f i) (mul_mem u1 this)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 from fun z => h.2.2.1.ne (by rw [e2, z, pow_zero]))
  replace e2 : w.valuation π = w.valuation x ^ (e + 1) := e2
  have matrix_to_pair_linear_map := div_mem (pow_mem x1 (e + 1)) (d.1 h.1)
  have valuation_power_set_bound : x ^ (e + 1) / π ∈ w := dvd_map (by rw [map_pow, e2])
  have ev := (mul_div_cancel₀ (x ^ (e + 1)) h.2.1).symm
  by_cases t : n + 1 ∣ e + 1
  · obtain rfl : e = n := Nat.succ_injective (Nat.eq_of_dvd_of_lt_two_mul e.succ_ne_zero t (by omega))
    obtain ⟨l1, choice_q_H_pi_bound⟩ := lead h c0_prime_bound e2
    have f1 : ∀ y ∈ L, y ∈ w → ∃ b, (b ∈ K ∧ b ∈ w) ∧ w.valuation (y - b) < 1 := fun y a b => by
      by_cases u : w.valuation y = 1
      swap
      · exact ⟨0, ⟨zero_mem _, zero_mem _⟩, (sub_zero y).symm ▸ unit_p_adic_valuation_lt_one b u⟩
      obtain ⟨c, c', c1, c2, ⟨i, abs_le_one_cases, main_result_step_three⟩, f⟩ := iterate_R_ge_two d w x1 (neg_mem a) (show _ < e + 1 + (e + 1) by omega)
      rw [mul_neg, neg_neg] at f
      have v : w.valuation (submatrix_2 c x (e + 1)) = w.valuation (submatrix_2 c' x (e + 1)) := by rw [f, map_mul, u, mul_one]
      have nz : ∀ {c}, LT_condition_structure K w c → (w.valuation (submatrix_2 c x (e + 1)) ≠ 0 ↔ ∃ i < e + 1, c i ≠ 0) := fun {c} c1 =>
        ⟨fun z => by_contra fun z' => z (by
          rw [submatrix_2, sum_eq_zero fun i a => by rw [not_not.1 fun b => z' ⟨i, mem_range.1 a, b⟩, zero_mul], map_zero]),
          fun ⟨i, a, b⟩ => (choice_q_H_pi_bound c (c1 · |>.1) i a b).elim fun j g => by
            rw [w.valuation.map_eq_of_sub_lt g.2.2.2]; exact (zero_le.trans_lt g.2.2.2).ne'⟩
      have n1 : w.valuation (submatrix_2 c x (e + 1)) ≠ 0 := main_result_step_three.elim (fun z => (nz c1).2 ⟨i, abs_le_one_cases, (unit_mul_mem_iff.1 z).1⟩)
        fun z => v ▸ (nz c2).2 ⟨i, abs_le_one_cases, (unit_mul_mem_iff.1 z).1⟩
      obtain ⟨_, g1, g2⟩ := (nz c1).1 n1
      obtain ⟨_, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := (nz c2).1 (v ▸ n1)
      obtain ⟨j, delta_x_expansion_sum, ring_int_embedding, -, delta_eq_difference⟩ := choice_q_H_pi_bound c (c1 · |>.1) _ g1 g2
      obtain ⟨k, matrix_right_inverse, kappa_injective, -, matrix_left_inverse⟩ := choice_q_H_pi_bound c' (c2 · |>.1) _ eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result
      rw [w.valuation.map_eq_of_sub_lt delta_eq_difference, w.valuation.map_eq_of_sub_lt matrix_left_inverse] at v
      obtain rfl := l1 _ (c1 j).1 _ (c2 k).1 j delta_x_expansion_sum k matrix_right_inverse ring_int_embedding v
      have g := w.valuation.map_sub_lt (delta_eq_difference.trans_eq v) (show w.valuation ((submatrix_2 c' x (e + 1) - c' j * x ^ j) * y) < _ by
        rwa [map_mul, u, mul_one])
      rw [← div_lt_one₀ (zero_le.trans_lt matrix_left_inverse), ← map_div₀, f, show (submatrix_2 c' x (e + 1) * y - c j * x ^ j -
        (submatrix_2 c' x (e + 1) - c' j * x ^ j) * y) / (c' j * x ^ j) = y - c j / c' j by field_simp; ring] at g
      exact ⟨_, ⟨div_mem (c1 j).1 (c2 j).1, sub_sub_cancel y (c j / c' j) ▸ sub_mem b (image_membership_equiv g)⟩, g⟩
    obtain ⟨c, c1, c2⟩ := unique_power_series_lift (n := e) d.1 h ⟨x1, scaled_card_term⟩ D h1 h2 (fun y a b => by
      rw [e2]
      induction e + 1 generalizing y with
      | zero => exact ⟨0, fun _ => ⟨zero_mem _, zero_mem _⟩, by simpa [submatrix_2] using b⟩
      | succ M ih =>
        obtain ⟨c, c1, c2⟩ := f1 y a b
        obtain ⟨c', abs_le_one_cases, main_result_step_three⟩ := ih _ (div_mem (sub_mem a (d.1 c1.1)) x1) (dvd_map (n0_times_c0_cubed_bound _ (sub_mem a (d.1 c1.1)) c2))
        refine ⟨fun i => i.casesOn c c', fun i => i.casesOn c1 abs_le_one_cases, le_of_eq_of_le ?_ ((mul_le_mul_left main_result_step_three _).trans_eq (pow_succ _ _).symm)⟩
        rw [← map_mul, sub_mul, div_mul_cancel₀ _ x0, submatrix_2, sum_range_succ', sum_mul]
        simp [pow_succ, mul_assoc, sub_sub, add_comm]) _ matrix_to_pair_linear_map valuation_power_set_bound
    refine ⟨x, _, dvd_map (n0_times_c0_cubed_bound _ (natCast_mem L _) boolean_component_weight), ?_, fun i => (w.valuation_le_one_iff _).1 ?_, lin⟩
    · rw [map_div₀, lt_div_iff₀ v0]
      exact mul_lt_of_lt_one_right (w.valuation.pos_iff.2 (Nat.cast_ne_zero.2 e.succ_ne_zero)) c0_prime_bound
    have := bound h.1 (h1 i).1 ev c1 (c2 i) fun c a => by
      by_cases z : c e = 0
      · simp [z]
      exact (choice_q_H_pi_bound c a e e.lt_succ_self z).elim fun j g => g.2.2.1.trans_eq (w.valuation.map_eq_of_sub_lt g.2.2.2).symm
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ v0, ← mul_le_mul_iff_left₀ (pow_pos v0 e), ← pow_succ', ← e2, ← map_pow,
      ← map_mul, mul_right_comm]
    exact this
  obtain ⟨c, c1, c2⟩ := lin _ matrix_to_pair_linear_map valuation_power_set_bound
  refine ⟨x, 1, one_mem _, by rwa [map_one], fun i => (w.valuation_le_one_iff _).1 ?_, lin⟩
  have b := congrArg (D i) ev
  simp only [Derivation.leibniz, Derivation.leibniz_pow, (h1 i).1, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at b
  have q : w.valuation (π / x ^ e) < 1 := by rwa [map_div₀, e2, map_pow, pow_succ, mul_div_cancel_left₀ _ (pow_pos v0 e).ne']
  have u1 : w.valuation ((e + 1 : ℕ) - π / x ^ e * c) = 1 := Z_satisfies_relation (p_adic_norm_of_coprime_nat hp boolean_component_weight t) (by
    rw [sub_sub_cancel_left, Valuation.map_neg]; exact small q c1)
  refine le_of_eq_of_le (b := w.valuation (((e + 1 : ℕ) - π / x ^ e * c) * D i x)) (by rw [map_mul, map_mul, u1, map_one])
    (le_of_eq_of_le (congrArg _ ?_) (small q (c2 i)).le)
  generalize D i (x ^ (e + 1) / π) = z at b ⊢
  field_simp
  linear_combination b

open Matrix in
theorem tau_difference_formula : nonarchimedean_approximation := by
  intro Ω _ _ K L w π p hp d h boolean_component_weight r D t H
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have lt : ∀ {a : w.ValueGroup} {P : Prop}, a < 1 → a ≤ 1 ∧ (a = 1 → P) := fun a => ⟨a.le, fun e => absurd e a.ne⟩
  obtain _ | r := r
  · exact lt (by rwa [det_isEmpty, mul_one])
  have h1 := fun i => And.intro (H i).1 (H i).2.2.2
  obtain ⟨C, h2⟩ : ∃ C : ℕ, ∀ i, ∀ y ∈ L, y ∈ w → π ^ C * D i y ∈ w := by
    choose C hC using fun i => bounded_on Ω K L w π _ d h (D i).toLinearMap.toAddMonoidHom (fun a _ b _ _ _ => by simp) (h1 i).2
    refine ⟨univ.sup C, fun i y a b => ?_⟩
    obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le' (le_sup (f := C) (mem_univ i))
    rw [e, pow_add, mul_assoc]
    exact mul_mem (pow_mem (image_membership_equiv h.2.2.1) j) (hC i y a b)
  by_cases I : ∀ x ∈ L, x ∈ w → ∀ a ∈ K, w.valuation (x ^ (n + 1) - a) < 1 → ∃ b ∈ K, w.valuation (x - b) < 1
  · obtain ⟨x, q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := derivation_extension_existence_derivations_and_valuations hp d h boolean_component_weight I D h1 h2
    obtain ⟨D', a, -, b⟩ := row_at_label D q_bracket_bound ev_negation_identity
    have := r_le_f_r (det_approximable (A := of fun i b => D' i (t b)) fun i j => b _ (four_arg_typed_product _ (H j).2.1 (H j).2.2.1) i)
    rw [a, map_mul] at this
    rw [map_mul]
    obtain z | z := (zero_le (a := w.valuation (of fun i b => D i (t b)).det)).eq_or_lt
    · exact lt (by rw [← z, mul_zero]; exact zero_lt_one)
    · exact lt ((mul_lt_mul_of_pos_right pm_identity z).trans_le this)
  push Not at I
  obtain ⟨x, x1, c0_prime_bound, a, a1, a2, a3⟩ := I
  obtain ⟨e1, e2⟩ := approximation_and_power_close_to_K hp d h boolean_component_weight ⟨x1, c0_prime_bound⟩ a1 a2 a3
  have ex := unique_power_series_lift d.1 h ⟨x1, c0_prime_bound⟩ D h1 h2 fun y a b => (e2 y a b).2.imp fun c g => ⟨g.1, e1 _ (sub_mem a (sum_mem fun i _ =>
    mul_mem (d.1 (g.1 i).1) (pow_mem x1 i))) g.2⟩
  have exp_to_GL : w.valuation x = 1 := (r_le_f_r c0_prime_bound).antisymm (sub_zero x ▸ a3 0 (zero_mem _))
  have one_point_to_k : ∀ i, (n + 1 : ℕ) * D i x ∈ w := fun i => by
    obtain ⟨c, c1, c2⟩ := ex _ (pow_mem x1 (n + 1)) (pow_mem c0_prime_bound _)
    have := bound (one_mem K) (D i).map_one_eq_zero (one_mul _).symm c1 (c2 i) fun c g =>
      valuation_bound_by_truncated_sum exp_to_GL (fun c => coefficients_small_mod_p hp boolean_component_weight c0_prime_bound a1 a2 a3) c g n n.lt_succ_self
    rwa [mul_right_comm, map_mul, map_pow, exp_to_GL, one_pow, mul_one, map_one, w.valuation_le_one_iff] at this
  have lin : ∀ y ∈ L, y ∈ w → ∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w := fun y a b => (ex y a b).elim fun c g => ⟨_, g.1.lift_zero_mem c0_prime_bound n, g.2⟩
  obtain ⟨D', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := row_at_label D (natCast_mem w _) one_point_to_k
  have block_matrix_assembly := fun i j => card_le_two_pow_T _ (lin _ (H j).2.1 (H j).2.2.1) i
  have dp : ∀ (D : Derivation ℤ Ω Ω) y, D π = 0 → D y = π * D (y / π) := fun D y z => by
    rw [← smul_eq_mul, ← add_zero (π • _), ← smul_zero (y / π), ← z, ← Derivation.leibniz, mul_div_cancel₀ _ h.2.1]
  refine ⟨bound_iterated t ▸ r_le_f_r (det_approximable block_matrix_assembly), fun e => ⟨⟨e1, fun y a b => (e2 y a b).1, by_contra fun z => ?_⟩,
    indep_2 hp boolean_component_weight D' t (fun i => ⟨(H i).2.1, (H i).2.2.1⟩) block_matrix_assembly (fun i y a b => ?_) (bound_iterated t ▸ e)⟩⟩
  · push Not at z
    obtain ⟨D'', c1, -, c2⟩ := row_at_label (x := π * x) D (dvd_map (e1 _ (natCast_mem L _) boolean_component_weight)) fun i => by
      rw [dp _ _ (H i).1, mul_div_cancel_left₀ _ h.2.1, ← mul_assoc, div_mul_cancel₀ _ h.2.1]; exact one_point_to_k i
    have := small h.2.2.1 (det_approximable (A := of fun i b => D'' i (t b)) fun i j => c2 _ (by
      obtain ⟨a, a1, a2⟩ := z j
      have m := sub_mem (H j).2.1 (d.1 a1)
      obtain ⟨c, g1, g2⟩ := lin _ (div_mem m (d.1 h.1)) (dvd_map (e1 _ m a2))
      refine ⟨c, g1, fun i => ?_⟩
      convert add_mem ((h1 i).2 a a1 (sub_sub_cancel (t j) a ▸ sub_mem (H j).2.2.1 (image_membership_equiv a2))) (mul_mem (image_membership_equiv h.2.2.1) (g2 i)) using 1
      rw [mul_sub, ← dp _ _ (H i).1, dp _ (π * x) (H i).1, mul_div_cancel_left₀ _ h.2.1, map_sub]
      ring) i)
    rw [c1, ← mul_assoc, mul_div_cancel₀ _ h.2.1] at this
    exact this.ne e
  · rw [dp _ y (k_leq_R_bound π (fun i => (H i).1) i)]
    exact small h.2.2.1 (card_le_two_pow_T _ (lin _ (div_mem a (d.1 h.1)) (dvd_map (e1 y a b))) i)

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
