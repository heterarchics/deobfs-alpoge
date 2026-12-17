module
public import Proofs.minkowski_lattice_height_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open Finset

theorem powerset_card_containing_element {n p : ℕ} (hp : 1 ≤ p) (i : Fin n) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun S => i ∈ S).card =
      (n - 1).choose (p - 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h_algebraic_indep : (univ : Finset (Fin n)) = insert i (univ.erase i) := (insert_erase (mem_univ i)).symm
  rw [h_algebraic_indep, powersetCard_succ_insert (notMem_erase i univ), filter_union]
  have h1 : ((powersetCard (q + 1) (univ.erase i)).filter fun S => i ∈ S) = ∅ := by
    refine filter_eq_empty_iff.mpr fun S hS hiS => ?_
    exact notMem_erase i univ ((mem_powersetCard.mp hS).1 hiS)
  have h2 : (((powersetCard q (univ.erase i)).image (insert i)).filter fun S => i ∈ S) =
      (powersetCard q (univ.erase i)).image (insert i) :=
    filter_true_of_mem fun S hS => by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hS
      exact mem_insert_self i A
  rw [h1, h2, empty_union, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  intro A hA B hB hAB
  have h_compat : i ∉ A := fun h => notMem_erase i univ ((mem_powersetCard.mp hA).1 h)
  have teichmuller_le_b : i ∉ B := fun h => notMem_erase i univ ((mem_powersetCard.mp hB).1 h)
  have := congrArg (fun S => S.erase i) hAB
  simpa [erase_insert h_compat, erase_insert teichmuller_le_b] using this

theorem sum_over_p_subsets_eq_sum_over_set {n p : ℕ} (φ : Fin n → ℝ) (S : s_subsets_of_fin_n n p) :
    ∑ a : Fin p, φ (index_to_s_subset n p (equiv_s_subsets_to_fin n p S) a) = ∑ x ∈ S.1, φ x := by
  classical
  have hS : index_to_s_subset n p (equiv_s_subsets_to_fin n p S) = S.1.orderEmbOfFin S.2 := by
    simp [index_to_s_subset]
  rw [hS]
  conv_rhs => rw [← image_orderEmbOfFin_univ S.1 S.2]
  rw [sum_image fun a _ b _ h => (S.1.orderEmbOfFin S.2).injective h]

theorem double_sum_p_subsets_eq_binomial_times_sum {n p : ℕ} (hp : 1 ≤ p) (φ : Fin n → ℝ) :
    ∑ I : Fin (n.choose p), ∑ a : Fin p, φ (index_to_s_subset n p I a) =
      ((n - 1).choose (p - 1) : ℝ) * ∑ i, φ i := by
  classical
  rw [← (equiv_s_subsets_to_fin n p).sum_comp]
  simp_rw [sum_over_p_subsets_eq_sum_over_set]
  rw [← sum_subtype (powersetCard p (univ : Finset (Fin n)))
    (fun S => by simp [mem_powersetCard]) (fun S => ∑ x ∈ S, φ x)]
  have : ∀ S : Finset (Fin n), ∑ x ∈ S, φ x = ∑ x, if x ∈ S then φ x else 0 := fun S => by
    rw [sum_ite_mem, univ_inter]
  simp_rw [this]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, powerset_card_containing_element hp i, nsmul_eq_mul]
  simp only [mem_univ, if_true]

theorem strict_mono_shift_bound {p : ℕ} (f : Fin p → ℕ) (hf : StrictMono f) (a : Fin p) :
    ∀ j (hj : a.val + j < p), f a + j ≤ f ⟨a.val + j, hj⟩
  | 0, _ => le_of_eq (by simp)
  | j + 1, hj => by
    have ih := strict_mono_shift_bound f hf a j (by omega)
    have : f ⟨a.val + j, by omega⟩ < f ⟨a.val + (j + 1), hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

theorem order_emb_of_fin_upper_bound {n p : ℕ} (J : Finset (Fin n)) (left_kernel_of_one_minus_eps : J.card = p) (a : Fin p) :
    (J.orderEmbOfFin left_kernel_of_one_minus_eps a : ℕ) + p ≤ n + a := by
  have hmono : StrictMono fun b : Fin p => (J.orderEmbOfFin left_kernel_of_one_minus_eps b : ℕ) :=
    fun b c hbc => (J.orderEmbOfFin left_kernel_of_one_minus_eps).strictMono hbc
  have hb : a.val + (p - 1 - a.val) < p := by have := a.isLt; omega
  have h := strict_mono_shift_bound _ hmono a (p - 1 - a.val) hb
  have hlt := (J.orderEmbOfFin left_kernel_of_one_minus_eps ⟨a.val + (p - 1 - a.val), hb⟩).isLt
  have := a.isLt
  omega

theorem monotone_product_inequality {n k p : ℕ} (hkp : k + p = n) (from_membership : 1 ≤ k) (hp : 1 ≤ p)
    (f : Fin n → ℝ) (rational_in_zmultiples_implies_zero : ∀ i, 0 ≤ f i) (hmono : Monotone f) (J : Finset (Fin n))
    (left_kernel_of_one_minus_eps : J.card = p) (third_component_4 : ∃ i ∈ J, i.val < k) :
    (∏ a : Fin p, f (J.orderEmbOfFin left_kernel_of_one_minus_eps a)) * f ⟨k, by omega⟩ ≤
      f ⟨k - 1, by omega⟩ * ∏ a : Fin p, f ⟨k + a.val, by have := a.isLt; omega⟩ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : f (J.orderEmbOfFin left_kernel_of_one_minus_eps 0) ≤ f ⟨k - 1, by omega⟩ := by
    apply hmono
    obtain ⟨i, h_not_mem, hik⟩ := third_component_4
    have hz : J.orderEmbOfFin left_kernel_of_one_minus_eps 0 = J.min' ⟨i, h_not_mem⟩ :=
      orderEmbOfFin_zero left_kernel_of_one_minus_eps (Nat.succ_pos q)
    rw [hz, Fin.le_iff_val_le_val]
    have := J.min'_le i h_not_mem
    rw [Fin.le_iff_val_le_val] at this
    simp only
    omega
  have hs : ∏ a : Fin q, f (J.orderEmbOfFin left_kernel_of_one_minus_eps a.succ) ≤
      ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by have := a.isLt; simp; omega⟩ := by
    refine Finset.prod_le_prod₀ (fun a _ => rational_in_zmultiples_implies_zero _) fun a _ => hmono ?_
    rw [Fin.le_iff_val_le_val]
    have := order_emb_of_fin_upper_bound J left_kernel_of_one_minus_eps a.succ
    simp only [Fin.val_succ] at this ⊢
    omega
  have hk : f ⟨k, by omega⟩ = f ⟨k + (0 : Fin (q + 1)).val, by simp; omega⟩ := by simp
  have hA : 0 ≤ ∏ a : Fin q, f (J.orderEmbOfFin left_kernel_of_one_minus_eps a.succ) := prod_nonneg fun a _ => rational_in_zmultiples_implies_zero _
  rw [← hk]
  calc f (J.orderEmbOfFin left_kernel_of_one_minus_eps 0) * (∏ a : Fin q, f (J.orderEmbOfFin left_kernel_of_one_minus_eps a.succ)) * f ⟨k, by omega⟩
      ≤ f ⟨k - 1, by omega⟩ * (∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) * f ⟨k, by omega⟩ := by
        gcongr
        · exact rational_in_zmultiples_implies_zero _
        · exact rational_in_zmultiples_implies_zero _
    _ = f ⟨k - 1, by omega⟩ * (f ⟨k, by omega⟩ * ∏ a : Fin q, f ⟨k + (a.succ : Fin (q + 1)).val, by
          have := a.isLt; simp; omega⟩) := by ring

theorem enumeration_injective_height_and_lattice_definitions (n s : ℕ) (I : Fin (n.choose s)) : Function.Injective (index_to_s_subset n s I) := by
  unfold index_to_s_subset
  exact (Finset.orderEmbOfFin _ _).injective

theorem binomial_ge_two {n k : ℕ} (hk : k < n) (from_membership : 1 ≤ k) : 2 ≤ n.choose (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, m + 1 - k = q + 1 := ⟨m - k, by omega⟩
  rw [hq, Nat.choose_succ_succ']
  have h1 := Nat.choose_pos (show q ≤ m by omega)
  have h2 := Nat.choose_pos (show q + 1 ≤ m by omega)
  omega

theorem binomial_times_factorial_le_factorial_height_and_lattice_definitions {n p : ℕ} (hp : p ≤ n) : n.choose p * p.factorial ≤ n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  calc n.choose p * p.factorial ≤ n.choose p * p.factorial * (n - p).factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ = n.factorial := h

theorem polynomial_bound_inequality_height_and_lattice_definitions (n d C₃ aux_param_fn : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) + n.factorial + n * aux_param_fn + C₃ + n * ((d : ℝ) + 1) * (n.factorial + n) ≤
      ((C₃ : ℝ) + aux_param_fn + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (C₃ : ℝ) + aux_param_fn + 1 := by have := (Nat.cast_nonneg C₃ : (0 : ℝ) ≤ _); have := (Nat.cast_nonneg aux_param_fn : (0 : ℝ) ≤ _); linarith
  have hb : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ _); linarith
  have rational_in_zmultiples_implies_zero : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) + 1 := by linarith
  set cc : ℝ := (C₃ : ℝ) + aux_param_fn + 1
  set tower_function_growth_tower_construction : ℝ := (d : ℝ) + 1
  set d_dx2 : ℝ := (n.factorial : ℝ) + 1
  set Q := cc * tower_function_growth_tower_construction * d_dx2
  have hcb : 1 ≤ cc * tower_function_growth_tower_construction := one_le_mul_of_one_le_of_one_le hc hb
  have hbf : 1 ≤ tower_function_growth_tower_construction * d_dx2 := one_le_mul_of_one_le_of_one_le hb hf
  have h_q_plus_one_bound : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hcb hf
  have one_minus_eps_commutes_with_ad : cc ≤ Q := by
    have : cc * 1 ≤ cc * (tower_function_growth_tower_construction * d_dx2) := mul_le_mul_of_nonneg_left hbf (by linarith)
    simp only [Q]; nlinarith
  have hQf : d_dx2 ≤ Q := by
    have : 1 * d_dx2 ≤ (cc * tower_function_growth_tower_construction) * d_dx2 := mul_le_mul_of_nonneg_right hcb (by linarith)
    simp only [Q]; linarith
  have h_tower_growth : tower_function_growth_tower_construction * d_dx2 ≤ Q := by
    have : 1 * (tower_function_growth_tower_construction * d_dx2) ≤ cc * (tower_function_growth_tower_construction * d_dx2) := mul_le_mul_of_nonneg_right hc (by linarith)
    simp only [Q]; nlinarith
  have hQb : tower_function_growth_tower_construction ≤ Q := by
    have : tower_function_growth_tower_construction * 1 ≤ tower_function_growth_tower_construction * d_dx2 := mul_le_mul_of_nonneg_left hf (by linarith)
    linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by linarith
  have a1 : (n : ℝ) * cc ≤ n * Q := mul_le_mul_of_nonneg_left one_minus_eps_commutes_with_ad quadratic_form_real_part_nonnegativity
  have a2 : (n : ℝ) * (tower_function_growth_tower_construction * d_dx2) ≤ n * Q := mul_le_mul_of_nonneg_left h_tower_growth quadratic_form_real_part_nonnegativity
  have a3 : (n : ℝ) ^ 2 * tower_function_growth_tower_construction ≤ n ^ 2 * Q := mul_le_mul_of_nonneg_left hQb (by positivity)
  have a_le_t_minus_invR_times_J_with_Q : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q := mul_le_mul_of_nonneg_left h_q_plus_one_bound (by linarith)
  have ackermann_bound_by_A : (C₃ : ℝ) ≤ n * C₃ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn'
  have iterate_ack_four_le_ack_six : (n : ℝ) * tower_function_growth_tower_construction * (n.factorial + n) = n * (tower_function_growth_tower_construction * d_dx2) - n * tower_function_growth_tower_construction + n ^ 2 * tower_function_growth_tower_construction := by
    simp only [d_dx2]; ring
  have a7 : (0 : ℝ) ≤ n * tower_function_growth_tower_construction := by positivity
  have iterated_ackermann_bound_galois_descent_iterated_bounds : cc * (n + 2) ^ 2 * tower_function_growth_tower_construction * d_dx2 = Q * (n ^ 2 + 4 * n + 4) := by simp only [Q]; ring
  rw [iterated_ackermann_bound_galois_descent_iterated_bounds]
  nlinarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
