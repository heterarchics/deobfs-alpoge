module
public import Proofs.number_field_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.dual_extension_main_theorem
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem membership_monotone_in_gamma_weight_le_submodule_membership_properties {Q : computable_with_exp_bound K dep} {γ γ' : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show dual_vector_sum_formula p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem membership_monotone_in_multiples {c m m' : ℕ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m' * c : ℕ) : ℝ) :=
  membership_monotone_in_gamma_weight_le_submodule_membership_properties hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem membership_product_additive {c m m' : ℕ} {Q R : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m * c : ℕ) : ℝ))
    (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m' * c : ℕ) : ℝ)) : Q * R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  membership_monotone_in_gamma_weight_le_submodule_membership_properties (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR) (le_of_eq (by push_cast; ring))

theorem membership_power_multiplicative {c m : ℕ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m * c : ℕ) : ℝ)) (N : ℕ) :
    Q ^ N ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((N * m * c : ℕ) : ℝ) :=
  membership_monotone_in_gamma_weight_le_submodule_membership_properties (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hQ N) (le_of_eq (by push_cast; ring))

theorem membership_finset_product {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → computable_with_exp_bound K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
      simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
    simpa using h1
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact membership_product_additive (hf i (mem_insert_self i s)) (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end bounded_height_framework.V.number_field_p_adic_transfer.dual_extension_main_theorem

namespace bounded_height_framework.V.number_field_p_adic_transfer
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial Finset bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer.dual_extension_main_theorem

theorem blowup_square_main_step : submodule_product_growth := by
  intro d a c G
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + G i + d * G i)) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg cubic_diophantine_bound_for_helper_fn F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + G i + d * G i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : witt_mv_polynomial K n ι, y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → witt_mv_polynomial K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a := ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have sum_erase_bound : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i => by
    calc ∑ _i' ∈ univ.erase i, G i * 1 ≤ ∑ _i' : Fin d, G i * 1 := sum_le_sum_of_subset (erase_subset _ _)
      _ = d * G i := by simp
  have prod_pow_in_set : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    membership_finset_product _ (fun i' => w i' ^ G i) (fun _ => G i * 1)
      fun i' _ => membership_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn i').2.2.2.1) (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d), B j' i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact membership_monotone_in_multiples (membership_product_additive (membership_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn i).2.1) (a + G i)) (prod_pow_in_set i))
        (Nat.add_le_add (Nat.mul_one _).le (sum_erase_bound i))
    · exact membership_monotone_in_multiples (membership_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i => by
    rw [hS]; exact single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have bilinear_form_action_on_e_j : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have h_weight_le : ∀ j' : ℕ, F j' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := fun j' => by
    rw [hF, hS]
    exact membership_product_additive (u _ hg) (membership_finset_product univ _ _ fun i _ => hfac j' i)
  refine ⟨membership_monotone_in_multiples (h_weight_le _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + G j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ G j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have h_diag_eq_pow : B j j = h j ^ a := by rw [hB]; simp
  have h_bj_eq : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have h_b_stable : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have h_scaled_product_cont : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), h_diag_eq_pow, hR]; ring
  have h_f_succ_eq : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), h_bj_eq, hR, prod_congr rfl h_b_stable]; ring
  have h_prod_pow : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have h_aux_result_2 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact membership_monotone_in_multiples (membership_product_additive (u _ hg) (membership_finset_product _ _ _ fun i _ => hfac j i)) (by omega)
  have h_int_structure : W ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]; exact membership_monotone_in_multiples (prod_pow_in_set j) ((sum_erase_bound j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (membership_product_additive (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.1) (u _ (cubic_diophantine_bound_for_helper_fn j).1))
      (membership_product_additive (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.1) (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.2.1))
  have h_contradiction_2 : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have height_bound_witness : (∏ i, w i) ^ G j ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h_mem_t_3 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (cubic_diophantine_bound_for_helper_fn j).2.2.2.2.2))
  have h_mem_t_2 : R * h j ^ a ∈ T := by rw [← h_scaled_product_cont]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h_geom_sum := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h_f_succ_eq]; linear_combination (-(R * W)) * h_geom_sum
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h_mem_t_3 ?_) ?_
  ·
    have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have epsilon_bound_v2 := mem_range.1 hi
      exact membership_monotone_in_multiples (membership_product_additive (membership_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn j).2.1) i) (membership_power_multiplicative hxm _))
        (by omega)
    exact membership_monotone_in_multiples (membership_product_additive (membership_product_additive h_aux_result_2 h_int_structure) hsum) (by omega)
  ·
    rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) * ((N.choose m : ℕ) : witt_mv_polynomial K n ι)) =
      N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      membership_product_additive (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.1) (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul h_mem_t_2 ?_
      exact membership_monotone_in_multiples (membership_product_additive (membership_product_additive (membership_product_additive h_int_structure
        (membership_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.1) _)) (membership_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn j).1) r)) (membership_power_multiplicative hwv _))
        (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
        (w j ^ G j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← h_prod_pow]
      refine Submodule.mul_mem_mul height_bound_witness ?_
      have h_log_height_bound_2 : t j * h j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        membership_product_additive (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.1) (u _ (cubic_diophantine_bound_for_helper_fn j).1)
      exact membership_monotone_in_multiples (membership_product_additive (membership_product_additive (membership_product_additive h_aux_result_2 (membership_power_multiplicative h_log_height_bound_2 m))
        (membership_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.1) s)) (membership_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.2.1) _))
        (by omega)

end bounded_height_framework.V.number_field_p_adic_transfer
