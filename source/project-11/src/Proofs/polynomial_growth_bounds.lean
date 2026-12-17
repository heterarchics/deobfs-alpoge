import Proofs.witt_vector_approximation
import Proofs.filtration_level_algebra

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial Finset

private theorem polynomial_bound_with_sum (d a c : ℕ) (Γ : Fin d → ℕ) :
    (1 + 4 * ∑ i, (a + Γ i + d * Γ i)) * c ≤ (d + a + c + ∑ i, Γ i + 2) ^ 4 := by
  have hS : ∑ i, (a + Γ i + d * Γ i) = d * a + (d + 1) * ∑ i, Γ i := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    ring
  rw [hS]
  generalize ∑ i, Γ i = s
  obtain ⟨b, hb⟩ : ∃ b, b = d + a + c + s := ⟨_, rfl⟩
  rw [← hb]
  calc (1 + 4 * (d * a + (d + 1) * s)) * c ≤ (1 + 4 * (b * b + (b + 1) * b)) * b := by
        gcongr <;> omega
    _ ≤ (b + 2) ^ 4 := by
      have h4 : (1 + 4 * (b * b + (b + 1) * b)) * b + (b ^ 4 + 20 * b ^ 2 + 31 * b + 16) =
          (b + 2) ^ 4 := by ring
      omega

theorem polynomial_growth_fourth_power : height_bound_main.submodule_membership_statement_height_bound_main_2 fun b => (b + 2) ^ 4 := by
  intro d a c Γ
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + Γ i + d * Γ i)) * c, polynomial_bound_with_sum d a c Γ, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg cubic_diophantine_bound_for_helper_fn F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + Γ i + d * Γ i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : number_field_height_closure.witt_polynomial_ring K n ι, y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → number_field_height_closure.witt_polynomial_ring K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + Γ i) * ∏ i' ∈ univ.erase i, w i' ^ Γ i else h i ^ a :=
    ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have sum_erase_bound : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ d * Γ i := fun i => by
    calc ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ ∑ _i' : Fin d, Γ i * 1 :=
          sum_le_sum_of_subset (erase_subset _ _)
      _ = d * Γ i := by simp
  have prod_pow_in_set : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ Γ i ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, Γ i * 1) * c : ℕ) : ℝ) := fun i =>
    approximation_teichmuller.number_field_p_adic_transfer.product_in_valuation_ball_height_function_properties _ (fun i' => w i' ^ Γ i) (fun _ => Γ i * 1)
      fun i' _ => approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn i').2.2.2.1) (Γ i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((a + Γ i + d * Γ i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact approximation_teichmuller.number_field_p_adic_transfer.filtration_integer_scaling
        (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn i).2.1) (a + Γ
            i)) (prod_pow_in_set i))
        (Nat.add_le_add (Nat.mul_one _).le (sum_erase_bound i))
    · exact approximation_teichmuller.number_field_p_adic_transfer.filtration_integer_scaling (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + Γ i + d * Γ i ≤ S := fun i => by
    rw [hS]
    exact single_le_sum (f := fun i => a + Γ i + d * Γ i) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
  have bilinear_form_action_on_e_j : ∑ i ∈ univ.erase j, (a + Γ i + d * Γ i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have h_weight_le : ∀ j' : ℕ, F j' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    fun j' => by
    rw [hF, hS]
    exact approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (u _ hg) (approximation_teichmuller.number_field_p_adic_transfer.product_in_valuation_ball_height_function_properties univ _ _
        fun i _ => hfac j' i)
  refine ⟨approximation_teichmuller.number_field_p_adic_transfer.filtration_integer_scaling (h_weight_le _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + Γ j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ Γ j := ⟨_, rfl⟩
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
  have h_prod_pow : (∏ i, w i) ^ Γ j = w j ^ Γ j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ Γ j) (mem_univ j)]
  have h_aux_result_2 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact approximation_teichmuller.number_field_p_adic_transfer.filtration_integer_scaling
      (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (u _ hg) (approximation_teichmuller.number_field_p_adic_transfer.product_in_valuation_ball_height_function_properties _ _ _
          fun i _ => hfac j i)) (by omega)
  have h_int_structure : W ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]
    exact approximation_teichmuller.number_field_p_adic_transfer.filtration_integer_scaling (prod_pow_in_set j) ((sum_erase_bound j).trans (le_trans (Nat.le_add_left _ _)
        (he j)))
  have hxm : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.1) (u _ (cubic_diophantine_bound_for_helper_fn j).1))
      (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.1) (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.2.1))
  have h_contradiction : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have height_bound_witness : (∏ i, w i) ^ Γ j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h_mem_t_2 : ℓ j - x ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (cubic_diophantine_bound_for_helper_fn j).2.2.2.2.2))
  have h_mem_t : R * h j ^ a ∈ T := by
    rw [← h_scaled_product_cont]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h_geom_sum := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h_f_succ_eq]; linear_combination (-(R * W)) * h_geom_sum
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h_mem_t_2 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have epsilon_bound_v2 := mem_range.1 hi
      exact approximation_teichmuller.number_field_p_adic_transfer.filtration_integer_scaling
        (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn j).2.1) i)
            (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative hxm _))
        (by omega)
    exact approximation_teichmuller.number_field_p_adic_transfer.filtration_integer_scaling (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive
        (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive h_aux_result_2 h_int_structure) hsum) (by omega)
  · rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) *
        ((N.choose m : ℕ) : number_field_height_closure.witt_polynomial_ring K n ι)) =
        N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by
        rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.1) (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul h_mem_t ?_
      exact approximation_teichmuller.number_field_p_adic_transfer.filtration_integer_scaling (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive
          (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive h_int_structure
        (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.1) _)) (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative (u
            _ (cubic_diophantine_bound_for_helper_fn j).1) r))
        (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative hwv _)) (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = Γ j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (Γ j + s)) =
        (w j ^ Γ j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (Γ j + s)) by ring, ← h_prod_pow]
      refine Submodule.mul_mem_mul height_bound_witness ?_
      have h_log_height_bound_2 : t j * h j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.1) (u _ (cubic_diophantine_bound_for_helper_fn j).1)
      exact approximation_teichmuller.number_field_p_adic_transfer.filtration_integer_scaling (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive
          (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive (approximation_teichmuller.number_field_p_adic_transfer.filtration_product_additive h_aux_result_2
        (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative h_log_height_bound_2 m)) (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn
            j).2.2.2.1) s))
        (approximation_teichmuller.number_field_p_adic_transfer.filtration_power_multiplicative (u _ (cubic_diophantine_bound_for_helper_fn j).2.2.2.2.1) _)) (by omega)

private theorem exponential_bound_by_growth_function (A b e : ℕ) (he : e ≤ 100) : (b + 2) ^ e ≤ tower_growth_function_number_field_approximation_and_witt_vectors A b := by
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have lam_ge_hundred : 100 ≤ (A + 10) ^ 2 := by
    simpa using Nat.pow_le_pow_left (show 10 ≤ A + 10 by omega) 2
  calc (b + 2) ^ e ≤ (A + b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (A + b + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (he.trans lam_ge_hundred)

private theorem exponential_bound_via_relation {A : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function A G G') (b e : ℕ) (he : e ≤ 100) :
    (b + 2) ^ e ≤ G' b := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, is_match_at⟩ := h
  have hb : b ≤ G b := by
    have := (exponential_bound_by_growth_function A b 1 (by norm_num)).trans (h_growth_axioms b)
    rw [pow_one] at this
    omega
  calc (b + 2) ^ e ≤ G^[1] b := (exponential_bound_by_growth_function A b e he).trans (h_growth_axioms b)
    _ ≤ G^[9] b := hmono.monotone_iterate_of_le_map hb (by norm_num)
    _ ≤ G' b := is_match_at b

theorem linear_bound_via_growth_function {A : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function A G G')
    (d N n k a a' κ E : ℕ) :
    d * (E + E * N + κ * a') ≤ G' (d + N + n + k + a + a' + κ + E) := by
  set S := d + N + n + k + a + a' + κ + E
  refine le_trans ?_ (exponential_bound_via_relation h S 5 (by norm_num))
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  calc d * (E + E * N + κ * a')
      ≤ (S + 2) * ((S + 2) + (S + 2) * (S + 2) + (S + 2) * (S + 2)) := by gcongr
    _ ≤ (S + 2) ^ 5 := by ring_nf; omega

theorem complex_polynomial_bound_via_growth {A : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function A G G')
    (d N n k a a' κ E s grand_bound_to_the_eight : ℕ) (h_degree_eq : grand_bound_to_the_eight ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4) :
    1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) + grand_bound_to_the_eight ≤ G' (d + N + n + k + a + a' + κ + E + s) := by
  set T := d + N + n + k + a + a' + κ + E + s
  refine le_trans ?_ (exponential_bound_via_relation h T 21 (by norm_num))
  have hd : d ≤ T + 2 := by omega
  have hN : N ≤ T + 2 := by omega
  have hn : n ≤ T + 2 := by omega
  have hk : k ≤ T + 2 := by omega
  have ha : a ≤ T + 2 := by omega
  have ha' : a' ≤ T + 2 := by omega
  have hκ : κ ≤ T + 2 := by omega
  have hE : E ≤ T + 2 := by omega
  have hs : s ≤ T + 2 := by omega
  have hY : d + a' + (d * (E + E * N) + κ + 1) + s + 2 ≤ 4 * (T + 2) ^ 3 := by
    calc d + a' + (d * (E + E * N) + κ + 1) + s + 2
        ≤ (T + 2) + (T + 2) + ((T + 2) * ((T + 2) + (T + 2) * (T + 2)) + (T + 2) + 1) +
          (T + 2) + 2 := by gcongr
      _ ≤ 4 * (T + 2) ^ 3 := by ring_nf; omega
  have h_bound_pow_le : grand_bound_to_the_eight ≤ (4 * (T + 2) ^ 3) ^ 4 := h_degree_eq.trans (Nat.pow_le_pow_left hY 4)
  have h_prod_bound_2 : 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) ≤ 25 * (T + 2) ^ 3 := by
    calc 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
          d * (k + (E * N + κ * a' + k) + E)
        ≤ 1 + (T + 2) * ((T + 2) + (T + 2)) + (2 * (T + 2) * ((T + 2) + 1) + (T + 2) + (T + 2) +
          (T + 2) + (T + 2) * ((T + 2) + (T + 2) + 1)) + (T + 2) * ((T + 2) +
          ((T + 2) * (T + 2) + (T + 2) * (T + 2) + (T + 2)) + (T + 2)) := by gcongr
      _ ≤ 25 * (T + 2) ^ 3 := by ring_nf; omega
  obtain ⟨B, hB⟩ : ∃ B, B = T + 2 := ⟨_, rfl⟩
  rw [← hB] at h_bound_pow_le h_prod_bound_2 ⊢
  have etale_lifting_3 : 2 ≤ B := by omega
  have h3 : B ^ 3 ≤ B ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_sub_ne_zero : 2 ^ 9 ≤ B ^ 9 := Nat.pow_le_pow_left etale_lifting_3 9
  calc _ ≤ (4 * B ^ 3) ^ 4 + 25 * B ^ 3 := by omega
    _ = 256 * B ^ 12 + 25 * B ^ 3 := by ring
    _ ≤ 2 ^ 9 * B ^ 12 := by norm_num; omega
    _ ≤ B ^ 9 * B ^ 12 := Nat.mul_le_mul_right _ h_sub_ne_zero
    _ = B ^ 21 := by ring

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
