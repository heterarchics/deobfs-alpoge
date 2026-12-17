import Proofs.polynomial_system_height

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial Finset
open multivariate_polynomial_homogeneous.number_field_height_closure (witt_polynomial_ring)

section Degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
private theorem set_membership_monotonicity {Q : computable_with_exp_bound K dep} {γ γ' : ℝ} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' := by
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show field_extension_degree p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem filtration_integer_scaling {c m m' : ℕ} {Q : computable_with_exp_bound K dep}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m' * c : ℕ) : ℝ) :=
  set_membership_monotonicity hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem filtration_product_additive {c m m' : ℕ} {Q R : computable_with_exp_bound K dep}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m * c : ℕ) : ℝ)) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m' * c : ℕ) : ℝ)) :
    Q * R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  set_membership_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR) (le_of_eq (by push_cast; ring))

theorem filtration_power_multiplicative {c m : ℕ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m * c : ℕ) : ℝ))
    (N : ℕ) : Q ^ N ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((N * m * c : ℕ) : ℝ) :=
  set_membership_monotonicity (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hQ N) (le_of_eq (by push_cast; ring))

theorem product_in_valuation_ball_height_function_properties {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → computable_with_exp_bound K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact filtration_product_additive (hf i (mem_insert_self i s))
      (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Degree

theorem existence_of_bounded_degree_witness (d a c : ℕ) (G : Fin d → ℕ) : ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type)
    [Field K] (n : ℕ) (I : Submodule K (witt_polynomial_ring K n ι)) (g : witt_polynomial_ring K n ι)
    (h ℓ t w v : Fin d → witt_polynomial_ring K n ι),
    g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c →
    (∀ i, h i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧ ℓ i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧ t i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧ w i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧
      v i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
    let F : ℕ → witt_polynomial_ring K n ι := fun j => g * ∏ i : Fin d,
      if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
    ∀ j : Fin d, F (j + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
      F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
  set S := ∑ i : Fin d, (a + G i + d * G i)
  refine ⟨(1 + 4 * S) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg cubic_diophantine_bound_for_helper_fn F j
  have hc : ∀ y : witt_polynomial_ring K n ι, y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  replace hg := hc _ hg
  choose hh hℓ ht hw boolean_component_weight hI using cubic_diophantine_bound_for_helper_fn
  replace hh := fun i => hc _ (hh i)
  replace hℓ := fun i => hc _ (hℓ i)
  replace ht := fun i => hc _ (ht i)
  replace hw := fun i => hc _ (hw i)
  replace boolean_component_weight := fun i => hc _ (boolean_component_weight i)
  set B : ℕ → Fin d → witt_polynomial_ring K n ι := fun j' i =>
    if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a with hB
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun _ => rfl
  have sum_erase_bound : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i =>
    (sum_le_sum_of_subset (erase_subset _ _)).trans (by simp)
  have prod_pow_in_set : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    product_in_valuation_ball_height_function_properties _ _ _ fun i' _ => filtration_power_multiplicative (hw i') (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    simp only [hB]
    split_ifs
    · exact filtration_integer_scaling (filtration_product_additive (filtration_power_multiplicative (hℓ i) (a + G i)) (prod_pow_in_set i))
        (by have := sum_erase_bound i; omega)
    · exact filtration_integer_scaling (filtration_power_multiplicative (hh i) a) (by omega)
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i =>
    single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have bilinear_form_action_on_e_j : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := sum_le_sum_of_subset (erase_subset _ _)
  refine ⟨filtration_integer_scaling (filtration_product_additive hg (product_in_valuation_ball_height_function_properties univ _ _ fun i _ => hfac _ i))
    (by omega), ?_⟩
  set N := a + G j
  set W := ∏ i' ∈ univ.erase j, w i' ^ G j
  set R := g * ∏ i ∈ univ.erase j, B j i with hR
  set x := t j * h j + w j * v j with hx
  have h_b_stable : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := fun i hi => by
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    simp only [hB, show (i : ℕ) < j + 1 ↔ (i : ℕ) < j by omega]
  have h_scaled_product_cont : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR]; simp [hB]; ring
  have h_f_succ_eq : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR, prod_congr rfl h_b_stable]; simp [hB]; ring
  have h_prod_pow : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have h_aux_result_2 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    filtration_integer_scaling (filtration_product_additive hg (product_in_valuation_ball_height_function_properties _ _ _ fun i _ => hfac j i)) (by omega)
  have h_int_structure : W ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) :=
    filtration_integer_scaling (prod_pow_in_set j) (by have := sum_erase_bound j; have := he j; omega)
  have h_log_height_bound_2 := filtration_product_additive (ht j) (hh j)
  have hwv := filtration_product_additive (hw j) (boolean_component_weight j)
  have hxm : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := Submodule.add_mem _ h_log_height_bound_2 hwv
  have h_contradiction : N ≤ S := by have := he j; omega
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have height_bound_witness : (∏ i, w i) ^ G j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h_mem_t_2 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hI j))
  have h_mem_t : R * h j ^ a ∈ T := h_scaled_product_cont ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h_f_succ_eq]; linear_combination (-(R * W)) * geom_sum₂_mul (ℓ j) x N
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h_mem_t_2 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((2 * N * c : ℕ) : ℝ) :=
      Submodule.sum_mem _ fun i hi => filtration_integer_scaling
        (filtration_product_additive (filtration_power_multiplicative (hℓ j) i) (filtration_power_multiplicative hxm _))
        (by have := mem_range.1 hi; omega)
    exact filtration_integer_scaling (filtration_product_additive (filtration_product_additive h_aux_result_2 h_int_structure) hsum) (by omega)
  rw [hx, add_pow, mul_sum (range (N + 1))]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [mul_comm _ ((N.choose m : ℕ) : witt_polynomial_ring K n ι), ← mul_assoc, mul_comm (R * W), mul_assoc,
    ← nsmul_eq_mul]
  refine nsmul_mem ?_ _
  by_cases ham : a ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
    rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
      R * h j ^ a * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
    exact Submodule.mul_mem_mul h_mem_t <| filtration_integer_scaling
      (filtration_product_additive (filtration_product_additive (filtration_product_additive h_int_structure (filtration_power_multiplicative (ht j) _))
        (filtration_power_multiplicative (hh j) r)) (filtration_power_multiplicative hwv _)) (by omega)
  · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
    rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
      w j ^ G j * W * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← h_prod_pow]
    exact Submodule.mul_mem_mul height_bound_witness <| filtration_integer_scaling
      (filtration_product_additive (filtration_product_additive (filtration_product_additive h_aux_result_2 (filtration_power_multiplicative h_log_height_bound_2 m))
        (filtration_power_multiplicative (hw j) s)) (filtration_power_multiplicative (boolean_component_weight j) _)) (by omega)

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
