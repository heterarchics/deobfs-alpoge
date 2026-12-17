import Proofs.witt_vector_coefficient_bounds_2

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

private lemma sum_eq_weight {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : spanning_communicator_condition fun _ : κ => n) :
    ∑ k, iterated_power_tower_bounded_height_finiteness p I k = Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : κ => n => p ^ v.1.2) I := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma times_p_pow_eq_weight {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : spanning_communicator_condition fun _ : ζ => m + 1) :
    degree_2 p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ζ => m + 1 => p ^ v.1.2) b : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [adjugate_times_eval, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma two_weight_le_index {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : spanning_communicator_condition fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma eval_matrix_in_witt_ball (hS : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (ratio_le_sum_cross : ∀ l a, derivation_in_unit_ball p K (m + 1) w (C : ℕ) (v l a)) (I : spanning_communicator_condition fun _ : κ => m + 1)
    (M : local_chart_data_theta_series_lie_algebra K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, iterated_power_tower_bounded_height_finiteness p b (i, k) = iterated_power_tower_bounded_height_finiteness p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ witt_filter_submodule p K (m + 1) w
      (C * ((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m)) := by
  have pm_intertwining_2 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have total_coeff_degree : M ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro b hb
    have h1 := times_p_pow_eq_weight (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← sum_eq_weight, ← sum_eq_weight, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change degree_2 p 1 b ≤ _
    rw [le_div_iff₀ pm_intertwining_2, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ witt_filter_submodule p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem total_coeff_degree
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => ratio_le_sum_cross q.1 q.2) hmem

private lemma level_set_pow (hS : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ witt_filter_submodule p K n w a) (r : ℕ) : z ^ r ∈ witt_filter_submodule p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring


private lemma coeff_zero_pow_in_valuation (hS : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : derivation_in_unit_ball p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ witt_filter_submodule p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := level_set_pow hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem monomial_bound_implies_final_division : implies_monomial_to_final := by
  intro hS hL hId h_intro_param_8 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w h_set_eq_singleton hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, ratio_le_sum_cross, hu, -, hy⟩ := h_set_eq_singleton
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have pm_intertwining_2 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_pow_pos_3 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast pm_intertwining_2
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have h_aeval_eq_eta : v = witt_matrix_construction p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [witt_matrix_construction, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, ratio_le_sum_cross l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨diophantine_approximation_property_matrix_quadratic_form_bounds_3, approx_matrix, h_approx_prop⟩ := hL p m Γ K (Option ι) κ (by omega)
  have h_index_le : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds_3 J' I) ≠ 0 → index p m Γ J' ≤ index p m Γ I := by
    intro J' I h
    have kernel_nonzero : diophantine_approximation_property_matrix_quadratic_form_bounds_3 J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (diophantine_approximation_property_matrix_quadratic_form_bounds_3 J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (approx_matrix J' I b hb).2.2
    omega
  have h_coeff_ne_zero_2 : ∀ J J', (ev K _ (witt_vector_polynomial_construction p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := h_intro_param_8 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : spanning_communicator_condition fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤ θ + 1 := by
    intro I hI
    have := two_weight_le_index (p := p) hΓ I
    rw [div_le_iff₀ h_pow_pos_3]
    have hle : Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I ≤ (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (edge_point p m x (witt_matrix_construction p x u₁ e δ) Q).support,
      (ev K _ (witt_vector_polynomial_construction p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds_3 J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [h_aeval_eq_eta, (h_approx_prop S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds_3 J' I) = 0
    · simp [h2]
    · have hle := h_index_le J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp kernel_nonzero
      exact (h_coeff_ne_zero_2 _ _ h1).trans (h_index_le _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds_3 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_index_le J' I h2
    obtain ⟨-, hP⟩ := h_intro_param_8 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have log_height_division_bound : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [log_height_division_bound, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have sup_tangent_det_pos := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', u_one_exists, h_exists_23⟩ := hu.2
    have u_eq_u_' : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [u_one_exists, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have h_poly_comb_prop_3 : derivation_in_unit_ball p K (m + 1) w (c : ℕ) u₁ := by rw [u_eq_u_']; exact h_exists_23
    have hb := coeff_zero_pow_in_valuation hS h_poly_comb_prop_3 (δ * (θ + 1))
    have corollary_Q : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (witt_vector_polynomial_construction p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (witt_vector_polynomial_construction p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), corollary_Q, one_pow, one_mul]
    have h_applied_bound := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb sup_tangent_det_pos
    rw [← hM₁] at h_applied_bound
    have h_eval_matrix := eval_matrix_in_witt_ball (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (diophantine_approximation_property_matrix_quadratic_form_bounds_3 J' I) fun b hb k => (approx_matrix J' I b hb).2.1 k
    have hua := coeff_zero_pow_in_valuation hS hu.1 a
    have cubic_diophantine_bound_for_helper_fn := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ h_applied_bound h_eval_matrix)
    refine (hS p K (m + 1) η S w).1 ?_ cubic_diophantine_bound_for_helper_fn
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have logHeight_nat_bound : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have h_delta_bound_6 : δ * (θ + 1) ≤ θ + 1 := by
        calc δ * (θ + 1) ≤ 1 * (θ + 1) := Nat.mul_le_mul_right _ hδ1
          _ = θ + 1 := one_mul _
      have h1 : a * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : δ * (θ + 1) * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : c * (θ + 1) ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 4 ≤ (c + k + 2) ^ 3 :=
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ (c + k + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      calc a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1)
          ≤ 4 * ((c + k + 2) * (c + k + 2)) := by omega
        _ ≤ (c + k + 2) ^ 3 * ((c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h4
        _ = (c + k + 2) ^ 5 := by ring
    have s_comp_c_eq : (c : ℝ) * (((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have g_cubed_bound : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast logHeight_nat_bound
    push_cast at g_cubed_bound s_comp_c_eq ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds_3 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_index_le J' I h2
    obtain ⟨-, hP⟩ := h_intro_param_8 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have log_height_division_bound : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt h_pow_pos_3)
    rw [log_height_division_bound] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : derivation_in_unit_ball p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have h_intro_var_70 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have eval_in_ball := eval_matrix_in_witt_ball (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (diophantine_approximation_property_matrix_quadratic_form_bounds_3 J' I)
      fun b hb k => (approx_matrix J' I b hb).2.1 k
    have cubic_diophantine_bound_for_helper_fn := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ h_intro_var_70 eval_in_ball
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ cubic_diophantine_bound_for_helper_fn
    have hW := hWr I hI
    have logHeight_nat_bound : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have g_cubed_bound : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast logHeight_nat_bound
    push_cast at g_cubed_bound ⊢
    linarith

end bounded_height_framework_2.witt_vector_valuation_filtration
