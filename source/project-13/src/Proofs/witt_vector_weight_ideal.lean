import Proofs.witt_vector_filtration_poly
import Proofs.witt_vector_truncation_valuation
import Proofs.witt_weighted_homogeneity

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

private lemma sum_eq_weight {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : grid_index_type fun _ : κ => n) :
    ∑ k, level_weight p I k = Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : κ => n => p ^ v.1.2) I := by
  simp only [level_weight, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma witt_vector_weight_eq_finsupp_weight {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : grid_index_type fun _ : ζ => m + 1) :
    degree_2 p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ζ => m + 1 => p ^ v.1.2) b :
             ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [monomial_weight, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma weight_index_bound {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : grid_index_type fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have boolean_component_weight : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma matrix_eval_in_witt_ideal (hS : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (boolean_component_weight : ∀ l a, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (C : ℕ) (v l a)) (I : grid_index_type fun _ : κ => m + 1)
    (M : witt_mv_polynomial K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, level_weight p b (i, k) = level_weight p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ witt_vector_weight_submodule p K (m + 1) w
      (C * ((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) /
          (p : ℝ) ^ m)) := by
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have total_coeff_degree : M ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro b hb
    have h1 := witt_vector_weight_eq_finsupp_weight (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← sum_eq_weight, ← sum_eq_weight, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change degree_2 p 1 b ≤ _
    rw [le_div_iff₀ pm_intertwining, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ witt_vector_weight_submodule p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem total_coeff_degree
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => boolean_component_weight q.1 q.2) hmem

private lemma level_set_pow (hS : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ witt_vector_weight_submodule p K n w a) (r : ℕ) : z ^ r ∈ witt_vector_weight_submodule p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring

private lemma witt_coeff_power_in_ideal (hS : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type}
    [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ witt_vector_weight_submodule p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := level_set_pow hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem monomial_to_final_implication : implies_monomial_to_final := by
  intro hS hL hId h_intro_param_2 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w h_set_eq_singleton hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, boolean_component_weight, hu, -, hy⟩ := h_set_eq_singleton
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have pm_intertwining : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_pow_pos_2 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast pm_intertwining
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have h_aeval_eq_eta : v = transition_matrix_construction p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [transition_matrix_construction, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y
        (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, boolean_component_weight l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨diophantine_approximation_property_matrix_quadratic_form_bounds, approx_matrix, h_approx_prop⟩ := hL p m Γ K (Option ι) κ (by omega)
  have h_index_le : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds J' I) ≠ 0 → index p m Γ J' ≤
      index p m Γ I := by
    intro J' I h
    have kernel_nonzero : diophantine_approximation_property_matrix_quadratic_form_bounds J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (diophantine_approximation_property_matrix_quadratic_form_bounds J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (approx_matrix J' I b hb).2.2
    omega
  have h_coeff_ne_zero : ∀ J J', (ev K _ (auxiliary_element_construction_witt_vector_valuation_filtration_3 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff
      J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := h_intro_param_2 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : grid_index_type fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤
          θ + 1 := by
    intro I hI
    have := weight_index_bound (p := p) hΓ I
    rw [div_le_iff₀ h_pow_pos_2]
    have hle : Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I ≤
        (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (edge_point p m x (transition_matrix_construction p x u₁ e δ) Q).support,
      (ev K _ (auxiliary_element_construction_witt_vector_valuation_filtration_3 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [h_aeval_eq_eta, (h_approx_prop S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds J' I) = 0
    · simp [h2]
    · have hle := h_index_le J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp kernel_nonzero
      exact (h_coeff_ne_zero _ _ h1).trans (h_index_le _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_index_le J' I h2
    obtain ⟨-, hP⟩ := h_intro_param_2 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have log_height_division_bound : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [log_height_division_bound, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have sup_tangent_det_pos := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', u_one_exists, h_exists_5⟩ := hu.2
    have u_eq_u_' : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [u_one_exists, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have h_poly_comb_prop_3 : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (c : ℕ) u₁ := by rw [u_eq_u_']; exact h_exists_5
    have hb := witt_coeff_power_in_ideal hS h_poly_comb_prop_3 (δ * (θ + 1))
    have corollary_Q : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (auxiliary_element_construction_witt_vector_valuation_filtration_3 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (auxiliary_element_construction_witt_vector_valuation_filtration_3 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), corollary_Q, one_pow, one_mul]
    have h_applied_bound := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb sup_tangent_det_pos
    rw [← hM₁] at h_applied_bound
    have h_eval_matrix := matrix_eval_in_witt_ideal (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (diophantine_approximation_property_matrix_quadratic_form_bounds J' I) fun b hb k => (approx_matrix J' I b hb).2.1 k
    have hua := witt_coeff_power_in_ideal hS hu.1 a
    have cubic_diophantine_bound_for_helper_fn := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ h_applied_bound h_eval_matrix)
    refine (hS p K (m + 1) η S w).1 ?_ cubic_diophantine_bound_for_helper_fn
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have logHeight_nat_bound : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have h_delta_bound : δ * (θ + 1) ≤ θ + 1 := by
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
    have s_comp_c_eq : (c : ℝ) * (((Finsupp.weight (fun z : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => p ^ z.1.2) I :
        ℕ) : ℝ) /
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
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (diophantine_approximation_property_matrix_quadratic_form_bounds J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := h_index_le J' I h2
    obtain ⟨-, hP⟩ := h_intro_param_2 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have log_height_division_bound : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt h_pow_pos_2)
    rw [log_height_division_bound] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have h_intro_var_24 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have eval_in_ball := matrix_eval_in_witt_ideal (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (diophantine_approximation_property_matrix_quadratic_form_bounds J' I)
      fun b hb k => (approx_matrix J' I b hb).2.1 k
    have cubic_diophantine_bound_for_helper_fn := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ h_intro_var_24 eval_in_ball
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ cubic_diophantine_bound_for_helper_fn
    have hW := hWr I hI
    have logHeight_nat_bound : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have g_cubed_bound : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast logHeight_nat_bound
    push_cast at g_cubed_bound ⊢
    linarith

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace gauss_norm_submodule

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem set_monotone_in_radius_gauss_norm_submodule {r r' : ℝ} (h : r ≤ r') : witt_vector_weight_submodule p K n w r ≤ witt_vector_weight_submodule p K n w r' :=
  Submodule.map_mono fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem identity_in_set_at_zero : (1 : S) ∈ witt_vector_weight_submodule p K n w 0 := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem level_set_mul {r r' : ℝ} {y z : S} (hy : y ∈ witt_vector_weight_submodule p K n w r)
    (hz : z ∈ witt_vector_weight_submodule p K n w r') :
    y * z ∈ witt_vector_weight_submodule p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def poly_gauss_norm_submodule (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ witt_vector_weight_submodule p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem poly_gauss_norm_monotone {r r' : ℝ} (h : r ≤ r') : poly_gauss_norm_submodule p K n w σ r ≤ poly_gauss_norm_submodule p K n w σ r' :=
  fun _ hg I => set_monotone_in_radius_gauss_norm_submodule h (hg I)

theorem poly_gauss_norm_one : (1 : MvPolynomial σ S) ∈ poly_gauss_norm_submodule p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact identity_in_set_at_zero
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem constant_map_into_polynomial_ideal {r : ℝ} {s : S} (hs : s ∈ witt_vector_weight_submodule p K n w r) :
    (C s : MvPolynomial σ S) ∈ poly_gauss_norm_submodule p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem poly_gauss_norm_X (v : σ) : (X v : MvPolynomial σ S) ∈ poly_gauss_norm_submodule p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact identity_in_set_at_zero
  · exact Submodule.zero_mem _

theorem poly_gauss_norm_mul {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ poly_gauss_norm_submodule p K n w σ r)
    (hh : h ∈ poly_gauss_norm_submodule p K n w σ r') : g * h ∈ poly_gauss_norm_submodule p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => level_set_mul (hg x.1) (hh x.2)

theorem poly_gauss_norm_pow {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ poly_gauss_norm_submodule p K n w σ r) (k : ℕ) :
    g ^ k ∈ poly_gauss_norm_submodule p K n w σ (k * r) := by
  induction k with
  | zero => simpa using poly_gauss_norm_one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact poly_gauss_norm_mul ih hg

theorem polynomial_ideal_finset_prod {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ poly_gauss_norm_submodule p K n w σ (r i)) : ∏ i ∈ s,
        g i ∈ poly_gauss_norm_submodule p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_gauss_norm_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact poly_gauss_norm_mul (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem polynomial_ideal_aeval_weighted {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S)
    (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D)
    (hf : ∀ v ∈ F.vars, f v ∈ poly_gauss_norm_submodule p K n w σ (wt v * t)) :
    aeval f F ∈ poly_gauss_norm_submodule p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have H_product_rule := polynomial_ideal_finset_prod a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => poly_gauss_norm_pow (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine poly_gauss_norm_monotone (le_of_eq ?_) H_product_rule
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def step_finite_decomposition (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ poly_gauss_norm_submodule p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem step_finite_decomposition.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : step_finite_decomposition p K n w σ N c t A)
    (hB : step_finite_decomposition p K n w σ N c t B) : step_finite_decomposition p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine polynomial_ideal_aeval_weighted _ _ _ t (bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.wittAdd_isWeightedHomogeneous p c j) ?_
  rintro ⟨b, i⟩ boolean_component_weight
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittAdd_vars p j boolean_component_weight)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.two_weight_function] using hA i hi
  · simpa [bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.two_weight_function] using hB i hi

theorem step_finite_decomposition.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : step_finite_decomposition p K n w σ N c t A)
    (hB : step_finite_decomposition p K n w σ N 0 t B) : step_finite_decomposition p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.wittMul_weighted_homog_witt_vector_weight_filtration_3 p c 0 j
  rw [add_zero] at h
  refine polynomial_ideal_aeval_weighted _ _ _ t h ?_
  rintro ⟨b, i⟩ boolean_component_weight
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittMul_vars p j boolean_component_weight)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.two_weight_function] using hA i hi
  · simpa [bounded_height_framework.height_bound_implications.equal_sums_powers_main.Loc.two_weight_function] using hB i hi

theorem step_finite_decomposition.finsum_x {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι)
    (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, step_finite_decomposition p K n w σ N c t (A i)) : step_finite_decomposition p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add
        (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end gauss_norm_submodule

open gauss_norm_submodule in
theorem coeff_membership_via_weight_bound : gauss_norm_submodule := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have is_unit_preserved_under_ring_map : ∀ (a : WittVector p S) (c' : ℕ), coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w c' a →
      step_finite_decomposition p K (m + 1) w (tree_node_tree_pullback_submodule fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact constant_map_into_polynomial_ideal (ha j hj)
  have huni : ∀ k, step_finite_decomposition p K (m + 1) w (tree_node_tree_pullback_submodule fun _ : κ => m + 1) (m + 1) 0 t
      (teichm_ller_lift p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using poly_gauss_norm_X (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, step_finite_decomposition p K (m + 1) w (tree_node_tree_pullback_submodule fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * teichm_ller_lift p (fun _ : κ => m + 1) S k) :=
          fun l =>
    (is_unit_preserved_under_ring_map _ _ (hx l)).add (step_finite_decomposition.finsum_x _ _ fun k _ => (is_unit_preserved_under_ring_map _ _ (hν l k)).mul (huni k))
  suffices h : edge_point p m x ν Q ∈ poly_gauss_norm_submodule p K (m + 1) w (tree_node_tree_pullback_submodule fun _ : κ => m + 1)
      ((c * d : ℕ) : ℝ) from h I
  unfold edge_point ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have H_product_rule := polynomial_ideal_finset_prod a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => poly_gauss_norm_pow (hX v.1.1 v.1.2 v.2) (a v)
  refine poly_gauss_norm_monotone ?_ H_product_rule
  have total_coeff_degree := mem_closed_sublevel_iff.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * degree_2 p 1 a := by
        rw [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [monomial_weight, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left total_coeff_degree (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end bounded_height_framework.witt_vector_valuation_filtration

end
