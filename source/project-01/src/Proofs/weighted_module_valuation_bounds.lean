import Proofs.witt_vector_transfer
import Proofs.frobenius_witt_vector_ideal
import Proofs.witt_vector_coefficients_2
import Proofs.witt_vector_filtration_5

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

namespace over_atom_case
open bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership

variable {p : ℕ} [Fact p.Prime]

theorem variable_in_valuation_ball {ι : Type} {n : ℕ} (hn : 0 < n) (l : ι) :
    d_minus p (fun _ : ι => n) (alg_closure p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using frobenius_twist_valuation_bound (p := p) (K := alg_closure p) m (X l : MvPolynomial ι (alg_closure p)) 1 1 zero_le_one
    fun _ _ => le_rfl

theorem constant_coeff_in_weighted_module {α : Type} {n N : ℕ} (hn : 0 < n) (den : MvPolynomial α (witt_vector_over_Zp p)) (hN : den.totalDegree ≤ N) :
    (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (teichm_ller_lift p (fun _ : α => n) (alg_closure p)) den).coeff 0 ^ p ^ (n - 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => n) (alg_closure p) 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := eval2_commutes_with_frobenius_rename (p := p) (K := alg_closure p) m (id : α → α) den
  rw [rename_id, frobenius_iterate_composed_constant_coeff_eval] at h
  rw [Nat.add_sub_cancel, witt_eval_hom_witt_vector_polynomial_idioms, MvPolynomial.algebraMap_eq, coe_eval₂Hom]
  simp only [id_eq, AlgHom.id_apply] at h
  rw [h]
  refine bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.filtered_module_monotone_in_threshold (frobenius_twist_valuation_bound (p := p) (K := alg_closure p) m
    (map (frobenius_iterate_composed_with_constant_coeff (alg_closure p) m) den) 1 1 zero_le_one fun _ _ => le_rfl) ?_
  rw [one_mul]
  exact_mod_cast (map_total_degree_leq_original_frobenius_iterate_valuation _ den).trans hN

theorem uniform_weight_scaling {ι : Type} {n : ℕ} {ω : ι → ℝ} {t₀ c : ℝ} {A : local_chart_data_theta_series_lie_algebra (alg_closure p) n ι} (h₀ : 0 ≤ t₀)
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 c) : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) ω (t₀ * c) := by
  refine mem_closed_sublevel_iff.2 fun a ha => (weighted_sum_monotone_in_weights hω a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h a ha) h₀)
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

end over_atom_case

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

open bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem (mixed_submodule_monotone submodule_in_filtered_product_nonneg one_in_filtered_module_at_zero)
open bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius (filtered_module_monotone_in_threshold power_in_filtration_scaled)

private theorem product_valuation_bound_witt_vector_filtration_main {w : ℝ} : ∀ {L : ℕ} (x : Fin L → local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)),
    (∀ i, D.evaluation_hom_ext (x i) ∈ D.matrix_image w) → D.evaluation_hom_ext (∏ i, x i) ∈ D.matrix_image (L * w)
  | 0, _, _ => by simpa using D.one_in_zero
  | L + 1, x, hx => by
    rw [Fin.prod_univ_succ, map_mul]
    refine D.matrix_span_monotone (le_of_eq (by push_cast; ring)) (D.supermultiplicative _ _ (Submodule.mul_mem_mul (hx 0)
      (product_valuation_bound_witt_vector_filtration_main (fun i => x i.succ) fun i => hx i.succ)))

private theorem mul_valuation_submodule_shift {M : Submodule (alg_closure p) D.Field} {a b : ℝ} {x y : D.Field} (hx : x ∈ M * D.matrix_image a)
    (hy : y ∈ D.matrix_image b) : x * y ∈ M * D.matrix_image (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (D.supermultiplicative a b) : _ ≤ _) h

private theorem mul_valuation_power_shift {M : Submodule (alg_closure p) D.Field} {m : ℕ} {a b : ℝ} {x y : D.Field}
    (hx : x ∈ M * D.matrix_image a) (hy : y ∈ M ^ m * D.matrix_image b) : x * y ∈ M ^ (m + 1) * D.matrix_image (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm, ← pow_succ'] at h
  exact (mul_le_mul' le_rfl (D.supermultiplicative a b) : _ ≤ _) h

private theorem submodule_power_valuation_bound {M : Submodule (alg_closure p) D.Field} {c : ℝ} (h : M ≤ D.matrix_image c) :
    ∀ m : ℕ, M ^ m ≤ D.matrix_image (m * c)
  | 0 => by simpa using Submodule.one_le.2 D.one_in_zero
  | m + 1 => by
    rw [pow_succ]
    exact (mul_le_mul' (submodule_power_valuation_bound h m) h).trans ((D.supermultiplicative _ _).trans
      (D.matrix_span_monotone (le_of_eq (by push_cast; ring))))

private theorem prod_split_sum_type (M : Submodule (alg_closure p) D.Field) {k w : ℝ} (u : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β))
    (hu : u ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 1) : ∀ (L : ℕ) (r v : Fin L → local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)),
    (∀ i, r i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 k) → (∀ i, v i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (k + 1)) →
    (∀ i, D.evaluation_hom_ext (u * r i + v i) ∈ D.matrix_image w) → (∀ i, D.evaluation_hom_ext (u * r i) ∈ D.matrix_image w) →
    (∀ i, D.evaluation_hom_ext (v i) ∈ M * D.matrix_image w) → ∀ e m : ℕ, e + m = L →
    ∃ W ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (L * (k + 1) - e),
      D.evaluation_hom_ext (∏ i, (u * r i + v i) - u ^ e * W) ∈ M ^ m * D.matrix_image (L * w) := by
  intro L
  induction L with
  | zero =>
    intro r v _ _ _ _ _ e m h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    exact ⟨1, one_in_filtered_module_at_zero (by simp), by simp⟩
  | succ L ih =>
    intro r v hr ratio_le_sum_cross hx nonvanishing_on_closed_ball norm_bound_4 e m h
    have hx' : ∀ i, u * r i + v i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (k + 1) := fun i =>
      add_mem (filtered_module_monotone_in_threshold (norm_set_mul hu (hr i)) (by linarith)) (ratio_le_sum_cross i)
    rcases e with _ | e
    · refine ⟨∏ i, (u * r i + v i), ?_, by simp⟩
      have := power_in_filtration_scaled (fun i => u * r i + v i) hx'
      simpa using this
    rcases m with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero, pow_zero, one_mul]
      exact D.product_valuation_bound_witt_vector_filtration_main _ hx
    obtain ⟨W₁, hW₁, h₁⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _) (fun i => ratio_le_sum_cross _)
      (fun i => hx _) (fun i => nonvanishing_on_closed_ball _) (fun i => norm_bound_4 _) e (m + 1) (by omega)
    obtain ⟨W₂, hW₂, h₂⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _) (fun i => ratio_le_sum_cross _)
      (fun i => hx _) (fun i => nonvanishing_on_closed_ball _) (fun i => norm_bound_4 _) (e + 1) m (by omega)
    refine ⟨r 0 * W₁ + v 0 * W₂, add_mem ?_ ?_, ?_⟩
    · exact filtered_module_monotone_in_threshold (norm_set_mul (hr 0) hW₁) (by push_cast; linarith)
    · exact filtered_module_monotone_in_threshold (norm_set_mul (ratio_le_sum_cross 0) hW₂) (by push_cast; linarith)
    have e1 : ∏ i, (u * r i + v i) - u ^ (e + 1) * (r 0 * W₁ + v 0 * W₂) =
        (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ e * W₁) * (u * r 0) +
          v 0 * (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ (e + 1) * W₂) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [e1, map_add]
    refine add_mem ?_ ?_
    · rw [map_mul D.evaluation_hom_ext _ (u * r 0)]
      exact (mul_le_mul' le_rfl (D.matrix_span_monotone (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mul_valuation_submodule_shift h₁ (nonvanishing_on_closed_ball 0))
    · rw [map_mul D.evaluation_hom_ext (v 0)]
      exact (mul_le_mul' le_rfl (D.matrix_span_monotone (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mul_valuation_power_shift (norm_bound_4 0) h₂)


private theorem main_conjunction_of_bounds {n N T c e_base_sequence : ℕ} (hT : 1 ≤ T) (hB0 : e_base_sequence ≤ T)
    (hc : 4 * (n + 1) * (n * N + 1) * T + n * N + N + 1 ≤ c) :
    1 ≤ (n * N + 1) * T ∧ 2 * ((n * N + 1) * T) ≤ c ∧ n * e_base_sequence * N ≤ (n * N + 1) * T ∧
      n * T - n * e_base_sequence + (n * e_base_sequence + n * (2 * ((n * N + 1) * T) - 1)) ≤ c ∧
      2 * ((n * N + 1) * T) + n * N * (2 * ((n * N + 1) * T)) + (n * T - n * e_base_sequence) * N ≤ 2 * c ^ 2 ∧
      c ^ 2 + n * (2 * ((n * N + 1) * T)) * N ≤ 2 * c ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = n * N + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s * T := ⟨_, rfl⟩
  rw [← hs, mul_assoc (4 * (n + 1)), ← hX] at hc
  rw [← hs, ← hX]
  have hs1 : 1 ≤ s := by omega
  have mul_support_subset : T ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ hs1
  have poly_sum_expr : s ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ hT
  have h4 : 4 * (n + 1) * X = 4 * (n * X) + 4 * X := by ring
  have hnB : n * e_base_sequence ≤ n * T := Nat.mul_le_mul_left _ hB0
  have norm_eq_self : n * T ≤ n * X := Nat.mul_le_mul_left _ mul_support_subset
  have hnN : n * N < s := by omega
  have hNX : n * N * X ≤ s * X := Nat.mul_le_mul_right _ hnN.le
  have h3 : n * e_base_sequence * N ≤ X := by
    calc n * e_base_sequence * N ≤ n * T * N := Nat.mul_le_mul_right _ hnB
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have hn2 : n * (2 * X - 1) ≤ 2 * (n * X) := by
    rw [Nat.mul_sub, mul_one]
    have : n * (2 * X) = 2 * (n * X) := by ring
    omega
  have hcc : 16 * (s * X) ≤ c * c := by
    have := Nat.mul_le_mul (show 4 * X ≤ c by omega) (show 4 * s ≤ c by omega)
    nlinarith
  have le_mul_left_x : X ≤ s * X := Nat.le_mul_of_pos_left _ hs1
  have h_degree_le_n : (n * T - n * e_base_sequence) * N ≤ X := by
    calc (n * T - n * e_base_sequence) * N ≤ n * T * N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have e1 : n * N * (2 * X) = 2 * (n * N * X) := by ring
  have e2 : n * (2 * X) * N = 2 * (n * N * X) := by ring
  rw [sq]
  refine ⟨by rw [hX]; exact Nat.mul_le_mul hs1 hT, by omega, h3, by omega, by omega, by omega⟩

private theorem single_element_transform_membership_witt_vector_filtration_main_2 (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) {a : ℕ}
    (ha : a < D.len) (valuation_bound_2 : D.submodule_weight_bounds 𝒞 a) {d : ℕ} (hd : d ≤ D.exponent_bound_witt_vector_filtration_main) {A : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 d)
    (hy : D.evaluation_hom_ext A ∈ (𝒞 a ⊔ D.kernel_eval_hom) ^ ((D.H + 2) ^ a) * D.matrix_image (D.coefficient_def a)) :
    D.pullback_hom_alpha_beta (D.T A) ∈ D.iterate_next (3 * a + 1) := by
  have hn := D.n_positive
  have pullback_pos_def_instance := D.main_existence_result (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨e_base_sequence, hB0⟩ : ∃ e_base_sequence, e_base_sequence = (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.coefficient_def a := ⟨_, rfl⟩
  have h_max_ideal_bound : e_base_sequence ≤ D.exponent_bound_witt_vector_filtration_main := by rw [hB0]; have := D.D_plus_term_le ha.le; omega
  have htop : 1 ≤ D.exponent_bound_witt_vector_filtration_main := by
    have : 0 < D.exponent_bound_witt_vector_filtration_main := by unfold exponent_bound_witt_vector_filtration_main lipschitz_evaluation_step_threshold_formula; positivity
    omega
  have hc := D.D_c_upper_bound
  have hq : 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1 ≤ D.c :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D.t + 1)) hc
  obtain ⟨hb1, hbc, heN, h_special_derivation, hK1, hK2⟩ := main_conjunction_of_bounds htop h_max_ideal_bound hq
  obtain ⟨b, hb⟩ : ∃ b, b = (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main := ⟨_, rfl⟩
  rw [← hb] at hb1 hbc heN h_special_derivation hK1 hK2
  have h_cc_plus_one_le : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.c_cube_le_k
  have h_t_upper : D.exponent_bound_witt_vector_filtration_main ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_image_bound : 𝒞 a ≤ D.matrix_image D.k := by
    rcases a with _ | a
    · rw [h𝒞.1]; exact bot_le
    · exact (h𝒞.2.1 a (by omega)).1
  have transition_bound : (D.k : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_cast_left : ((D.N * D.k : ℕ) : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have witt_filter_bound : 𝒞 a ⊔ D.kernel_eval_hom ≤ D.matrix_image ((D.N + 1) * D.k : ℕ) :=
    sup_le (h_image_bound.trans (D.matrix_span_monotone transition_bound)) (D.ideal_containment_bound.trans (D.matrix_span_monotone h_cast_left))
  have h_choose_7 : D.evaluation_hom_ext A ∈ D.matrix_image e_base_sequence := by
    have := (mul_le_mul' (D.submodule_power_valuation_bound witt_filter_bound _) le_rfl : _ ≤ _) hy
    exact D.matrix_span_monotone (le_of_eq (by rw [hB0]; push_cast; ring)) (D.supermultiplicative _ _ this)
  obtain ⟨elliptic_curve_axioms, h_log_height_nonneg_2, section_degree_bound⟩ := D.lattice_bound h_choose_7
  have h_n_mul_le_lift : D.n * e_base_sequence ≤ D.degree_bound_gaussian_theta_transformations_2 := Nat.mul_le_mul_left _ h_max_ideal_bound
  have pred_trace := D.transfer (b := b) (e := D.n * e_base_sequence) hb1 (hbc.trans (by nlinarith [h_cc_plus_one_le])) heN
    (filtered_module_monotone_in_threshold hA (by exact_mod_cast hd.trans h_t_upper))
    (filtered_module_monotone_in_threshold h_log_height_nonneg_2 (by rw [hb]; exact_mod_cast Nat.mul_le_mul_left _ h_max_ideal_bound)) section_degree_bound.symm
  have hQ := valuation_bound_2 _ hy (elliptic_curve_axioms * D.coeff_zero_power ^ (D.degree_bound_gaussian_theta_transformations_2 - D.n * e_base_sequence)) (by
    rw [map_mul, section_degree_bound, map_pow]
    conv_rhs => rw [← Nat.add_sub_cancel' h_n_mul_le_lift, pow_add]
    ring)
  have h_theta_6 : D.pullback_hom_alpha D.coeff_zero_power ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.N :=
    (D.main_existence_result _ (Sum.inl_injective.comp Sum.inl_injective)).1 1 D.N _
      (by rw [Pi.one_comp]; exact over_atom_case.constant_coeff_in_weighted_module hn D.den D.den_total_degree_le_n)
  have hE : D.pullback_hom_alpha D.coeff_zero_power ^ ((D.degree_bound_gaussian_theta_transformations_2 - D.n * e_base_sequence) + (D.n * e_base_sequence + D.n * (2 * b - 1))) *
      D.pullback_hom_alpha_beta (D.T A) ∈ (D.iterate_next (3 * a) ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    have e2 : D.pullback_hom_alpha D.coeff_zero_power ^ ((D.degree_bound_gaussian_theta_transformations_2 - D.n * e_base_sequence) + (D.n * e_base_sequence + D.n * (2 * b - 1))) *
        D.pullback_hom_alpha_beta (D.T A) = (D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * e_base_sequence + D.n * (2 * b - 1)) * D.pullback_hom_alpha_beta (D.T A) -
          D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * (2 * b)) * D.pullback_hom_alpha elliptic_curve_axioms) * D.pullback_hom_alpha D.coeff_zero_power ^ (D.degree_bound_gaussian_theta_transformations_2 - D.n * e_base_sequence) +
        D.pullback_hom_alpha (elliptic_curve_axioms * D.coeff_zero_power ^ (D.degree_bound_gaussian_theta_transformations_2 - D.n * e_base_sequence)) * D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * (2 * b)) := by
      rw [map_mul, map_pow]
      ring
    rw [e2]
    refine add_mem (mixed_submodule_monotone le_sup_right ?_
      (bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.submodule_valuation_mul pred_trace (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_theta_6 _)))
      (mixed_submodule_monotone le_rfl ?_ (bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.submodule_valuation_mul hQ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_theta_6 _)))
    · rw [degree_bound_gaussian_theta_transformations_2]; exact_mod_cast hK1
    · exact_mod_cast hK2
  have hdc : d + (D.n * D.N + D.N + 1) ≤ D.c := by
    have : D.exponent_bound_witt_vector_filtration_main ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hBc : D.pullback_hom_alpha_beta (D.T A) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.c := by
    have h1 := D.T_degree_bound 1 1 _ A zero_le_one (fun _ => by simp) hA
    refine filtered_module_monotone_in_threshold (pullback_pos_def_instance.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    rw [one_mul]; exact_mod_cast hdc
  have h_in_weight_submodule_2 : D.pullback_hom_alpha_beta (D.T A) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) D.τ D.c := by
    have h0 := over_atom_case.uniform_weight_scaling (ω := D.τ ∘ Sum.inl) (Nat.cast_nonneg D.t) (fun l => (D.tau_bounds_2 _).2) hA
    have h1 := D.T_degree_bound (D.τ ∘ Sum.inl) D.t _ A (Nat.cast_nonneg _) (fun l => D.tau_bounds_2 _) h0
    refine filtered_module_monotone_in_threshold (pullback_pos_def_instance.1 D.τ _ _ h1) ?_
    have h2 : D.t * (d + (D.n * D.N + D.N + 1)) ≤ D.c := by
      have : D.t * (d + (D.n * D.N + D.N + 1)) ≤
          (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1) := by
        have : D.exponent_bound_witt_vector_filtration_main ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main := Nat.le_mul_of_pos_left _ (by positivity)
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      omega
    have h3 : ((D.t * (d + (D.n * D.N + D.N + 1)) : ℕ) : ℝ) ≤ D.c := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  exact D.wit_complex_inductive_step (j := 3 * a) (by omega) (by rw [degree_bound_gaussian_theta_transformations_2]; exact h_special_derivation) le_rfl hBc h_in_weight_submodule_2 hE

theorem product_transform_membership (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) {a : ℕ} (ha : a < D.len)
    (valuation_bound_2 : D.submodule_weight_bounds 𝒞 a) (P R : Fin ((D.H + 1) * (D.H + 2) ^ a) → local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β))
    (hP : ∀ i, P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) (D.τ ∘ .inl) (D.γ a) ∧ P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k ∧
      R i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k ∧
      D.evaluation_hom_ext (P i - localized_power p (alg_closure p) D.n (D.u a) * R i) ∈ (𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k) :
    D.pullback_hom_alpha_beta (D.T (∏ i, P i)) ∈ D.iterate_next (3 * a + 2) := by
  have hn := D.n_positive
  have h31 : (3 * a + 1) % 3 = 1 := by omega
  have h3a : (3 * a + 1) / 3 = a := by omega
  have pullback_pos_def_instance := D.main_existence_result (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨L, hL⟩ : ∃ L, L = (D.H + 1) * (D.H + 2) ^ a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D.H * (D.H + 2) ^ a := ⟨_, rfl⟩
  have hw : D.k + 1 ≤ D.lipschitz_evaluation_step_threshold_formula ∧ (D.N + 1) * D.k ≤ D.lipschitz_evaluation_step_threshold_formula ∧ (D.N + 1) * (D.k + 1) ≤ D.lipschitz_evaluation_step_threshold_formula := by
    unfold lipschitz_evaluation_step_threshold_formula
    exact ⟨by nlinarith, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _), Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have h_l_zero_2 : L * D.lipschitz_evaluation_step_threshold_formula ≤ D.coefficient_def a := by
    have h1 := D.D_decreasing_step ha
    have h2 : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : L * D.lipschitz_evaluation_step_threshold_formula ≤ D.lipschitz_evaluation_step_threshold_formula * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    omega
  have h_product_bound_2 := D.D_plus_term_le ha.le
  have h_l_eq_top : L * (D.k + 1) ≤ D.exponent_bound_witt_vector_filtration_main := by
    have := Nat.mul_le_mul_left L hw.1
    omega
  have hq : D.exponent_bound_witt_vector_filtration_main + (D.n * D.N + D.N + 1) ≤ D.c := by
    have h1 := D.D_c_upper_bound
    have : D.exponent_bound_witt_vector_filtration_main ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main := Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left (4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1)
      (by omega : 0 < D.t + 1)
    omega
  have h_cc_plus_one_le : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.c_cube_le_k
  obtain ⟨ub, select_local_pick_structure⟩ : ∃ ub, ub = localized_power p (alg_closure p) D.n (β := β) (D.u a) := ⟨_, rfl⟩
  simp only [← select_local_pick_structure] at hP
  have ub_in_weight_submodule : ub ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 1 := by
    rw [select_local_pick_structure, bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.teichmuller_on_variable_eq_frobenius_variable]
    exact over_atom_case.variable_in_valuation_ball hn _
  have d_commutes_ub_pow : ∀ (j : ℕ) W, D.T (ub ^ j * W) = ub ^ j * D.T W := by
    intro j W
    rw [select_local_pick_structure, bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.witt_map_eq_pull_inl, ← map_pow, D.torus_le_image_under_local_hom]
  have h_pullback_eq : D.pullback_hom_alpha_beta ub = d_minus p _ (alg_closure p) (X (D.var_selector (3 * a + 1))) := by
    have intertwining_structured_decomposition_partition_3 : D.var_selector (3 * a + 1) = .inl (.inl (D.u a)) := by simp only [var_selector, h31, h3a, ↓reduceIte]
    rw [intertwining_structured_decomposition_partition_3, select_local_pick_structure, bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.teichmuller_on_variable_eq_frobenius_variable, pullback_hom_alpha_beta, pullback_pos_def_instance.2.2.2.1, rename_X]
  have h_nk_plus_k_bound : D.matrix_image D.k ≤ D.matrix_image D.lipschitz_evaluation_step_threshold_formula := D.matrix_span_monotone (by exact_mod_cast (Nat.le_succ _).trans hw.1)
  have hgen : ∀ {c : ℕ} {A : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)}, A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 c → (D.N + 1) * c ≤ D.lipschitz_evaluation_step_threshold_formula →
      D.evaluation_hom_ext A ∈ D.matrix_image D.lipschitz_evaluation_step_threshold_formula := fun hA h_aeval_eq_submodule =>
    D.matrix_span_monotone (by exact_mod_cast h_aeval_eq_submodule) (D.ideal_power_membership_bound_witt_vector_filtration_main hA)
  have nonvanishing_on_closed_ball : ∀ i, ub * R i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 ((D.k + 1 : ℕ) : ℝ) := fun i =>
    filtered_module_monotone_in_threshold (norm_set_mul ub_in_weight_submodule (hP i).2.2.1) (by push_cast; linarith)
  obtain ⟨W, hW, hdiff⟩ := D.prod_split_sum_type (𝒞 a ⊔ D.kernel_eval_hom) (k := D.k) (w := D.lipschitz_evaluation_step_threshold_formula) ub ub_in_weight_submodule _ R
    (fun i => P i - ub * R i) (fun i => (hP i).2.2.1)
    (fun i => sub_mem (filtered_module_monotone_in_threshold (hP i).2.1 (by linarith)) (filtered_module_monotone_in_threshold (nonvanishing_on_closed_ball i) (by push_cast; linarith)))
    (fun i => by rw [show ub * R i + (P i - ub * R i) = P i by ring]; exact hgen (hP i).2.1 hw.2.1)
    (fun i => hgen (nonvanishing_on_closed_ball i) hw.2.2) (fun i => (mul_le_mul' le_rfl h_nk_plus_k_bound : _ ≤ _) (hP i).2.2.2) e ((D.H + 2) ^ a)
    (by rw [he]; ring)
  rw [Finset.prod_congr rfl fun i _ => show ub * R i + (P i - ub * R i) = P i by ring] at hdiff
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ i, P i - ub ^ e * W := ⟨_, rfl⟩
  rw [← hA] at hdiff
  have hsplit : ∏ i, P i = ub ^ e * W + A := by rw [hA]; ring
  have factorization_eq : ((L : ℕ) : ℝ) * D.k ≤ ((L * (D.k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _)
  have auxiliary_result : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 ((L * (D.k + 1) : ℕ) : ℝ) := by
    rw [hA]
    refine sub_mem (filtered_module_monotone_in_threshold (power_in_filtration_scaled _ fun i => (hP i).2.1) (by rw [← hL]; exact factorization_eq))
      (filtered_module_monotone_in_threshold (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 ub_in_weight_submodule e) hW) ?_)
    rw [← hL]; push_cast; linarith
  have hB := D.single_element_transform_membership_witt_vector_filtration_main_2 𝒞 h𝒞 ha valuation_bound_2 h_l_eq_top auxiliary_result
    ((mul_le_mul' le_rfl (D.matrix_span_monotone (by rw [← hL]; exact_mod_cast h_l_zero_2)) : _ ≤ _) hdiff)
  have h_recursive_bound : ∀ x, x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k' → x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) D.τ (D.bound (3 * a + 1)) →
      x ∈ (Submodule.span (alg_closure p) {d_minus p _ (alg_closure p) (X (D.var_selector (3 * a + 1))) ^ D.finsupp_of_fin_function (3 * a + 1)} ⊔ D.target_submodule_def ⊔
        D.iterate_next (3 * a + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k' → x ∈ D.iterate_next (3 * a + 2) := by
    intro x h1 h2 h3
    unfold iterate_next Witt_null_submodule_construction
    exact bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem.nullspace_membership_step h1 h2 fun _ => h3
  have total_coeff_degree : ∀ {d : ℝ} {F : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)}, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 d → d ≤ D.exponent_bound_witt_vector_filtration_main →
      D.pullback_hom_alpha_beta (D.T F) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k' := by
    intro d F hF hd
    have h1 := D.T_degree_bound 1 1 _ F zero_le_one (fun _ => by simp) hF
    refine filtered_module_monotone_in_threshold (pullback_pos_def_instance.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    have : ((D.exponent_bound_witt_vector_filtration_main + (D.n * D.N + D.N + 1) : ℕ) : ℝ) ≤ D.k' := by exact_mod_cast hq.trans h_cc_plus_one_le
    push_cast at this ⊢
    linarith
  refine h_recursive_bound _ (total_coeff_degree (power_in_filtration_scaled _ fun i => (hP i).2.1) ?_) ?_ ?_
  · have : ((L * D.k : ℕ) : ℝ) ≤ D.exponent_bound_witt_vector_filtration_main := by exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h_l_eq_top
    rw [← hL]; push_cast at this ⊢; linarith
  · have h1 := D.T_degree_bound (D.τ ∘ Sum.inl) D.t _ _ (Nat.cast_nonneg _) (fun l => D.tau_bounds_2 _)
      (power_in_filtration_scaled _ fun i => (hP i).1)
    refine filtered_module_monotone_in_threshold (pullback_pos_def_instance.1 D.τ _ _ h1) (le_of_eq ?_)
    simp only [bound, h31, h3a, ↓reduceIte]
    push_cast
    ring
  · rw [hsplit, map_add, d_commutes_ub_pow, map_add, map_mul, map_pow, h_pullback_eq,
      show D.finsupp_of_fin_function (3 * a + 1) = e by simp only [finsupp_of_fin_function, h31, h3a, ↓reduceIte, he]]
    refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (total_coeff_degree hW ?_)) (submodule_in_filtered_product_nonneg (Nat.cast_nonneg _)
        (Submodule.mem_sup_right hB))
    have : ((L * (D.k + 1) : ℕ) : ℝ) ≤ D.exponent_bound_witt_vector_filtration_main := by exact_mod_cast h_l_eq_top
    rw [← hL]; push_cast at this ⊢; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
