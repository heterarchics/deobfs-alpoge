import Proofs.witt_vector_filtration_14
import Proofs.witt_vector_ghost_frobenius
import Proofs.witt_vector_coefficients

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace over_atom_case
open bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership

variable {p : ℕ} [Fact p.Prime]

theorem constant_poly_membership {ι : Type} {n : ℕ} (hn : 0 < n) (l : ι) :
    map_stab p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using polynomial_norm_bound_frobenius_twist_valuation_ideal_membership (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m
      (X l : MvPolynomial ι (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) 1 1 zero_le_one
    fun _ _ => le_rfl

theorem constant_coeff_power_membership_weighted_module_membership {α : Type} {n N : ℕ} (hn : 0 < n) (den : MvPolynomial α (witt_vector_over_Zp p))
    (hN : den.totalDegree ≤ N) :
    (witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (teichm_ller_lift p (fun _ : α => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) den).coeff 0 ^ p ^ (n - 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := eval2_rename_commute (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (id : α → α) den
  rw [rename_id, frobenius_iterate_composed_constant_coeff_eval] at h
  rw [Nat.add_sub_cancel, witt_vector_eval_hom, MvPolynomial.algebraMap_eq, coe_eval₂Hom]
  simp only [id_eq, AlgHom.id_apply] at h
  rw [h]
  refine bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.poly_weight_monotone
      (polynomial_norm_bound_frobenius_twist_valuation_ideal_membership (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m
    (map (frobenius_iterate_composed_with_constant_coeff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m) den) 1 1 zero_le_one fun _ _ => le_rfl) ?_
  rw [one_mul]
  exact_mod_cast (map_totalDegree_le_frobenius_twist_valuation_ideal_membership _ den).trans hN

theorem weight_scaling {ι : Type} {n : ℕ} {ω : ι → ℝ} {t₀ c : ℝ} {A : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ι} (h₀ : 0 ≤ t₀)
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c) : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (t₀ * c) := by
  refine mem_closed_sublevel_iff.2 fun a ha => (weighted_sum_monotone_in_weights hω a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h a ha) h₀)
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

end over_atom_case

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

open bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem (mixed_submodule_monotone module_in_filtration_nonneg one_in_zero_ball)
open bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius (poly_weight_monotone power_in_filtration_scaled)

private theorem valuation_product_bound_witt_vector_filtration_main {w : ℝ} : ∀ {L : ℕ} (x : Fin L → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β)),
    (∀ i, D.evaluation_hom_ext (x i) ∈ D.matrix_image w) → D.evaluation_hom_ext (∏ i, x i) ∈ D.matrix_image (L * w)
  | 0, _, _ => by simpa using D.one_in_zero
  | L + 1, x, hx => by
    rw [Fin.prod_univ_succ, map_mul]
    refine D.matrix_span_monotone (le_of_eq (by push_cast; ring))
        (D.submodule_product_inequality_witt_vector_filtration_main _ _ (Submodule.mul_mem_mul (hx 0)
      (valuation_product_bound_witt_vector_filtration_main (fun i => x i.succ) fun i => hx i.succ)))

private theorem valuation_mul_submodule_shift {M : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field} {a b : ℝ} {x y : D.Field}
    (hx : x ∈ M * D.matrix_image a)
    (hy : y ∈ D.matrix_image b) : x * y ∈ M * D.matrix_image (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (D.submodule_product_inequality_witt_vector_filtration_main a b) : _ ≤ _) h

private theorem valuation_mul_submodule_power {M : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field} {m : ℕ} {a b : ℝ}
    {x y : D.Field}
    (hx : x ∈ M * D.matrix_image a) (hy : y ∈ M ^ m * D.matrix_image b) : x * y ∈ M ^ (m + 1) * D.matrix_image (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm, ← pow_succ'] at h
  exact (mul_le_mul' le_rfl (D.submodule_product_inequality_witt_vector_filtration_main a b) : _ ≤ _) h

private theorem submodule_power_valuation_bound {M : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field} {c : ℝ} (h : M ≤ D.matrix_image c) :
    ∀ m : ℕ, M ^ m ≤ D.matrix_image (m * c)
  | 0 => by simpa using Submodule.one_le.2 D.one_in_zero
  | m + 1 => by
    rw [pow_succ]
    exact (mul_le_mul' (submodule_power_valuation_bound h m) h).trans ((D.submodule_product_inequality_witt_vector_filtration_main _ _).trans
      (D.matrix_span_monotone (le_of_eq (by push_cast; ring))))

private theorem prod_split_sum_type (M : Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field) {k w : ℝ} (u : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β))
    (hu : u ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1) : ∀ (L : ℕ) (r v : Fin L → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β)),
    (∀ i, r i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) → (∀ i, v i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k + 1)) →
    (∀ i, D.evaluation_hom_ext (u * r i + v i) ∈ D.matrix_image w) → (∀ i, D.evaluation_hom_ext (u * r i) ∈ D.matrix_image w) →
    (∀ i, D.evaluation_hom_ext (v i) ∈ M * D.matrix_image w) → ∀ e m : ℕ, e + m = L →
    ∃ W ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (L * (k + 1) - e),
      D.evaluation_hom_ext (∏ i, (u * r i + v i) - u ^ e * W) ∈ M ^ m * D.matrix_image (L * w) := by
  intro L
  induction L with
  | zero =>
    intro r v _ _ _ _ _ e m h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    exact ⟨1, one_in_zero_ball (by simp), by simp⟩
  | succ L ih =>
    intro r v hr boolean_component_weight hx nonvanishing_on_closed_ball norm_bound_2 e m h
    have hx' : ∀ i, u * r i + v i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k + 1) := fun i =>
      add_mem (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hu (hr i)) (by linarith)) (boolean_component_weight i)
    rcases e with _ | e
    · refine ⟨∏ i, (u * r i + v i), ?_, by simp⟩
      have := power_in_filtration_scaled (fun i => u * r i + v i) hx'
      simpa using this
    rcases m with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero, pow_zero, one_mul]
      exact D.valuation_product_bound_witt_vector_filtration_main _ hx
    obtain ⟨W₁, hW₁, h₁⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => boolean_component_weight _)
      (fun i => hx _) (fun i => nonvanishing_on_closed_ball _) (fun i => norm_bound_2 _) e (m + 1) (by omega)
    obtain ⟨W₂, hW₂, h₂⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => boolean_component_weight _)
      (fun i => hx _) (fun i => nonvanishing_on_closed_ball _) (fun i => norm_bound_2 _) (e + 1) m (by omega)
    refine ⟨r 0 * W₁ + v 0 * W₂, add_mem ?_ ?_, ?_⟩
    · exact poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hr 0) hW₁) (by push_cast; linarith)
    · exact poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (boolean_component_weight 0) hW₂) (by push_cast; linarith)
    have e1 : ∏ i, (u * r i + v i) - u ^ (e + 1) * (r 0 * W₁ + v 0 * W₂) =
        (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ e * W₁) * (u * r 0) +
          v 0 * (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ (e + 1) * W₂) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [e1, map_add]
    refine add_mem ?_ ?_
    · rw [map_mul D.evaluation_hom_ext _ (u * r 0)]
      exact (mul_le_mul' le_rfl (D.matrix_span_monotone (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.valuation_mul_submodule_shift h₁ (nonvanishing_on_closed_ball 0))
    · rw [map_mul D.evaluation_hom_ext (v 0)]
      exact (mul_le_mul' le_rfl (D.matrix_span_monotone (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.valuation_mul_submodule_power (norm_bound_2 0) h₂)

private theorem lattice_invariant_bounds {n N T c valuation_maximal_ideal_adjoin : ℕ} (hT : 1 ≤ T) (hB0 : valuation_maximal_ideal_adjoin ≤ T)
    (hc : 4 * (n + 1) * (n * N + 1) * T + n * N + N + 1 ≤ c) :
    1 ≤ (n * N + 1) * T ∧ 2 * ((n * N + 1) * T) ≤ c ∧ n * valuation_maximal_ideal_adjoin * N ≤ (n * N + 1) * T ∧
      n * T - n * valuation_maximal_ideal_adjoin + (n * valuation_maximal_ideal_adjoin + n * (2 * ((n * N + 1) * T) - 1)) ≤ c ∧
      2 * ((n * N + 1) * T) + n * N * (2 * ((n * N + 1) * T)) + (n * T - n * valuation_maximal_ideal_adjoin) * N ≤ 2 * c ^ 2 ∧
      c ^ 2 + n * (2 * ((n * N + 1) * T)) * N ≤ 2 * c ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = n * N + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s * T := ⟨_, rfl⟩
  rw [← hs, mul_assoc (4 * (n + 1)), ← hX] at hc
  rw [← hs, ← hX]
  have hs1 : 1 ≤ s := by omega
  have mul_support_subset : T ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ hs1
  have poly_sum_expr : s ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ hT
  have h4 : 4 * (n + 1) * X = 4 * (n * X) + 4 * X := by ring
  have hnB : n * valuation_maximal_ideal_adjoin ≤ n * T := Nat.mul_le_mul_left _ hB0
  have norm_eq_self : n * T ≤ n * X := Nat.mul_le_mul_left _ mul_support_subset
  have hnN : n * N < s := by omega
  have hNX : n * N * X ≤ s * X := Nat.mul_le_mul_right _ hnN.le
  have h3 : n * valuation_maximal_ideal_adjoin * N ≤ X := by
    calc n * valuation_maximal_ideal_adjoin * N ≤ n * T * N := Nat.mul_le_mul_right _ hnB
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
  have h_degree_le_n : (n * T - n * valuation_maximal_ideal_adjoin) * N ≤ X := by
    calc (n * T - n * valuation_maximal_ideal_adjoin) * N ≤ n * T * N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have e1 : n * N * (2 * X) = 2 * (n * N * X) := by ring
  have e2 : n * (2 * X) * N = 2 * (n * N * X) := by ring
  rw [sq]
  refine ⟨by rw [hX]; exact Nat.mul_le_mul hs1 hT, by omega, h3, by omega, by omega, by omega⟩

private theorem single_element_transform_membership_witt_vector_filtration_main_3 (𝒞 : ℕ → Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field)
    (h𝒞 : D.chain_condition_witt_vector_filtration_main 𝒞) {a : ℕ}
    (ha : a < D.len) (valuation_bound : D.submodule_weight_bounds 𝒞 a) {d : ℕ} (hd : d ≤ D.exponent_bound_witt_vector_filtration_main)
    {A : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β)}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d)
    (hy : D.evaluation_hom_ext A ∈ (𝒞 a ⊔ D.kernel_eval_map) ^ ((D.H + 2) ^ a) * D.matrix_image (D.geometric_decay_bound a)) :
    D.algebra_map_sum_to_triple (D.T A) ∈ D.iterate_next (3 * a + 1) := by
  have hn := D.n_positive
  have pullback_pos_def_instance := D.main_theorem_statement_3 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨valuation_maximal_ideal_adjoin, hB0⟩ : ∃ valuation_maximal_ideal_adjoin, valuation_maximal_ideal_adjoin = (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.geometric_decay_bound a := ⟨_, rfl⟩
  have h_max_ideal_bound : valuation_maximal_ideal_adjoin ≤ D.exponent_bound_witt_vector_filtration_main := by rw [hB0]; have := D.partial_sum_bound_witt_vector_filtration_main ha.le; omega
  have htop : 1 ≤ D.exponent_bound_witt_vector_filtration_main := by
    have : 0 < D.exponent_bound_witt_vector_filtration_main := by unfold exponent_bound_witt_vector_filtration_main lipschitz_evaluation_step_threshold_formula; positivity
    omega
  have hc := D.D_c_upper_bound
  have hq : 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1 ≤ D.c :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D.t + 1)) hc
  obtain ⟨hb1, hbc, heN, h_special_derivation, hK1, hK2⟩ := lattice_invariant_bounds htop h_max_ideal_bound hq
  obtain ⟨b, hb⟩ : ∃ b, b = (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main := ⟨_, rfl⟩
  rw [← hb] at hb1 hbc heN h_special_derivation hK1 hK2
  have h_cc_plus_one_le : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.c_cube_le_k
  have h_t_upper : D.exponent_bound_witt_vector_filtration_main ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_image_bound : 𝒞 a ≤ D.matrix_image D.k := by
    rcases a with _ | a
    · rw [h𝒞.1]; exact bot_le
    · exact (h𝒞.2.1 a (by omega)).1
  have transition_bound : (D.k : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h_cast_left : ((D.N * D.k : ℕ) : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have witt_filter_bound : 𝒞 a ⊔ D.kernel_eval_map ≤ D.matrix_image ((D.N + 1) * D.k : ℕ) :=
    sup_le (h_image_bound.trans (D.matrix_span_monotone transition_bound)) (D.filtration_subgroup_inequality.trans (D.matrix_span_monotone h_cast_left))
  have h_choose_4 : D.evaluation_hom_ext A ∈ D.matrix_image valuation_maximal_ideal_adjoin := by
    have := (mul_le_mul' (D.submodule_power_valuation_bound witt_filter_bound _) le_rfl : _ ≤ _) hy
    exact D.matrix_span_monotone (le_of_eq (by rw [hB0]; push_cast; ring)) (D.submodule_product_inequality_witt_vector_filtration_main _ _ this)
  obtain ⟨vandermonde_and_nonvanishing, h_log_height_nonneg_2, section_degree_bound⟩ := D.submodule_b_characterization h_choose_4
  have h_n_mul_le_lift : D.n * valuation_maximal_ideal_adjoin ≤ D.scaled_exponent_bound := Nat.mul_le_mul_left _ h_max_ideal_bound
  have pred_trace := D.transfer (b := b) (e := D.n * valuation_maximal_ideal_adjoin) hb1 (hbc.trans (by nlinarith [h_cc_plus_one_le])) heN
    (poly_weight_monotone hA (by exact_mod_cast hd.trans h_t_upper))
    (poly_weight_monotone h_log_height_nonneg_2 (by rw [hb]; exact_mod_cast Nat.mul_le_mul_left _ h_max_ideal_bound)) section_degree_bound.symm
  have hQ := valuation_bound _ hy (vandermonde_and_nonvanishing * D.coeff_zero_power ^ (D.scaled_exponent_bound - D.n * valuation_maximal_ideal_adjoin)) (by
    rw [map_mul, section_degree_bound, map_pow]
    conv_rhs => rw [← Nat.add_sub_cancel' h_n_mul_le_lift, pow_add]
    ring)
  have h_theta_3 : D.algebra_map_alpha_to_triple D.coeff_zero_power ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.N :=
    (D.main_theorem_statement_3 _ (Sum.inl_injective.comp Sum.inl_injective)).1 1 D.N _
      (by rw [Pi.one_comp]; exact over_atom_case.constant_coeff_power_membership_weighted_module_membership hn D.den D.den_total_degree_le_n)
  have hE : D.algebra_map_alpha_to_triple D.coeff_zero_power ^ ((D.scaled_exponent_bound - D.n * valuation_maximal_ideal_adjoin) + (D.n * valuation_maximal_ideal_adjoin + D.n * (2 * b - 1))) *
      D.algebra_map_sum_to_triple (D.T A) ∈ (D.iterate_next (3 * a) ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
          ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    have e2 : D.algebra_map_alpha_to_triple D.coeff_zero_power ^ ((D.scaled_exponent_bound - D.n * valuation_maximal_ideal_adjoin) + (D.n * valuation_maximal_ideal_adjoin + D.n * (2 * b - 1))) *
        D.algebra_map_sum_to_triple (D.T A) = (D.algebra_map_alpha_to_triple D.coeff_zero_power ^ (D.n * valuation_maximal_ideal_adjoin + D.n * (2 * b - 1)) * D.algebra_map_sum_to_triple
            (D.T A) -
          D.algebra_map_alpha_to_triple D.coeff_zero_power ^ (D.n * (2 * b)) * D.algebra_map_alpha_to_triple vandermonde_and_nonvanishing) * D.algebra_map_alpha_to_triple
              D.coeff_zero_power ^ (D.scaled_exponent_bound - D.n * valuation_maximal_ideal_adjoin) +
        D.algebra_map_alpha_to_triple (vandermonde_and_nonvanishing * D.coeff_zero_power ^ (D.scaled_exponent_bound - D.n * valuation_maximal_ideal_adjoin)) * D.algebra_map_alpha_to_triple
            D.coeff_zero_power ^ (D.n * (2 * b)) := by
      rw [map_mul, map_pow]
      ring
    rw [e2]
    refine add_mem (mixed_submodule_monotone le_sup_right ?_
      (bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.mul_mem_span_mul_ball_add pred_trace (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_theta_3 _)))
      (mixed_submodule_monotone le_rfl ?_ (bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.mul_mem_span_mul_ball_add hQ
          (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_theta_3 _)))
    · rw [scaled_exponent_bound]; exact_mod_cast hK1
    · exact_mod_cast hK2
  have hdc : d + (D.n * D.N + D.N + 1) ≤ D.c := by
    have : D.exponent_bound_witt_vector_filtration_main ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main :=
        Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hBc : D.algebra_map_sum_to_triple (D.T A) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.c := by
    have h1 := D.T_degree_bound 1 1 _ A zero_le_one (fun _ => by simp) hA
    refine poly_weight_monotone (pullback_pos_def_instance.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    rw [one_mul]; exact_mod_cast hdc
  have h_in_weight_submodule_2 : D.algebra_map_sum_to_triple (D.T A) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.τ D.c := by
    have h0 := over_atom_case.weight_scaling (ω := D.τ ∘ Sum.inl) (Nat.cast_nonneg D.t)
        (fun l => (D.tau_bounds _).2) hA
    have h1 := D.T_degree_bound (D.τ ∘ Sum.inl) D.t _ A (Nat.cast_nonneg _) (fun l => D.tau_bounds _) h0
    refine poly_weight_monotone (pullback_pos_def_instance.1 D.τ _ _ h1) ?_
    have h2 : D.t * (d + (D.n * D.N + D.N + 1)) ≤ D.c := by
      have : D.t * (d + (D.n * D.N + D.N + 1)) ≤
          (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1) := by
        have : D.exponent_bound_witt_vector_filtration_main ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main :=
            Nat.le_mul_of_pos_left _ (by positivity)
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      omega
    have h3 : ((D.t * (d + (D.n * D.N + D.N + 1)) : ℕ) : ℝ) ≤ D.c := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  exact D.valuation_step_lemma (j := 3 * a) (by omega)
      (by rw [scaled_exponent_bound]; exact h_special_derivation) le_rfl hBc h_in_weight_submodule_2 hE

theorem product_elements_transform_membership (𝒞 : ℕ → Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field) (h𝒞 : D.chain_condition_witt_vector_filtration_main 𝒞) {a : ℕ}
    (ha : a < D.len)
    (valuation_bound : D.submodule_weight_bounds 𝒞 a) (P R : Fin ((D.H + 1) * (D.H + 2) ^ a) → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β))
    (hP : ∀ i, P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (D.τ ∘ .inl) (D.γ a) ∧ P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.k ∧
      R i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.k ∧
      D.evaluation_hom_ext (P i - localized_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (D.u a) * R i) ∈ (𝒞 a ⊔ D.kernel_eval_map) * D.matrix_image D.k) :
    D.algebra_map_sum_to_triple (D.T (∏ i, P i)) ∈ D.iterate_next (3 * a + 2) := by
  have hn := D.n_positive
  have h31 : (3 * a + 1) % 3 = 1 := by omega
  have h3a : (3 * a + 1) / 3 = a := by omega
  have pullback_pos_def_instance := D.main_theorem_statement_3 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨L, hL⟩ : ∃ L, L = (D.H + 1) * (D.H + 2) ^ a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D.H * (D.H + 2) ^ a := ⟨_, rfl⟩
  have hw : D.k + 1 ≤ D.lipschitz_evaluation_step_threshold_formula ∧ (D.N + 1) * D.k ≤ D.lipschitz_evaluation_step_threshold_formula ∧ (D.N + 1) * (D.k + 1) ≤ D.lipschitz_evaluation_step_threshold_formula := by
    unfold lipschitz_evaluation_step_threshold_formula
    exact ⟨by nlinarith, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _),
        Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have h_l_zero_2 : L * D.lipschitz_evaluation_step_threshold_formula ≤ D.geometric_decay_bound a := by
    have h1 := D.bound_decreasing_step ha
    have h2 : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : L * D.lipschitz_evaluation_step_threshold_formula ≤ D.lipschitz_evaluation_step_threshold_formula * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    omega
  have h_product_bound := D.partial_sum_bound_witt_vector_filtration_main ha.le
  have h_l_eq_top : L * (D.k + 1) ≤ D.exponent_bound_witt_vector_filtration_main := by
    have := Nat.mul_le_mul_left L hw.1
    omega
  have hq : D.exponent_bound_witt_vector_filtration_main + (D.n * D.N + D.N + 1) ≤ D.c := by
    have h1 := D.D_c_upper_bound
    have : D.exponent_bound_witt_vector_filtration_main ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main :=
        Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left (4 * (D.n + 1) *
        (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1)
      (by omega : 0 < D.t + 1)
    omega
  have h_cc_plus_one_le : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.c_cube_le_k
  obtain ⟨ub, select_local_pick_structure⟩ : ∃ ub, ub = localized_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (β := β) (D.u a) := ⟨_, rfl⟩
  simp only [← select_local_pick_structure] at hP
  have ub_in_weight_submodule : ub ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
    rw [select_local_pick_structure, bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.ghost_component_of_variable_frobenius_twist_valuation_ideal_membership]
    exact over_atom_case.constant_poly_membership hn _
  have d_commutes_ub_pow : ∀ (j : ℕ) W, D.T (ub ^ j * W) = ub ^ j * D.T W := by
    intro j W
    rw [select_local_pick_structure, bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.witt_map_eq_pull_inl, ← map_pow, D.torus_le_image_under_local_hom]
  have h_pullback_eq : D.algebra_map_sum_to_triple ub = map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (D.choose_witness (3 * a + 1))) := by
    have intertwining_structured_decomposition_partition_3 : D.choose_witness (3 * a + 1) = .inl (.inl (D.u a)) := by
      simp only [choose_witness, h31, h3a, ↓reduceIte]
    rw [intertwining_structured_decomposition_partition_3, select_local_pick_structure, bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.ghost_component_of_variable_frobenius_twist_valuation_ideal_membership, algebra_map_sum_to_triple, pullback_pos_def_instance.2.2.2.1, rename_X]
  have h_nk_plus_k_bound : D.matrix_image D.k ≤ D.matrix_image D.lipschitz_evaluation_step_threshold_formula :=
      D.matrix_span_monotone (by exact_mod_cast (Nat.le_succ _).trans hw.1)
  have hgen : ∀ {c : ℕ} {A : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β)}, A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c → (D.N + 1) * c ≤
      D.lipschitz_evaluation_step_threshold_formula →
      D.evaluation_hom_ext A ∈ D.matrix_image D.lipschitz_evaluation_step_threshold_formula := fun hA h_aeval_eq_submodule =>
    D.matrix_span_monotone (by exact_mod_cast h_aeval_eq_submodule) (D.ideal_power_membership_bound_witt_vector_filtration_main hA)
  have nonvanishing_on_closed_ball : ∀ i, ub * R i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((D.k + 1 : ℕ) : ℝ) := fun i =>
    poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ub_in_weight_submodule (hP i).2.2.1) (by push_cast; linarith)
  obtain ⟨W, hW, hdiff⟩ := D.prod_split_sum_type (𝒞 a ⊔ D.kernel_eval_map) (k := D.k) (w := D.lipschitz_evaluation_step_threshold_formula) ub ub_in_weight_submodule _ R
    (fun i => P i - ub * R i) (fun i => (hP i).2.2.1)
    (fun i => sub_mem (poly_weight_monotone (hP i).2.1 (by linarith))
        (poly_weight_monotone (nonvanishing_on_closed_ball i) (by push_cast; linarith)))
    (fun i => by rw [show ub * R i + (P i - ub * R i) = P i by ring]; exact hgen (hP i).2.1 hw.2.1)
    (fun i => hgen (nonvanishing_on_closed_ball i) hw.2.2) (fun i => (mul_le_mul' le_rfl h_nk_plus_k_bound : _ ≤ _) (hP i).2.2.2) e
        ((D.H + 2) ^ a)
    (by rw [he]; ring)
  rw [Finset.prod_congr rfl fun i _ => show ub * R i + (P i - ub * R i) = P i by ring] at hdiff
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ i, P i - ub ^ e * W := ⟨_, rfl⟩
  rw [← hA] at hdiff
  have hsplit : ∏ i, P i = ub ^ e * W + A := by rw [hA]; ring
  have factorization_eq : ((L : ℕ) : ℝ) * D.k ≤ ((L * (D.k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _)
  have auxiliary_result : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((L * (D.k + 1) : ℕ) : ℝ) := by
    rw [hA]
    refine sub_mem (poly_weight_monotone (power_in_filtration_scaled _ fun i => (hP i).2.1)
        (by rw [← hL]; exact factorization_eq))
      (poly_weight_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 ub_in_weight_submodule e) hW) ?_)
    rw [← hL]; push_cast; linarith
  have hB := D.single_element_transform_membership_witt_vector_filtration_main_3 𝒞 h𝒞 ha valuation_bound h_l_eq_top auxiliary_result
    ((mul_le_mul' le_rfl (D.matrix_span_monotone (by rw [← hL]; exact_mod_cast h_l_zero_2)) : _ ≤ _) hdiff)
  have h_recursive_bound : ∀ x, x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.k' → x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.τ (D.bound (3 * a + 1)) →
      x ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (D.choose_witness (3 * a + 1))) ^ D.degree_bound_polynomial_unit_cancellation (3 * a + 1)} ⊔
          D.target_submodule_def ⊔
        D.iterate_next (3 * a + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.k' → x ∈ D.iterate_next (3 * a + 2) := by
    intro x h1 h2 h3
    unfold iterate_next p_adic_null_submodule
    exact bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.null_space_step h1 h2 fun _ => h3
  have total_coeff_degree : ∀ {d : ℝ} {F : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n (α ⊕ β)}, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d → d ≤ D.exponent_bound_witt_vector_filtration_main →
      D.algebra_map_sum_to_triple (D.T F) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D.k' := by
    intro d F hF hd
    have h1 := D.T_degree_bound 1 1 _ F zero_le_one (fun _ => by simp) hF
    refine poly_weight_monotone (pullback_pos_def_instance.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    have : ((D.exponent_bound_witt_vector_filtration_main + (D.n * D.N + D.N + 1) : ℕ) : ℝ) ≤ D.k' := by exact_mod_cast hq.trans h_cc_plus_one_le
    push_cast at this ⊢
    linarith
  refine h_recursive_bound _ (total_coeff_degree (power_in_filtration_scaled _ fun i => (hP i).2.1) ?_) ?_ ?_
  · have : ((L * D.k : ℕ) : ℝ) ≤ D.exponent_bound_witt_vector_filtration_main := by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h_l_eq_top
    rw [← hL]; push_cast at this ⊢; linarith
  · have h1 := D.T_degree_bound (D.τ ∘ Sum.inl) D.t _ _ (Nat.cast_nonneg _) (fun l => D.tau_bounds _)
      (power_in_filtration_scaled _ fun i => (hP i).1)
    refine poly_weight_monotone (pullback_pos_def_instance.1 D.τ _ _ h1) (le_of_eq ?_)
    simp only [bound, h31, h3a, ↓reduceIte]
    push_cast
    ring
  · rw [hsplit, map_add, d_commutes_ub_pow, map_add, map_mul, map_pow, h_pullback_eq,
      show D.degree_bound_polynomial_unit_cancellation (3 * a + 1) = e by simp only [degree_bound_polynomial_unit_cancellation, h31, h3a, ↓reduceIte, he]]
    refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (total_coeff_degree hW ?_)) (module_in_filtration_nonneg (Nat.cast_nonneg _)
        (Submodule.mem_sup_right hB))
    have : ((L * (D.k + 1) : ℕ) : ℝ) ≤ D.exponent_bound_witt_vector_filtration_main := by exact_mod_cast h_l_eq_top
    rw [← hL]; push_cast at this ⊢; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

private theorem existence_of_bounded_approximant_witt_vector_filtration_main {r w : D.Field} (hr : r ∈ D.kernel_eval_map)
    (hw : w ∈ D.matrix_image D.exponent_bound_witt_vector_filtration_main) :
    ∃ Q : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeff_zero_power ^ D.scaled_exponent_bound * (r * w) ∧
      D.algebra_map_alpha_to_triple Q ∈ (D.iterate_next 0 ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main := by
      calc (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main = 1 * ((D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.D_c_upper_bound)
  have degree_le_x : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.exponent_bound_witt_vector_filtration_main := by
      have hw : D.k ≤ D.lipschitz_evaluation_step_threshold_formula := by
        unfold lipschitz_evaluation_step_threshold_formula
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold exponent_bound_witt_vector_filtration_main
      calc D.k ≤ D.lipschitz_evaluation_step_threshold_formula := hw
        _ ≤ 2 * D.lipschitz_evaluation_step_threshold_formula := by omega
        _ ≤ 2 * D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.exponent_bound_witt_vector_filtration_main ≤ (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.c_cube_le_k)))
  obtain ⟨Z, -, hz_property, morphism_evaluation_at_points⟩ := D.existence_of_lifting_in_filtration hr degree_le_x
  obtain ⟨O, hO, h_degree_bound_14⟩ := D.submodule_b_characterization hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, hz_property, h_degree_bound_14, scaled_exponent_bound]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right morphism_evaluation_at_points) ?_
  have h_comap_bound : D.algebra_map_alpha_to_triple O ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main : ℕ) :=
    ((D.main_theorem_statement_3 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine bounded_height_framework.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.poly_weight_monotone h_comap_bound ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem chain_of_submodules_trivial (𝒞 : ℕ → Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field) (h𝒞 : D.chain_condition_witt_vector_filtration_main 𝒞) : D.submodule_weight_bounds 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.matrix_image (D.geometric_decay_bound 0) ≤ D.matrix_image D.exponent_bound_witt_vector_filtration_main :=
    D.matrix_span_monotone (by
      exact_mod_cast Nat.le_of_add_right_le (D.partial_sum_bound_witt_vector_filtration_main (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.coeff_zero_power ^ D.scaled_exponent_bound * y ∧
      D.algebra_map_alpha_to_triple Q' ∈ (D.iterate_next 0 ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.existence_of_bounded_approximant_witt_vector_filtration_main hr (hle hw)) ?_
    rintro x z ⟨restricted_subring_mem, hx, hQx⟩ ⟨restricted_subring_def, hz, hQz⟩
    exact ⟨restricted_subring_mem + restricted_subring_def, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds

end
