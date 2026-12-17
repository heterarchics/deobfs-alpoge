import Proofs.bound_growth_evaluation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open scoped NNReal

namespace induction_hypothesis_numeric_bounds

variable {T : bounded_height_framework.problem_data} {s : scale_params} {m : ℕ}

theorem half_le_one : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem pi_single_le_one_induction_hypothesis_numeric_bounds (β β' : G.partition_block T.dep) : (Pi.single β (1 : ℝ≥0) : G.partition_block T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | kernel_nonzero_3
  · simp
  · simp [kernel_nonzero_3]

theorem indep_exists_block (h : T.problem_valid) (l : T.ι) : ∃ β : G.partition_block T.dep, G.partition_block.fst_2 β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

theorem card_dep_le_k_sq (h : T.problem_valid) : Fintype.card (G.partition_block T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.partition_block T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.partition_block T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)

theorem le_k_sq (h : T.problem_valid) (U : Finset T.ι) : G.term_ajacic T.dep U ≤ T.k ^ 2 := by
  unfold G.term_ajacic
  exact (Finset.card_le_univ _).trans (card_dep_le_k_sq h)

theorem m_at_least_one (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this

theorem m_le_m_cubed (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := m_at_least_one h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]

theorem abs_A_le_two_m_cubed (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := m_at_least_one h
  have h3 := m_le_m_cubed h
  have hA := h.A
  have h_poly_coeff_nonneg := s.A_pos
  rw [abs_le]; constructor <;> linarith

theorem abs_A_plus_eps_N_le_two_m_cubed (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := m_at_least_one h
  have h3 := m_le_m_cubed h
  have hA := h.A
  have h_poly_coeff_nonneg := s.A_pos
  have h_epsilon_bound : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.ratio_pos_x.le
  have hN := h.N
  have h_eps_pos_2 : 0 < s.ε * s.N := mul_pos s.ε_pos s.ratio_pos_x
  rw [abs_le]; constructor <;> linarith

theorem abs_gamma_N_le_two_m_cubed (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) {γ : ℝ} (h_diag_bound : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := m_at_least_one h
  have h3 := m_le_m_cubed h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right h_diag_bound h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg h_diag_bound s.ratio_pos_x.le
  rw [abs_le]; constructor <;> linarith

theorem abs_A_minus_theta_N_le_two_m_cubed (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) (U : Finset T.ι) {θ : ℝ} (h_siegel_exists : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.term_ajacic T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := m_at_least_one h
  have h3 := m_le_m_cubed h
  have hnb : (G.term_ajacic T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.term_ajacic T.dep U ≤ m ^ 2 := (le_k_sq h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have h_poly_coeff_nonneg := s.A_pos
  have h_counting_bound : (G.term_ajacic T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA h_poly_coeff_nonneg.le (sq_nonneg _)
  have h_poly_ineq_2 : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have h_counting_nonneg : 0 ≤ (G.term_ajacic T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) h_poly_coeff_nonneg.le
  have theta_s_le_theta : θ * s.N ≤ θ := mul_le_of_le_one_right h_siegel_exists h.N
  have theta_s_nonneg : 0 ≤ θ * s.N := mul_nonneg h_siegel_exists s.ratio_pos_x.le
  rw [abs_le]; constructor <;> linarith

theorem satisfies_properties_induction_hypothesis_numeric_bounds_2 (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) (β : G.partition_block T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m (G.scale_params.atom_2 (V := main_hypothesis_structure_valuation_geometric_conditions_2 T) T.dep β α) ∧ extended_graph_type.trivial_flag_extended_graph T (G.scale_params.atom_2 (V := main_hypothesis_structure_valuation_geometric_conditions_2 T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol
  refine ⟨fun β' => ⟨pi_single_le_one_induction_hypothesis_numeric_bounds β β', pi_single_le_one_induction_hypothesis_numeric_bounds β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.partition_block T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact half_le_one

theorem single_beta_satisfies_properties (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) (β : G.partition_block T.dep) :
    extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m (⟨0, 0, Pi.single β 1, 0⟩ : extended_graph_type T) ∧ extended_graph_type.trivial_flag_extended_graph T (⟨0, 0, Pi.single β 1, 0⟩ : extended_graph_type T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol
  refine ⟨fun β' => ⟨zero_le_one, pi_single_le_one_induction_hypothesis_numeric_bounds β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.partition_block T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact half_le_one
  · have := m_le_m_cubed h
    have := m_at_least_one h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity

theorem satisfies_properties_induction_hypothesis_numeric_bounds_3 (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (h_omega_ge_half : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m (G.scale_params.step_indicator_diff_orthogonal_pair_lattice_steps (V := main_hypothesis_structure_valuation_geometric_conditions_2 T) T.dep s ω γ) ∧ extended_graph_type.trivial_flag_extended_graph T (G.scale_params.step_indicator_diff_orthogonal_pair_lattice_steps (V := main_hypothesis_structure_valuation_geometric_conditions_2 T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol
  obtain ⟨l, hl⟩ := h_omega_ge_half
  obtain ⟨β, hβ⟩ := indep_exists_block h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.partition_block.fst_2 β)
  rw [hβ]
  exact hl

theorem satisfies_induction_hypothesis_numeric_bounds (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) {y : main_hypothesis_structure_valuation_geometric_conditions_2 T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (h_siegel_exists : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m (G.scale_params.of_target (V := main_hypothesis_structure_valuation_geometric_conditions_2 T) T.dep s y U θ) := by
  unfold extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := indep_exists_block h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, abs_A_minus_theta_N_le_two_m_cubed h U h_siegel_exists (hθ.trans hk), hy⟩
  · show (if G.partition_block.fst_2 β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.partition_block.fst_2 β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact half_le_one

theorem M_property (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) :
    (G.scale_params.M (V := main_hypothesis_structure_valuation_geometric_conditions_2 T) T.dep s).holds_free_lattice_evaluation (fun a => extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ extended_graph_type.trivial_flag_extended_graph T a) := by
  have h_free_lattice_eval : ∀ β, (G.scale_params.atom_beta_pair (V := main_hypothesis_structure_valuation_geometric_conditions_2 T) T.dep s β).holds_free_lattice_evaluation (fun a => extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ extended_graph_type.trivial_flag_extended_graph T a) :=
    fun β => ⟨satisfies_properties_induction_hypothesis_numeric_bounds_2 h β (abs_A_le_two_m_cubed h), single_beta_satisfies_properties h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := indep_exists_block h.wf l
  have kernel_nonzero_3 : (Finset.univ : Finset (G.partition_block T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.scale_params.M
  split
  · rename_i he
    exact absurd he kernel_nonzero_3
  · exact (boolean_formula.holds_for_append_iff ..).2 ⟨h_free_lattice_eval _, List.forall_mem_map.2 fun β _ => h_free_lattice_eval β⟩

theorem property_lattice_element_properties (h : derivation_valuation_structure_valuation_quadratic_form_bounds T s m) :
    (G.scale_params.computable_with_exp_bound (V := main_hypothesis_structure_valuation_geometric_conditions_2 T) T.dep s).holds_free_lattice_evaluation (fun a => extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ extended_graph_type.trivial_flag_extended_graph T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨M_property h, (boolean_formula.holds_for_cons_iff ..).2 ⟨satisfies_properties_induction_hypothesis_numeric_bounds_3 h (fun _ => le_rfl) ⟨l, half_le_one⟩
    (abs_gamma_N_le_two_m_cubed h zero_le_one (m_at_least_one h)), List.forall_mem_map.2 fun β _ => satisfies_properties_induction_hypothesis_numeric_bounds_2 h β (abs_A_plus_eps_N_le_two_m_cubed h)⟩⟩

end induction_hypothesis_numeric_bounds

open induction_hypothesis_numeric_bounds

theorem m_bound_membership_result : m_bound_membership := fun _ _ _ h => ⟨M_property h, property_lattice_element_properties h⟩

theorem up_preserves_bound_result : up_preserves_bound := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : extended_graph_type T, extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ extended_graph_type.trivial_flag_extended_graph T a → extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ extended_graph_type.option_flagged_extended_graph T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine boolean_formula.holds_free_lattice_evaluation.bind_2 (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have h_mem_prime_factors : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨boolean_formula.holds_free_lattice_evaluation.mono hfix (M_property h), ⟨satisfies_induction_hypothesis_numeric_bounds h h_mem_prime_factors.1.1 h_mem_prime_factors.1.2.1 h_mem_prime_factors.1.2.2 (fun _ => h_mem_prime_factors.2), rfl⟩⟩,
      boolean_formula.holds_free_lattice_evaluation.mono hfix (property_lattice_element_properties h)⟩
  | c ω γ =>
    have h_mem_prime_factors : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨boolean_formula.holds_free_lattice_evaluation.mono hfix (M_property h), hfix _ (satisfies_properties_induction_hypothesis_numeric_bounds_3 h h_mem_prime_factors.1 h_mem_prime_factors.2.1
      (abs_gamma_N_le_two_m_cubed h h_mem_prime_factors.2.2.1 (h_mem_prime_factors.2.2.2.trans hk)))⟩, boolean_formula.holds_free_lattice_evaluation.mono hfix (property_lattice_element_properties h)⟩

theorem up_atom_preserves_bound_result : up_atom_preserves_bound := by
  intro T s m h z U θ h_theta_param
  have h_theta_bounds : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := h_theta_param
  have hfix : ∀ a : extended_graph_type T, extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ extended_graph_type.trivial_flag_extended_graph T a → extended_graph_type.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ extended_graph_type.option_flagged_extended_graph T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨boolean_formula.holds_free_lattice_evaluation.mono hfix (M_property h),
    ⟨satisfies_induction_hypothesis_numeric_bounds h h_theta_bounds.1 h_theta_bounds.2.1 h_theta_bounds.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, boolean_formula.holds_free_lattice_evaluation.mono hfix (property_lattice_element_properties h)⟩

end bounded_height_framework.E.local_field_graph_evaluation
