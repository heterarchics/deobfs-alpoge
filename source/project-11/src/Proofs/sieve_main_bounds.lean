import Proofs.sieve_main_bounds_2

noncomputable section

namespace multivariate_polynomial_homogeneous.sieve_main_bounds
open entropy_decomposition_determinant bounded_height_framework
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open scoped NNReal

variable {T : bounded_height_framework.problem_data} {s : scale_params} {m : ℕ}

private theorem parameter_m_at_least_one (h : sieve_hypotheses_sieve_main_bounds T s m) : (1 : ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.problem_valid_2.card.2.2.trans_le h.tail_span_le_full_span)

private theorem absolute_value_bound_by_two_m_cubed (h : sieve_hypotheses_sieve_main_bounds T s m) {x : ℝ} (h₁ : -(m : ℝ) ≤ x)
    (h₂ : x ≤ (m : ℝ) ^ 3 + m) : |x| ≤ 2 * (m : ℝ) ^ 3 := by
  have hm := parameter_m_at_least_one h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem m_cubed_at_least_one (h : sieve_hypotheses_sieve_main_bounds T s m) : 1 ≤ (m : ℝ) ^ 3 :=
  one_le_pow₀ (parameter_m_at_least_one h)

private theorem index_surjection_onto_labels (h : T.problem_valid) (l : T.ι) : ∃ β : G.partition_block T.dep, G.partition_block.fst_2 β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

private theorem dependency_count_bound (h : T.problem_valid) (U : Finset T.ι) : G.count_in_set T.dep U ≤ T.k ^ 2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (G.partition_block T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1

private theorem element_satisfies_property_from_constraints (h : sieve_hypotheses_sieve_main_bounds T s m) {a : indexed_family_sieve_main_bounds T} (hy : a.y = 0)
    (hle : ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (half_r_s_eq : ∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β)
    (h_snd_eq_zero : |a.β| ≤ 2 * (m : ℝ) ^ 3) : indexed_family_sieve_main_bounds.valid_params_structure T m a :=
  ⟨hle, half_r_s_eq, h_snd_eq_zero, fun _ => hy ▸ h.problem_valid_2.zero⟩

private theorem pi_single_le_one_sieve_main_bounds (β β' : G.partition_block T.dep) :
    (Pi.single β (1 : ℝ≥0) : G.partition_block T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | kernel_nonzero <;> simp [*]

private theorem single_dependency_element_properties (h : sieve_hypotheses_sieve_main_bounds T s m) (β : G.partition_block T.dep) {α : ℝ}
    (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    indexed_family_sieve_main_bounds.valid_params_structure T m (G.scale_params.atom_2 T.dep β α) ∧ indexed_family_sieve_main_bounds.is_trivial_element T (G.scale_params.atom_2 T.dep β α) :=
  ⟨element_satisfies_property_from_constraints h rfl (fun β' => ⟨pi_single_le_one_sieve_main_bounds β β', pi_single_le_one_sieve_main_bounds β β'⟩)
    ⟨β, .inl (by simp [G.scale_params.atom_2])⟩ hα, rfl, le_rfl⟩

private theorem zero_element_properties (h : sieve_hypotheses_sieve_main_bounds T s m) (β : G.partition_block T.dep) :
    indexed_family_sieve_main_bounds.valid_params_structure T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      indexed_family_sieve_main_bounds.is_trivial_element T (⟨0, 0, Pi.single β 1, 0⟩ : indexed_family_sieve_main_bounds T) :=
  ⟨element_satisfies_property_from_constraints h rfl (fun β' => ⟨zero_le_one, pi_single_le_one_sieve_main_bounds β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩

private theorem weighted_element_properties (h : sieve_hypotheses_sieve_main_bounds T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1)
    (half_r_s_eq : ∃ l, 1 / 2 ≤ ω l) (bdd_above_cond : 0 ≤ γ) (hγ : γ ≤ m) :
    indexed_family_sieve_main_bounds.valid_params_structure T m (G.scale_params.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s ω γ) ∧
      indexed_family_sieve_main_bounds.is_trivial_element T (G.scale_params.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := half_r_s_eq
  obtain ⟨β, rfl⟩ := index_surjection_onto_labels h.problem_valid_2 l
  refine ⟨element_satisfies_property_from_constraints h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have : γ * s.N ≤ γ := mul_le_of_le_one_right bdd_above_cond h.lattice_norm_exp_bound
  have := m_cubed_at_least_one h
  exact absolute_value_bound_by_two_m_cubed h (x := γ * s.N) (by nlinarith [s.ratio_pos_x]) (by linarith)

private theorem small_element_property (h : sieve_hypotheses_sieve_main_bounds T s m) {y : tagged_vertex T} {U : Finset T.ι} {θ : ℝ}
    (hU : U.Nonempty) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ m) (hy : y.2 = false → y.1 ∈ T.small) :
    indexed_family_sieve_main_bounds.valid_params_structure T m (G.scale_params.of_target T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := index_surjection_onto_labels h.problem_valid_2 l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [G.scale_params.of_target]
    split_ifs <;> simp
  · simp [G.scale_params.of_target, hl]
  have hnb : (G.count_in_set T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (dependency_count_bound h.problem_valid_2 U).trans (Nat.pow_le_pow_left h.tail_span_le_full_span 2)
  have hA : (G.count_in_set T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m :=
    mul_le_mul hnb h.ack_bound_by_iterate_bounded_complex_field_properties s.A_pos.le (sq_nonneg _)
  have : θ * s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.lattice_norm_exp_bound
  have := mul_nonneg (Nat.cast_nonneg (G.count_in_set T.dep U)) s.A_pos.le
  have := mul_nonneg hθ₀ s.ratio_pos_x.le
  exact absolute_value_bound_by_two_m_cubed h (by simp only [G.scale_params.of_target]; linarith)
    (by simp only [G.scale_params.of_target]; nlinarith)

private theorem M_covers_property_pair (h : sieve_hypotheses_sieve_main_bounds T s m) :
    (G.scale_params.M T.dep s : boolean_formula (indexed_family_sieve_main_bounds T)).holds_free_lattice_evaluation
      (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_trivial_element T a) := by
  have := m_cubed_at_least_one h
  have hβ (β : G.partition_block T.dep) : (G.scale_params.atom_meet T.dep s β : boolean_formula (indexed_family_sieve_main_bounds T)).holds_free_lattice_evaluation
      (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_trivial_element T a) :=
    ⟨single_dependency_element_properties h β (absolute_value_bound_by_two_m_cubed h (by linarith [s.A_pos])
      (by linarith [h.ack_bound_by_iterate_bounded_complex_field_properties])), zero_element_properties h β⟩
  obtain ⟨l⟩ := h.problem_valid_2.ne
  obtain ⟨β₀, -⟩ := index_surjection_onto_labels h.problem_valid_2 l
  unfold G.scale_params.M
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact (boolean_formula.holds_for_append_iff ..).2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩

private theorem covers_property_pair (h : sieve_hypotheses_sieve_main_bounds T s m) :
    (G.scale_params.computable_with_exp_bound T.dep s : boolean_formula (indexed_family_sieve_main_bounds T)).holds_free_lattice_evaluation
      (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_trivial_element T a) := by
  have hm := parameter_m_at_least_one h
  obtain ⟨l⟩ := h.problem_valid_2.ne
  have : s.ε * s.N ≤ 1 := by nlinarith [h.epsilon_upper_bound_one_over_hundred, h.lattice_norm_exp_bound, s.ε_pos, s.ratio_pos_x]
  have := m_cubed_at_least_one h
  refine ⟨M_covers_property_pair h, (boolean_formula.holds_for_cons_iff ..).2 ⟨weighted_element_properties h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => single_dependency_element_properties h β ?_⟩⟩
  exact absolute_value_bound_by_two_m_cubed h (by nlinarith [s.A_pos, s.ε_pos, s.ratio_pos_x])
    (by linarith [h.ack_bound_by_iterate_bounded_complex_field_properties])

theorem both_structures_cover_property_pair (h : sieve_hypotheses_sieve_main_bounds T s m) :
    (G.scale_params.M T.dep s : boolean_formula (indexed_family_sieve_main_bounds T)).holds_free_lattice_evaluation
        (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_trivial_element T a) ∧
      (G.scale_params.computable_with_exp_bound T.dep s : boolean_formula (indexed_family_sieve_main_bounds T)).holds_free_lattice_evaluation
        (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_trivial_element T a) :=
  ⟨M_covers_property_pair h, covers_property_pair h⟩

theorem main_result_sieve_main_bounds : false_branch_membership := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.tail_span_le_full_span
  have hfix (a : indexed_family_sieve_main_bounds T) (ha : indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_trivial_element T a) :
      indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := (M_covers_property_pair h).mono hfix
  have hO := (covers_property_pair h).mono hfix
  refine boolean_formula.holds_free_lattice_evaluation.bind_2 (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, small_element_property h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | c ω γ =>
    obtain ⟨⟨hω, half_r_s_eq, bdd_above_cond, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (weighted_element_properties h hω half_r_s_eq bdd_above_cond (hγ.trans hk))⟩, hO⟩

theorem true_branch_atom_membership_sieve_main_bounds_2 : true_branch_atom_membership_sieve_main_bounds_3 := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a : indexed_family_sieve_main_bounds T) (ha : indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_trivial_element T a) :
      indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨(M_covers_property_pair h).mono hfix, small_element_property h hU hθ₀ (hθ.trans (by exact_mod_cast h.tail_span_le_full_span))
    nofun, .inl rfl⟩, (covers_property_pair h).mono hfix⟩

end multivariate_polynomial_homogeneous.sieve_main_bounds
