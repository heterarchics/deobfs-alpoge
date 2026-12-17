import Proofs.assignment_weight_existence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting relative_rank_complement)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

namespace lattice_node_weight_bounds

theorem expression_node_count_additivity_on_meet {α : Type} (a b : galois_setting α) : expression_node_count (a ⊓ b) = expression_node_count a + expression_node_count b := rfl
theorem expression_node_count_of_atom {α : Type} (a : α) : expression_node_count (galois_setting.atom a) = 1 := rfl
theorem membership_of_meet {α : Type} (q : α → Prop) (a b : galois_setting α) : (a ⊓ b).holds_free_lattice_evaluation q ↔ a.holds_free_lattice_evaluation q ∧ b.holds_free_lattice_evaluation q := Iff.rfl

theorem expression_node_count_of_sup_list {α : Type} (x₀ : galois_setting α) : ∀ l : List (galois_setting α), expression_node_count (galois_setting.supList x₀ l) = expression_node_count x₀ + (l.map expression_node_count).sum
  | [] => by simp [galois_setting.supList]
  | a :: l => by
    have ih := expression_node_count_of_sup_list x₀ l
    simp only [galois_setting.supList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, expression_node_count, ih]
    omega

theorem list_operation_preserves_predicate {α : Type} {q : α → Prop} (x₀ : galois_setting α) (h₀ : x₀.holds_free_lattice_evaluation q) :
    ∀ l : List (galois_setting α), (∀ w ∈ l, w.holds_free_lattice_evaluation q) → (galois_setting.supList x₀ l).holds_free_lattice_evaluation q
  | [], _ => by simpa [galois_setting.supList] using h₀
  | a :: l, h => by
    have ih := list_operation_preserves_predicate x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [galois_setting.supList] at ih ⊢
    simp only [List.foldr_cons, galois_setting.holds_free_lattice_evaluation]
    exact ⟨h a (by simp), ih⟩

theorem bound_on_K_measure {ι V : Type} (o : V) (r : rule_2 ι V) (c : ℕ) (h : ∀ f ∈ r.pl, expression_node_count f.P ≤ c) :
    expression_node_count (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (rule_entry ι V), (∀ f ∈ L, expression_node_count f.P ≤ c) →
      ((L.map fun f => f.P ⊓ galois_setting.atom (move_type.t o {f.ϖ} (f.g + r.θ))).map expression_node_count).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, expression_node_count_additivity_on_meet, expression_node_count_of_atom]
      nlinarith
  unfold rule_2.K
  rw [expression_node_count_of_sup_list, expression_node_count_of_atom]
  exact Nat.add_le_add_left (key r.pl h) 1

theorem K_satisfies_predicate {ι V : Type} (o : V) (r : rule_2 ι V) (q : move_type ι V → Prop) (hc : q (move_type.c r.ω r.γ))
    (intertwining_structured_decomposition_partition_3 : ∀ f ∈ r.pl, f.P.holds_free_lattice_evaluation q ∧ q (move_type.t o {f.ϖ} (f.g + r.θ))) : (r.K o).holds_free_lattice_evaluation q := by
  unfold rule_2.K
  refine list_operation_preserves_predicate (q := q) (galois_setting.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (membership_of_meet q _ _).2 ⟨(intertwining_structured_decomposition_partition_3 f hf).1, (intertwining_structured_decomposition_partition_3 f hf).2⟩

section residue_subfield
variable {k s : ℕ}

private theorem inverse_twelve_k_sq_positive (hk : 1 ≤ k) : 0 < inverse_twelve_k_sq k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold inverse_twelve_k_sq; positivity

theorem inverse_twelve_k_sq_at_most_one (hk : 1 ≤ k) : inverse_twelve_k_sq k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold inverse_twelve_k_sq
  rw [div_le_one (by positivity)]
  nlinarith

private theorem geometric_decay_term_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ constant_map_preserves_degree_bound k s j := by
  have he := inverse_twelve_k_sq_positive hk
  unfold constant_map_preserves_degree_bound constant_polynomial_is_bounded
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

theorem geometric_decay_term_at_most_one (hk : 1 ≤ k) (j : ℕ) : constant_map_preserves_degree_bound k s j ≤ 1 := by
  have he0 := inverse_twelve_k_sq_positive hk
  have he1 := inverse_twelve_k_sq_at_most_one hk
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold constant_map_preserves_degree_bound constant_polynomial_is_bounded
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ inverse_twelve_k_sq k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : inverse_twelve_k_sq k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem base_scale_factor_nonneg (hk : 1 ≤ k) : 0 ≤ base_scale_factor k s := by
  unfold base_scale_factor
  exact div_nonneg (mul_nonneg (geometric_decay_term_nonneg hk 1) (inverse_twelve_k_sq_positive hk).le) (by positivity)

theorem base_scale_factor_le_one (hk : 1 ≤ k) : base_scale_factor k s ≤ 1 := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold base_scale_factor
  rw [div_le_one (by positivity)]
  have := mul_le_mul (geometric_decay_term_at_most_one (s := s) hk 1) (inverse_twelve_k_sq_at_most_one hk) (inverse_twelve_k_sq_positive hk).le zero_le_one
  nlinarith

theorem linear_weighted_base_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ linear_weighted_base k s j :=
  mul_nonneg (by positivity) (base_scale_factor_nonneg hk)

theorem linear_weighted_base_le_one_plus_two_k (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : linear_weighted_base k s j ≤ 1 + 2 * k := by
  unfold linear_weighted_base
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := base_scale_factor_nonneg (s := s) hk
  have h3 := base_scale_factor_le_one (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - base_scale_factor k s)]

theorem nonneg_gap_le_k (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : nonneg_gap k s j G ≤ k := by
  unfold nonneg_gap gap_expression
  have hc := geometric_decay_term_at_most_one (s := s) hk j
  have hc' := geometric_decay_term_nonneg (s := s) hk (j - 1)
  have hθ := base_scale_factor_nonneg (s := s) hk
  have h_min_spec : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h_g_le_k : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg h_min_spec (by linarith : (0 : ℝ) ≤ 2 * constant_map_preserves_degree_bound k s (j - 1) + 4 * base_scale_factor k s),
    mul_le_mul_of_nonneg_left hc h_min_spec]

theorem affine_bound_expr_nonneg (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ affine_bound_expr k s j γ' := by
  unfold affine_bound_expr
  have := mul_nonneg (geometric_decay_term_nonneg (s := s) hk j) hγ
  have := linear_weighted_base_nonneg (s := s) hk j
  have := base_scale_factor_nonneg (s := s) hk
  linarith

theorem bound_le_k_sq_plus_2k_plus_2 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    affine_bound_expr k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold affine_bound_expr
  have := mul_le_mul (geometric_decay_term_at_most_one (s := s) hk j) hγ' hγ zero_le_one
  have := linear_weighted_base_le_one_plus_two_k hk hs j
  have := base_scale_factor_le_one (s := s) hk
  linarith

theorem lower_bound_lattice_node_weight_bounds (hd_one_one : parameter_growth_conditions) (hk : 1 ≤ k) (hs : s ≤ k) : k ^ 2 + 2 * k + 2 ≤ tower_height k := by
  have := (hd_one_one k s hk hs).2.2.2.2.2.1
  nlinarith

theorem arithmetic_ineq_w_plus_k_plus_g (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith

end residue_subfield


section cone_target_map
variable {ι V : Type}
theorem iff_t (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (move_type.t z T θ : move_type ι V).density_condition_good_points_density R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem iff_c (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (move_type.c ω γ : move_type ι V).density_condition_good_points_density R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem iff_t_membership (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (move_type.t z T θ : move_type ι V).closure_under_ops_analytic_closure_operations A ↔ z ∈ A := Iff.rfl
theorem c_always_holds (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (move_type.c ω γ : move_type ι V).closure_under_ops_analytic_closure_operations A := trivial
end cone_target_map

section main_structure_instance_transcendence_size_parameter
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def non_inr_inl_set (ι : Type) (s B : ℕ) : Set (generator_map_coefficient_valuation_bounds ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}

def full_data_transcendence_bounded_freeness (ι κ φ : Type) (s B k : ℕ) (a : move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s B)) : Prop :=
  a.density_condition_good_points_density (tower_height k) ∧ a.closure_under_ops_analytic_closure_operations (non_inr_inl_set ι s B)

theorem inl_unit_in_non_inr_inl (B : ℕ) : (Sum.inl () : generator_map_coefficient_valuation_bounds ι s B) ∈ non_inr_inl_set ι s B := by simp [non_inr_inl_set]
theorem inr_inr_in_non_inr_inl (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : generator_map_coefficient_valuation_bounds ι s B) ∈ non_inr_inl_set ι s B := by simp [non_inr_inl_set]

theorem deep_inr_belongs_to_prefix_filter_set (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : compatible_norm_map_structure ι κ φ s) ∈ prefix_filter_set κ i := by
  simp [prefix_filter_set]
theorem deep_inr_belongs_to_special_nodes_set : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : compatible_norm_map_structure ι κ φ s) ∈ special_nodes_set κ := by
  simp [special_nodes_set]

theorem weight_lower_upper_bound (hR : 3 ≤ tower_height k) (x : index_data_structure ι φ s k) (l : ι) :
    2 / (tower_height k : ℝ) ≤ (normalized_index_value x l : ℝ) ∧ (normalized_index_value x l : ℝ) ≤ 1 - 1 / (tower_height k : ℝ) := by
  have ratio_le_sum_cross : (x.1 l : ℕ) < tower_height k := (x.1 l).isLt
  have exponential_inverse_for_level_two : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ tower_height k := by
    have : max 2 (x.1 l : ℕ) ≤ tower_height k - 1 := max_le (by omega) (by omega)
    omega
  have e : (normalized_index_value x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (tower_height k : ℝ) := by
    rw [normalized_index_value, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have r_nonneg : (0 : ℝ) < tower_height k := by exact_mod_cast (show 0 < tower_height k by omega)
  have h_two_le_max : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast exponential_inverse_for_level_two
  have h_m_le_n : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ tower_height k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right h_two_le_max r_nonneg.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one r_nonneg]
  exact h_m_le_n

theorem weight_combined_decomposition (x : index_data_structure ι φ s k) (l : compatible_norm_map_structure ι κ φ s) : (∃ l', node_scale_map x l = normalized_index_value x l') ∨ node_scale_map x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

theorem weight_alt_bound (hR : 3 ≤ tower_height k) (x : index_data_structure ι φ s k) (l : compatible_norm_map_structure ι κ φ s) :
    2 / (tower_height k : ℝ) ≤ (node_scale_map x l : ℝ) ∧ (node_scale_map x l : ℝ) ≤ 1 := by
  have r_nonneg : (0 : ℝ) < tower_height k := by exact_mod_cast (show 0 < tower_height k by omega)
  have valuation_compat_expansion : (3 : ℝ) ≤ tower_height k := by exact_mod_cast hR
  rcases weight_combined_decomposition x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := weight_lower_upper_bound hR x l'
    have hp : 0 ≤ 1 / (tower_height k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one r_nonneg]; linarith, le_rfl⟩

private theorem le_one_transcendence_size_parameter (hR : 3 ≤ tower_height k) (x : index_data_structure ι φ s k) (l : compatible_norm_map_structure ι κ φ s) : node_scale_map x l ≤ 1 := by
  have := (weight_alt_bound hR x l).2
  exact_mod_cast this

theorem component_nonneg_and_bounded (hk : 1 ≤ k) (x : index_data_structure ι φ s k) (i : Fin s) : 0 ≤ normalized_coordinate_transcendence_size_parameter x i ∧ normalized_coordinate_transcendence_size_parameter x i ≤ (k : ℝ) ^ 2 := by
  have r_nonneg : (0 : ℝ) < tower_height k := by exact_mod_cast (show 0 < tower_height k from Nat.one_le_two_pow)
  have ratio_le_sum_cross : (x.2.1 i : ℕ) ≤ k * k * tower_height k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have coord_i_le_k_sq : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * tower_height k := by
    rw [sq]; exact_mod_cast ratio_le_sum_cross
  unfold normalized_coordinate_transcendence_size_parameter
  exact ⟨by positivity, by rw [div_le_iff₀ r_nonneg]; exact coord_i_le_k_sq⟩


theorem base_measure_equals_exp_formula (i : Fin s) :
    expression_node_count (atom_collection κ n i : galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)))) = 1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)))),
      (∀ b, expression_node_count (f b) = 1) → ((L.map f).map expression_node_count).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold atom_collection
  rw [expression_node_count_of_sup_list, expression_node_count_of_atom, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem partition_element_structure (x : index_data_structure ι φ s k) (i : Fin s) (P : galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k))))
    {f : rule_entry (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k))} (hf : f ∈ (make_rule κ n x i P).pl) :
    f.P = P ⊓ atom_collection κ n i ⊓ scaled_zeta_value κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = nonneg_gap k s j (x.2.2.1 i f') := by
  simp only [make_rule, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

theorem partition_list_length_bounded (hφ : Fintype.card φ ≤ k) (x : index_data_structure ι φ s k) (i : Fin s)
    (P : galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)))) : (make_rule κ n x i P).pl.length ≤ k := by
  simp only [make_rule, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

theorem partition_K_measure_bound (hφ : Fintype.card φ ≤ k) (x : index_data_structure ι φ s k) (i : Fin s)
    (P : galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)))) :
    expression_node_count ((make_rule κ n x i P).K (.inl ())) ≤ 1 + k * (expression_node_count P + (1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := bound_on_K_measure (Sum.inl ()) (make_rule κ n x i P) (expression_node_count P + (1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(partition_element_structure x i P hf).1, expression_node_count_additivity_on_meet, expression_node_count_additivity_on_meet, base_measure_equals_exp_formula]; exact le_rfl)
  have hl := partition_list_length_bounded (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem cumulative_measure_recurrence_lattice_node_weight_bounds (x : index_data_structure ι φ s k) (j : ℕ) : recursive_intersection κ n x (j + 1) =
    if h : j < s then recursive_intersection κ n x j ⊓ rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, h⟩ else recursive_intersection κ n x j := rfl

theorem iterative_evaluation_growth_bound (hφ : Fintype.card φ ≤ k) (x : index_data_structure ι φ s k) : ∀ j : ℕ,
    expression_node_count (recursive_intersection κ n x j) + (1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := iterative_evaluation_growth_bound hφ x j
    rw [cumulative_measure_recurrence_lattice_node_weight_bounds]
    split_ifs with h
    · rw [expression_node_count_additivity_on_meet]
      have hK : expression_node_count (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, h⟩) ≤
          1 + k * (expression_node_count (recursive_intersection κ n x j) + (1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 2) :=
        partition_K_measure_bound hφ x ⟨j, h⟩ (recursive_intersection κ n x j)
      calc expression_node_count (recursive_intersection κ n x j) + expression_node_count (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨j, h⟩) + (1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (expression_node_count (recursive_intersection κ n x j) + (1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 3) := arithmetic_ineq_w_plus_k_plus_g _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem cumulative_measure_as_sum (x : index_data_structure ι φ s k) : ∀ j : ℕ, expression_node_count (recursive_intersection κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then expression_node_count (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, cumulative_measure_recurrence_lattice_node_weight_bounds]
    split_ifs with h
    · rw [expression_node_count_additivity_on_meet, cumulative_measure_as_sum x j]; omega
    · rw [cumulative_measure_as_sum x j]; omega

theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 (hd_one_one : parameter_growth_conditions) (hk : 1 ≤ k) (hs : s ≤ k) (hι : Fintype.card ι ≤ k) (hφ : Fintype.card φ ≤ k)
    (hnk : n ≤ k) (x : index_data_structure ι φ s k) : ((List.finRange s).map fun i => expression_node_count (rule_kernel_hilbert_nullstellensatz_core κ n x i)).sum ≤ tower_height k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, expression_node_count (rule_kernel_hilbert_nullstellensatz_core κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then expression_node_count (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then expression_node_count (rule_kernel_hilbert_nullstellensatz_core κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := cumulative_measure_as_sum (κ := κ) (n := n) x s
  have h3 := iterative_evaluation_growth_bound (κ := κ) (n := n) hφ x s
  have hB := ((hd_one_one k s hk hs).2.2.2.2.1 (Fintype.card ι) n hι hnk).2.2
  have h4 : (k + 2) ^ s ≤ (k + 2) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι ≤ (block_count_with_ceil (Fintype.card ι) n k s + 2) ^ k :=
    (Nat.pow_le_pow_left (by unfold block_count_from_fintype; omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have reduction_coordinate_height_dichotomy : (k + 2) ^ s * ((1 + (block_count_from_fintype ι n s k + 1) ^ Fintype.card ι) + 4) ≤
      (k + 2) ^ (2 * k + 2) * ((block_count_with_ceil (Fintype.card ι) n k s + 2) ^ k + 8) :=
    Nat.mul_le_mul h4 (by omega)
  omega

section gt_implies_trivial_gt
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ tower_height k) (valuation_compat_expansion : 3 ≤ tower_height k)
include hk hR

theorem global_element_satisfies_property : (scaled_zeta_value κ n : galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)))).holds_free_lattice_evaluation (full_data_transcendence_bounded_freeness ι κ φ s (block_count_from_fintype ι n s k) k) :=
  ⟨(iff_t _ _ _ _).2 ⟨⟨_, deep_inr_belongs_to_special_nodes_set⟩, base_scale_factor_nonneg hk, by nlinarith [base_scale_factor_le_one (s := s) hk]⟩, inl_unit_in_non_inr_inl _⟩

theorem indexed_element_satisfies_property_lattice_node_weight_bounds (i : Fin s) :
    (atom_collection κ n i : galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)))).holds_free_lattice_evaluation (full_data_transcendence_bounded_freeness ι κ φ s (block_count_from_fintype ι n s k) k) := by
  have h0 := base_scale_factor_nonneg (s := s) hk
  have h1 := base_scale_factor_le_one (s := s) hk
  unfold atom_collection
  refine list_operation_preserves_predicate (q := full_data_transcendence_bounded_freeness ι κ φ s (block_count_from_fintype ι n s k) k) _ ?_ _ ?_
  · exact ⟨(iff_t _ _ _ _).2 ⟨⟨_, deep_inr_belongs_to_prefix_filter_set i⟩, by linarith, by nlinarith⟩, inr_inr_in_non_inr_inl _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(iff_t _ _ _ _).2 ⟨⟨_, deep_inr_belongs_to_prefix_filter_set i⟩, by linarith, by nlinarith⟩, inr_inr_in_non_inr_inl _ i _⟩

include hs valuation_compat_expansion in
theorem partition_K_inherits_property (x : index_data_structure ι φ s k) (i : Fin s) (P : galois_setting (move_type (compatible_norm_map_structure ι κ φ s) (generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k))))
    (hP : P.holds_free_lattice_evaluation (full_data_transcendence_bounded_freeness ι κ φ s (block_count_from_fintype ι n s k) k)) :
    ((make_rule κ n x i P).K (.inl ())).holds_free_lattice_evaluation (full_data_transcendence_bounded_freeness ι κ φ s (block_count_from_fintype ι n s k) k) := by
  have h0 := base_scale_factor_nonneg (s := s) hk
  have h1 := base_scale_factor_le_one (s := s) hk
  have hg := component_nonneg_and_bounded hk x i
  apply K_satisfies_predicate
  · refine ⟨(iff_c _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, c_always_holds _ _ _⟩
    · show indicator_weight_hilbert_nullstellensatz_core κ x i l ≤ 1
      unfold indicator_weight_hilbert_nullstellensatz_core
      split_ifs
      exacts [le_one_transcendence_size_parameter valuation_compat_expansion x l, zero_le_one]
    · show 1 / 2 ≤ indicator_weight_hilbert_nullstellensatz_core κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold indicator_weight_hilbert_nullstellensatz_core
      rw [if_pos (deep_inr_belongs_to_prefix_filter_set i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact affine_bound_expr_nonneg hk _ hg.1
    · exact (bound_le_k_sq_plus_2k_plus_2 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := partition_element_structure x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, indexed_element_satisfies_property_lattice_node_weight_bounds hk hR i⟩, global_element_satisfies_property hk hR⟩
    · have hG := nonneg_gap_le_k (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(iff_t _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inl_unit_in_non_inr_inl _⟩
      · show 0 ≤ f.g + base_scale_factor k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + base_scale_factor k s ≤ _
        rw [hgf]
        nlinarith

include hs valuation_compat_expansion in
theorem iterated_derivative_bound_lattice_node_weight_bounds (x : index_data_structure ι φ s k) : ∀ j : ℕ, (recursive_intersection κ n x j).holds_free_lattice_evaluation (full_data_transcendence_bounded_freeness ι κ φ s (block_count_from_fintype ι n s k) k)
  | 0 => global_element_satisfies_property hk hR
  | j + 1 => by
    rw [cumulative_measure_recurrence_lattice_node_weight_bounds]
    split_ifs with h
    · exact (membership_of_meet _ _ _).2 ⟨iterated_derivative_bound_lattice_node_weight_bounds x j, partition_K_inherits_property hk hs hR valuation_compat_expansion x ⟨j, h⟩ _ (iterated_derivative_bound_lattice_node_weight_bounds x j)⟩
    · exact iterated_derivative_bound_lattice_node_weight_bounds x j
end gt_implies_trivial_gt

end main_structure_instance_transcendence_size_parameter

end lattice_node_weight_bounds

theorem opaque_hypothesis_implies_opaque_conclusion_hilbert_nullstellensatz_core (hd_one_one : parameter_growth_conditions) : sz_bound_and_solution_property_ideal_membership_bounds := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  have hk : 1 ≤ k := by omega
  have hE := (hd_one_one k s hk hs).2.2.2.2.2.1
  have hR : k ^ 2 + 2 * k + 2 ≤ tower_height k := by nlinarith
  have valuation_compat_expansion : 3 ≤ tower_height k := by nlinarith
  have h_size_bound_6 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ tower_height k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ tower_height k by omega), (show 0 < tower_height k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (compatible_norm_map_structure ι κ φ s) ≤ tower_height k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < node_weight_hilbert_nullstellensatz_core ι κ φ n s l ∧ node_weight_hilbert_nullstellensatz_core ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((tower_height k : ℕ) : ℝ) ≤ (node_scale_map x l : ℝ) ∧ (node_scale_map x l : ℝ) ≤ 2 - 1 / ((tower_height k : ℕ) : ℝ)
    have h := lattice_node_weight_bounds.weight_alt_bound valuation_compat_expansion x l
    have r_nonneg : (1 : ℝ) ≤ tower_height k := by exact_mod_cast (show 1 ≤ tower_height k by omega)
    have : 1 / ((tower_height k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact r_nonneg
    exact ⟨h.1, by linarith [h.2]⟩
  · exact lattice_node_weight_bounds.inl_unit_in_non_inr_inl _
  · show (((List.finRange s).map fun i => make_rule κ n x i (recursive_intersection κ n x i)).map
      fun r => expression_node_count (r.K (Sum.inl ()))).sum ≤ tower_height k
    rw [List.map_map]
    exact lattice_node_weight_bounds.polynomial_power_inequality_witt_vector_valuation_filtration_3 hd_one_one hk hs hι hφ hnk x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, lattice_node_weight_bounds.partition_K_inherits_property hk hs h_size_bound_6 valuation_compat_expansion x i _ (lattice_node_weight_bounds.iterated_derivative_bound_lattice_node_weight_bounds hk hs h_size_bound_6 valuation_compat_expansion x i), ?_⟩
    · show move_type.density_condition_good_points_density (tower_height k) (move_type.t (Sum.inr (Sum.inl i) : generator_map_coefficient_valuation_bounds ι s (block_count_from_fintype ι n s k)) (prefix_filter_set κ i) (base_scale_factor k s))
      exact (lattice_node_weight_bounds.iff_t _ _ _ _).2 ⟨⟨_, lattice_node_weight_bounds.deep_inr_belongs_to_prefix_filter_set i⟩, lattice_node_weight_bounds.base_scale_factor_nonneg hk,
        by nlinarith [lattice_node_weight_bounds.base_scale_factor_le_one (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := lattice_node_weight_bounds.partition_element_structure x i _ hf
      refine ⟨?_, ?_⟩
      · show node_weight_hilbert_nullstellensatz_core ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end bounded_height_framework_2.hilbert_nullstellensatz_core
