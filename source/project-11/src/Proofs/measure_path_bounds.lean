import Proofs.weighted_solution_construction
import Proofs.sz_logarithmic_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open bounded_height_framework bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable [size_parameter_class]

namespace path_measure_sequence_bounds

private theorem weight_additive_on_meet {α : Type} (a b : boolean_formula α) : expression_node_count (a ⊓ b) = expression_node_count a + expression_node_count b := rfl
private theorem measure_of_atom_is_one {α : Type} (a : α) : expression_node_count (boolean_formula.atom a) = 1 := rfl
private theorem membership_of_meet_iff {α : Type} (q : α → Prop) (a b : boolean_formula α) : (a ⊓ b).holds_free_lattice_evaluation q ↔ a.holds_free_lattice_evaluation q ∧
    b.holds_free_lattice_evaluation q := Iff.rfl

private theorem norm_of_fold_add {α : Type} (x₀ : boolean_formula α) : ∀ l : List (boolean_formula α), expression_node_count (boolean_formula.supList x₀ l) = expression_node_count x₀ +
    (l.map expression_node_count).sum
  | [] => by simp [boolean_formula.supList]
  | a :: l => by
    have ih := norm_of_fold_add x₀ l
    simp only [boolean_formula.supList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, expression_node_count, ih]
    omega

theorem holds_for_cons_iff {α : Type} {q : α → Prop} (x₀ : boolean_formula α) (h₀ : x₀.holds_free_lattice_evaluation q) :
    ∀ l : List (boolean_formula α), (∀ w ∈ l, w.holds_free_lattice_evaluation q) → (boolean_formula.supList x₀ l).holds_free_lattice_evaluation q
  | [], _ => by simpa [boolean_formula.supList] using h₀
  | a :: l, h => by
    have ih := holds_for_cons_iff x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [boolean_formula.supList] at ih ⊢
    simp only [List.foldr_cons, boolean_formula.holds_free_lattice_evaluation]
    exact ⟨h a (by simp), ih⟩

private theorem k_bound_by_path_length {ι V : Type} (o : V) (r : rule_2 ι V) (c : ℕ) (h : ∀ f ∈ r.pl, expression_node_count f.P ≤ c) :
    expression_node_count (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (rule_entry ι V), (∀ f ∈ L, expression_node_count f.P ≤ c) →
      ((L.map fun f => f.P ⊓ boolean_formula.atom (move_type.t o {f.ϖ} (f.g + r.θ))).map expression_node_count).sum ≤ L.length *
          (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, weight_additive_on_meet, measure_of_atom_is_one]
      nlinarith
  unfold rule_2.K
  rw [norm_of_fold_add, measure_of_atom_is_one]
  exact Nat.add_le_add_left (key r.pl h) 1

private theorem k_preserves_predicate {ι V : Type} (o : V) (r : rule_2 ι V) (q : move_type ι V → Prop) (hc : q
    (move_type.c r.ω r.γ))
    (intertwining_structured_decomposition_partition_3 : ∀ f ∈ r.pl, f.P.holds_free_lattice_evaluation q ∧ q (move_type.t o {f.ϖ} (f.g + r.θ))) : (r.K o).holds_free_lattice_evaluation q := by
  unfold rule_2.K
  refine holds_for_cons_iff (q := q) (boolean_formula.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (membership_of_meet_iff q _ _).2 ⟨(intertwining_structured_decomposition_partition_3 f hf).1, (intertwining_structured_decomposition_partition_3 f hf).2⟩

section sz_and_log_bounds
variable {k s : ℕ}

private theorem inv_twelve_k_sq_positive (hk : 1 ≤ k) : 0 < tower_double_exp_bound.inv_twelve_k_sq k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold tower_double_exp_bound.inv_twelve_k_sq; positivity

private theorem le_one_path_measure_sequence_bounds_2 (hk : 1 ≤ k) : tower_double_exp_bound.inv_twelve_k_sq k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold tower_double_exp_bound.inv_twelve_k_sq
  rw [div_le_one (by positivity)]
  nlinarith

private theorem nonneg_combinatorial_weight_encoding (hk : 1 ≤ k) (j : ℕ) : 0 ≤ tower_double_exp_bound.geometric_term k s j := by
  have he := inv_twelve_k_sq_positive hk
  unfold tower_double_exp_bound.geometric_term tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

private theorem le_one_path_measure_sequence_bounds_3 (hk : 1 ≤ k) (j : ℕ) : tower_double_exp_bound.geometric_term k s j ≤ 1 := by
  have he0 := inv_twelve_k_sq_positive hk
  have he1 := le_one_path_measure_sequence_bounds_2 hk
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold tower_double_exp_bound.geometric_term tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ tower_double_exp_bound.inv_twelve_k_sq k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : tower_double_exp_bound.inv_twelve_k_sq k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (tower_double_exp_bound.inv_twelve_k_sq k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem nonneg_path_measure_sequence_bounds_3 (hk : 1 ≤ k) : 0 ≤ tower_double_exp_bound.base_weight k s := by
  unfold tower_double_exp_bound.base_weight
  exact div_nonneg (mul_nonneg (nonneg_combinatorial_weight_encoding hk 1) (inv_twelve_k_sq_positive hk).le) (by positivity)

theorem le_one_path_measure_sequence_bounds_4 (hk : 1 ≤ k) : tower_double_exp_bound.base_weight k s ≤ 1 := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold tower_double_exp_bound.base_weight
  rw [div_le_one (by positivity)]
  have := mul_le_mul (le_one_path_measure_sequence_bounds_3 (s := s) hk 1) (le_one_path_measure_sequence_bounds_2 hk) (inv_twelve_k_sq_positive hk).le zero_le_one
  nlinarith

private theorem nonneg_path_measure_sequence_bounds_4 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ tower_double_exp_bound.scaled_weight_recursive_bound_estimates k s j :=
  mul_nonneg (by positivity) (nonneg_path_measure_sequence_bounds_3 hk)

private theorem le_1_plus_2k (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : tower_double_exp_bound.scaled_weight_recursive_bound_estimates k s j ≤ 1 + 2 * k := by
  unfold tower_double_exp_bound.scaled_weight_recursive_bound_estimates
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := nonneg_path_measure_sequence_bounds_3 (s := s) hk
  have h3 := le_one_path_measure_sequence_bounds_4 (s := s) hk
  nlinarith [mul_nonneg
      (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ))
      (by linarith : (0 : ℝ) ≤ 1 - tower_double_exp_bound.base_weight k s)]

private theorem le_k (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : tower_double_exp_bound.natural_log_evaluation k s j G ≤ k :=
    by
  unfold tower_double_exp_bound.natural_log_evaluation tower_double_exp_bound.weighted_coefficient_difference
  have hc := le_one_path_measure_sequence_bounds_3 (s := s) hk j
  have hc' := nonneg_combinatorial_weight_encoding (s := s) hk (j - 1)
  have hθ := nonneg_path_measure_sequence_bounds_3 (s := s) hk
  have h_min_spec : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h_g_le_k : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith
      [mul_nonneg h_min_spec
          (by linarith : (0 : ℝ) ≤ 2 * tower_double_exp_bound.geometric_term k s
              (j - 1) + 4 * tower_double_exp_bound.base_weight k s),
    mul_le_mul_of_nonneg_left hc h_min_spec]

private theorem nonneg_path_measure_sequence_bounds_5 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ tower_double_exp_bound.affine_coefficient_sum k s j
    γ' := by
  unfold tower_double_exp_bound.affine_coefficient_sum
  have := mul_nonneg (nonneg_combinatorial_weight_encoding (s := s) hk j) hγ
  have := nonneg_path_measure_sequence_bounds_4 (s := s) hk j
  have := nonneg_path_measure_sequence_bounds_3 (s := s) hk
  linarith

private theorem le_bound_path_measure_sequence_bounds (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤
    (k : ℝ) ^ 2) :
    tower_double_exp_bound.affine_coefficient_sum k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold tower_double_exp_bound.affine_coefficient_sum
  have := mul_le_mul (le_one_path_measure_sequence_bounds_3 (s := s) hk j) hγ' hγ zero_le_one
  have := le_1_plus_2k hk hs j
  have := le_one_path_measure_sequence_bounds_4 (s := s) hk
  linarith

private theorem natural_ineq_wkg (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) *
    (W + G + 3) := by
  nlinarith

end sz_and_log_bounds


section three_component_tuple
variable {ι V : Type}
private theorem t_membership_iff (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (move_type.t z T θ : move_type ι V).valid_encoding_structure_conditional_midpoint_protocol R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
private theorem c_iff_weights_and_gamma (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (move_type.c ω γ : move_type ι V).valid_encoding_structure_conditional_midpoint_protocol R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R :=
        Iff.rfl
private theorem c_holds (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (move_type.c ω γ : move_type ι V).stabilized_up_to_n A := trivial
end three_component_tuple

section main_construction_combinatorial_weight_encoding
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

private def no_inr_inl_elements (ι : Type) (s B : ℕ) : Set (tower_double_exp_bound.number_field_height ι s B) := {v | ∀ i, v ≠ .inr (.inl
    i)}

private def good_function_structure_probabilistic_independence_bounds (ι κ φ : Type) (s B k : ℕ) (a : move_type (tower_double_exp_bound.entropy_method_data ι κ φ s) (tower_double_exp_bound.number_field_height ι
    s B)) : Prop :=
  a.valid_encoding_structure_conditional_midpoint_protocol (size_parameter_class.sz k) ∧ a.stabilized_up_to_n (no_inr_inl_elements ι s B)

private theorem inl_in_no_inr_inl (B : ℕ) : (Sum.inl () : tower_double_exp_bound.number_field_height ι s B) ∈ no_inr_inl_elements ι s B :=
    by simp [no_inr_inl_elements]
private theorem inr_inr_in_no_inr_inl (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : tower_double_exp_bound.number_field_height ι s B) ∈ no_inr_inl_elements ι s B := by simp [no_inr_inl_elements]

theorem deep_inr_in_path_measure_sequence_bounds_2 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    ()))) : tower_double_exp_bound.entropy_method_data ι κ φ s) ∈ tower_double_exp_bound.filtered_prefix_subset κ i := by
  simp [tower_double_exp_bound.filtered_prefix_subset]
theorem deep_inr_in_path_measure_sequence_bounds_3 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : tower_double_exp_bound.entropy_method_data ι κ φ s) ∈
    tower_double_exp_bound.special_elements_subset κ := by
  simp [tower_double_exp_bound.special_elements_subset]

private theorem bounds_path_measure_sequence_bounds_2 (hR : 3 ≤ size_parameter_class.sz k) (x : encoding_tuple_type ι φ s k) (l : ι) :
    2 / (size_parameter_class.sz k : ℝ) ≤ (normalized_vertex_weight x l : ℝ) ∧ (normalized_vertex_weight x l : ℝ) ≤ 1 - 1 / (size_parameter_class.sz k : ℝ) :=
        by
  have boolean_component_weight : (x.1 l : ℕ) < size_parameter_class.sz k := (x.1 l).isLt
  have exponential_inverse_for_level_two : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ size_parameter_class.sz k := by
    have : max 2 (x.1 l : ℕ) ≤ size_parameter_class.sz k - 1 := max_le (by omega) (by omega)
    omega
  have e : (normalized_vertex_weight x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (size_parameter_class.sz k : ℝ) := by
    rw [normalized_vertex_weight, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have r_nonneg : (0 : ℝ) < size_parameter_class.sz k := by exact_mod_cast (show 0 < size_parameter_class.sz k by omega)
  have h_two_le_max : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast exponential_inverse_for_level_two
  have h_m_le_n : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ size_parameter_class.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right h_two_le_max r_nonneg.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one r_nonneg]
  exact h_m_le_n

private theorem eq_or_one (x : encoding_tuple_type ι φ s k) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) : (∃ l',
    vertex_weight_fn x l = normalized_vertex_weight x l') ∨ vertex_weight_fn x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

private theorem bounds_path_measure_sequence_bounds_3 (hR : 3 ≤ size_parameter_class.sz k) (x : encoding_tuple_type ι φ s k)
    (l : tower_double_exp_bound.entropy_method_data ι κ φ s) :
    2 / (size_parameter_class.sz k : ℝ) ≤ (vertex_weight_fn x l : ℝ) ∧ (vertex_weight_fn x l : ℝ) ≤ 1 := by
  have r_nonneg : (0 : ℝ) < size_parameter_class.sz k := by exact_mod_cast (show 0 < size_parameter_class.sz k by omega)
  have valuation_compat_expansion : (3 : ℝ) ≤ size_parameter_class.sz k := by exact_mod_cast hR
  rcases eq_or_one x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := bounds_path_measure_sequence_bounds_2 hR x l'
    have hp : 0 ≤ 1 / (size_parameter_class.sz k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one r_nonneg]; linarith, le_rfl⟩

private theorem extended_coordinate_le_one (hR : 3 ≤ size_parameter_class.sz k) (x : encoding_tuple_type ι φ s k)
    (l : tower_double_exp_bound.entropy_method_data ι κ φ s) : vertex_weight_fn x l ≤ 1 := by
  have := (bounds_path_measure_sequence_bounds_3 hR x l).2
  exact_mod_cast this

private theorem bounds_path_measure_sequence_bounds_4 (hk : 1 ≤ k) (x : encoding_tuple_type ι φ s k)
    (i : Fin s) : 0 ≤ normalized_layer_value x i ∧ normalized_layer_value x i ≤ (k : ℝ) ^ 2 := by
  have r_nonneg : (0 : ℝ) < size_parameter_class.sz k :=
      by exact_mod_cast (show 0 < size_parameter_class.sz k by have := size_parameter_class.lam_ge_100 k; omega)
  have boolean_component_weight : (x.2.1 i : ℕ) ≤ k * k * size_parameter_class.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have coord_i_le_k_sq : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * size_parameter_class.sz k := by
    rw [sq]; exact_mod_cast boolean_component_weight
  unfold normalized_layer_value
  exact ⟨by positivity, by rw [div_le_iff₀ r_nonneg]; exact coord_i_le_k_sq⟩


private theorem of_path_measure_sequence_bounds (i : Fin s) :
    expression_node_count (base_precondition_recursive_bound_estimates κ n i : boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ s) (tower_double_exp_bound.number_field_height ι s
                          (tower_double_exp_bound.bound_index ι n s k)))) = 1 +
                          (bound_index ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ s)
      (tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k)))),
      (∀ b, expression_node_count (f b) = 1) → ((L.map f).map expression_node_count).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold base_precondition_recursive_bound_estimates
  rw [norm_of_fold_add, measure_of_atom_is_one, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fin]

private theorem pl_element_structure (x : encoding_tuple_type ι φ s k) (i : Fin s) (P : boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ
    φ s) (tower_double_exp_bound.number_field_height ι s
    (tower_double_exp_bound.bound_index ι n s k))))
    {f : rule_entry (tower_double_exp_bound.entropy_method_data ι κ φ s) (tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k))} (hf : f ∈
        (layer_rule κ n x i P).pl) :
    f.P = P ⊓ base_precondition_recursive_bound_estimates κ n i ⊓ tower_double_exp_bound.base_hyperedge κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = tower_double_exp_bound.natural_log_evaluation k s j (x.2.2.1
          i f') := by
  simp only [layer_rule, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

private theorem pl_length_le_k (hφ : Fintype.card φ ≤ k) (x : encoding_tuple_type ι φ s k) (i : Fin s)
    (P : boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ s) (tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k)))) :
        (layer_rule κ n x i P).pl.length ≤ k := by
  simp only [layer_rule, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

private theorem bound_on_step_left_component (hφ : Fintype.card φ ≤ k) (x : encoding_tuple_type ι φ s k) (i : Fin s)
    (P : boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ s) (tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k)))) :
    expression_node_count ((layer_rule κ n x i P).K (.inl ())) ≤ 1 + k * (expression_node_count P + (1 +
                          (bound_index ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := k_bound_by_path_length (Sum.inl ()) (layer_rule κ n x i P) (expression_node_count P + (1 +
      (bound_index ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(pl_element_structure x i P hf).1, weight_additive_on_meet, weight_additive_on_meet, of_path_measure_sequence_bounds]; exact le_rfl)
  have hl := pl_length_le_k (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem recursive_sequence_succ_eq (x : encoding_tuple_type ι φ s k) (j : ℕ) : iterative_precondition κ n x (j + 1) =
    if h : j < s then iterative_precondition κ n x j ⊓ layer_precondition κ n x ⟨j, h⟩ else iterative_precondition κ n x j := rfl

private theorem sequence_size_exponential_bound (hφ : Fintype.card φ ≤ k) (x : encoding_tuple_type ι φ s k) :
    ∀ j : ℕ,
    expression_node_count (iterative_precondition κ n x j) + (1 + (bound_index ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (bound_index ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := sequence_size_exponential_bound hφ x j
    rw [recursive_sequence_succ_eq]
    split_ifs with h
    · rw [weight_additive_on_meet]
      have hK : expression_node_count (layer_precondition κ n x ⟨j, h⟩) ≤
          1 + k * (expression_node_count (iterative_precondition κ n x j) + (1 + (bound_index ι n s k + 1) ^ Fintype.card ι) + 2) :=
        bound_on_step_left_component hφ x ⟨j, h⟩ (iterative_precondition κ n x j)
      calc expression_node_count (iterative_precondition κ n x j) + expression_node_count (layer_precondition κ n x ⟨j, h⟩) + (1 +
             (bound_index ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (expression_node_count (iterative_precondition κ n x j) + (1 +
              (bound_index ι n s k + 1) ^ Fintype.card ι) + 3) := natural_ineq_wkg _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (bound_index ι n s k + 1) ^ Fintype.card ι) + 4)) :=
            Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (bound_index ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem sequence_size_as_sum (x : encoding_tuple_type ι φ s k) : ∀ j : ℕ, expression_node_count
    (iterative_precondition κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then expression_node_count (layer_precondition κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, recursive_sequence_succ_eq]
    split_ifs with h
    · rw [weight_additive_on_meet, sequence_size_as_sum x j]; omega
    · rw [sequence_size_as_sum x j]; omega

private theorem support_size_decreases (hL : sufficient_conditions ι κ φ n s k) (hφ : Fintype.card φ ≤ k)
    (x : encoding_tuple_type ι φ s k) : ((List.finRange s).map fun i => expression_node_count
        (layer_precondition κ n x i)).sum ≤ size_parameter_class.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, expression_node_count (layer_precondition κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then expression_node_count (layer_precondition κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then expression_node_count (layer_precondition κ n x ⟨i,
        h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := sequence_size_as_sum (κ := κ) (n := n) x s
  have h3 := sequence_size_exponential_bound (κ := κ) (n := n) hφ x s
  have hB := hL.feasible_set_def
  omega

section kernel_induced_distance
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ size_parameter_class.sz k) (valuation_compat_expansion : 3 ≤ size_parameter_class.sz k)
include hk hR

private theorem base_element_satisfies_property : (tower_double_exp_bound.base_hyperedge κ n : boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ
    s) (tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k)))).holds_free_lattice_evaluation
    (good_function_structure_probabilistic_independence_bounds ι κ φ s (tower_double_exp_bound.bound_index ι n s k) k) :=
  ⟨(t_membership_iff _ _ _ _).2 ⟨⟨_, deep_inr_in_path_measure_sequence_bounds_3⟩, nonneg_path_measure_sequence_bounds_3 hk,
      by nlinarith [le_one_path_measure_sequence_bounds_4 (s := s) hk]⟩, inl_in_no_inr_inl _⟩

private theorem indexed_element_satisfies_property_path_measure_sequence_bounds (i : Fin s) :
    (base_precondition_recursive_bound_estimates κ n i : boolean_formula (move_type (tower_double_exp_bound.entropy_method_data ι κ φ s) (tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι
        n s k)))).holds_free_lattice_evaluation (good_function_structure_probabilistic_independence_bounds ι κ φ s
        (tower_double_exp_bound.bound_index ι n s k) k) := by
  have h0 := nonneg_path_measure_sequence_bounds_3 (s := s) hk
  have h1 := le_one_path_measure_sequence_bounds_4 (s := s) hk
  unfold base_precondition_recursive_bound_estimates
  refine holds_for_cons_iff (q := good_function_structure_probabilistic_independence_bounds ι κ φ s (tower_double_exp_bound.bound_index ι n s k) k) _ ?_ _ ?_
  · exact ⟨(t_membership_iff _ _ _ _).2 ⟨⟨_, deep_inr_in_path_measure_sequence_bounds_2 i⟩, by linarith, by nlinarith⟩, inr_inr_in_no_inr_inl _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(t_membership_iff _ _ _ _).2 ⟨⟨_, deep_inr_in_path_measure_sequence_bounds_2 i⟩, by linarith, by nlinarith⟩, inr_inr_in_no_inr_inl _ i _⟩

include hs valuation_compat_expansion in
private theorem step_preserves_property (x : encoding_tuple_type ι φ s k) (i : Fin s) (P : boolean_formula (move_type
    (tower_double_exp_bound.entropy_method_data ι κ φ s)
    (tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k))))
    (hP : P.holds_free_lattice_evaluation (good_function_structure_probabilistic_independence_bounds ι κ φ s (tower_double_exp_bound.bound_index ι n s k) k)) :
    ((layer_rule κ n x i P).K (.inl ())).holds_free_lattice_evaluation (good_function_structure_probabilistic_independence_bounds ι κ φ s (tower_double_exp_bound.bound_index ι n s k) k) := by
  have h0 := nonneg_path_measure_sequence_bounds_3 (s := s) hk
  have h1 := le_one_path_measure_sequence_bounds_4 (s := s) hk
  have hg := bounds_path_measure_sequence_bounds_4 hk x i
  apply k_preserves_predicate
  · refine ⟨(c_iff_weights_and_gamma _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩,
      c_holds _ _ _⟩
    · show indicator_weight_combinatorial_weight_encoding κ x i l ≤ 1
      unfold indicator_weight_combinatorial_weight_encoding
      split_ifs
      exacts [extended_coordinate_le_one valuation_compat_expansion x l, zero_le_one]
    · show 1 / 2 ≤ indicator_weight_combinatorial_weight_encoding κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold indicator_weight_combinatorial_weight_encoding
      rw [if_pos (deep_inr_in_path_measure_sequence_bounds_2 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact nonneg_path_measure_sequence_bounds_5 hk _ hg.1
    · exact (le_bound_path_measure_sequence_bounds hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := pl_element_structure x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, indexed_element_satisfies_property_path_measure_sequence_bounds hk hR i⟩, base_element_satisfies_property hk hR⟩
    · have hG := le_k (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(t_membership_iff _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inl_in_no_inr_inl _⟩
      · show 0 ≤ f.g + tower_double_exp_bound.base_weight k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + tower_double_exp_bound.base_weight k s ≤ _
        rw [hgf]
        nlinarith

include hs valuation_compat_expansion in
private theorem sequence_all_satisfy_property (x : encoding_tuple_type ι φ s k) : ∀ j : ℕ, (iterative_precondition κ n x j).holds_free_lattice_evaluation
    (good_function_structure_probabilistic_independence_bounds ι κ φ s (tower_double_exp_bound.bound_index ι n s k) k)
  | 0 => base_element_satisfies_property hk hR
  | j + 1 => by
    rw [recursive_sequence_succ_eq]
    split_ifs with h
    · exact (membership_of_meet_iff _ _ _).2 ⟨sequence_all_satisfy_property x j, step_preserves_property hk hs hR valuation_compat_expansion x ⟨j, h⟩ _
        (sequence_all_satisfy_property x j)⟩
    · exact sequence_all_satisfy_property x j
end kernel_induced_distance

end main_construction_combinatorial_weight_encoding

end path_measure_sequence_bounds

theorem main_existence_result_combinatorial_weight_encoding : main_existence_statement_combinatorial_weight_encoding := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk : 1 ≤ k := by omega
  have hE : (4 * k ^ 2 + 2 * k + 1) * k ≤ size_parameter_class.sz k := by
    have := size_parameter_class.lam_ge_100 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hR : k ^ 2 + 2 * k + 2 ≤ size_parameter_class.sz k := by nlinarith
  have valuation_compat_expansion : 3 ≤ size_parameter_class.sz k := by nlinarith
  have h_size_bound : (k : ℝ) ^ 2 + 2 * k + 2 ≤ size_parameter_class.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ size_parameter_class.sz k
      by omega), (show 0 < size_parameter_class.sz k
      by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (tower_double_exp_bound.entropy_method_data ι κ φ s) ≤ size_parameter_class.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < tower_double_exp_bound.color_assignment ι κ φ n s l ∧ tower_double_exp_bound.color_assignment ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((size_parameter_class.sz k : ℕ) : ℝ) ≤ (vertex_weight_fn x l : ℝ) ∧ (vertex_weight_fn x l : ℝ) ≤ 2 - 1 /
        ((size_parameter_class.sz k : ℕ) : ℝ)
    have h := path_measure_sequence_bounds.bounds_path_measure_sequence_bounds_3 valuation_compat_expansion x l
    have r_nonneg : (1 : ℝ) ≤ size_parameter_class.sz k := by exact_mod_cast (show 1 ≤ size_parameter_class.sz k by omega)
    have : 1 / ((size_parameter_class.sz k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact r_nonneg
    exact ⟨h.1, by linarith [h.2]⟩
  · exact path_measure_sequence_bounds.inl_in_no_inr_inl _
  · show (((List.finRange s).map fun i => layer_rule κ n x i (iterative_precondition κ n x i)).map
      fun r => expression_node_count (r.K (Sum.inl ()))).sum ≤ size_parameter_class.sz k
    rw [List.map_map]
    exact path_measure_sequence_bounds.support_size_decreases hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, path_measure_sequence_bounds.step_preserves_property hk hs h_size_bound valuation_compat_expansion x i _
      (path_measure_sequence_bounds.sequence_all_satisfy_property hk hs h_size_bound valuation_compat_expansion x i),
        ?_⟩
    · show move_type.valid_encoding_structure_conditional_midpoint_protocol (size_parameter_class.sz k) (move_type.t (Sum.inr (Sum.inl i) : tower_double_exp_bound.number_field_height ι s
        (tower_double_exp_bound.bound_index ι n s k)) (tower_double_exp_bound.filtered_prefix_subset κ i)
        (tower_double_exp_bound.base_weight k s))
      exact (path_measure_sequence_bounds.t_membership_iff _ _ _ _).2 ⟨⟨_, path_measure_sequence_bounds.deep_inr_in_path_measure_sequence_bounds_2 i⟩, path_measure_sequence_bounds.nonneg_path_measure_sequence_bounds_3 hk,
        by nlinarith [path_measure_sequence_bounds.le_one_path_measure_sequence_bounds_4 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := path_measure_sequence_bounds.pl_element_structure x i _ hf
      refine ⟨?_, ?_⟩
      · show tower_double_exp_bound.color_assignment ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
