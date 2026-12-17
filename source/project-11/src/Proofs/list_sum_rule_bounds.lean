import Proofs.error_bound_lifted
import Proofs.prime_avoidance_condition
import Proofs.energy_per_particle_bound
import Proofs.enat_map_laws
import Proofs.rule_potential_bounds
import Proofs.real_inequality_m_gamma

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant E
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem list_sum_pointwise_bound {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem list_elem_le_sum : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (list_elem_le_sum l x hx).trans (Nat.le_add_left _ _)

private theorem map_sum_monotone {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (map_sum_monotone c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem flat_map_sum_bound_power_of_two_bounds {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flat_map_sum_bound_power_of_two_bounds g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem list_sum_scalar_factor {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

def rule_up_list_construction (T : problem_data) (fin_prod_embedding : T.V → ℝ) (s : scale_params) : List (boolean_formula (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points T)) := T.rules.flatMap fun r =>
  local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) :: (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false f.P, local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T : problem_data} {fin_prod_embedding : T.V → ℝ} {s : scale_params} {m : ℕ}

theorem rule_index_bounded (h : local_field_graph_evaluation.wellformedness_conditions T s m) (hl : ∀ r ∈ T.rules, 0 ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k) {r : rule_2 T.ι T.V}
    (hr : r ∈ T.rules) : (move_type.t r.z r.T (fin_prod_embedding r.z) : move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k :=
  ⟨(show (move_type.t r.z r.T r.θ : move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem construction_properties (h : local_field_graph_evaluation.wellformedness_conditions T s m) (hl : ∀ r ∈ T.rules, 0 ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k) :
    (∀ x ∈ rule_up_list_construction T fin_prod_embedding s, x.holds_free_lattice_evaluation (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m) ∧ expression_node_count x ≤ 35 * m ^ 3) ∧
    ((rule_up_list_construction T fin_prod_embedding s).map expression_node_count).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ∈ rule_up_list_construction T fin_prod_embedding s ∧
      (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false (r.K T.o)) ∈ rule_up_list_construction T fin_prod_embedding s ∧
      ∀ f ∈ r.pl, (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false f.P) ∈ rule_up_list_construction T fin_prod_embedding s ∧
        (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ rule_up_list_construction T fin_prod_embedding s := by
  have hk : T.k ≤ m := h.k
  have holds_free_lattice_eval : ∀ r ∈ T.rules, (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)).holds_free_lattice_evaluation (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m) := fun r hr =>
    (multivariate_polynomial_homogeneous.sieve_main_bounds.true_branch_atom_membership_sieve_main_bounds_2 T s m (condition_a_implies_condition_b_power_of_two_bounds h) r.z r.T _ (rule_index_bounded h hl hr)).mono fun _ ha => ha.1
  have h_rules_hold_free : ∀ r ∈ T.rules, (local_field_graph_evaluation.up T s false (r.K T.o)).holds_free_lattice_evaluation (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m) := fun r hr =>
    (multivariate_polynomial_homogeneous.sieve_main_bounds.main_result_sieve_main_bounds T s m (condition_a_implies_condition_b_power_of_two_bounds h) _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have holds_free_evaluation : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (local_field_graph_evaluation.up T s false f.P).holds_free_lattice_evaluation (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m) := fun r hr f hf =>
    (multivariate_polynomial_homogeneous.sieve_main_bounds.main_result_sieve_main_bounds T s m (condition_a_implies_condition_b_power_of_two_bounds h) _ ((multivariate_polynomial_homogeneous.sieve_main_bounds.rule_K_decomposition_main_result T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have h_rule_prop : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (local_field_graph_evaluation.up T s true (.atom (.t r.z {f.ϖ} r.θ))).holds_free_lattice_evaluation (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m) := fun r hr f hf =>
    (multivariate_polynomial_homogeneous.sieve_main_bounds.true_branch_atom_membership_sieve_main_bounds_2 T s m (condition_a_implies_condition_b_power_of_two_bounds h) r.z {f.ϖ} r.θ ((multivariate_polynomial_homogeneous.sieve_main_bounds.rules_boundedness_proved T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have cubic_diophantine_bound_for_helper_fn : ∀ x ∈ rule_up_list_construction T fin_prod_embedding s, x.holds_free_lattice_evaluation (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact holds_free_lattice_eval r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨holds_free_lattice_eval r hr, h_rules_hold_free r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨holds_free_lattice_eval r hr, holds_free_evaluation r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨holds_free_lattice_eval r hr, h_rule_prop r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have bound_monotone_exponent : ∀ (b : Bool) x, expression_node_count (local_field_graph_evaluation.up T s b x) ≤ c * expression_node_count x := fun b x => multivariate_polynomial_homogeneous.sieve_main_bounds.eval_size_bound_under_sieve T s m (condition_a_implies_condition_b_power_of_two_bounds h) b x
  have h_sum_filter : ∀ r ∈ T.rules,
      ((local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) :: (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false f.P, local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          expression_node_count).sum ≤ c * (3 * expression_node_count (r.K T.o)) := by
    intro r hr
    have hS1 : expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)) ≤ c := by simpa [evaluated_atom, expression_node_count] using bound_monotone_exponent true (evaluated_atom fin_prod_embedding r)
    have hK := bound_monotone_exponent false (r.K T.o)
    have intertwining_structured_decomposition_partition_3 : ((r.pl.flatMap fun f =>
        [local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false f.P, local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          expression_node_count).sum ≤ (r.pl.map fun f => c * (expression_node_count f.P + 1 + 1 + 1)).sum := by
      refine flat_map_sum_bound_power_of_two_bounds _ _ _ r.pl fun f _ => ?_
      have h1 := bound_monotone_exponent false f.P
      have h2 : expression_node_count (local_field_graph_evaluation.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [expression_node_count] using bound_monotone_exponent true (.atom (.t r.z {f.ϖ} r.θ))
      show expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)) + expression_node_count (local_field_graph_evaluation.up T s false f.P) +
        (expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)) + expression_node_count (local_field_graph_evaluation.up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have log_height_upper_bound_height_bounds_and_monotonicity := (multivariate_polynomial_homogeneous.sieve_main_bounds.rule_K_decomposition_main_result T h.wf r hr).1
    have htwo : (r.pl.map fun f => expression_node_count f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (expression_node_count f.P + 1)).sum :=
      map_sum_monotone _ _ r.pl fun f _ => by
        have := entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.node_count_at_least_one f.P
        omega
    rw [List.sum_map_mul_left] at intertwining_structured_decomposition_partition_3 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * expression_node_count (r.K T.o) = c + c * (r.pl.map fun f => expression_node_count f.P + 1).sum := by rw [log_height_upper_bound_height_bounds_and_monotonicity]; ring
    have e0 : expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false (r.K T.o)) =
        expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)) + expression_node_count (local_field_graph_evaluation.up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have h_sum_bound_5 : ((rule_up_list_construction T fin_prod_embedding s).map expression_node_count).sum ≤ 35 * m ^ 3 := by
    have h1 := flat_map_sum_bound_power_of_two_bounds _ expression_node_count (fun r => c * (3 * expression_node_count (r.K T.o))) T.rules h_sum_filter
    have h2 : (T.rules.map fun r => c * (3 * expression_node_count (r.K T.o))).sum = c * 3 * (T.rules.map fun r => expression_node_count (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((rule_up_list_construction T fin_prod_embedding s).map expression_node_count).sum ≤ c * 3 * (T.rules.map fun r => expression_node_count (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨cubic_diophantine_bound_for_helper_fn x hx, (list_elem_le_sum _ _ (List.mem_map_of_mem hx)).trans h_sum_bound_5⟩, h_sum_bound_5, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) :: (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s false f.P, local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r) ⊓ local_field_graph_evaluation.up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ rule_up_list_construction T fin_prod_embedding s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

section
variable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : local_field_graph_evaluation.local_field_structure T s m dp w ε)

theorem evaluation_bound_per_rule_power_of_two_bounds_3 (hH : local_field_graph_evaluation.wellformedness_conditions T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : rule_2 T.ι T.V} (hr : r ∈ T.rules)
    {f : rule_entry T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.fintype_index r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (valued_lattice.rel S (L.ev T false f.P) +
      valued_lattice.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set fin_measurable := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, h_result_6⟩ := multivariate_polynomial_homogeneous.sieve_main_bounds.rule_K_decomposition_main_result T hH.wf r hr
  obtain ⟨result_x, hf_witness⟩ := h_result_6 f hf
  have node_count_bound_2 : expression_node_count f.P ≤ T.k := ((multivariate_polynomial_homogeneous.sieve_main_bounds.rules_boundedness_proved T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have apply_lemma := multivariate_polynomial_homogeneous.sieve_main_bounds.main_result_sieve_main_bounds T s m (condition_a_implies_condition_b_power_of_two_bounds hH) f.P result_x
  have atom_bound_result := multivariate_polynomial_homogeneous.sieve_main_bounds.main_result_sieve_main_bounds T s m (condition_a_implies_condition_b_power_of_two_bounds hH) (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hf_witness, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have log_height_upper_bound_height_bounds_and_monotonicity : expression_node_count (local_field_graph_evaluation.up T s false f.P) + expression_node_count (local_field_graph_evaluation.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := multivariate_polynomial_homogeneous.sieve_main_bounds.eval_size_bound_under_sieve T s m (condition_a_implies_condition_b_power_of_two_bounds hH) false f.P
    have h2 := multivariate_polynomial_homogeneous.sieve_main_bounds.eval_size_bound_under_sieve T s m (condition_a_implies_condition_b_power_of_two_bounds hH) false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : expression_node_count (boolean_formula.atom (move_type.t T.o {f.ϖ} (f.g + r.θ)) : boolean_formula (move_type T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * expression_node_count f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (node_count_bound_2.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * expression_node_count f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.triangle_inequality_sieve_tower_construction_2 r hr f hf S (P ⊓ O) K
  have e2 := L.upper_bound_sieve_tower_construction r hr f hf (P ⊓ O) K
  have inf_le_k : P ⊓ O ≤ K := (multivariate_polynomial_homogeneous.sieve_main_bounds.atom_and_pair_eval_le_K_eval T s L.val r).2 f hf
  rw [show valued_lattice.rel (P ⊓ O) K = 0 by simp [valued_lattice.rel, inf_eq_left.mpr inf_le_k], mul_zero] at e2
  have eval_rename_sum_inr_eq_aeval_map := L.inf_subadditivity r hr f hf (local_field_graph_evaluation.up T s false f.P) (local_field_graph_evaluation.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have bounded_rational_projection_from_linear_map := L.triangle_inequality_sieve_tower_construction_2 r hr f hf S fin_measurable O
  have bounded_height_and_index_main_implication := L.upper_bound_sieve_tower_construction r hr f hf S P
  have nonzero_weight_existence_main_implication_chains_2 := L.upper_bound_sieve_tower_construction r hr f hf S fin_measurable
  have h_weight_3 : L.fintype_index r f fin_measurable O ≤ 7 * w * ε :=
    (lattice_to_extracted_data L).atom_rule_potential_bound (condition_a_implies_condition_b_power_of_two_bounds hH) hε hw r hr f hf
  have opaque_ten_hypothesis_implication_chain : L.io P O ≤ 3 * w * ε := (lattice_to_extracted_data L).difference_quotient_upper_bound hε none _ _ apply_lemma atom_bound_result log_height_upper_bound_height_bounds_and_monotonicity
  change L.fintype_index r f S (P ⊓ O) ≤ L.fintype_index r f S P + L.fintype_index r f S O + L.io P O at eval_rename_sum_inr_eq_aeval_map
  change L.io P O ≤ 3 * w * ε at opaque_ten_hypothesis_implication_chain
  change L.fintype_index r f S K ≤ c * (valued_lattice.rel S P + valued_lattice.rel S fin_measurable) + 10 * w * ε
  rw [mul_add]
  linarith

theorem aggregated_rule_bound (hH : local_field_graph_evaluation.wellformedness_conditions T s m) (hl : ∀ r ∈ T.rules, 0 ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : rule_2 T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false f.P) +
        valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, h_field_le, -, -, hlen, -⟩ := multivariate_polynomial_homogeneous.sieve_main_bounds.rules_boundedness_proved T hH.wf T.k le_rfl r hr
  have hN := s.ratio_pos_x
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.nilpotent_part_in_domain
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have h_mul_le_mul_3 : 1 ≤ m := by exact_mod_cast hm1
  have final_assembly_result := hH.k
  have h_holds_free_lattice : (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)).holds_free_lattice_evaluation (fun a => local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.option_flagged_extended_graph T (some r.z) a) :=
    multivariate_polynomial_homogeneous.sieve_main_bounds.true_branch_atom_membership_sieve_main_bounds_2 T s m (condition_a_implies_condition_b_power_of_two_bounds hH) r.z r.T _ (rule_index_bounded hH hl hr)
  have h_holds_free_eval : (local_field_graph_evaluation.up T s false (r.K T.o)).holds_free_lattice_evaluation (fun a => local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points.option_flagged_extended_graph T none a) :=
    multivariate_polynomial_homogeneous.sieve_main_bounds.main_result_sieve_main_bounds T s m (condition_a_implies_condition_b_power_of_two_bounds hH) (r.K T.o) (hH.wf.rule r hr).2.1
  have h_node_count_bound_2 : expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)) ≤ 7 * m ^ 2 := by
    have h1 : expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)) ≤ 7 * m ^ 2 * expression_node_count (evaluated_atom fin_prod_embedding r) :=
      multivariate_polynomial_homogeneous.sieve_main_bounds.eval_size_bound_under_sieve T s m (condition_a_implies_condition_b_power_of_two_bounds hH) true (evaluated_atom fin_prod_embedding r)
    simpa [evaluated_atom, expression_node_count] using h1
  have h_node_count_bound : expression_node_count (local_field_graph_evaluation.up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := multivariate_polynomial_homogeneous.sieve_main_bounds.eval_size_bound_under_sieve T s m (condition_a_implies_condition_b_power_of_two_bounds hH) false (r.K T.o)
    have h2 : expression_node_count (r.K T.o) ≤ m := h_field_le.trans final_assembly_result
    calc expression_node_count (local_field_graph_evaluation.up T s false (r.K T.o)) ≤ 7 * m ^ 2 * expression_node_count (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have h_pow_le_4 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right h_mul_le_mul_3 (by norm_num)
  have log_height_upper_bound_height_bounds_and_monotonicity : expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)) + expression_node_count (local_field_graph_evaluation.up T s false (r.K T.o)) ≤ w := by omega
  have h_k_g_snd : ((local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)).eval L.val ⊔ (local_field_graph_evaluation.up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.scale_params.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s r.ω r.γ) ≤ (local_field_graph_evaluation.up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.scale_params.M T.dep s : boolean_formula (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points T)).eval L.val ⊓ L.val (G.scale_params.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s r.ω r.γ)) ⊔
        (G.scale_params.computable_with_exp_bound T.dep s : boolean_formula (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points T)).eval L.val ≤ (local_field_graph_evaluation.up T s false (r.K T.o)).eval L.val :=
      (multivariate_polynomial_homogeneous.sieve_main_bounds.atom_and_pair_eval_le_K_eval T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (multivariate_polynomial_homogeneous.sieve_main_bounds.up_eval_le_goal_eval T s L.val true (evaluated_atom fin_prod_embedding r)) (multivariate_polynomial_homogeneous.sieve_main_bounds.up_eval_le_goal_eval T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have liouville_ineq : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.fintype_index r f (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (evaluated_atom fin_prod_embedding r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.conjugate_bound_inequality r hr _ _ (h_holds_free_lattice.mono fun _ h => h.1) (h_holds_free_eval.mono fun _ h => h.1) (h_holds_free_lattice.mono fun _ h => h.2)
      (h_holds_free_eval.mono fun _ h => h.2) log_height_upper_bound_height_bounds_and_monotonicity
      (fun β => (multivariate_polynomial_homogeneous.sieve_main_bounds.up_eval_le_goal_eval T s L.val true (evaluated_atom fin_prod_embedding r)).trans (multivariate_polynomial_homogeneous.sieve_main_bounds.goal_eval_le_unit_vector_eval T s L.val β)) h_k_g_snd
  have hTS : -((3 * (expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (evaluated_atom fin_prod_embedding r)) :=
    (lattice_to_extracted_data L).slope_lower_bound (some r.z) _ h_holds_free_lattice ((Nat.le_add_right _ _).trans log_height_upper_bound_height_bounds_and_monotonicity)
  have hTK : -((3 * (expression_node_count (local_field_graph_evaluation.up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    (lattice_to_extracted_data L).slope_lower_bound none _ h_holds_free_eval ((Nat.le_add_left _ _).trans log_height_upper_bound_height_bounds_and_monotonicity)
  have node_count_bound : (expression_node_count (local_field_graph_evaluation.up T s true (evaluated_atom fin_prod_embedding r)) : ℝ) + expression_node_count (local_field_graph_evaluation.up T s false (r.K T.o)) ≤ w := by exact_mod_cast log_height_upper_bound_height_bounds_and_monotonicity
  have eventually_near_zero_2 : -L.Ψ (some r.z) (L.ev T true (evaluated_atom fin_prod_embedding r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right node_count_bound hε
    nlinarith
  have h_chain_ratio_sum : (r.pl.map fun f => L.fintype_index r f (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false f.P) +
        valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := list_sum_pointwise_bound r.pl (fun f => L.fintype_index r f (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false f.P) +
        valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := evaluation_bound_per_rule_power_of_two_bounds_3 L hH hε hw hr hf (L.ev T true (evaluated_atom fin_prod_embedding r))
        linarith
    rwa [list_sum_scalar_factor] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact list_sum_scalar_factor _ _ _
  rw [hC] at liouville_ineq
  have path_length_bound : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans final_assembly_result
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h_length_bound : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right path_length_bound hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have log_height_division_bound : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, log_height_division_bound]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

theorem evaluation_approximation_error {𝒲 : List (boolean_formula (local_field_graph_evaluation.good_point_structure_auxiliary_data_good_points T))} (hε : 0 ≤ ε) (hw : ∀ x ∈ 𝒲, expression_node_count x ≤ w) {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ)
    (E : G.is_norm_on_R2 T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_nonvanishing_frame : L.approximation_condition_local_field_graph_evaluation T 𝒲 ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : boolean_formula (move_type T.ι T.V)) (h₁ : local_field_graph_evaluation.up T s b u ∈ 𝒲) (h₂ : (local_field_graph_evaluation.up T s b u ⊓ local_field_graph_evaluation.up T s b' u') ∈ 𝒲) :
    |valued_lattice.rel (L.ev T b u) (L.ev T b' u') - valued_lattice.rel (G.eval_measure_bound s ζ E σ y' u) (G.eval_measure_bound s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ x ∈ 𝒲, (expression_node_count x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (h_nonvanishing_frame _ h₁) (log_height_upper_bound_height_bounds_and_monotonicity _ h₁)
  have e₂ := le_trans (h_nonvanishing_frame _ h₂) (log_height_upper_bound_height_bounds_and_monotonicity _ h₂)
  rw [multivariate_polynomial_homogeneous.sieve_main_bounds.eval_eq_map_eval_under_vanishing T s p W ζ σ E y' hy b u, multivariate_polynomial_homogeneous.sieve_main_bounds.eval_eq_map_eval_under_vanishing T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (multivariate_polynomial_homogeneous.lattice_val_approximate_continuity (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
end

theorem main_conclusion_from_construction {Q : ℕ} {J : ℝ} (hH : local_field_graph_evaluation.wellformedness_conditions T s m) (hl : ∀ r ∈ T.rules, 0 ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k)
    (j_squared_eq_neg_one : 0 ≤ J) (hF : prime_avoidance_condition_power_of_two_bounds_3 T s m Q J (rule_up_list_construction T fin_prod_embedding s)) : prime_existence_property_power_of_two_bounds T fin_prod_embedding s m Q J := by
  have hT := hH.wf
  intro M hM h_main_2
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hq_mem⟩ := hF M hM h_main_2
  have h_pos_2 : 0 < J := multivariate_polynomial_homogeneous.prime_bound_implies_J_positive hq j_squared_eq_neg_one norm_inv_two_rat_le_one
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hq_mem y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained, hpq_result, h_main_bound_2⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, prime_factor_data, h_poly_comb_prop, hU, h_last_obtained, hpq_result, fun y' hy' => ?_⟩
  have h0 := multivariate_polynomial_homogeneous.sieve_main_bounds.y_prime_vanishes_mod_p_pow_n T _ J q y e p y' hT hV hy'
  obtain ⟨cubic_diophantine_bound_for_helper_fn, -, hmem⟩ := construction_properties hH hl
  have key := evaluation_approximation_error L (by positivity) (fun x hx => (cubic_diophantine_bound_for_helper_fn x hx).2) ζ σ E y' h0 (h_main_bound_2 y' hy')
  have factorial_smul_divided_power := multivariate_polynomial_homogeneous.sieve_main_bounds.energy_per_particle_in_unit_interval T _ J q y e hT h_pos_2 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_sum_filter := aggregated_rule_bound L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, h_diag_bound, h_assumption, hlen, intertwining_structured_decomposition_partition_3⟩ := multivariate_polynomial_homogeneous.sieve_main_bounds.rules_boundedness_proved T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g ∧ bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_coeff_eq_3 := factorial_smul_divided_power r hr f hf
    have h2' := intertwining_structured_decomposition_partition_3 f hf
    refine ⟨mul_nonneg h_coeff_eq_3.1 h2'.1, ?_⟩
    have := mul_le_mul h_coeff_eq_3.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨valuation_compat_2, hC⟩ := multivariate_polynomial_homogeneous.list_sum_bounded_by_length_times_bound r.pl (fun f => bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := multivariate_polynomial_homogeneous.list_sum_perturbation_bound r.pl (fun f => bounded_height_framework.negation_vector (y r.z f.ϖ) / J * f.g)
    (fun f => valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false f.P))
    (fun f => valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => valued_lattice.rel (G.eval_measure_bound s ζ E σ y' (evaluated_atom fin_prod_embedding r)) (G.eval_measure_bound s ζ E σ y' f.P))
    (fun f => valued_lattice.rel (G.eval_measure_bound s ζ E σ y' (evaluated_atom fin_prod_embedding r)) (G.eval_measure_bound s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (valued_lattice.rel (L.ev T true (evaluated_atom fin_prod_embedding r)) (L.ev T false (r.K T.o)))
    (valued_lattice.rel (G.eval_measure_bound s ζ E σ y' (evaluated_atom fin_prod_embedding r)) (G.eval_measure_bound s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) h_sum_filter
  have he := multivariate_polynomial_homogeneous.sieve_main_bounds.real_inequality_m_c_gamma T.k m _ r.γ s.N hk hH.k hH.nilpotent_part_in_domain valuation_compat_2 hC h_diag_bound h_assumption
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

theorem main_conclusion_from_precondition {A : adelic_structure} {d : entropy_structure A} {S : multivariate_polynomial_homogeneous.siegel_lemma_data_multivariate_polynomial_homogeneous d T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : multivariate_polynomial_homogeneous.scale_params.construction_hypothesis S b C J t (100 * m ^ 3)) (hH : local_field_graph_evaluation.wellformedness_conditions T s m) (hl : ∀ r ∈ T.rules, 0 ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k)
    (j_squared_eq_neg_one : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : prime_existence_property_power_of_two_bounds T fin_prod_embedding s m Q J :=
  have ok := construction_properties hH hl
  main_conclusion_from_construction hH hl j_squared_eq_neg_one (prime_avoidance_from_pre pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)

end bounded_height_framework.power_of_two_bounds_2
