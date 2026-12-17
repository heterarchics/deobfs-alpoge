module

public import Proofs.power_bound_arithmetic_lemmas

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

variable {R X integral_matrix V : Type} [Fintype X] [Fintype integral_matrix] [Fintype V] {J γ : ℕ}

lemma enumeration_membership_characterization {S : integral_matrix → Prop} {n : ℕ} (h : small_nats_distinct_mod_p_private S ≤ n) (j : integral_matrix) :
    S j ↔ ∃ s : Fin n, find_first_satisfying S s = some j := by
  exact ⟨fun hj => ⟨⟨_, (enumeration_index_lt_card hj).trans_le h⟩, pred_index_eq_some_iff.2 ⟨hj, rfl⟩⟩, fun ⟨_, e⟩ => (pred_index_eq_some_iff.1 e).1⟩

lemma enumeration_injective_dyadic_decoding {S : integral_matrix → Prop} {i i' : ℕ} {j : integral_matrix} (h : find_first_satisfying S i = some j)
    (h' : find_first_satisfying S i' = some j) : i = i' := by
  exact (pred_index_eq_some_iff.1 h).2.symm.trans (pred_index_eq_some_iff.1 h').2

def parameter_size_constraints_complexity_degree_bounds (γ : ℕ) (ac : Bool → integral_matrix → Prop) (j : ℕ) : Prop := ∀ b, small_nats_distinct_mod_p_private (ac b) ≤ 2 ^ j * cond b 1 γ
def local_data_structure_local_embedding_approximation_2 (γ : ℕ) (ac : X → Bool → integral_matrix → Prop) (j : ℕ) (v : X) : Prop :=
  parameter_size_constraints_complexity_degree_bounds γ (ac v) j ∧ (j = 0 ∨ ¬ parameter_size_constraints_complexity_degree_bounds γ (ac v) (j - 1))
def lookup_via_enumeration (γ : ℕ) (ac : X → Bool → integral_matrix → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)]
    (p : Σ j, Pl j) :
    Option X := find_first_satisfying (local_data_structure_local_embedding_approximation_2 γ ac p.1) (Fintype.equivFin _ p.2)

lemma parameter_size_constraints_complexity_degree_bounds.mono {ac : Bool → integral_matrix → Prop} {i j : ℕ} (H : parameter_size_constraints_complexity_degree_bounds γ ac i) (h : i ≤ j) : parameter_size_constraints_complexity_degree_bounds γ ac j := by
  exact fun b => (H b).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos h))

variable {ac : X → Bool → integral_matrix → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma local_data_structure_local_embedding_approximation_2.lift_ae_eq_implies_eq {i j : ℕ} {v : X} (hi : local_data_structure_local_embedding_approximation_2 γ ac i v) (hj : local_data_structure_local_embedding_approximation_2 γ ac j v) : i = j := by
  by_contra kernel_nonzero
  rcases Nat.lt_or_gt_of_ne kernel_nonzero with l | l
  · exact hj.2.resolve_left (by omega) (hi.1.mono (by omega))
  · exact hi.2.resolve_left (by omega) (hj.1.mono (by omega))

lemma predicate_existence_up_to_J (hγ : 1 ≤ γ) (h1 : card integral_matrix ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), local_data_structure_local_embedding_approximation_2 γ ac j v := by
  have left_kernel_of_one_minus_eps : parameter_size_constraints_complexity_degree_bounds γ (ac v) J := fun b =>
    (card_le_univ _).trans (h1.trans (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega)))
  refine ⟨⟨Nat.find ⟨J, left_kernel_of_one_minus_eps⟩, Nat.lt_succ_of_le (Nat.find_min' _ left_kernel_of_one_minus_eps)⟩, Nat.find_spec ⟨J, left_kernel_of_one_minus_eps⟩, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find ⟨J, left_kernel_of_one_minus_eps⟩) with h | h
  exacts [.inl h, .inr (Nat.find_min _ (Nat.sub_lt h one_pos))]

lemma local_data_structure_local_embedding_approximation_2.jacobian_u_bound_exp {j : ℕ} {v : X} (h : local_data_structure_local_embedding_approximation_2 γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + small_nats_distinct_mod_p_private (ac v true)) + small_nats_distinct_mod_p_private (ac v false)) := by
  obtain ⟨h1, h | h⟩ := h
  · subst h; simp; nlinarith
  cases j with
  | zero => exact absurd h1 h
  | succ k =>
    simp only [parameter_size_constraints_complexity_degree_bounds, not_forall, not_le, Nat.add_sub_cancel] at h
    obtain ⟨_ | _, h⟩ := h <;> simp [pow_succ] at h ⊢ <;> nlinarith

lemma sum_bound_by_cardinality (j : ℕ) :
    small_nats_distinct_mod_p_private (local_data_structure_local_embedding_approximation_2 γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + small_nats_distinct_mod_p_private (ac v true)) + small_nats_distinct_mod_p_private (ac v false)) := by
  unfold small_nats_distinct_mod_p_private
  rw [card_eq_sum_ones, sum_mul, mul_sum]
  simp only [one_mul]
  exact (sum_le_sum fun v boolean_component_weight => local_data_structure_local_embedding_approximation_2.jacobian_u_bound_exp (by simpa using boolean_component_weight)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

lemma sigma_type_weight_bound {p : Σ j, Pl j} {v : X} (h : lookup_via_enumeration γ ac Pl p = some v) (b : Bool) :
    small_nats_distinct_mod_p_private (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := by
  exact (pred_index_eq_some_iff.1 h).1.1 b

lemma unique_encoding_existence (hγ : 1 ≤ γ) (h1 : card integral_matrix ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + small_nats_distinct_mod_p_private (ac v true)) + small_nats_distinct_mod_p_private (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ))
    (v : X) :
    ∃! p, lookup_via_enumeration γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := predicate_existence_up_to_J (ac := ac) hγ h1 v
  have hc := Nat.le_of_mul_le_mul_right ((sum_bound_by_cardinality j).trans (h3 j))
    (Nat.mul_pos (Nat.two_pow_pos _) hγ)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (enumeration_index_lt_card hj).trans_le hc⟩⟩, pred_index_eq_some_iff.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨j', x⟩ h
  obtain rfl := Fin.ext (local_data_structure_local_embedding_approximation_2.lift_ae_eq_implies_eq (pred_index_eq_some_iff.1 h).1 hj)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact (Fintype.equivFin _).injective (Fin.ext (by simpa using (pred_index_eq_some_iff.1 h).2.symm))

set_option maxHeartbeats 2000000 in
lemma main_computational_existence {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → integral_matrix → Prop)
    (smul_linear_map : (R → F) → X → integral_matrix → V → F)
    (ha : ∀ v b j, bracket_structure q fun κ (_ : Unit) => lift_equiv (ac κ v b j))
    (boolean_component_weight : ∀ v j k, bracket_structure q fun κ (_ : Unit) => smul_linear_map κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card integral_matrix ≤ 2 ^ J)
    (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (reduction_coordinate_height_dichotomy : card V ≤ q) (h7 : σ ≤ q) (z_sub_x_ne_zero : 10 ^ 5 ≤ q)
    (h_sub_ne_zero : 2 * N ≤ 2 ^ σ) (eval_sum_result : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    bracket_structure (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (lookup_via_enumeration γ (ac κ) Pl y.1).elim 0 fun v =>
        (find_first_satisfying (ac κ v y.2.1) y.2.2.1).elim 0 (smul_linear_map κ v) y.2.2.2 := by
  have h_m_bound_2 : 100000 ≤ q := by simpa using z_sub_x_ne_zero
  have hn : 2 ^ J ≤ 2 ^ J * γ := Nat.le_mul_of_pos_right _ hγ
  have left_kernel_of_one_minus_eps : J < 2 ^ J := Nat.lt_two_pow_self
  have infimum_related_value : ∀ m, m ≤ J → ∀ b,
      (Fin.ofNat (2 ^ J * γ + 1) (2 ^ m * cond b 1 γ) : ℕ) = 2 ^ m * cond b 1 γ := fun m h b =>
    Nat.mod_eq_of_lt (by
      have := Nat.mul_le_mul (p_ne_two_jet_integral_uniqueness h) (show cond b 1 γ ≤ γ by cases b <;> simp [hγ]); omega)
  have h_main_conjunction := bracket_structure.function_from_p (s := q) (g := fun κ (t : X × integral_matrix × (Bool ⊕ Option V)) =>
      t.2.2.elim (fun b => lift_equiv (ac κ t.1 b t.2.1)) fun (o : Option V) =>
        o.elim 1 (smul_linear_map κ t.1 t.2.1)) fun
    | (v, j, .inl b) => ha v b j
    | (_, _, .inr none) => (bracket_structure.bounded_select_finite (ι := R) (κ := Empty) nofun fun _ => 1).le (by simp; omega)
        fun _ => rfl
    | (v, j, .inr (some k)) => boolean_component_weight v j k
  have ad_cubed_eq_ad := bracket_structure.function_from_p fun t : (X × Fin (J + 1)) ⊕ (X × Bool) × Fin (2 ^ J * γ + 1) × Option V =>
    bracket_structure.bounded_select_finite (t.elim (fun vj e => ((vj.1, e.1),
      Fin.ofNat (2 ^ J * γ + 1) (2 ^ cond e.2 vj.2.1 (vj.2.1 - 1) * cond e.1 1 γ), none))
      fun p _ => p)
      (t.elim (fun vj y => lift_equiv ((∀ b, y (b, true) = 0) ∧ (vj.2.1 = 0 ∨ ¬ ∀ b, y (b, false) = 0)))
        fun _ y => y (true, true))
  have dvr_uniformizer_order := bracket_structure.function_from_p fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V =>
    bracket_structure.bounded_select_finite (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun z => z ()
  refine ((((h_main_conjunction.comp (bracket_structure.iInf_mem_x fun vb : X × Bool => bracket_structure.nth_element (V := Option V) (σ := σ)
    (n := 2 ^ J * γ + 1) (by omega) (fun j => (vb.1, j, .inl vb.2)) fun j o =>
    (vb.1, j, .inr o))).comp
    ad_cubed_eq_ad).comp (bracket_structure.iInf_mem_x fun j : Fin (J + 1) => bracket_structure.nth_element (V := Bool × Fin (2 ^ J * γ + 1) × V) (σ := σ)
    (n := N) (by omega) (fun v => .inl (v, j)) fun v t => .inr ((v, t.1), t.2.1, some t.2.2))).comp
    dvr_uniformizer_order).le ?_ ?_
  · have h_mem_23 : J + 1 ≤ q := by omega
    have hs : ∑ j, card (Pl j) ≤ N * q ^ 1 :=
      (sum_le_sum fun j _ => h2 j).trans (by simp; nlinarith)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_sigma, Fintype.card_unit, Nat.reducePow, Nat.reduceMul] at hs ⊢
    generalize ∑ j, card (Pl j) = P at hs ⊢
    have h_index_2 : card integral_matrix ≤ q := by omega
    generalize 2 ^ J * γ = g at h5 ⊢
    have one : 1 ≤ q ^ 1 := le_one_pow (by omega)
    have pm_identity : 2 ≤ q ^ 1 := le_one_pow (by omega)
    have h_third_component_2 : g + 1 ≤ q ^ 1 := le_one_pow h5
    have symplectic_form_base_change : J + 1 ≤ q ^ 1 := le_one_pow h_mem_23
    have field_extension_rational_function_closure : 100000 ≤ q ^ 1 := le_one_pow h_m_bound_2
    have h_add_le_pow_succ := add_bound_bounded_arithmetic_instances_2 (le_one_pow reduction_coordinate_height_dichotomy) one
    have q_sequence := add_bound_bounded_arithmetic_instances_2 (le_one_pow h7) one
    have mul_le_pow_chain := mul_bound_bounded_arithmetic_instances_2 pm_identity (mul_bound_bounded_arithmetic_instances_2 h_third_component_2 (le_one_pow reduction_coordinate_height_dichotomy))
    have h_mul_le_pow := mul_bound_bounded_arithmetic_instances_2 (le_one_pow h_index_2) (add_bound_bounded_arithmetic_instances_2 pm_identity h_add_le_pow_succ)
    have nN : N ≤ N * q ^ 0 := le_mul_pow_zero le_rfl
    have w_field_2 : card X ≤ N * q ^ 0 := le_mul_pow_zero h4
    have h_mul_le_pow_add := mul_le_mul_pow_add w_field_2 pm_identity
    have germ_valuation_axioms := mul_le_mul_pow_add w_field_2 symplectic_form_base_change
    have etale_lifting := mul_le_mul_pow_add h_mul_le_pow_add (mul_bound_bounded_arithmetic_instances_2 h_third_component_2 h_add_le_pow_succ)
    exact le_of_le_pow_mono (add_le_mul_pow_add_succ (mul_comm_le_mul_pow_add (mul_le_mul_pow_add nN mul_le_pow_chain) symplectic_form_base_change) (add_le_mul_pow_add_succ (add_le_mul_pow_add_succ (add_le_mul_pow_add_succ germ_valuation_axioms etale_lifting) (add_le_mul_pow_add_succ (add_le_mul_pow_add_succ etale_lifting (add_le_mul_pow_add_succ (add_le_mul_pow_add_succ (mul_le_mul_pow_add w_field_2 h_mul_le_pow)
      (add_le_mul_pow_add_succ (mul_le_mul_pow_add (mul_le_mul_pow_add w_field_2 h_mul_le_pow) (le_one_pow le_rfl)) (mul_le_mul_pow_add h_mul_le_pow_add (mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 field_extension_rational_function_closure (add_bound_bounded_arithmetic_instances_2 (le_one_pow h_index_2) h_third_component_2))
      (add_bound_bounded_arithmetic_instances_2 (add_bound_bounded_arithmetic_instances_2 h_add_le_pow_succ (le_one_pow h7)) one)) (pow_le_pow_mul_circuit_complexity_encoding 2 q_sequence))))) (mul_le_mul_pow_add (add_le_mul_pow_add_succ germ_valuation_axioms etale_lifting) (le_one_pow (by omega)))))
      (mul_comm_le_mul_pow_add (mul_le_mul_pow_add (mul_le_mul_pow_add (mul_comm_le_mul_pow_add (add_le_mul_pow_add_succ w_field_2 nN) field_extension_rational_function_closure) (add_bound_bounded_arithmetic_instances_2 (add_bound_bounded_arithmetic_instances_2 mul_le_pow_chain (le_one_pow h7)) one)) (pow_le_pow_mul_circuit_complexity_encoding 2 q_sequence)) symplectic_form_base_change)))
      (mul_le_mul_pow_add (mul_le_mul_pow_add hs mul_le_pow_chain) (le_one_pow (by omega))))) (by omega)
  intro κ; funext y; obtain ⟨⟨j, x⟩, b, i, k⟩ := y
  have e1 : ∀ {α β : Type} (o : Option α) (f : α → β → F) (w : β),
      (o.elim 0 f) w = o.elim 0 (f · w) := fun o _ _ => by cases o <;> rfl
  have e2 : ∀ {α : Type} (o : Option α), (o.elim 0 fun _ => (1 : F)) = 0 ↔ o = none := fun o => by
    cases o <;> simp
  have hj : j.1 ≤ J ∧ j.1 - 1 ≤ J := by omega
  simp only [lookup_via_enumeration, constraint_eval_eq_find_first, ite_bool_eq_one_iff, Sum.elim_inl, Sum.elim_inr, Fin.coe_castLE, e1,
    Option.elim_none, Option.elim_some, e2, pred_index_eq_none_iff, infimum_related_value _ hj.1, infimum_related_value _ hj.2,
    cond_true, cond_false]
  rfl
end
end entropy_decomposition_determinant.circuit_complexity_encoding.valid_partition_condition_cone_pairing_decomposition
