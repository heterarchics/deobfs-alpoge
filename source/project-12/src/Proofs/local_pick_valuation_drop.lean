import Proofs.valuation_approximation_graph
import Proofs.norm_intermediate_dirichlet

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open bounded_height_framework.derivation_valuation_complex Classical
namespace valuation_approximation_graph

section analytic_inequality_bounds
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : full_covering_structure l D} {j : A.I}
  (Q : data_structure_valuation_approximation_graph (A.c j))
local notation "K" => PadicAlgCl p

def select_local_pick_structure (x : Q.V) : local_pick_structure A j x.1.1 x.1.2 (matrix_selector Q.Z x.1.2) :=
  (nonempty_star_instance A j x.2.2.2.1 _ (Q.projection_norm_bound_and_trichotomy x) fun _ _ h => by rw [matrix_selector, matrix_selector, open_ball_eq_of_close_centers h]).some
abbrev directed_element_type : Type := Σ x : Q.V, (select_local_pick_structure Q x).S.Dir
def le_pow_two (e e' : directed_element_type Q) : Prop := e.2 = (select_local_pick_structure Q e.1).top ∧ Q.no_element_between e.1.1.2 e'.1.1.2 ∧
  ‖e.1.1.1 - e'.1.1.1‖ ≤ ‖e'.1.1.2‖ ∧ e'.2 = (select_local_pick_structure Q e'.1).make_residue_ball_data e.1.1.1

theorem top_direction_satisfies_valuation_and_approximation (x : Q.V) : valuation_condition_def_valuation_approximation_graph (A.c j) x.1.1 x.1.2 true ∧
    log_valuation_approximation A j x.1.1 x.1.2 true ((select_local_pick_structure Q x).S.w (select_local_pick_structure Q x).top) := by
  have h := ((select_local_pick_structure Q x).side (select_local_pick_structure Q x).top).1
  rw [(select_local_pick_structure Q x).shift_by_neg_mean_2] at h
  have a := x.2.2.2.1
  exact ⟨⟨a.1, a.2.1, by simpa using ⟨a.2.2.1, by simpa using a.2.2.2.le⟩⟩, by simpa using h⟩

theorem non_top_direction_satisfies_valuation_and_approximation (x : Q.V) (d : (select_local_pick_structure Q x).S.Dir) (hd : d ≠ (select_local_pick_structure Q x).top) :
    matrix_selector Q.Z x.1.2 ((select_local_pick_structure Q x).shift_by_neg_mean d) = (select_local_pick_structure Q x).shift_by_neg_mean d ∧ valuation_condition_def_valuation_approximation_graph (A.c j) ((select_local_pick_structure Q x).shift_by_neg_mean d) x.1.2 false ∧
    log_valuation_approximation A j ((select_local_pick_structure Q x).shift_by_neg_mean d) x.1.2 false ((select_local_pick_structure Q x).S.w d) := by
  obtain ⟨h1, h2⟩ := (select_local_pick_structure Q x).all d hd
  have e := ((select_local_pick_structure Q x).h_pick_property _ h1).2
  rw [← h2] at e
  have a := x.2.2.2.1
  refine ⟨e.symm, ⟨e ▸ (Q.projection_norm_bound_and_trichotomy x _ h1).2, a.2.1, ?_⟩, by simpa [hd] using ((select_local_pick_structure Q x).side d).1⟩
  rw [if_neg Bool.false_ne_true]
  exact ⟨a.2.2.1.le, move a.2.2.2 (by rwa [norm_sub_rev])⟩

theorem adjacent_implies_non_top_successor {e e' : directed_element_type Q} (h : le_pow_two Q e e') : e'.2 ≠ (select_local_pick_structure Q e'.1).top ∧ (select_local_pick_structure Q e'.1).shift_by_neg_mean e'.2 = e.1.1.1 := by
  have := (select_local_pick_structure Q e'.1).h_pick_property _ h.2.2.1
  rw [Q.projection_fixes_element e.1 h.2.1, ← h.2.2.2] at this
  exact this

theorem zero_base_predecessor_exists (x : Q.V) (h : x.1.1 = 0) :
    (select_local_pick_structure Q x).make_residue_ball_data 0 ≠ (select_local_pick_structure Q x).top ∧ (select_local_pick_structure Q x).shift_by_neg_mean ((select_local_pick_structure Q x).make_residue_ball_data 0) = 0 := by
  have hm : (0 : K) ∈ Q.Z ∩ open_ball 0 x.1.2 := ⟨Q.zero, center_in_open_ball x.2.2.2.1.2.1⟩
  have := (select_local_pick_structure Q x).h_pick_property 0 (by simp [h])
  rwa [matrix_selector, if_pos ⟨0, hm⟩, min_elem_zero hm] at this

theorem valuation_drop_bound (hc : A.c j ≠ 0) (x : Q.V) (h : x.1.1 = 0) (d : (select_local_pick_structure Q x).S.Dir) (hd : (select_local_pick_structure Q x).shift_by_neg_mean d = 0) :
    approximation_data_structure_inner_product_convergence (select_local_pick_structure Q x).S d ∧ A.drop (j, (select_local_pick_structure Q x).shift_by_neg_mean d) ((select_local_pick_structure Q x).S.w d) ≤ 0 := by
  refine ⟨dirichlet_like_property A j hc (h ▸ x.2.2.2.1) _ d (by rw [(select_local_pick_structure Q x).base_valuation, h]) (hd ▸ ((select_local_pick_structure Q x).side d).1), ?_⟩
  by_cases e : d = (select_local_pick_structure Q x).top
  · subst e
    rw [(select_local_pick_structure Q x).shift_by_neg_mean_2]
    exact (value_group_log_decomposition A j (top_direction_satisfies_valuation_and_approximation Q x).1 (top_direction_satisfies_valuation_and_approximation Q x).2).2.2.2 rfl
  · exact (value_group_log_decomposition A j (non_top_direction_satisfies_valuation_and_approximation Q x d e).2.1 (non_top_direction_satisfies_valuation_and_approximation Q x d e).2.2).2.2.1 hc hd

theorem exists_reduction_element (x : Q.V) (h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖) : ∃ e', le_pow_two Q ⟨x, (select_local_pick_structure Q x).top⟩ e' := by
  obtain ⟨g, hg, hn⟩ := Q.gen_set_at_j _ h
  obtain ⟨y, e, hy⟩ := Q.exists_V_near x.2.1 hg (x.2.2.2.1.2.2.2.trans_le (max_le_max le_rfl hn.1.le))
  exact ⟨⟨y, (select_local_pick_structure Q y).make_residue_ball_data x.1.1⟩, rfl, e ▸ hn, e ▸ hy, rfl⟩

theorem nonempty_witness_under_hypotheses (base : Set F) (T : A.I × K → Set F) (T' : K → Set F) (hT : ∀ a, T (j, a) ⊆ T' a)
    (hq : ∀ a, ∀ g ∈ base, ∀ h ∈ base, h / g ∈ T' a)
    (morphism_evaluation_at_points : ∀ a, stabilized_up_to_n (A.c j) a → (∃ g ∈ base, valuation_int_part ((A.H j).u a g) ≠ 0) → a ∈ Q.Z)
    (hL : ∀ a ∈ Q.Z, ∀ σ w' ρ w, valuation_condition_def_valuation_approximation_graph (A.c j) a σ false → log_valuation_approximation A j a σ false w' → valuation_condition_def_valuation_approximation_graph (A.c j) a ρ true →
      log_valuation_approximation A j a ρ true w → Q.no_element_between ρ σ → canonical_submodule_pair (T' a) w w')
    (hE : ∀ a ∈ Q.Z, ∀ σ w', valuation_condition_def_valuation_approximation_graph (A.c j) a σ false → log_valuation_approximation A j a σ false w' → stabilized_up_to_n (A.c j) a →
      (¬ ∃ g ∈ Q.G, ‖g‖ < ‖σ‖) → A.valuation_admissibility_condition (T' a) (j, a) w') : Nonempty (graph_structure A base T j) := by
  obtain ⟨eval_option_sum, t0, mk_indexed_function, unit_type_decidable⟩ := Q.top
  obtain ⟨xl, relative_measure_of_cell_submodule, ln, lie_subalgebra_from_embedding⟩ := Q.low
  have mono : ∀ {a w w'}, canonical_submodule_pair (T' a) w w' → canonical_submodule_pair (T (j, a)) w w' :=
    fun ⟨len, h1, h2⟩ => ⟨len, h1, fun g hg => h2 g (hT _ hg)⟩
  have valuation_admissible : ∀ {a w}, A.valuation_admissibility_condition (T' a) (j, a) w → A.valuation_admissibility_condition (T (j, a)) (j, a) w :=
    fun h => ⟨h.1, fun g hg => h.2 g (hT _ hg)⟩
  have degree_shift_add_monoid_hom : ∀ e e', le_pow_two Q e e' → (select_local_pick_structure Q e.1).shift_by_neg_mean e.2 = (select_local_pick_structure Q e'.1).shift_by_neg_mean e'.2 ∧
      canonical_submodule_pair (T (j, (select_local_pick_structure Q e.1).shift_by_neg_mean e.2)) ((select_local_pick_structure Q e.1).S.w e.2) ((select_local_pick_structure Q e'.1).S.w e'.2) := by
    rintro ⟨x, d⟩ e' h
    obtain rfl : d = (select_local_pick_structure Q x).top := h.1
    obtain ⟨h1, h2⟩ := adjacent_implies_non_top_successor Q h
    have h3 := (non_top_direction_satisfies_valuation_and_approximation Q e'.1 e'.2 h1).2
    rw [h2] at h3 ⊢
    dsimp only
    rw [(select_local_pick_structure Q x).shift_by_neg_mean_2]
    exact ⟨rfl, mono (hL _ x.2.1 _ _ _ _ h3.1 h3.2 (top_direction_satisfies_valuation_and_approximation Q x).1 (top_direction_satisfies_valuation_and_approximation Q x).2 h.2.1)⟩
  have box_first_coord_proj : ∀ e e', le_pow_two Q e e' → e.1.1.1 = 0 → e'.1.1.1 = 0 := fun e e' h h0 =>
    Q.V_small_component_zero _ (by simpa [h0] using h.2.2.1)
  have log_val_sum_bound : ∀ a ∈ Q.Z, stabilized_up_to_n (A.c j) a → ∃ e : directed_element_type Q, (select_local_pick_structure Q e.1).shift_by_neg_mean e.2 = a ∧
      A.valuation_admissibility_condition (T' a) (j, a) ((select_local_pick_structure Q e.1).S.w e.2) := by
    intro a ha hi
    obtain ⟨permuted_u_nonzero, h0, -⟩ := Q.sigma_tendsto_at_top
    obtain ⟨g, hg, hn⟩ := Q.gen_set_at_j 0 ⟨permuted_u_nonzero, h0, by simpa using (Q.max_distance permuted_u_nonzero h0).1⟩
    obtain ⟨x, e, hx⟩ := Q.exists_V_near ha hg (hi.2.elim (fun h => lt_max_of_lt_right (h ▸ hn.1)) lt_max_of_lt_left)
    subst e
    obtain ⟨h1, h2⟩ := (select_local_pick_structure Q x).h_pick_property a hx
    have hm : a ∈ Q.Z ∩ tuple_x a 0 := ⟨ha, center_in_closed_ball _ _⟩
    have h3 : matrix_selector Q.Z x.1.2 a = a := by
      rw [matrix_selector, Q.mk_word ha hn, if_pos ⟨a, hm⟩]
      simpa [tuple_x, sub_eq_zero] using (min_elem_mem ⟨a, hm⟩).2
    have h4 := (non_top_direction_satisfies_valuation_and_approximation Q x _ h1).2
    rw [h2, h3] at h4
    exact ⟨⟨x, (select_local_pick_structure Q x).make_residue_ball_data a⟩, h2.trans h3, hE a ha _ _ h4.1 h4.2 hi
      fun ⟨g', h', h''⟩ => hn.2 g' h' ⟨by simpa using (Q.max_distance g' h').1, h''⟩⟩
  refine ⟨{
    V := Q.V
    finite := Q.finite_2
    S := fun x => (select_local_pick_structure Q x).S
    src := fun e => (j, (select_local_pick_structure Q e.1).shift_by_neg_mean e.2)
    upper_set := ?_
    Edge := fun e e' => le_pow_two Q e e' ∨ le_pow_two Q e' e
    symm := fun _ _ h => h.symm
    edge := ?_
    port := fun b => match b with
      | true => ⟨eval_option_sum, (select_local_pick_structure Q eval_option_sum).top⟩
      | false => ⟨xl, (select_local_pick_structure Q xl).make_residue_ball_data 0⟩
    port_source_eq := ?_
    link := ?_
    kinds := ?_
    conn := ?_
    core := fun x => A.c j ≠ 0 ∧ x.1.1 = 0
    up := fun x => (select_local_pick_structure Q x).top
    good_tuple_drop := fun x b => if b then (select_local_pick_structure Q x).top else (select_local_pick_structure Q x).make_residue_ball_data 0
    height := fun x => (Q.G.filter fun g => ‖g‖ < ‖x.1.2‖).card
    side := ?_
    nonzero_coeff := ?_
    sum_val_inf := ?_
    full := ?_
    marks := ?_ }⟩
  · rintro ⟨x, d⟩
    by_cases e : d = (select_local_pick_structure Q x).top
    · subst e
      have h := value_group_log_decomposition A j (top_direction_satisfies_valuation_and_approximation Q x).1 (top_direction_satisfies_valuation_and_approximation Q x).2
      refine ⟨?_, ((select_local_pick_structure Q x).side _).2, ?_⟩ <;> dsimp only <;> rw [(select_local_pick_structure Q x).shift_by_neg_mean_2]
      exacts [h.1, h.2.1]
    · have h := value_group_log_decomposition A j (non_top_direction_satisfies_valuation_and_approximation Q x d e).2.1 (non_top_direction_satisfies_valuation_and_approximation Q x d e).2.2
      exact ⟨h.1, ((select_local_pick_structure Q x).side _).2, h.2.1⟩
  · rintro e e' (h | h)
    · exact ⟨Prod.ext rfl (degree_shift_add_monoid_hom e e' h).1, (degree_shift_add_monoid_hom e e' h).2⟩
    · exact ⟨Prod.ext rfl (degree_shift_add_monoid_hom e' e h).1.symm, (degree_shift_add_monoid_hom e' e h).1 ▸ valuation_equivalence_symm (degree_shift_add_monoid_hom e' e h).2⟩
  · rintro (_ | _)
    · exact Prod.ext rfl (zero_base_predecessor_exists Q xl relative_measure_of_cell_submodule).2
    · exact Prod.ext rfl ((select_local_pick_structure Q eval_option_sum).shift_by_neg_mean_2.trans t0)
  · rintro (_ | _) hb w hw
    · have h := (non_top_direction_satisfies_valuation_and_approximation Q xl _ (zero_base_predecessor_exists Q xl relative_measure_of_cell_submodule).1).2
      rw [(zero_base_predecessor_exists Q xl relative_measure_of_cell_submodule).2] at h
      exact mono (hL 0 Q.zero _ _ _ _ h.1 h.2 ⟨Or.inr rfl, hb rfl, by simpa using (A.H j).thin⟩
        (germ_implies A j hw) ln)
    · have h := top_direction_satisfies_valuation_and_approximation Q eval_option_sum
      exact valuation_equivalence_symm (mono (hL 0 Q.zero 1 w _ _ ⟨Or.inr rfl, one_ne_zero, by simpa using (A.H j).thin⟩
        (germ_implies A j hw) (t0 ▸ h.1) (t0 ▸ h.2) mk_indexed_function))
  · rintro ⟨x, d⟩
    by_cases e : d = (select_local_pick_structure Q x).top
    · subst e
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := exists_reduction_element Q x h
        exact Or.inl ⟨e', Or.inl h'⟩
      · obtain rfl := unit_type_decidable x h
        exact Or.inr (Or.inl ⟨true, by simp, rfl⟩)
    obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := non_top_direction_satisfies_valuation_and_approximation Q x d e
    obtain ⟨a1, a2⟩ := (select_local_pick_structure Q x).all d e
    by_cases kernel_nonzero_3 : (Q.Z ∩ open_ball ((select_local_pick_structure Q x).shift_by_neg_mean d) x.1.2).Nonempty
    swap
    · refine Or.inr (Or.inr (Or.inl (hensel_lift_convergence A j base s2 main_theorem_chain_2_main_implication_chains fun a ha => ?_)))
      have hi := predicate_from_ball_membership x.2.2.2.1 a1 (fun h => kernel_nonzero_3 ⟨0, Q.zero, h⟩) ha
      exact ⟨hi, fun g hg => by_contra fun h => kernel_nonzero_3 ⟨a, morphism_evaluation_at_points a hi ⟨g, hg, h⟩, ha⟩⟩
    rw [matrix_selector, if_pos kernel_nonzero_3] at s1
    have hz : (select_local_pick_structure Q x).shift_by_neg_mean d ∈ Q.Z := s1 ▸ (min_elem_mem kernel_nonzero_3).1
    have inner : ¬ stabilized_up_to_n (A.c j) ((select_local_pick_structure Q x).shift_by_neg_mean d) → (∀ g ∈ Q.G, ¬ (‖A.c j‖ < ‖g‖ ∧ ‖g‖ < ‖x.1.2‖)) →
        A.c j ≠ 0 ∧ (⟨x, d⟩ : directed_element_type Q) = ⟨xl, (select_local_pick_structure Q xl).make_residue_ball_data 0⟩ := by
      intro hi hg
      have index_three : (select_local_pick_structure Q x).shift_by_neg_mean d = 0 := (Q.ok _ hz).resolve_left hi
      have x0 : x.1.1 = 0 := Q.V_small_component_zero x (by simpa [index_three] using a1)
      obtain rfl := lie_subalgebra_from_embedding x x0 ⟨by simpa [x0] using x.2.2.2.1.2.2.2, hg⟩
      rw [index_three] at a2
      exact ⟨fun h => hi ⟨by simp [index_three], Or.inl h⟩, by rw [← a2]⟩
    by_cases hb : ∃ g ∈ Q.G, ‖g‖ < ‖x.1.2‖
    · obtain ⟨g, hg, hn⟩ := Q.interval_index_set _ hb
      by_cases hc : ‖A.c j‖ < max ‖(select_local_pick_structure Q x).shift_by_neg_mean d‖ ‖g‖
      · rw [Q.mk_word hz hn] at s1
        exact Or.inl ⟨⟨⟨(_, g), hz, hg, ⟨Q.ok _ hz, (Q.max_distance g hg).1, (Q.max_distance g hg).2, hc⟩, s1⟩, (select_local_pick_structure Q _).top⟩,
          Or.inr ⟨rfl, hn, a1, a2⟩⟩
      · have h := inner (fun hi => hc (hi.2.elim (fun h => lt_max_of_lt_right (by simpa [h] using (Q.max_distance g hg).1))
          lt_max_of_lt_left)) fun g' h' h'' =>
            hn.2 g' h' ⟨((le_max_right _ _).trans (not_lt.1 hc)).trans_lt h''.1, h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
    · by_cases hi : stabilized_up_to_n (A.c j) ((select_local_pick_structure Q x).shift_by_neg_mean d)
      · exact Or.inr (Or.inr (Or.inr (valuation_admissible (hE _ hz _ _ s2 main_theorem_chain_2_main_implication_chains hi hb))))
      · have h := inner hi fun g' h' h'' => hb ⟨g', h', h''.2⟩
        exact Or.inr (Or.inl ⟨false, fun _ => h.1, h.2⟩)
  · intro x
    induction hn : (Q.G.filter fun g => ‖x.1.2‖ < ‖g‖).card using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases h : ∃ g ∈ Q.G, ‖x.1.2‖ < ‖g‖
      · obtain ⟨e', h'⟩ := exists_reduction_element Q x h
        refine (ih _ (hn ▸ Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩) e'.1 rfl).tail
          ⟨e'.2, _, Or.inr h'⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, h'.2.1.1.trans hg.2⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h'.2.1.1⟩))).2
      · obtain rfl := unit_type_decidable x h
        exact Relation.ReflTransGen.refl
  · rintro e e' (h | h)
    · by_cases hc : A.c j ≠ 0 ∧ e.1.1.1 = 0
      · have h0 := valuation_drop_bound Q hc.1 e.1 hc.2 e.2 (by rw [h.1, (select_local_pick_structure Q e.1).shift_by_neg_mean_2, hc.2])
        exact Or.inr (Or.inr ⟨hc, ⟨hc.1, box_first_coord_proj e e' h hc.2⟩, h0.1, h0.2, true, h.1⟩)
      · exact Or.inr (Or.inl ⟨hc, h.1⟩)
    · by_cases hc : A.c j ≠ 0 ∧ e'.1.1.1 = 0
      · have h0 := valuation_drop_bound Q hc.1 e.1 (box_first_coord_proj e' e h hc.2) e.2 ((adjacent_implies_non_top_successor Q h).2.trans hc.2)
        exact Or.inr (Or.inr ⟨⟨hc.1, box_first_coord_proj e' e h hc.2⟩, hc, h0.1, h0.2, false, by simpa [hc.2] using h.2.2.2⟩)
      · refine Or.inl ⟨hc, h.1, Finset.card_lt_card ⟨fun g hg => ?_, fun hs => ?_⟩⟩
        · rw [Finset.mem_filter] at hg ⊢
          exact ⟨hg.1, hg.2.trans h.2.1.1⟩
        · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨e'.1.2.2.1, h.2.1.1⟩))).2
  · rintro (_ | _) hb
    · have h0 := valuation_drop_bound Q (hb rfl) xl relative_measure_of_cell_submodule _ (zero_base_predecessor_exists Q xl relative_measure_of_cell_submodule).2
      rw [(zero_base_predecessor_exists Q xl relative_measure_of_cell_submodule).2] at h0
      exact Or.inr ⟨hb rfl, ⟨hb rfl, relative_measure_of_cell_submodule⟩, h0.1, h0.2, false, rfl⟩
    · by_cases hc : A.c j = 0
      · exact Or.inl ⟨fun h => h.1 hc, rfl⟩
      · have h0 := valuation_drop_bound Q hc eval_option_sum t0 _ ((select_local_pick_structure Q eval_option_sum).shift_by_neg_mean_2.trans t0)
        rw [(select_local_pick_structure Q eval_option_sum).shift_by_neg_mean_2.trans t0] at h0
        exact Or.inr ⟨hc, ⟨hc, t0⟩, h0.1, h0.2, true, rfl⟩
  · intro x _
    dsimp only
    rw [(select_local_pick_structure Q x).shift_by_neg_mean_2]
    exact (value_group_log_decomposition A j (top_direction_satisfies_valuation_and_approximation Q x).1 (top_direction_satisfies_valuation_and_approximation Q x).2).2.2.2 rfl
  · intro g hg h hh a hi h0
    obtain ⟨h1, h2⟩ := valuation_ratio_nonunit _ ((A.H j).place a hi).1.1 g h h0
    obtain ⟨e, -, he⟩ := log_val_sum_bound a (morphism_evaluation_at_points a hi (h2.elim (fun h' => ⟨g, hg, h'⟩) fun h' => ⟨h, hh, h'⟩)) hi
    have h3 := not_le.1 fun h' => h1 ((he.2 _ (hq a g hg h hh)).2.1 h')
    rw [map_div₀] at h3
    refine ⟨e.1, e.2, not_le.1 fun h' => absurd h3 (not_lt.2 (div_le_one_of_le₀ h' zero_le'))⟩
  · intro a hi h
    obtain ⟨e, h1, h2⟩ := log_val_sum_bound a (morphism_evaluation_at_points a hi h) hi
    exact ⟨e, Prod.ext rfl h1, valuation_admissible h2⟩

theorem nonempty_witness_finite_case (A : full_covering_structure l D) (base : Set F) (T : A.I × K → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (graph_structure A base T j) := by
  choose R hR hR' using fun a => finite_exceptional_set_for_valuation_comparison A j a (T (j, a) ∪ Set.image2 (· / ·) base base)
    ((hT _).union (hb.image2 _ hb))
  have morphism_evaluation_at_points := (fiber_finite_with_base A j base hb).insert 0
  obtain ⟨G, g1, g2, unit_valuation_of_u3, analytic_zeta_polynomial_dependence_result⟩ := finite_norm_representatives (A.c j) (A.H j).thin _
    ((morphism_evaluation_at_points.biUnion fun a _ => hR a).union (morphism_evaluation_at_points.image2 (· - ·) morphism_evaluation_at_points))
  have ok : ∀ z ∈ insert 0 {a | stabilized_up_to_n (A.c j) a ∧ ∃ g ∈ base, valuation_int_part ((A.H j).u a g) ≠ 0}, stabilized_up_to_n (A.c j) z ∨ z = 0 :=
    fun z hz => hz.elim Or.inr fun h => Or.inl h.1
  refine nonempty_witness_under_hypotheses ⟨_, G, morphism_evaluation_at_points, Set.mem_insert _ _, ok, g1, g2, unit_valuation_of_u3, fun z hz z' hz' kernel_nonzero_3 => analytic_zeta_polynomial_dependence_result _
    (Or.inr (Set.mem_image2_of_mem hz hz')) (sub_ne_zero.2 kernel_nonzero_3) ((triangular_map z 0 z').trans_lt (max_lt
      (by simpa using norm_lt_one_of_condition (ok z hz)) (by simpa using norm_lt_one_of_condition (ok z' hz'))))⟩ base T _
    (fun _ => Set.subset_union_left) (fun a g hg h hh => Or.inr (Set.mem_image2_of_mem hh hg))
    (fun a hi h => Or.inr ⟨hi, h⟩) ?_ ?_
  · intro a ha σ w' ρ w d1 s1 d2 s2 hn
    refine (hR' a σ w' d1 s1).1 ρ w d2 s2 hn.1 fun r hr h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := analytic_zeta_polynomial_dependence_result r (Or.inl (Set.mem_biUnion ha hr))
      (norm_pos_iff.1 ((norm_nonneg ρ).trans_lt h.1)) (h.2.trans_le h1)
    exact hn.2 g hg (e ▸ h)
  · intro a ha σ w' d1 s1 hi hn
    refine (hR' a σ w' d1 s1).2 hi fun r hr h0 => not_lt.1 fun h => ?_
    have h1 : ‖σ‖ ≤ 1 := by have := d1.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
    obtain ⟨g, hg, e⟩ := analytic_zeta_polynomial_dependence_result r (Or.inl (Set.mem_biUnion ha hr)) h0 (h.trans_le h1)
    exact hn ⟨g, hg, e ▸ h⟩
end analytic_inequality_bounds

end valuation_approximation_graph

end bounded_height_framework.valuation_derivation_framework
