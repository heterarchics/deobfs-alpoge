module

public import Proofs.approximation_error_bound_7
public import Proofs.fiber_decomposition_height
public import Proofs.approximation_extension_fiber
public import Proofs.bounded_increment_extension
public import Proofs.indexed_family_extension
public import Proofs.swap_inner_product_bound
public import Proofs.bounded_multiset_column

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem multilinear_sum_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (n Q : ℕ) [NeZero Q], diophantine_approximation_triple E m r₁ r₂ F F' → (∃ e, Q = E.P ^ e) →
      E.good_norm_condition m (r₁ + r₂) Q → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) →
      is_admissible_packing E.w E.sc m Q → is_admissible_packing E.w E.sc m (Q * E.Υ ^ 2) → ((n + r₂ + 1 : ℕ) : ℝ) ≤ E.Z ^ κ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ∀ _ : ι, product_finite_type → vec_mod_q E.w.D Q), Fintype.card ι = n →
        E.family_independence X → E.pairwise_inner_product F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ≤
          4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * (3 * (E.Z ^ k)⁻¹) := by
  intro κ k
  obtain ⟨combined_param, hA⟩ := main_approximation_error_bound_approximation_extension_fiber_decomposition hH κ k
  obtain ⟨nat_matrix_to_real, hR⟩ := approximate_fiber_decomposition_error hH κ k
  obtain ⟨sigma_embedding_s_component, hD⟩ := lift_top_mod_p_pow_r hH κ k
  obtain ⟨cS, hS⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.swap hH κ k
  obtain ⟨tower_height_base, hB⟩ := bound hH κ
  refine ⟨max (max combined_param nat_matrix_to_real) (max (max sigma_embedding_s_component cS) tower_height_base), fun E hE => ?_⟩
  have subalgebra_le_e : E.valid_encoding_structure_conditional_midpoint_protocol combined_param := spectral_character_approximation.main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (le_max_left combined_param nat_matrix_to_real) (le_max_left _ _)) hE
  have h_taylor_eq : E.valid_encoding_structure_conditional_midpoint_protocol nat_matrix_to_real := spectral_character_approximation.main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (le_max_right combined_param nat_matrix_to_real) (le_max_left _ _)) hE
  have h_one_le_pow_7 : E.valid_encoding_structure_conditional_midpoint_protocol sigma_embedding_s_component :=
    spectral_character_approximation.main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (le_trans (le_max_left sigma_embedding_s_component cS) (le_max_left _ tower_height_base)) (le_max_right _ _)) hE
  have h_intro_39 : E.valid_encoding_structure_conditional_midpoint_protocol cS :=
    spectral_character_approximation.main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (le_trans (le_max_right sigma_embedding_s_component cS) (le_max_left _ tower_height_base)) (le_max_right _ _)) hE
  have hb_applied : E.valid_encoding_structure_conditional_midpoint_protocol tower_height_base := spectral_character_approximation.main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (le_max_right _ tower_height_base) (le_max_right _ _)) hE
  intro m r₁ r₂ F F' n Q _ graded_ring_inst hQ subharmonic_implication h_bound_33 h_trivial_pred h_aeval_eq_4 h_intro_assumption_2 hN ι _ _ X hcard hX
  obtain ⟨hm1, witt_map_eq, hmn, h_cubic_identity_2, spectrum_map_comp, implication_chain, h_mem_4⟩ := id graded_ring_inst
  have h_delta_nonneg_3 : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith [E.lower_bound_z]) k)
  have h_fintype_lemma : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ),
      Multiset.card (∑ z, ({t z} : Multiset (ℕ × ℕ))) = Fintype.card ν := by
    intro ν _ t
    classical
    have key : ∀ s : Finset ν, Multiset.card (∑ z ∈ s, ({t z} : Multiset (ℕ × ℕ))) = s.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.card_insert_of_notMem ha, Multiset.card_singleton]
        ring
    rw [key, Finset.card_univ]
  have mem_sum_multiset : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (z : ν), t z ∈ ∑ z', ({t z'} : Multiset (ℕ × ℕ)) :=
    fun ν _ t z => Multiset.mem_sum.mpr ⟨z, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  have hPl : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) M →
        valuation_transfer_main E m r₁ r₂ t (fun _ => Q) := by
    intro ν _ t M hs hF
    refine ⟨fun z => hF.1 _ ?_, fun _ => subharmonic_implication, fun _ => h_aeval_eq_4⟩
    rw [← hs]
    exact mem_sum_multiset ν t z
  have multiset_property : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) M →
        (Fintype.card ν : ℝ) ≤ E.Z ^ κ := by
    intro ν _ t M hs hF
    have h1 : Fintype.card ν ≤ n + r₂ + 1 := by rw [← h_fintype_lemma ν t, hs]; exact hF.2
    calc (Fintype.card ν : ℝ) ≤ ((n + r₂ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ E.Z ^ κ := hN
  have forall_fintype_pair : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (f : ν → ℕ × ℕ) (a : ν) (b : ℕ × ℕ),
      (∑ z, ({Function.update f a b z} : Multiset (ℕ × ℕ))) + {f a} = (∑ z, ({f z} : Multiset (ℕ × ℕ))) + {b} := by
    intro ν _ _ f a b
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun z => ({Function.update f a b z} : Multiset (ℕ × ℕ))) a,
      Fintype.sum_eq_add_sum_subtype_ne (fun z => ({f z} : Multiset (ℕ × ℕ))) a]
    have hr : (∑ z : {z // z ≠ a}, ({Function.update f a b z.1} : Multiset (ℕ × ℕ))) =
        ∑ z : {z // z ≠ a}, ({f z.1} : Multiset (ℕ × ℕ)) :=
      Finset.sum_congr rfl fun z _ => by rw [Function.update_of_ne z.2]
    simp only [Function.update_self]
    rw [hr]
    abel
  let Val : Multiset (ℕ × ℕ) → Set ℝ := fun M => {v | ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν)
    (t : ν → ℕ × ℕ) (Y : ∀ _ : ν, product_finite_type → vec_mod_q E.w.D Q), (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M ∧ E.family_independence Y ∧
      v = E.pairwise_inner_product F F' t (fun _ => Q) Y}
  have hNe : ∀ M, (Val M).Nonempty := by
    intro M
    refine Multiset.induction_on M ?_ ?_
    · exact ⟨_, Empty, inferInstance, inferInstance, fun z => z.elim, fun z => z.elim, by simp,
        empty_index_family_trivially_valid E _ _, rfl⟩
    · intro a M ih
      obtain ⟨v, ν, _, _, t, Y, hs, hY, -⟩ := ih
      obtain ⟨Y', hY', -⟩ := rep_ratfunc_extension E (fun _ => Q) Y hY
      refine ⟨_, Option ν, inferInstance, inferInstance, fun z => Option.elim z a t, Y', ?_, hY', rfl⟩
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
  obtain ⟨C, hC⟩ := hB E hb_applied m r₁ r₂ F F' graded_ring_inst
  have h_l1_norm_height : ∀ M, spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) M → BddAbove (Val M) := by
    intro M hF
    refine ⟨C, ?_⟩
    rintro v ⟨ν, _, _, t, Y, hs, hY, rfl⟩
    exact hC t (fun _ => Q) Y (multiset_property ν t M hs hF) (hPl ν t M hs hF) hY
  let φ : Multiset (ℕ × ℕ) → ℝ := fun M => sSup (Val M) - sSup (Val 0)
  have hcmp : ∀ A B : Multiset (ℕ × ℕ), spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) B → ∀ ε : ℝ,
      (∀ v ∈ Val A, ∃ w ∈ Val B, v ≤ w + ε) → φ A ≤ φ B + ε := by
    intro A B h_witness_60 ε h
    have h' : sSup (Val A) ≤ sSup (Val B) + ε := csSup_le (hNe A) fun v boolean_component_weight => by
      obtain ⟨w, hw, hvw⟩ := h v boolean_component_weight
      linarith [le_csSup (h_l1_norm_height B h_witness_60) hw]
    show sSup (Val A) - sSup (Val 0) ≤ sSup (Val B) - sSup (Val 0) + ε
    linarith
  have h_tendsto_cubic_bound : ∀ (t : ℕ × ℕ) (M : Multiset (ℕ × ℕ)), spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) (t ::ₘ M) →
      spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) M := fun t M hF =>
    ⟨fun s hs => hF.1 s (Multiset.mem_cons_of_mem hs), by have := hF.2; rw [Multiset.card_cons] at this; omega⟩
  have bound_add_diophantine_approximation_bounds_7 : ∀ M t, spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF
    apply hcmp M (t ::ₘ M) hF
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨Y', hY', group_morphism_eq_of_hom_eq⟩ := rep_ratfunc_extension E (fun _ => Q) Y hY
    have hs' : (∑ z, ({Option.elim z t tt} : Multiset (ℕ × ℕ))) = t ::ₘ M := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
    refine ⟨_, ⟨Option ν, inferInstance, inferInstance, fun z => Option.elim z t tt, Y', hs', hY', rfl⟩, ?_⟩
    have h_le_y_prime : (fun z => Y' (some z)) = Y := funext group_morphism_eq_of_hom_eq
    subst h_le_y_prime
    have h : E.pairwise_inner_product F F' tt (fun _ => Q) (fun z => Y' (some z)) ≤
        E.pairwise_inner_product F F' (fun z => Option.elim z t tt) (fun _ => Q) Y' + (E.Z ^ k)⁻¹ :=
      hA E subalgebra_le_e m r₁ r₂ F F' (fun z => Option.elim z t tt) (fun _ => Q) Y'
        (multiset_property (Option ν) _ _ hs' hF) graded_ring_inst (hPl (Option ν) _ _ hs' hF) hY'
    linarith
  have lin_diff_eq : ∀ M t, spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF h0
    apply hcmp (t ::ₘ M) M (h_tendsto_cubic_bound t M hF)
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show t ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self t M)
    rw [Multiset.mem_singleton] at hx
    have hs' : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    refine ⟨_, ⟨{z // z ≠ x}, inferInstance, inferInstance, fun z => tt z.1, fun z => Y z.1, hs',
      restrict_family_removing_element E (fun _ => Q) Y hY x, rfl⟩, ?_⟩
    have h : E.pairwise_inner_product F F' tt (fun _ => Q) Y ≤
        E.pairwise_inner_product F F' (fun z : {z // z ≠ x} => tt z.1) (fun _ => Q) (fun z => Y z.1) + (E.Z ^ k)⁻¹ :=
      hR E h_taylor_eq m r₁ r₂ F F' tt (fun _ => Q) Y x (multiset_property ν tt _ hs hF) graded_ring_inst (hPl ν tt _ hs hF) hY
        (by rw [← hx]; exact h0)
    linarith
  have lo_sq_bound : E.Υ ≠ 0 := by
    unfold spectral_character_approximation.main_structure_spectral_character_approximation.Υ
    exact pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.lower_bound_on_M))
  have card_lower_bound_5 : Q * E.Υ ^ 2 ≠ 0 := mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ lo_sq_bound)
  have hswap : ∀ M i j, spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M i j hF
    have ha := hF.1 _ (Multiset.mem_cons_self _ _)
    have h_witness_60 : spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) := by
      have imaginary_part_inequality : i + 1 ≤ r₁ := ha.1
      have main_implication_one_holds_number_theoretic_transfer : j + 1 ≤ r₂ := ha.2
      refine ⟨fun s hs => ?_, by have := hF.2; simp only [Multiset.card_cons] at this ⊢; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨imaginary_part_inequality, by show j ≤ r₂; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨by show i ≤ r₁; omega, main_implication_one_holds_number_theoretic_transfer⟩
      · exact hF.1 s (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))
    apply hcmp _ _ h_witness_60
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show (i + 1, j + 1) ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hx
    have h_prod_bound : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = (i, j) ::ₘ M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    obtain ⟨⟨y, hyx⟩, -, hy⟩ := Multiset.mem_sum.mp
      (show (i, j) ∈ ∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ)) by rw [h_prod_bound]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hy
    have hy' : tt y = (i, j) := hy.symm
    have hxy : x ≠ y := fun h => hyx h.symm
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ν → ℕ, q₁ = Function.update (fun _ => Q) x (Q * E.Υ ^ 2) := ⟨_, rfl⟩
    have aeval_q1_zero : q₁ x = Q * E.Υ ^ 2 := by rw [hq₁, Function.update_self]
    have h_aeval_nonzero : ∀ z, z ≠ x → q₁ z = Q := fun z hz => by rw [hq₁, Function.update_of_ne hz]
    haveI : ∀ z, NeZero (q₁ z) := fun z => ⟨by
      by_cases h : z = x
      · rw [h, aeval_q1_zero]; exact card_lower_bound_5
      · rw [h_aeval_nonzero z h]; exact NeZero.ne Q⟩
    have h_apply_5 := hPl ν tt _ hs hF
    have aux_height : ∀ z, E.good_norm_condition m (r₁ + r₂) (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, aeval_q1_zero]; exact h_bound_33
      · rw [h_aeval_nonzero z h]; exact subharmonic_implication
    have h_good_sequence_2 : ∀ z, is_admissible_packing E.w E.sc m (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, aeval_q1_zero]; exact h_intro_assumption_2
      · rw [h_aeval_nonzero z h]; exact h_aeval_eq_4
    have h_sqrt_card_le_2 : valuation_transfer_main E m r₁ r₂ tt q₁ := ⟨h_apply_5.1, aux_height, h_good_sequence_2⟩
    have eq_6_x := multiset_property ν tt _ hs hF
    obtain ⟨Y₁, pos_def_preserved, h1⟩ := hD E h_one_le_pow_7 m r₁ r₂ F F' tt (fun _ => Q) q₁ Y eq_6_x graded_ring_inst h_apply_5 h_sqrt_card_le_2 hY
    obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ν → ℕ × ℕ, t₂ = Function.update (Function.update tt x (i + 1, j)) y (i, j + 1) :=
      ⟨_, rfl⟩
    have h2 := hS E h_intro_39 m r₁ r₂ F F' tt x y i j Q q₁ Y₁ eq_6_x hm1 witt_map_eq hmn h_cubic_identity_2 spectrum_map_comp implication_chain h_mem_4 hxy hx.symm hy'
      h_apply_5.1 hQ subharmonic_implication h_bound_33 h_trivial_pred aeval_q1_zero h_aeval_nonzero h_good_sequence_2 pos_def_preserved
    rw [← ht₂] at h2
    have h_sum_mult_log : (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M := by
      have e1 := forall_fintype_pair ν tt x (i + 1, j)
      have e2 := forall_fintype_pair ν (Function.update tt x (i + 1, j)) y (i, j + 1)
      rw [Function.update_of_ne hxy.symm, hy', ← ht₂] at e2
      rw [← hx, hs] at e1
      apply add_right_cancel (b := ({(i, j)} : Multiset (ℕ × ℕ)) + {(i + 1, j + 1)})
      calc (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + ({(i, j)} + {(i + 1, j + 1)})
          = ((∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + {(i, j)}) + {(i + 1, j + 1)} := (add_assoc _ _ _).symm
        _ = (∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i, j + 1)} + {(i + 1, j + 1)} := by
          rw [e2]
        _ = ((∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i + 1, j + 1)}) + {(i, j + 1)} :=
          add_right_comm _ _ _
        _ = ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) + {(i + 1, j)} + {(i, j + 1)} := by rw [e1]
        _ = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M + ({(i, j)} + {(i + 1, j + 1)}) := by
          simp only [← Multiset.singleton_add]
          abel
    have h_ramification_2 : valuation_transfer_main E m r₁ r₂ t₂ (fun _ => Q) := hPl ν t₂ _ h_sum_mult_log h_witness_60
    have h_ramification : valuation_transfer_main E m r₁ r₂ t₂ q₁ := ⟨h_ramification_2.1, aux_height, h_good_sequence_2⟩
    obtain ⟨Y₂, h_map_im_eq, h3⟩ := hD E h_one_le_pow_7 m r₁ r₂ F F' t₂ q₁ (fun _ => Q) Y₁ eq_6_x graded_ring_inst h_ramification h_ramification_2 pos_def_preserved
    refine ⟨_, ⟨ν, inferInstance, inferInstance, t₂, Y₂, h_sum_mult_log, h_map_im_eq, rfl⟩, ?_⟩
    linarith
  have phi_bound : φ 0 = 0 := sub_self _
  have eval2_homogeneous_scaling_compatible_embedding_lifting := spectral_character_approximation.bounded_multiset_column_operations.smul_corner_bound r₁ r₂ n (3 * (E.Z ^ k)⁻¹) (by positivity) φ phi_bound bound_add_diophantine_approximation_bounds_7 lin_diff_eq hswap
  have sum_abs_nonneg : (∑ _z : ι, ({(r₁, r₂)} : Multiset (ℕ × ℕ))) = n • {(r₁, r₂)} := by
    rw [Finset.sum_const, Finset.card_univ, hcard]
  have hFn : spectral_character_approximation.bounded_multiset_column_operations.parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) (n • {(r₁, r₂)}) := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [← sum_abs_nonneg] at hs
      obtain ⟨_, -, hs⟩ := Multiset.mem_sum.mp hs
      rw [Multiset.mem_singleton] at hs
      subst hs
      exact ⟨le_rfl, le_rfl⟩
    · rw [Multiset.card_nsmul, Multiset.card_singleton]
      omega
  have hmem : E.pairwise_inner_product F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ∈ Val (n • {(r₁, r₂)}) :=
    ⟨ι, inferInstance, inferInstance, _, X, sum_abs_nonneg, hX, rfl⟩
  have hle := le_csSup (h_l1_norm_height _ hFn) hmem
  have h_index_le_length : sSup (Val 0) ≤ 0 := by
    refine csSup_le (hNe 0) ?_
    rintro v ⟨ν, _, _, t, Y, hs, -, rfl⟩
    have h0 : Fintype.card ν = 0 := by rw [← h_fintype_lemma ν t, hs, Multiset.card_zero]
    haveI : IsEmpty ν := Fintype.card_eq_zero_iff.mp h0
    rw [empty_index_is_zero]
  have phi_coeff_eq : φ (n • {(r₁, r₂)}) = sSup (Val (n • {(r₁, r₂)})) - sSup (Val 0) := rfl
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
