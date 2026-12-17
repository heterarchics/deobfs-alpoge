module

public import Proofs.box_extension_identities
public import Proofs.independence_measure_action
public import Proofs.valuation_ordering_property
public import Proofs.equidistribution_height_bound
public import Proofs.entropy_w_function_bounds
public import Proofs.finset_sum_pair_ops

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.valuation_ordering_error_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

section h_section_16

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem log_Q_bound_tow (hT : zmod_equidistribution_main.sieve_condition sc) {M : ℕ} [NeZero M] (h_le_submodule : Real.log M ≤ sc.T ^ (1 / 1000 : ℝ))
    {b : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc M b) : valuation_ordering_property J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction sc.T 8 (zmod_equidistribution_main.sieve_decay_power sc 1) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have not_in_t1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have h_indep_family_2 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T :=
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpi := zmod_equidistribution_main.product_equidistribution_bound (σ := Unit) hT (by simpa using not_in_t1) (Q := fun _ => M) (fun _ => h_le_submodule)
    (a := fun _ => b) (fun _ => J) (S := sc.T) (by simpa using h_le_submodule.trans h_indep_family_2)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod M)).symm
  have hu : ∀ Z : product_finite_type → ZMod M, uniform_random_variable Z → uniform_random_variable (f ∘ Z) := fun Z one_point_weighted_sum_probabilistic_independence_bounds => one_point_weighted_sum_probabilistic_independence_bounds.comp (matrix_word_data.equiv_is_valid f)
  have h_destructured_2 : probability_x (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 h_destructured_2
  have hY : ∀ Z : product_finite_type → ZMod M,
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit => J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (f ∘ Z) = J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y Z := by
    intro Z
    show span_of_finset_pairwise Finset.univ (fun α : Unit => J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => (f ∘ Z) o α) = _
    rw [modular_pair_constructions.finprod_single (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

theorem zero_bound_trivial {Γ : Type} [Fintype Γ] (S : ℝ) : valuation_ordering_property (zero_2 : approximation_data_field_sieve_construction w Γ) S 0 0 := by
  intro X X' _ _ τ _ _ _
  simp [zero_2]

theorem list_foldr_bound_additive {Γ : Type} [Fintype Γ] {S Λ e : ℝ} (l : List (approximation_data_field_sieve_construction w Γ)) (h : ∀ y ∈ l, valuation_ordering_property y S Λ e) :
    valuation_ordering_property (l.foldr add zero_2) S (l.length * Λ) (l.length * e) := by
  induction l with
  | nil => simpa using zero_bound_trivial (w := w) (Γ := Γ) S
  | cons y l ih =>
    have h' := additive_predicate_height_bounds (h y (by simp)) (ih fun z hz => h z (by simp [hz]))
    simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
    convert h' using 1 <;> ring

theorem fintype_sum_bound_additive {Γ ι : Type} [Fintype Γ] [Fintype ι] {S Λ e : ℝ} (F : ι → approximation_data_field_sieve_construction w Γ)
    (h : ∀ i, valuation_ordering_property (F i) S Λ e) : valuation_ordering_property (finite_sum_fold F) S (Fintype.card ι * Λ) (Fintype.card ι * e) := by
  have := list_foldr_bound_additive (Finset.univ.toList.map F) (fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact h i)
  simpa [finite_sum_fold, Finset.length_toList] using this

end h_section_16

theorem error_bound_increment {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] [Fintype h_pl_type] {e : root_continuity_and_factorization Pl h_pl_type σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)]
    {a : ℕ} [∀ α, NeZero (e.rescale_modulus a q α)] [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q)
    (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) (hT : zmod_equidistribution_main.sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_log_bound_46 : ∀ α, Real.log (e.rescale_modulus a Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (wi : ℤ)
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α))
    (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π))) {y : approximation_data_field_sieve_construction w (Box (e.rescale_modulus a q))} {δ : ℝ}
    (h : Le (fun b c => box_add_at_index e 0 (fun π => -((a : ℤ) * q (e.up π) * e.inverse_linear_comb a wi c π))
        ((Equiv.ofBijective _ (ex_bijective e h_log_deriv wi)).symm (zmod_shift_add (e.ex a wi b) (e.ex a wi c))))
      (encoding_sum_construction e h_log_deriv (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) y δ) :
    Le (fun b c => box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c))
      (encoding_sum_construction e h_log_deriv (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) y
      (δ + zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  obtain ⟨y, hy0, h_root, h_pow_eq_5, integrality_result, valuation_product_bound⟩ := exists_root_with_inverse_property sc hT
  have integral_valued_implies_bounded_denominator : ∀ α, q α ≤ Q α := fun α => by
    have h1 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (le_trans (one_le_pow₀ (by norm_num)) hT.1)
    have : (q α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) (hQ α)
    exact_mod_cast this
  have ha0 : 0 < a := ha.1
  have hcard : (Fintype.card σ : ℝ) = 2 * Fintype.card Pl + Fintype.card h_pl_type := by
    have := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    rw [← this]; push_cast; ring
  have hM : valuation_ordering_property (encoding_sum_construction e h_log_deriv (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) sc.T
      (Fintype.card Pl * (8 + 8) + Fintype.card h_pl_type * 8)
      (Fintype.card Pl * (zmod_equidistribution_main.sieve_decay_power sc 1 + zmod_equidistribution_main.sieve_decay_power sc 1) + Fintype.card h_pl_type * zmod_equidistribution_main.sieve_decay_power sc 1) :=
    additive_predicate_height_bounds (fintype_sum_bound_additive _ fun π => additive_predicate_height_bounds (pullback_predicate_height_bounds _ (log_Q_bound_tow hT (h_log_bound_46 _) (J' (e.up π))))
        (pullback_predicate_height_bounds _ (log_Q_bound_tow hT (pair_second_component _) (h_approx_cond_12 π))))
      (fintype_sum_bound_additive _ fun i => pullback_predicate_height_bounds _ (log_Q_bound_tow hT (h_log_bound_46 _) (J' (e (Sum.inr i)))))
  have h_log_height_bound_7 : ∀ (b : Box (e.rescale_modulus a Q)) (c : Box (e.rescale_modulus a q)), (∀ π, e.lifted_coordinate a b π + e.lifted_coordinate a c π < Q (e.lo π)) →
      box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c) =
        box_add_at_index e 0 (fun π => -((a : ℤ) * q (e.up π) * e.inverse_linear_comb a wi c π))
          ((Equiv.ofBijective _ (ex_bijective e h_log_deriv wi)).symm (zmod_shift_add (e.ex a wi b) (e.ex a wi c))) := by
    intro b c hno
    have hs := box_extension_additivity e ha h_log_deriv integral_valued_implies_bounded_denominator wi b c hno
    rw [(Equiv.symm_apply_eq (Equiv.ofBijective _ (ex_bijective e h_log_deriv wi))).2 hs.symm, box_shift_compose]
    have h0 : ((fun π => (a : ℤ) * q (e.up π) * e.inverse_linear_comb a wi c π) +
        fun π => -((a : ℤ) * q (e.up π) * e.inverse_linear_comb a wi c π)) = 0 := by
      funext π; simp
    rw [h0, box_shift_zero]
  have ht_result : ∀ π, ((Finset.univ.filter fun b : Box (e.rescale_modulus a Q) =>
      Q (e.lo π) < e.lifted_coordinate a b π + q (e.lo π)).card : ℝ) ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.rescale_modulus a Q)) := by
    intro π
    obtain ⟨M', hM'⟩ := h_log_deriv.2 π
    obtain ⟨n', hn'⟩ := ha.2 π
    have hmM : e.rescale_modulus a Q (e.lo π) = M' := by rw [scaled_modulus_lower e a Q π, hM', Nat.mul_div_cancel_left _ ha0]
    have hm_root : n' ≤ M' := by
      have := integral_valued_implies_bounded_denominator (e.lo π); rw [hM', hn'] at this; exact Nat.le_of_mul_le_mul_left this ha0
    set V := (Finset.univ.filter fun v : ZMod (e.rescale_modulus a Q (e.lo π)) => M' - n' ≤ v.val) with hV
    have hsub : (Finset.univ.filter fun b : Box (e.rescale_modulus a Q) => Q (e.lo π) < e.lifted_coordinate a b π + q (e.lo π)) ⊆
        Finset.univ.filter fun b : Box (e.rescale_modulus a Q) => b (e.lo π) ∈ V := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hV] at hb ⊢
      unfold root_continuity_and_factorization.lifted_coordinate at hb
      rw [hM', hn'] at hb
      have hr : (b (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hlt : a * M' < a * ((b (e.lo π)).val + 1 + n') := by nlinarith
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have last_component_7 : ∀ v : ZMod (e.rescale_modulus a Q (e.lo π)),
        (Finset.univ.filter fun b : Box (e.rescale_modulus a Q) => b (e.lo π) = v).card * e.rescale_modulus a Q (e.lo π) =
          Fintype.card (Box (e.rescale_modulus a Q)) := by
      intro v
      have := box_projection_surjective_box_surjectivity_constructions (Q := e.rescale_modulus a Q) (e.lo π) v
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card] at this
      exact this
    have card_lt_bound : (Finset.univ.filter fun b : Box (e.rescale_modulus a Q) => b (e.lo π) ∈ V).card * e.rescale_modulus a Q (e.lo π) =
        V.card * Fintype.card (Box (e.rescale_modulus a Q)) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Box (e.rescale_modulus a Q) => b (e.lo π)) (t := V)
        (s := Finset.univ.filter fun b : Box (e.rescale_modulus a Q) => b (e.lo π) ∈ V)
        (by intro b hb; simpa using hb), Finset.sum_mul]
      rw [Finset.sum_congr rfl (g := fun _ => Fintype.card (Box (e.rescale_modulus a Q))) (fun v boolean_component_weight => by
        rw [← last_component_7 v]
        congr 2
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact boolean_component_weight, h⟩⟩)]
      simp
    have hVc : V.card ≤ n' := by
      have := Finset.card_le_card_of_injOn (fun v : ZMod (e.rescale_modulus a Q (e.lo π)) => v.val) (s := V)
        (t := Finset.Ico (M' - n') M')
        (by
          intro v boolean_component_weight
          simp only [hV, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.mem_coe] at boolean_component_weight
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_coe, Finset.mem_Ico]
          exact ⟨boolean_component_weight, by rw [← hmM]; exact ZMod.val_lt v⟩)
        (by intro v _ v' _ h; exact ZMod.val_injective _ h)
      simpa [Nat.card_Ico, Nat.sub_sub_self hm_root] using this
    have h_m_pos : (0 : ℝ) < M' := by rw [← hmM]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have t_plus_s1_ne : (0 : ℝ) < sc.T ^ 10 := by rw [← h_pow_eq_5]; positivity
    have hq_bound := hQ (e.lo π)
    rw [hn', hM'] at hq_bound
    push_cast at hq_bound
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
    have norm_eq_self_2 : (n' : ℝ) * sc.T ^ 10 ≤ M' := le_of_mul_le_mul_left (by linarith [hq_bound]) ha'
    calc ((Finset.univ.filter fun b : Box (e.rescale_modulus a Q) => Q (e.lo π) < e.lifted_coordinate a b π + q (e.lo π)).card : ℝ)
        ≤ (Finset.univ.filter fun b : Box (e.rescale_modulus a Q) => b (e.lo π) ∈ V).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ = V.card * Fintype.card (Box (e.rescale_modulus a Q)) / M' := by
          rw [eq_div_iff h_m_pos.ne', ← hmM]; exact_mod_cast card_lt_bound
      _ ≤ n' * Fintype.card (Box (e.rescale_modulus a Q)) / M' := by gcongr
      _ ≤ (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.rescale_modulus a Q)) := by
          rw [div_le_iff₀ h_m_pos]
          calc (n' : ℝ) * Fintype.card (Box (e.rescale_modulus a Q))
              = ((n' : ℝ) * sc.T ^ 10) * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.rescale_modulus a Q)) := by
                rw [mul_assoc (n' : ℝ) (sc.T ^ 10), mul_inv_cancel₀ t_plus_s1_ne.ne', mul_one]
            _ ≤ M' * (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.rescale_modulus a Q)) := by gcongr
            _ = (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.rescale_modulus a Q)) * M' := by ring
  have hPl : (Fintype.card Pl : ℝ) ≤ y := by
    have h1 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
      rw [hcard]; linarith [(Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (Fintype.card h_pl_type) : (0 : ℝ) ≤ _)]
    linarith [hσ, integrality_result]
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have card_bound_9 : (Fintype.card Pl : ℝ) * (sc.T ^ 10)⁻¹ ≤ (y⁻¹) ^ 88 := by
    rw [← h_pow_eq_5, ← pow_mul, inv_pow]
    calc (Fintype.card Pl : ℝ) * (y ^ (9 * 10))⁻¹ ≤ y * (y ^ (9 * 10))⁻¹ := by gcongr
      _ = (y ^ 88)⁻¹ * y⁻¹ := by field_simp
      _ ≤ (y ^ 88)⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hy1
      _ = (y ^ 88)⁻¹ := mul_one _
  have hτ1 : (y⁻¹) ^ 88 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hy0.le) (inv_le_one_of_one_le₀ hy1)
  refine le_monotone_in_delta (le_approximate_action (act' := fun b c => box_add_at_index e 1 (box_sum_mod_quotient e a b c) (zmod_shift_add b c)) (τ := (y⁻¹) ^ 88)
    h (fun c => box_pairing_bijective_main_equidistribution_and_entropy_bounds e c) (by positivity) hτ1 ?_ hM) ?_
  · calc _ ≤ ((Finset.univ.biUnion fun π : Pl => (Finset.univ.filter fun b : Box (e.rescale_modulus a Q) =>
            Q (e.lo π) < e.lifted_coordinate a b π + q (e.lo π)) ×ˢ (Finset.univ : Finset (Box (e.rescale_modulus a q)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter,
              and_true]
            by_contra hcon
            push_neg at hcon
            apply hp
            rw [h_log_height_bound_7 p.1 p.2 fun π => by
              have h1 := hcon π
              have h2 := lt_modulus e ha p.2 π
              omega]
            simp only [Nat.cast_mul])
      _ ≤ ∑ π : Pl, (((Finset.univ.filter fun b : Box (e.rescale_modulus a Q) =>
            Q (e.lo π) < e.lifted_coordinate a b π + q (e.lo π)).card : ℝ) * Fintype.card (Box (e.rescale_modulus a q))) := by
          have h := Finset.card_biUnion_le (s := Finset.univ) (t := fun π : Pl =>
            (Finset.univ.filter fun b : Box (e.rescale_modulus a Q) => Q (e.lo π) < e.lifted_coordinate a b π + q (e.lo π)) ×ˢ
              (Finset.univ : Finset (Box (e.rescale_modulus a q))))
          simp only [Finset.card_product, Finset.card_univ] at h
          exact_mod_cast h
      _ ≤ ∑ h_perm : Pl, (sc.T ^ 10)⁻¹ * Fintype.card (Box (e.rescale_modulus a Q)) * Fintype.card (Box (e.rescale_modulus a q)) := by
          gcongr with π
          exact ht_result π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ *
            (Fintype.card (Box (e.rescale_modulus a Q)) * Fintype.card (Box (e.rescale_modulus a q))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (y⁻¹) ^ 88 * (Fintype.card (Box (e.rescale_modulus a Q)) * Fintype.card (Box (e.rescale_modulus a q))) := by
          gcongr
  · set m : ℝ := ((Fintype.card σ : ℕ) : ℝ) with h_m_def
    set z : ℝ := y⁻¹ with z_def
    have norm_nonneg_z : 0 ≤ z := inv_nonneg.2 hy0.le
    have hzy : z * y = 1 := inv_mul_cancel₀ hy0.ne'
    have coordinate_satisfies_H : z ≤ 1 / 51 := by rw [z_def, one_div]; exact inv_anti₀ (by norm_num) h_root
    have weight_product_bound : zmod_equidistribution_main.sieve_decay_power sc 1 = z ^ 3 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      rw [← h_pow_eq_5, ← Real.rpow_natCast y 9, ← Real.rpow_mul hy0.le,
        show ((9 : ℕ) : ℝ) * -((1 / 3 : ℝ) ^ 1) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hy0.le, Real.rpow_natCast, z_def, inv_pow]
    have hκ : sqrt_three_tau_power_plus_tau_h (z ^ 88) sc.T ≤ 2 * z ^ 33 := by
      have im_lower_bound_relaxation : (z ^ 88) ^ ((3 : ℝ) / 4) = z ^ 66 := by
        rw [← Real.rpow_natCast z 88, ← Real.rpow_mul norm_nonneg_z,
          show ((88 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((66 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hypothesis_z : z ^ 88 * sc.T ≤ z ^ 66 := by
        rw [← h_pow_eq_5]
        have iterate_monotone_x : z ^ 88 * y ^ 9 = z ^ 79 := by
          rw [show z ^ 88 = z ^ 79 * z ^ 9 by ring, mul_assoc, ← mul_pow, hzy, one_pow, mul_one]
        rw [iterate_monotone_x]
        exact pow_le_pow_of_le_one norm_nonneg_z (by linarith) (by norm_num)
      unfold sqrt_three_tau_power_plus_tau_h
      rw [im_lower_bound_relaxation]
      calc Real.sqrt (3 * z ^ 66 + z ^ 88 * sc.T) ≤ Real.sqrt ((2 * z ^ 33) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hypothesis_z, pow_nonneg norm_nonneg_z 66])
        _ = 2 * z ^ 33 := Real.sqrt_sq (by positivity)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have monomial_degree_lt : m ≤ y := hσ.trans integrality_result
    have hs0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have pfaffian_as_determinant_of_submatrix : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    have hsy : Real.sqrt m ≤ y :=
      calc Real.sqrt m ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_sq hy0.le
    have z_pow_thirtythree_bound : z ^ 33 ≤ z ^ 3 / 51 := by
      have t_pow_bound_2 : z ^ 30 ≤ z := by
        simpa using pow_le_pow_of_le_one norm_nonneg_z (by linarith) (by norm_num : 1 ≤ 30)
      calc z ^ 33 = z ^ 30 * z ^ 3 := by ring
        _ ≤ z * z ^ 3 := by gcongr
        _ ≤ (1 / 51) * z ^ 3 := by gcongr
        _ = z ^ 3 / 51 := by ring
    have h_card_le_m : 8 * m * sqrt_three_tau_power_plus_tau_h (z ^ 88) sc.T ≤ m * z ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 8 * m)
      have h2 : m * z ^ 33 ≤ m * (z ^ 3 / 51) := mul_le_mul_of_nonneg_left z_pow_thirtythree_bound hm0
      have h3 : 0 ≤ m * z ^ 3 := by positivity
      nlinarith [h1, h2, h3]
    have hfin : 2 * (m * z ^ 3) ≤ z * Real.sqrt m := by
      have h_convolution_2 : m * z ^ 3 = Real.sqrt m ^ 2 * z ^ 3 := by rw [pfaffian_as_determinant_of_submatrix]
      have h1 : Real.sqrt m ^ 2 * z ^ 3 ≤ Real.sqrt m * y * z ^ 3 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy hs0) (pow_nonneg norm_nonneg_z 3)
        nlinarith [this]
      have h2 : Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 := by
        rw [show Real.sqrt m * y * z ^ 3 = Real.sqrt m * z ^ 2 * (z * y) by ring, hzy, mul_one]
      have h3 : 2 * (Real.sqrt m * z ^ 2) ≤ z * Real.sqrt m := by
        nlinarith [mul_nonneg (mul_nonneg hs0 norm_nonneg_z) (by linarith : (0 : ℝ) ≤ 1 - 2 * z)]
      linarith [h_convolution_2, h1, h2, h3]
    have h_orth_nilp : (Fintype.card Pl : ℝ) * (zmod_equidistribution_main.sieve_decay_power sc 1 + zmod_equidistribution_main.sieve_decay_power sc 1) + Fintype.card h_pl_type * zmod_equidistribution_main.sieve_decay_power sc 1 =
        m * z ^ 3 := by rw [weight_product_bound, hcard]; ring
    have h_sqrt_bound_9 : ((Fintype.card Pl : ℝ) * (8 + 8) + Fintype.card h_pl_type * 8) * sqrt_three_tau_power_plus_tau_h (z ^ 88) sc.T =
        8 * m * sqrt_three_tau_power_plus_tau_h (z ^ 88) sc.T := by rw [hcard]; ring
    have e2_intertwining : zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt m = z * Real.sqrt m := by rw [valuation_product_bound]
    linarith [h_orth_nilp, h_sqrt_bound_9, h_card_le_m, hfin, e2_intertwining]

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds.valuation_ordering_error_bounds
