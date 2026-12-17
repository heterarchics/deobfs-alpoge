import Proofs.frame_extension_conditions
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds

open Module
open scoped NNReal Classical

theorem existence_of_common_nonzero_element (hC : conjecture_bundle_reduced_basis_valuation) {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (E : divisor_data k K)
    (hE : 2 * (genus_2 k K : ℤ) ≤ E.degree_2) (P Q : valuation_subring_data_reduced_basis_valuation k K) :
    ∃ u ∈ bounded_element_submodule k E, u ≠ 0 ∧ P.to_fin_conversion u = -E P ∧ Q.to_fin_conversion u = -E Q := by
  have ex : ∀ R, ∃ u ∈ bounded_element_submodule k E, u ∉ bounded_element_submodule k (E - Finsupp.single R 1) := fun R => SetLike.not_le_iff_exists.mp fun h => by
    have := hC.h_finite_dim_7 k K (E - Finsupp.single R 1)
    have h1 := Submodule.finrank_mono h
    have h2 := hC.rank_decrease k K E R hE
    omega
  have valuation_int_part : ∀ R, ∀ u ∈ bounded_element_submodule k E, u ∉ bounded_element_submodule k (E - Finsupp.single R 1) → u ≠ 0 ∧ R.to_fin_conversion u = -E R := fun R u h1 h2 => by
    have u0 : u ≠ 0 := fun h => h2 (h ▸ zero_mem _)
    rw [hC.valuation_ring_membership] at h1 h2
    refine ⟨u0, not_not.mp fun h => h2 fun T => .inr ?_⟩
    have := (h1 T).resolve_left u0
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with e
    · subst e
      omega
    · omega
  obtain ⟨u, u1, primrec_snd_unpair⟩ := ex P
  obtain ⟨v, v1, v2⟩ := ex Q
  by_cases h1 : u ∈ bounded_element_submodule k (E - Finsupp.single Q 1)
  swap
  · exact ⟨u, u1, (valuation_int_part P u u1 primrec_snd_unpair).1, (valuation_int_part P u u1 primrec_snd_unpair).2, (valuation_int_part Q u u1 h1).2⟩
  by_cases h2 : v ∈ bounded_element_submodule k (E - Finsupp.single P 1)
  swap
  · exact ⟨v, v1, (valuation_int_part Q v v1 v2).1, (valuation_int_part P v v1 h2).2, (valuation_int_part Q v v1 v2).2⟩
  have h3 := valuation_int_part P _ (add_mem u1 v1) fun h => primrec_snd_unpair ((Submodule.add_mem_iff_left _ h2).mp h)
  exact ⟨_, add_mem u1 v1, h3.1, h3.2, (valuation_int_part Q _ (add_mem u1 v1) fun h => v2 ((Submodule.add_mem_iff_right _ h1).mp h)).2⟩

theorem rank_quotient_eq_zero (hC : conjecture_bundle_reduced_basis_valuation) (hK : skeleton_axioms) (rr : finite_rank_formula) {L : Type} [Field L] (S : galois_frame_structure L) (conn : S.group_action_transitive)
    (α : S.dependent_pair_type) (hα : α ∉ S.count_in_N) (k : ℤ) (hk : 1 ≤ k) (E₀ : ∀ i, divisor_data L (S.K i))
    (h0 : ∀ i P, E₀ i P = if α = ⟨i, P⟩ then k else 0) : 2 * (finrank L (S.poly_degree_bound_structure 1 E₀) : ℤ) ≤ ∑ i, S.d i + 2 * k := by
  obtain ⟨-, curry_pair, ge, -, -, mem, -⟩ := hK L S
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ : ∃ Q : ∀ i, valuation_subring_data_reduced_basis_valuation L (S.K i), (∀ i, ⟨i, Q i⟩ ∉ S.count_in_N) ∧ Q α.1 = α.2 := by
    choose Q hQ using fun i => (S.non_ramified_polynomials_infinite hC.infinitely_many_valuations_2 i).nonempty
    refine ⟨Function.update Q α.1 α.2, fun i => ?_, Function.update_self ..⟩
    rcases eq_or_ne i α.1 with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hQ i
  let E : ∀ i, divisor_data L (S.K i) := fun i => Finsupp.single (Q i) (if i = α.1 then k else 1)
  have prime_power_norm : ∀ β ∈ S.count_in_N, β.2 ≠ Q β.1 := fun β hβ h => q_bracket_bound β.1 (h ▸ hβ)
  have e1 : ∀ β ∈ S.count_in_N, E β.1 β.2 = 0 := fun β hβ => Finsupp.single_eq_of_ne (prime_power_norm β hβ)
  have e0 : ∀ β ∈ S.count_in_N, E₀ β.1 β.2 = 0 := fun β hβ => (h0 _ _).trans (if_neg fun h : α = β => hα (h ▸ hβ))
  have dg : ∀ i, (E i).degree_2 = if i = α.1 then k else 1 := fun i => Finsupp.sum_single_index rfl
  obtain ⟨fin, rk⟩ := rr L S 1 E ∅ e1 (fun _ h => h.elim) (fun _ _ h => h.elim) fun i _ => by
    rw [dg]
    split_ifs <;> omega
  have R : ∀ (D : ∀ i, divisor_data L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.indicator_divisor i + D i) ↔
      ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), P.upper_tail_sup (-(P.to_fin_conversion (S.gen ⟨i, P⟩) + D i P)) f := fun D i f => by
    rw [Frame.R, hC.valuation_ring_membership]
    exact forall_congr' fun P => by rw [(ge ⟨i, P⟩).2]; simp [add_assoc]
  let γ : ∀ i, S.K i := fun i => S.gen ⟨i, Q i⟩ * (Q i).frame_K_of_other_place
  have g_at_base : ∀ i, γ i ≠ 0 := fun i => mul_ne_zero (ge ⟨i, Q i⟩).1 ((Q i).valuation_uniformizer_is_nonzero hC.h_val_surjective)
  have g1 : ∀ i, (Q i).to_fin_conversion (γ i) = (Q i).to_fin_conversion (S.gen ⟨i, Q i⟩) + 1 := fun i => by
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (ge ⟨i, Q i⟩).1 ((Q i).valuation_uniformizer_is_nonzero hC.h_val_surjective), (Q i).valuation_uniformizer_val hC.h_val_surjective]
  have reg : ∀ (D : ∀ i, divisor_data L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.indicator_divisor i + D i) →
      (Q i).upper_tail_sup (1 - D i (Q i)) (f * γ i) := fun D i f h => by
    convert (Q i).field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((R D i f).mp h (Q i)) (.inr (g1 i).ge) using 1
    ring
  have h_upper_tail_sup_8 : ∀ (j : {i // i ≠ α.1}) f, f ∈ (S.X j).R 1 ((1 : ℤ) • S.indicator_divisor j + E j) → (Q j).upper_tail_sup 0 (f * γ j) :=
    fun j f h => by simpa [E, j.2] using reg E j f h
  let Φ : S.poly_degree_bound_structure 1 E →ₗ[L] ({i // i ≠ α.1} → L) :=
    { toFun := fun q j => (Q j).val (q.1 j * γ j)
      map_add' := fun q q' => funext fun j => (congrArg _ (add_mul _ _ _)).trans
        ((Q j).val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (h_upper_tail_sup_8 j _ (((mem 1 E _ e1).mp q.2).1 j))
          (h_upper_tail_sup_8 j _ (((mem 1 E _ e1).mp q'.2).1 j)))
      map_smul' := fun c q => funext fun j => (congrArg _ (smul_mul_assoc _ _ _)).trans
        ((Q j).smul_fst_commutes hC c (h_upper_tail_sup_8 j _ (((mem 1 E _ e1).mp q.2).1 j))) }
  let e : S.ι → {i // i ≠ α.1} → L := fun i j => if j.1 = i then 1 else 0
  have z : ∀ {i} (P : valuation_subring_data_reduced_basis_valuation L (S.K i)), P.val (0 : S.K i) = 0 := fun P =>
    (P.val_eq_zero_iff_nonunit hC (.inl rfl)).mpr (.inl rfl)
  have U : ∀ β ∈ S.count_in_N, ∃ (u : ∀ i, S.K i) (a : L), (∀ i, u i ∈ (S.X i).R 1 ((1 : ℤ) • S.indicator_divisor i + E i)) ∧
      (∀ δ ∈ S.count_in_N, δ.2.val (u δ.1 * S.gen δ) = if δ = β then 1 else 0) ∧ a ≠ 0 ∧
        ∀ j : {i // i ≠ α.1}, (Q j).val (u j * γ j) = a * e β.1 j := by
    rintro ⟨i, P⟩ hβ
    have ne : P ≠ Q i := prime_power_norm _ hβ
    obtain ⟨u, u1, u0, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := existence_of_common_nonzero_element hC ((S.X i).K + Finsupp.single P 1 + Finsupp.single (Q i) 1) (by
      rw [divisor_data.add_is_additive, divisor_data.add_is_additive, hC.rank_formula_3, divisor_data.degree_2, divisor_data.degree_2, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega) P (Q i)
    have u4 := fun T => ((hC.valuation_ring_membership _ _ _ _).mp u1 T).resolve_left u0
    have seq_q_param_toM : ∀ T : valuation_subring_data_reduced_basis_valuation L (S.K i), T.to_fin_conversion (S.gen ⟨i, T⟩) = (S.X i).K T + if ⟨i, T⟩ ∈ S.count_in_N then 1 else 0 :=
      fun T => (ge ⟨i, T⟩).2.trans (by rw [curry_pair])
    have h_lift_algebra := fun T : valuation_subring_data_reduced_basis_valuation L (S.K i) => hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ T _ _ u0 (ge ⟨i, T⟩).1
    simp only [Finsupp.add_apply, Finsupp.single_apply, ne, ne.symm, if_true, if_false] at primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 u4
    have p0 : P.to_fin_conversion (u * S.gen ⟨i, P⟩) = 0 := by rw [h_lift_algebra, seq_q_param_toM, if_pos hβ]; omega
    have p1 := (P.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC (mul_ne_zero u0 (ge ⟨i, P⟩).1) (.inr p0.ge)).mpr p0
    have poly_f : (Q i).to_fin_conversion (u * γ i) = 0 := by rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ u0 (g_at_base i), g1, seq_q_param_toM, if_neg (q_bracket_bound i)]; omega
    refine ⟨Pi.single i ((P.val (u * S.gen ⟨i, P⟩))⁻¹ • u), _, fun j => ?_, ?_, mul_ne_zero (inv_ne_zero p1)
      (((Q i).val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC (mul_ne_zero u0 (g_at_base i)) (.inr poly_f.ge)).mpr poly_f), ?_⟩
    · rcases eq_or_ne j i with rfl | h
      swap
      · exact Pi.single_eq_of_ne (M := S.K) h _ ▸ zero_mem _
      rw [Pi.single_eq_same]
      refine Submodule.smul_mem _ _ ((R E j u).mpr fun T => .inr (le_trans ?_ (u4 T)))
      have : P = T → (⟨j, T⟩ : S.dependent_pair_type) ∈ S.count_in_N := fun h => h ▸ hβ
      simp only [seq_q_param_toM, E, Finsupp.single_apply]
      split_ifs <;> first | omega | tauto
    · rintro ⟨j, T⟩ hδ
      rcases eq_or_ne j i with rfl | h
      swap
      · rw [Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg fun e => h (congrArg Sigma.fst e)]
      rw [Pi.single_eq_same, smul_mul_assoc]
      rcases eq_or_ne P T with rfl | h
      · rw [if_pos rfl, P.smul_fst_commutes hC _ (.inr p0.ge), inv_mul_cancel₀ p1]
      · have t1 := u4 T
        have t2 := h_lift_algebra T
        rw [if_neg h, if_neg (prime_power_norm _ hδ).symm] at t1
        rw [seq_q_param_toM, if_pos hδ] at t2
        rw [if_neg fun e : (⟨j, T⟩ : S.dependent_pair_type) = ⟨j, P⟩ => h (eq_of_heq (Sigma.mk.inj e).2).symm,
          T.smul_fst_commutes hC _ (.inr (by omega)),
          (T.val_eq_zero_iff_nonunit hC (.inr (by omega))).mpr (.inr (by omega)), mul_zero]
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j i with rfl | h
      · simp only [e, Pi.single_eq_same, if_true, mul_one, smul_mul_assoc]
        exact (Q j).smul_fst_commutes hC _ (.inr poly_f.ge)
      · simp only [e, Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg h, mul_zero]
  have all := conn {i | e i ∈ LinearMap.range Φ}
    ⟨α.1, 0, (map_zero Φ).trans (funext fun j => (if_neg j.2).symm)⟩ fun β h => by
      by_cases hβ : β ∈ S.count_in_N
      swap
      · rwa [S.not_mem_ramification_iff_fixed.mp hβ]
      obtain ⟨u, a, u1, primrec_snd_unpair, -, witt_vector_generator_root_height_bounds_3_2⟩ := U β hβ
      obtain ⟨v, c, v1, v2, c0, v3⟩ := U _ (S.action_membership_equiv.mpr hβ)
      have fin_n_vector : ∀ {w : ∀ i, S.K i}, (∀ i, w i ∈ (S.X i).R 1 ((1 : ℤ) • S.indicator_divisor i + E i)) → ∀ δ ∈ S.count_in_N,
          δ.2.upper_tail_sup 0 (w δ.1 * S.gen δ) := fun h δ hδ => by
        simpa [e1 δ hδ] using δ.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((R E _ _).mp (h δ.1) δ.2) (.inr (le_refl (δ.2.to_fin_conversion (S.gen δ))))
      have perm_from_sum_and_group : ∀ δ ∈ S.count_in_N, δ.2.val ((u - v) δ.1 * S.gen δ ^ (1 : ℤ)) =
          (if δ = β then 1 else 0) - if δ = S.H_dominates_image β then 1 else 0 := fun δ hδ => by
        rw [zpow_one, Pi.sub_apply, sub_mul, δ.2.val_subtraction hC (fin_n_vector u1 δ hδ) (fin_n_vector v1 δ hδ), primrec_snd_unpair δ hδ, v2 δ hδ]
      have m : u - v ∈ S.poly_degree_bound_structure 1 E := (mem 1 E _ e1).mpr ⟨fun i => sub_mem (u1 i) (v1 i), fun δ hδ => by
        rw [perm_from_sum_and_group δ hδ, perm_from_sum_and_group _ (S.action_membership_equiv.mpr hδ)]
        simp [S.conjugation_injective.eq_iff, S.conjugation_involutive_indexed_field_family_involution.eq_iff, @eq_comm _ δ (S.H_dominates_image β)]⟩
      refine ((LinearMap.range Φ).smul_mem_iff (x := e (S.H_dominates_image β).1) c0).mp ?_
      convert sub_mem (Submodule.smul_mem _ a h) (LinearMap.mem_range_self Φ ⟨_, m⟩) using 1
      funext j
      change c * _ = a * _ - (Q j).val ((u j - v j) * γ j)
      rw [sub_mul, (Q j).val_subtraction hC (h_upper_tail_sup_8 j _ (u1 j)) (h_upper_tail_sup_8 j _ (v1 j)), witt_vector_generator_root_height_bounds_3_2, v3, sub_sub_cancel]
  have top : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun f _ => by
    rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [show Pi.single j 1 = e j.1 from funext fun i => by simp [e, Subtype.val_inj, Pi.single_apply]]
    exact Set.eq_univ_iff_forall.mp all j.1
  have le : S.poly_degree_bound_structure 1 E₀ ≤ (LinearMap.ker Φ).map (S.poly_degree_bound_structure 1 E).subtype := fun q hq => by
    obtain ⟨h1, h2⟩ := (mem 1 E₀ q e0).mp hq
    have m : q ∈ S.poly_degree_bound_structure 1 E := (mem 1 E q e1).mpr ⟨fun i => (R E i _).mpr fun P =>
      P.val_mono_valuation_algebraic_properties_3 ?_ ((R E₀ i _).mp (h1 i) P), h2⟩
    · refine ⟨⟨q, m⟩, funext fun j => ?_, rfl⟩
      have := reg E₀ j _ (h1 j)
      rw [h0, if_neg fun h => j.2 (congrArg Sigma.fst h).symm, sub_zero] at this
      exact ((Q j).val_eq_zero_iff_nonunit hC ((Q j).val_mono_valuation_algebraic_properties_3 zero_le_one this)).mpr this
    · rw [h0]
      split_ifs with h
      · subst h
        simp [E, show Q i = P from pm_identity]
      · simp only [E, Finsupp.single_apply]
        split_ifs <;> omega
  have f1 := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  have f2 := Φ.finrank_range_add_finrank_ker
  rw [top, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_subtype] at f2
  simp only [dg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, nsmul_one] at rk
  rw [Finset.card_eq_one.mpr ⟨α.1, by ext; simp⟩, one_smul] at rk
  simp only [ne_eq] at f2
  omega

theorem main_theorem_as_implication_chain : conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → differential_operator_structure → finite_rank_formula → def_derivation_height_main_2 → diophantine_approximation_bounds.push_coefficient_bound_condition := by
  intro hC hK hF rr h_cond_3 L Ω F _ _ _ _ _ _ t hB hg X b S M hM x hx k hk
  refine ((hF L Ω F t hB hg X b S M hM).2.2.2.2 1 _ fun y hy => ?_).2 ?_
  · rwa [not_not.mp fun h => hy (Finsupp.single_eq_of_ne h)]
  have h1 := rank_quotient_eq_zero hC hK.skel rr S (h_cond_3 L Ω F t hB hg X b S M hM) _ hx k hk (M.push (Finsupp.single x k))
    fun i P => (M.push_eval_at_pair _ i P).trans (Finsupp.sum_single_index (ite_self _))
  have h2 := hC.linear_dim_growth Ω F X ((1 : ℤ) • X.K + Finsupp.single x k)
  rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, hC.rank_formula_3, divisor_data.degree_2, Finsupp.sum_single_index rfl] at h2
  rw [hK.degree L Ω F t hB X b S M hM.pre] at h1
  rw [Frame.R]
  omega

end bounded_height_framework.reduced_basis_valuation.diophantine_approximation_bounds
