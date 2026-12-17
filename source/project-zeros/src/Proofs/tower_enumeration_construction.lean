module

public import Proofs.box_surjectivity_constructions
public import Proofs.sieve_predicate_ops
public import Proofs.zmod_sieve_equidistribution
public import Proofs.scheduling_energy_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.tower_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions
open spectral_character_approximation.box_zmod_reindexing

private theorem y_coordinate_invariance_under_labeling {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {z : Fin k → approximation_data_field_sieve_construction w Γ} {z' : Fin k → approximation_data_field_sieve_construction w Γ'}
    {X : product_finite_type → Γ} {X' : product_finite_type → Γ'} (h : ∀ v, (z v).Y X = (z' v).Y X') :
    (to_multilinear_map hν pt t R z).Y X = (to_multilinear_map hν pt t R z').Y X' := by
  show scaled_equidistributed_point hν pt t R z X = scaled_equidistributed_point hν pt t R z' X'
  unfold scaled_equidistributed_point construct_approximating_family
  simp only [h]

private def zmod_equiv_unit_arrow (q : ℕ) : ZMod q ≃ (Unit → ZMod q) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := funext fun u => by cases u; rfl

private theorem tower_existence_from_parameters {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {s : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q s)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : (t : ℝ) * sc.G + 2 ≤ R) : approximable_by_ball J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (R / t) sc.e := by
  have h := spectral_character_approximation.canonical_submodule_pair.box_packing_bound.box_packing_covering_bound (σ := Unit) (Q := fun _ => q) (fun _ => J)
    (zmod_equiv_unit_arrow q) (probabilistic_independence_bounds.equiv_is_valid (zmod_equiv_unit_arrow q)) ht (R := R) (by simpa using hR)
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, hu, ?_⟩
  have hY : (preimage_2 (zmod_equiv_unit_arrow q) (probabilistic_independence_bounds.equiv_is_valid (zmod_equiv_unit_arrow q)) (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit => J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X =
      J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y X := by
    show span_of_finset_pairwise Finset.univ _ = _
    simp [span_of_finset_pairwise, Finset.univ_unique, op_zero_right]
    rfl
  simpa [hY] using hd

private theorem tower_nonempty_modulus_transport {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    {s : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q s) : Nonempty (w.field_sieve_data sc q' s) := by
  subst h
  exact ⟨J⟩

private theorem at_inr_equals_q {σ Pl h_pl_type : Type} (e : root_continuity_and_factorization Pl h_pl_type σ) (Q : σ → ℕ) (a : ℕ) (i : h_pl_type) :
    e.rescale_modulus a Q (e (Sum.inr i)) = Q (e (Sum.inr i)) := by
  simp [root_continuity_and_factorization.rescale_modulus]


private theorem binary_op_lipschitz_left {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (x x' y : w.A.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using op_lipschitz x y x' y

private def def_b {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (matrix_bundle_2 : ∀ α, w.field_sieve_data sc (Q α) (st α)) (v : ℤ) : ∀ β, approximation_data_field_sieve_construction w (partition_block e Q β)
  | .inl π => preimage_2 (e₂.rel_update v) (e₂.box_translation_preserves_uniform_fiber_cardinality v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 (inj e π α)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
  | .inr i => (matrix_bundle_2 (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction

private theorem tower_y_coordinate_formula {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_pl_type] [DecidableEq h_pl_type] (e : root_continuity_and_factorization Pl h_pl_type σ) {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (Q : σ → ℕ)
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (matrix_bundle_2 : ∀ α, w.field_sieve_data sc (Q α) (st α)) (v : ℤ) (X : product_finite_type → Box Q)
    (hX : uniform_random_variable X) :
    (preimage_2 (e.rel_update v) (e.box_translation_preserves_uniform_fiber_cardinality v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X =
      (approximation_data_field_sieve_construction.iInf_mem_x (def_b e Q matrix_bundle_2 v)).Y fun o => box_to_family e Q (X o) := by
  show (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => e.rel_update v (X o)) = _
  rw [box_eval_reindex_eq e _ _ (composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality v) X hX)]
  show span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
  congr 1
  funext β
  cases β with
  | inl π =>
    show (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 (inj e π α)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y _ =
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 (inj e π α)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y _
    congr 1
    funext o
    exact shift_commutes_with_inl e Q v (X o) π
  | inr i =>
    show (matrix_bundle_2 (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y _ = (matrix_bundle_2 (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y _
    congr 1
    funext o
    exact shift_commutes_with_inr e Q v (X o) i

theorem main_tower_bound : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] (e : root_continuity_and_factorization Pl h_pl_type σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a Q), a ≤ 2 →
    zmod_equidistribution_main.sieve_condition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    (∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) → ∀ t : ℝ≥0, 1 ≤ t →
    ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R →
    ∀ {st st' : σ → ℕ → ℝ → ℝ≥0}, (∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i))) →
    ∀ (matrix_bundle_2 : ∀ α, w.field_sieve_data sc (Q α) (st α)) (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α))
      (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ),
    (∀ π, main_density_condition w sc ν a wi t (st (e.up π)) (st (e.lo π)) (st' (e.up π)) (st' (e.lo π)) δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      corner_distance_structure (preimage_2 (e.ex a wi) (e.box_lifting_is_valid ha wi)
          (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            preimage_2 (e.rel_update (ν v)) (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
        (encoding_sum_construction e ha (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (zmod_equidistribution_main.sieve_decay_power sc 1 + 30 / t)) := by
  obtain ⟨ch, hch⟩ := spectral_character_approximation.canonical_submodule_pair.root_continuity_and_factorization.main_equidistribution_bound_box_lifting_fundamentals (σ := auxiliary_type_unit_fin2_or_empty)
  refine ⟨max ch 1, ?_⟩
  intro w sc σ Pl h_pl_type _ _ _ _ _ e Q _ a _ ha main_implication_one_holds_number_theoretic_transfer hT hσ k ν hν hk h_length_bound_2 Hn diff_helper wi hw0 hwH existence_special_eigenvector term_odirzr hQ t ht hΛ R hR
    st st' hst matrix_bundle_2 J' h_approx_cond_12 δ₀ h_t_2 he
  classical
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_ramification_tower : sc.e ≤ (sc.T ^ 1)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (le_max_right _ _)))
  have h_error_bound_8 := error_bound_from_energy hT h_ramification_tower
  rcases isEmpty_or_nonempty Pl with hPl | hPl
  · exact main_scheduling_bound e ha hT hν hk wi existence_special_eigenvector t ht R hR hst matrix_bundle_2 J' h_approx_cond_12 δ₀ h_error_bound_8
  have coroot_commutes_with_other_e : sc.e ≤ (sc.T ^ ch)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (le_max_left _ _)))
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := ht
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have htp : 0 < t := by exact_mod_cast height_of_finite_family_nonneg
  have subordinate_pair : sc.T ≤ sc.G := sc.t_upper_bound
  have h_lambda_nonneg_2 : ((t : ℝ) * sc.G * sc.T) ^ ch ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_right₀ ?_ (le_max_left ch 1)) hΛ
    have h1 : (1 : ℝ) ≤ (t : ℝ) * sc.G := by nlinarith
    nlinarith
  have h_exp_pos : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have h_card_le_injective : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card h_pl_type := by
    rw [← Fintype.card_congr e]
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  have w_card_bound : Fintype.card (Pl ⊕ h_pl_type) = Fintype.card Pl + Fintype.card h_pl_type := Fintype.card_sum
  have hP1 : 1 ≤ Fintype.card Pl := Fintype.card_pos
  set P := Fintype.card Pl with h_p_def_3
  set I := Fintype.card h_pl_type with eq_i_def
  set n := P + I with h_degree_eq_4
  have hn : 0 < n := by omega
  set R' := R / n with r'_def_2
  have hnR : n * R' ≤ R := Nat.mul_div_le R n
  have hxpos : (0 : ℝ) ≤ (t : ℝ) * (2 * sc.G + 1) + 4 := by nlinarith
  have h_t_bound_6 : (t : ℝ) * (2 * sc.G + 1) + 3 < R' := by
    have h1 : R < R / n * n + n := Nat.lt_div_mul_add hn
    have h_coeff_eq_5 : (R : ℝ) < ((R' : ℝ) + 1) * n := by
      have : (R : ℝ) < ((R / n * n + n : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [r'_def_2, add_mul] using this
    have h2 : (n : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R := by
      have nonunit_preservation : (n : ℝ) ≤ Fintype.card σ := by
        rw [h_card_le_injective]; push_cast; simp only [h_degree_eq_4]; push_cast; linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
      exact le_trans (mul_le_mul_of_nonneg_right nonunit_preservation hxpos) hR
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  intro X' hX'
  set st_decompose : product_finite_type → Box Q := fun o => e.ex a wi (X' o) with h_box_def
  have hXe : uniform_random_variable st_decompose := composition_preserves_property_predicate_height_bounds (e.box_lifting_is_valid ha wi) X' hX'
  set Z : product_finite_type → ∀ β, partition_block e Q β := fun o => box_to_family e Q (st_decompose o) with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := composition_preserves_property_predicate_height_bounds (probabilistic_independence_bounds.equiv_is_valid (box_equiv_family e Q)) st_decompose hXe
  set W : product_finite_type → ∀ β, box_or_zmod_family_shifted e a Q β := fun o => box_to_family_forward e a Q (X' o) with h_span
  have hW : uniform_random_variable W := composition_preserves_property_predicate_height_bounds (probabilistic_independence_bounds.equiv_is_valid (box_family_equiv e a Q)) X' hX'
  have h_unique_2 := indep_pi_iff.mp (show uniform_random_variable fun ω β => (fun β ω => W ω β) β ω from hW)
  have h_mem_z := indep_pi_iff.mp (show uniform_random_variable fun ω β => (fun β ω => Z ω β) β ω from one_point_weighted_sum_probabilistic_independence_bounds)
  have h_witt_cond : good_point_condition_predicate_height_bounds ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨?_, fun v => ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
    · intro h
      apply existence_special_eigenvector v
      simp only at h
      linarith
  have transition_matrix_existence : 0 < k := by omega
  have norm_inv_two_complex_le_one : (Fintype.card auxiliary_type_unit_fin2_or_empty : ℝ) = 2 := by simp [auxiliary_type_unit_fin2_or_empty]
  have h_coeff_filter : ∀ v β, approximable_by_ball (def_b e Q matrix_bundle_2 (ν v) β) (R' / t) (2 * sc.e) := by
    intro v β
    cases β with
    | inl π =>
      have h := spectral_character_approximation.canonical_submodule_pair.box_packing_bound.box_packing_covering_bound (σ := auxiliary_type_unit_fin2_or_empty) (Q := reindexed_Q e Q π) (fun α => matrix_bundle_2 (inj e π α))
        (e₂.rel_update (ν v)) (e₂.box_translation_preserves_uniform_fiber_cardinality (ν v)) htp (R := R') (by rw [norm_inv_two_complex_le_one]; nlinarith)
      rw [norm_inv_two_complex_le_one] at h
      exact h
    | inr i =>
      intro X hX
      obtain ⟨u, hu, hd⟩ := tower_existence_from_parameters (matrix_bundle_2 (e (Sum.inr i))) htp (R := R') (by nlinarith) X hX
      exact ⟨u, hu, hd.trans (by linarith)⟩
  have hpi := approximation_bound_composite hν h_witt_cond transition_matrix_existence htp (R := R) (R' := R') (by rw [w_card_bound]; exact hnR)
    (fun v => def_b e Q matrix_bundle_2 (ν v)) h_coeff_filter Z one_point_weighted_sum_probabilistic_independence_bounds
  set x : ∀ β, w.A.M.F := fun β =>
    (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => def_b e Q matrix_bundle_2 (ν v) β).Y fun o => Z o β with h_x_def
  set h_truncated_gauge : ∀ α, approximation_data_field_sieve_construction w (ZMod (e.rescale_modulus a Q α)) := fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with h_gauge_approx_def
  set good_tuple_approx : ∀ π, approximation_data_field_sieve_construction w (ZMod (Q (e.lo π))) := fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with h_gauge_approx
  set x' : ∀ β, w.A.M.F := fun β => (box_sum_construction e ha h_truncated_gauge good_tuple_approx β).Y fun o => W o β with x_prime_def
  have hZW : ∀ β, ∀ o o', W o β = W o' β → Z o β = Z o' β := by
    intro β o o' h
    cases β with
    | inl π =>
      show box_to_family e Q (e.ex a wi (X' o)) (.inl π) = box_to_family e Q (e.ex a wi (X' o')) (.inl π)
      rw [exponentiation_commutes_inl, exponentiation_commutes_inl]
      exact congrArg _ h
    | inr i =>
      show box_to_family e Q (e.ex a wi (X' o)) (.inr i) = box_to_family e Q (e.ex a wi (X' o')) (.inr i)
      rw [exponentiation_commutes_inr, exponentiation_commutes_inr]
      exact congrArg _ (congrArg ZMod.val h)
  have hx : ∀ β, stabilizer_of_coloring (fun o => W o β) (x β) ∧ (x β).step_mean = 0 := fun β =>
    ⟨((to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => def_b e Q matrix_bundle_2 (ν v) β).fix _ (h_mem_z.1 β)).mono
      (hZW β), (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => def_b e Q matrix_bundle_2 (ν v) β).mean _ (h_mem_z.1 β)⟩
  have hx' : ∀ β, stabilizer_of_coloring (fun o => W o β) (x' β) ∧ (x' β).step_mean = 0 := fun β =>
    ⟨(box_sum_construction e ha h_truncated_gauge good_tuple_approx β).fix _ (h_unique_2.1 β), (box_sum_construction e ha h_truncated_gauge good_tuple_approx β).mean _ (h_unique_2.1 β)⟩
  have commutator_in_r := product_dist_and_barycenter w.A h_unique_2.2 hx hx'
  set delta_total : ℝ := δ₀ + o₁ sc + 30 / t + (28 * sc.e + 4 / t) with ha_def_2
  set C : ℝ := 22 * sc.e + 22 / t with h_c_def_3
  set R'' : ℕ := max R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊ with rpp_def
  have hR'' : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R'' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have h_swap_eq_sum : ∀ π, dist (x (.inl π)) (x' (.inl π)) ≤ delta_total := by
    intro π
    have hq : e.rescale_modulus a Q (e.up π) = e₂.rescale_modulus a (reindexed_Q e Q π) (e₂.up ()) := inj_equiv e Q a π (.inl ((), 0))
    obtain ⟨irrelevant_ideal⟩ := tower_nonempty_modulus_transport hq (J' (e.up π))
    have hH := hch e₂ (Q := reindexed_Q e Q π) (coprimality_preserved_under_reindex e ha π) main_implication_one_holds_number_theoretic_transfer hν hk h_length_bound_2 diff_helper wi hw0 hwH existence_special_eigenvector term_odirzr (hQ π) t ht h_lambda_nonneg_2
      R'' hR'' (fun α => matrix_bundle_2 (inj e π α)) irrelevant_ideal (h_approx_cond_12 π) δ₀ (h_t_2 π) coroot_commutes_with_other_e
    have h_w_applied : uniform_random_variable fun o => W o (.inl π) := h_unique_2.1 (.inl π)
    have proper_analytic_action_24 : uniform_random_variable fun o => Z o (.inl π) := h_mem_z.1 (.inl π)
    have d1 := approximation_bound_monotone_predicate_height_bounds hν h_witt_cond transition_matrix_existence htp (le_max_left R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊)
      (fun v => def_b e Q matrix_bundle_2 (ν v) (.inl π)) (fun v => h_coeff_filter v (.inl π)) _ proper_analytic_action_24
    have d2 := hH _ h_w_applied
    have hex : (fun o => e₂.ex a wi (W o (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π)))) = fun o => Z o (.inl π) := by
      funext o
      exact (exponentiation_commutes_inl e Q a wi (X' o) π).symm
    have h_proper_analytic_46 : uniform_random_variable fun o => (W o (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) (.inl ((), 0)) :=
      (indep_pi_iff.mp (show uniform_random_variable fun ω α => (fun α ω => (W ω (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) α) α ω
        from h_w_applied)).1 _
    have d3 := flat_equivariant_dist_bound hq rfl (J' (e.up π)) irrelevant_ideal h_proper_analytic_46
    have d3_trans : dist ((add (preimage_2 (e₂.box_to_zmod_up a) (e₂.box_to_zmod_up_nonzero (coprimality_preserved_under_reindex e ha π)) irrelevant_ideal.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
        (preimage_2 (e₂.box_to_zmod_lo a) (e₂.box_to_zmod_lo_nonzero (coprimality_preserved_under_reindex e ha π)) (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y
          fun o => W o (.inl π)) (x' (.inl π)) ≤ 20 * sc.e := by
      refine (binary_op_lipschitz_left _ _ _).trans ?_
      rw [dist_comm]
      exact d3
    have n_k_plus_deriv_le_degree_bound : dist ((to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => def_b e Q matrix_bundle_2 (ν v) (.inl π)).Y
        fun o => Z o (.inl π)) ((add (preimage_2 (e₂.box_to_zmod_up a) (e₂.box_to_zmod_up_nonzero (coprimality_preserved_under_reindex e ha π)) irrelevant_ideal.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
        (preimage_2 (e₂.box_to_zmod_lo a) (e₂.box_to_zmod_lo_nonzero (coprimality_preserved_under_reindex e ha π)) (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y
          fun o => W o (.inl π)) ≤ δ₀ + o₁ sc + 30 / t := by
      rw [← hex]
      exact d2
    calc dist (x (.inl π)) (x' (.inl π)) ≤ _ := dist_triangle4 _ _ _ _
      _ ≤ (4 * (2 * sc.e) + 4 / t) + (δ₀ + o₁ sc + 30 / t) + 20 * sc.e := add_le_add (add_le_add d1 n_k_plus_deriv_le_degree_bound) d3_trans
      _ = delta_total := by rw [ha_def_2]; ring
  have h_prop_6 : ∀ i, dist (x (.inr i)) (x' (.inr i)) ≤ C := by
    intro i
    have h_char_eval : uniform_random_variable fun o => Z o (.inr i) := h_mem_z.1 (.inr i)
    have h_surj_4 : uniform_random_variable fun o => W o (.inr i) := h_unique_2.1 (.inr i)
    have d1 := approximation_bound_single hν h_witt_cond transition_matrix_existence htp ((matrix_bundle_2 (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (tower_existence_from_parameters (matrix_bundle_2 (e (Sum.inr i))) htp (R := R') (by nlinarith)) _ h_char_eval
    have h_z_inr_eq : (fun o => Z o (.inr i)) = fun o =>
        (((W o (.inr i) : ZMod (e.rescale_modulus a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
      funext o
      exact exponentiation_commutes_inr e Q a wi (X' o) i
    have d2 := flat_equivariant_dist_bound (at_inr_equals_q e Q a i).symm (hst i) (matrix_bundle_2 (e (Sum.inr i))) (J' (e (Sum.inr i))) h_surj_4
    rw [← h_z_inr_eq] at d2
    calc dist (x (.inr i)) (x' (.inr i)) ≤ _ := dist_triangle _ _ _
      _ ≤ (2 * sc.e + 22 / t) + 20 * sc.e := add_le_add d1 d2
      _ = C := by rw [h_c_def_3]; ring
  have hsum : ∑ β, dist (x β) (x' β) ^ 2 ≤ P * delta_total ^ 2 + I * C ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ π, dist (x (.inl π)) (x' (.inl π)) ^ 2 ≤ ∑ h_perm : Pl, delta_total ^ 2 :=
      Finset.sum_le_sum fun π _ => pow_le_pow_left₀ dist_nonneg (h_swap_eq_sum π) 2
    have h2 : ∑ i, dist (x (.inr i)) (x' (.inr i)) ^ 2 ≤ ∑ _i : h_pl_type, C ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h_prop_6 i) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    linarith
  obtain ⟨pi_ne_zero_3⟩ := hPl
  have h_poly_coeff_nonneg : 0 ≤ delta_total := dist_nonneg.trans (h_swap_eq_sum pi_ne_zero_3)
  have valuation_compat_3 : 0 ≤ C := by rw [h_c_def_3]; positivity
  have h_reindex_equiv : dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ≤ Real.sqrt P * delta_total + Real.sqrt I * C := by
    rw [← Real.sqrt_sq dist_nonneg, commutator_in_r.1]
    exact (Real.sqrt_le_sqrt hsum).trans (sqrt_weighted_cauchy_schwarz (by positivity) (by positivity) h_poly_coeff_nonneg valuation_compat_3)
  have hnum := sqrt_coefficient_inequality P I hP1 h_exp_pos height_of_finite_family_nonneg h_error_bound_8
  have hL : (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        preimage_2 (e.rel_update (ν v)) (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y st_decompose =
      (to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (def_b e Q matrix_bundle_2 (ν v))).Y Z :=
    y_coordinate_invariance_under_labeling hν _ t R fun v => tower_y_coordinate_formula e Q matrix_bundle_2 (ν v) st_decompose hXe
  have h_mem_span_4 := Y_component_compatibility e ha h_truncated_gauge good_tuple_approx X' hX'
  have hmid : dist ((approximation_data_field_sieve_construction.iInf_mem_x fun β => to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => def_b e Q matrix_bundle_2 (ν v) β).Y Z)
      ((approximation_data_field_sieve_construction.iInf_mem_x (box_sum_construction e ha h_truncated_gauge good_tuple_approx)).Y W) ≤ Real.sqrt P * delta_total + Real.sqrt I * C := h_reindex_equiv
  have hcast : (Fintype.card σ : ℝ) = 2 * P + I := by rw [h_card_le_injective]; push_cast; ring
  have h_conjugation_transfer : (Fintype.card (Pl ⊕ h_pl_type) : ℝ) = P + I := by rw [w_card_bound, h_degree_eq_4]; push_cast; ring
  have h_dist_bound_27 : dist ((to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (def_b e Q matrix_bundle_2 (ν v))).Y Z)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun β => to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => def_b e Q matrix_bundle_2 (ν v) β).Y Z) ≤
      (4 * sc.e + 22 / t) * (P + I) := by
    have h := hpi
    rw [h_conjugation_transfer] at h
    have : (2 * (2 * sc.e) + 22 / (t : ℝ)) * (P + I) = (4 * sc.e + 22 / t) * (P + I) := by ring
    rw [← this]
    exact h
  show dist ((to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        preimage_2 (e.rel_update (ν v)) (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y st_decompose)
      ((encoding_sum_construction e ha h_truncated_gauge good_tuple_approx).Y X') ≤ _
  rw [hL, h_mem_span_4, hcast]
  have hsplit : Real.sqrt P * delta_total = Real.sqrt P * (δ₀ + o₁ sc + 30 / t) + Real.sqrt P * (28 * sc.e + 4 / t) := by
    rw [ha_def_2]; ring
  have distance_triangle_ineq := dist_triangle ((to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (def_b e Q matrix_bundle_2 (ν v))).Y Z)
    ((approximation_data_field_sieve_construction.iInf_mem_x fun β => to_multilinear_map hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => def_b e Q matrix_bundle_2 (ν v) β).Y Z)
    ((approximation_data_field_sieve_construction.iInf_mem_x (box_sum_construction e ha h_truncated_gauge good_tuple_approx)).Y W)
  rw [h_c_def_3] at hmid
  linarith

end spectral_character_approximation.canonical_submodule_pair.tower_construction
