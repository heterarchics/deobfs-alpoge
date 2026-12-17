import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_pair_norm_relations

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}

theorem M_v_par_eq_one (hM : good_model b M) (β : S.dependent_pair_type) : M.v β.1 (M.par β) = 1 := by
  obtain ⟨h1, h2, -⟩ := hM.par β
  rw [hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one h1.2.1]
  intro h0
  rw [h0, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at h2
  exact zero_ne_one h2

theorem index_map_fin3_avoids_six (hM : good_model b M) (β : S.dependent_pair_type) : M.par β ≠ 0 := by
  intro h0
  have h := M_v_par_eq_one hM β
  rw [h0, map_zero] at h
  exact zero_ne_one h

theorem M_v_par_conj_lt_one (hM : good_model b M) {β : S.dependent_pair_type} {c : Ω}
    (hc : M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c) :
    M.v (S.H_dominates_image β).1 (M.par β) = b c ∧ M.v β.1 (M.par (S.H_dominates_image β)) = b c := by
  have e1 := congrArg (M.v (S.H_dominates_image β).1) hc
  have e2 := congrArg (M.v β.1) hc
  rw [map_mul, hM.tocompatible_valuation_axioms.ext, M_v_par_eq_one hM (S.H_dominates_image β), mul_one] at e1
  rw [map_mul, hM.tocompatible_valuation_axioms.ext, M_v_par_eq_one hM β, one_mul] at e2
  exact ⟨e1, e2⟩

theorem injective_nnreal {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : neg_log x = neg_log y) : x = y :=
  le_antisymm ((valuation_antitone_reduced_basis_valuation_3 hy hx).mp h.ge) ((valuation_antitone_reduced_basis_valuation_3 hx hy).mp h.le)

theorem pair_index_to_nat (hM : good_model b M) (s : S.ι → Ω) (k : S.dependent_pair_type → ℤ) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.count_in_N, neg_log (b (s (S.H_dominates_image β).1)) - neg_log (b (s β.1)) = k β * M.edge_length β)
    {β : S.dependent_pair_type} (hβ : β ∈ S.count_in_N) {c : Ω} (hc0 : c ≠ 0) (hc1 : b c < 1)
    (hc : M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F c) :
    k (S.H_dominates_image β) = -k β ∧ b (s (S.H_dominates_image β).1) = b (s β.1) * b c ^ k β := by
  obtain ⟨e1, e2⟩ := M_v_par_conj_lt_one hM hc
  have corollary_Q : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
  have l_ne_one : M.edge_length β = neg_log (b c) := by unfold reduction_problem_data.edge_length; rw [e1]
  have linear_le_tower : M.edge_length (S.H_dominates_image β) = neg_log (b c) := by unfold reduction_problem_data.edge_length; rw [S.involution_is_identity, e2]
  have hpos : 0 < neg_log (b c) := (valuation_pos_iff_lt_one_reduced_basis_valuation corollary_Q).mpr hc1
  have h1 := hk β hβ
  have h2 := hk (S.H_dominates_image β) (S.action_membership_equiv.mpr hβ)
  rw [S.involution_is_identity, linear_le_tower] at h2
  rw [l_ne_one] at h1
  refine ⟨?_, ?_⟩
  · have h3 : ((k (S.H_dominates_image β) + k β : ℤ) : ℝ) * neg_log (b c) = 0 := by push_cast; linarith
    have h4 : ((k (S.H_dominates_image β) + k β : ℤ) : ℝ) = 0 := (mul_eq_zero.mp     h3).resolve_right hpos.ne'
    have h5 : k (S.H_dominates_image β) + k β = 0 := by exact_mod_cast h4
    omega
  · have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    have hj : b (s (S.H_dominates_image β).1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    refine injective_nnreal hj (mul_ne_zero hi (zpow_ne_zero _ corollary_Q)) ?_
    rw [log_mul_nonneg hi (zpow_ne_zero _ corollary_Q), valuation_mul_pow]
    linarith

theorem valuation_of_power_valuation_pair_norm_relations (Kv : M.tovaluation_reduction_data_reduced_basis_valuation.main_prop_structure b) (β : S.dependent_pair_type) {a : F} (ha : a ≠ 0) (n : ℤ) :
    M.lift_to_pair_construction Ω β (a ^ n) = n * M.lift_to_pair_construction Ω β a := by
  have h1 : M.lift_to_pair_construction Ω β 1 = 0 := by simpa using Kv.has_valuation_shift_embedding β 1 one_ne_zero
  have hp : ∀ m : ℕ, M.lift_to_pair_construction Ω β (a ^ m) = m * M.lift_to_pair_construction Ω β a := by
    intro m
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      rw [pow_succ, Kv.matrix_mul_2x2_entry β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hp]
  · have e := Kv.matrix_mul_2x2_entry β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, hp] at e
    rw [zpow_neg, zpow_natCast]
    linarith

section span_structure

variable {s : S.ι → Ω} {k : S.dependent_pair_type → ℤ} {G : S.dependent_pair_type → F}

theorem constructed_element_nonzero_valuation_pair_norm_relations (hM : good_model b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.count_in_N then M.par β ^ k β else 1) (β : S.dependent_pair_type) : G β ≠ 0 := by
  rw [hG β, Algebra.smul_def]
  refine mul_ne_zero ((map_ne_zero _).mpr (hs _)) ?_
  split_ifs
  · exact zpow_ne_zero _ (index_map_fin3_avoids_six hM β)
  · exact one_ne_zero

theorem valuation_of_G_equals_norm (hM : good_model b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.count_in_N then M.par β ^ k β else 1) (β : S.dependent_pair_type) :
    M.v β.1 (G β) = b (s β.1) := by
  rw [hG β, hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction]
  split_ifs
  · rw [map_zpow₀, M_v_par_eq_one hM β, one_zpow, mul_one]
  · rw [map_one, mul_one]

theorem over_element_vanishes_on_G [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (hM : good_model b M) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.count_in_N then M.par β ^ k β else 1) {x : valuation_subring_data_reduced_basis_valuation Ω F}
    {β : S.dependent_pair_type} (hx : M.Over x β) : x.to_fin_conversion (G β) = 0 := by
  rw [hG β, Algebra.smul_def, x.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base (hs _)]
  split_ifs with hβ
  · obtain ⟨c, hc0, -, hc⟩ := (hM.par β).2.2 hβ
    have g1 := (hM.par β).1.1 x hx
    have g2 := (hM.par (S.H_dominates_image β)).1.1 x (M.over_iff_conjugation_over.mpr hx)
    rw [x.iff_le_valuation (index_map_fin3_avoids_six hM β)] at g1
    rw [x.iff_le_valuation (index_map_fin3_avoids_six hM (S.H_dominates_image β))] at g2
    have e := congrArg x.to_fin_conversion hc
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ (index_map_fin3_avoids_six hM _) (index_map_fin3_avoids_six hM _), hC.trivial_on_base Ω F x c hc0] at e
    rw [x.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (index_map_fin3_avoids_six hM β)]
    have h0 : x.to_fin_conversion (M.par β) = 0 := by omega
    rw [h0, mul_zero]
  · exact x.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio

theorem ratio_G_in [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (hM : good_model b M) (hs : ∀ i, s i ≠ 0)
    (hk : ∀ β ∈ S.count_in_N, neg_log (b (s (S.H_dominates_image β).1)) - neg_log (b (s β.1)) = k β * M.edge_length β)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.count_in_N then M.par β ^ k β else 1) (β : S.dependent_pair_type) :
    G (S.H_dominates_image β) / G β ∈ M.computable_with_exp_bound β := by
  by_cases hβ : β ∈ S.count_in_N
  · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨unit_ball_eq_one, hbs⟩ := pair_index_to_nat hM s k hs hk hβ hc0 hc1 hc
    have hp := index_map_fin3_avoids_six hM β
    have hq : M.par (S.H_dominates_image β) = algebraMap Ω F c * (M.par β)⁻¹ := by
      rw [← hc]; field_simp
    have h1 := zpow_ne_zero (k β) hp
    have h2 : algebraMap Ω F (s β.1) ≠ 0 := (map_ne_zero _).mpr (hs _)
    have e : G (S.H_dominates_image β) / G β = algebraMap Ω F (s (S.H_dominates_image β).1 * c ^ (-k β) * (s β.1)⁻¹) := by
      rw [hG (S.H_dominates_image β), hG β, ite_eq_left (S.action_membership_equiv.mpr hβ), ite_eq_left hβ, unit_ball_eq_one, hq,
        Algebra.smul_def, Algebra.smul_def, mul_zpow, inv_zpow', neg_neg, map_mul, map_mul,
        map_inv₀, map_zpow₀]
      field_simp
    rw [e]
    refine M.alg_map_mem_valuation_ideal hC hM.tocompatible_valuation_axioms β (le_of_eq ?_)
    have corollary_Q : b c ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    have hi : b (s β.1) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hs _)
    rw [map_mul, map_mul, map_inv₀, map_zpow₀, hbs, zpow_neg, mul_assoc (b (s β.1)),
      mul_inv_cancel₀ (zpow_ne_zero _ corollary_Q), mul_one, mul_inv_cancel₀ hi]
  · have ho := S.not_mem_ramification_iff_fixed.mp hβ
    rw [ho, div_self (constructed_element_nonzero_valuation_pair_norm_relations hM hs hG β), ← map_one (algebraMap Ω F)]
    exact M.alg_map_mem_valuation_ideal hC hM.tocompatible_valuation_axioms β (by rw [map_one])

theorem valuation_of_G_is_k (hM : good_model b M) (Kv : M.tovaluation_reduction_data_reduced_basis_valuation.main_prop_structure b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.count_in_N then M.par β ^ k β else 1) (β : S.dependent_pair_type) :
    M.lift_to_pair_construction Ω β (G β) = if β ∈ S.count_in_N then k β else 0 := by
  rw [hG β, Algebra.smul_def]
  split_ifs with hβ
  · rw [Kv.matrix_mul_2x2_entry β _ _ ((map_ne_zero _).mpr (hs _)) (zpow_ne_zero _ (index_map_fin3_avoids_six hM β)),
      Kv.has_valuation_shift_embedding β _ (hs _), zero_add, valuation_of_power_valuation_pair_norm_relations Kv β (index_map_fin3_avoids_six hM β)]
    have h1 : M.lift_to_pair_construction Ω β (M.par β) = 1 := by
      rw [Kv.eq_adjoined_ideal_of_homogeneous_agreement β (M.par β) 1 (by rw [one_smul]; exact M_v_par_eq_one hM β), one_smul]
      exact (hM.par β).2.1
    rw [h1, mul_one]
  · rw [mul_one, Kv.has_valuation_shift_embedding β _ (hs _)]

theorem equals_negative_sum_k (hM : good_model b M) (Kv : M.tovaluation_reduction_data_reduced_basis_valuation.main_prop_structure b) (hs : ∀ i, s i ≠ 0)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.count_in_N then M.par β ^ k β else 1) (i : S.ι) :
    gauss_valuation_exponent M G i = -∑ β ∈ S.count_in_N with β.1 = i, k β := by
  set T := S.count_in_N.filter (fun β : S.dependent_pair_type => β.1 = i) with hT
  have hf : ∀ P, -M.lift_to_pair_construction Ω ⟨i, P⟩ (G ⟨i, P⟩) =
      -(if (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N then k ⟨i, P⟩ else 0) := fun P => by
    rw [valuation_of_G_is_k hM Kv hs hG]
  have hsub : Function.support (fun P => -M.lift_to_pair_construction Ω ⟨i, P⟩ (G ⟨i, P⟩)) ⊆
      ↑(T.preimage (Sigma.mk (β := fun j => valuation_subring_data_reduced_basis_valuation L (S.K j)) i)
        sigma_mk_injective.injOn) := by
    intro P hP
    rw [Function.mem_support, hf] at hP
    rw [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, hT, Finset.mem_filter]
    by_contra h
    apply hP
    rw [ite_eq_right fun hn => h ⟨hn, rfl⟩, neg_zero]
  have hfin : (Function.support fun P => -M.lift_to_pair_construction Ω ⟨i, P⟩ (G ⟨i, P⟩)).Finite :=
    (Finset.finite_toSet (T.preimage (Sigma.mk (β := fun j => valuation_subring_data_reduced_basis_valuation L (S.K j)) i)
        sigma_mk_injective.injOn)).subset hsub
  have frame_derivative_formula : ∀ P, gauss_valuation_on_field_extension M G i P = -(if (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N then k ⟨i, P⟩ else 0) :=
    fun P => by unfold gauss_valuation_on_field_extension; rw [divisor_data.finite_support_sum_eval _ hfin, hf]
  have hsupp : (gauss_valuation_on_field_extension M G i).support ⊆ T.preimage (Sigma.mk (β := fun j => valuation_subring_data_reduced_basis_valuation L (S.K j)) i)
        sigma_mk_injective.injOn := by
    intro P hP
    rw [Finsupp.mem_support_iff, frame_derivative_formula, ← hf] at hP
    exact hsub hP
  have hpre : ∀ P ∈ T.preimage (Sigma.mk (β := fun j => valuation_subring_data_reduced_basis_valuation L (S.K j)) i)
        sigma_mk_injective.injOn,
      gauss_valuation_on_field_extension M G i P = (fun β : S.dependent_pair_type => -k β) (Sigma.mk i P) := by
    intro P hP
    rw [Finset.mem_preimage, hT, Finset.mem_filter] at hP
    rw [frame_derivative_formula, ite_eq_left hP.1]
  unfold gauss_valuation_exponent divisor_data.degree_2
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), Finset.sum_congr rfl hpre,
    Finset.sum_preimage (Sigma.mk i) T _ (fun β : S.dependent_pair_type => -k β), Finset.sum_neg_distrib]
  intro x hx hr
  rcases x with ⟨j, P⟩
  rw [hT, Finset.mem_filter] at hx
  obtain rfl : j = i := hx.2
  exact (hr ⟨P, rfl⟩).elim

theorem equals_norm_of_s (hC : conjecture_bundle_reduced_basis_valuation) (hM : good_model b M)
    (hG : ∀ β, G β = s β.1 • if β ∈ S.count_in_N then M.par β ^ k β else 1) (i : S.ι) :
    gauss_valuation_supremum M G i = b (s i) := by
  have := hC.infinitely_many_valuations_2 L (S.K i)
  have h : ∀ P, M.v i (G ⟨i, P⟩) = b (s i) := fun P => valuation_of_G_equals_norm hM hG ⟨i, P⟩
  unfold gauss_valuation_supremum
  simp only [h]
  exact ciSup_const

end span_structure

end valuation_pair_norm_relations

theorem valuation_pair_norm_relations : derivation_and_valuation_properties := by
  intro extended_scheme_structure_instance _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM s k G hs hk hG
  have hC := extended_scheme_structure_instance.def_X
  have Kv := extended_scheme_structure_instance.to_fiber_data hB hM
  have hz : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, -x.to_fin_conversion (G (M.sp x)) = 0 := fun x => by
    rw [valuation_pair_norm_relations.over_element_vanishes_on_G hC hM hs hG (M.over_sp_valuation x), neg_zero]
  refine ⟨⟨valuation_pair_norm_relations.constructed_element_nonzero_valuation_pair_norm_relations hM hs hG, valuation_pair_norm_relations.ratio_G_in hC hM hs hk hG,
    fun i P P' => (valuation_pair_norm_relations.valuation_of_G_equals_norm hM hG ⟨i, P⟩).trans (valuation_pair_norm_relations.valuation_of_G_equals_norm hM hG ⟨i, P'⟩).symm,
    Set.finite_empty.subset fun x hx => hx (valuation_pair_norm_relations.over_element_vanishes_on_G hC hM hs hG (M.over_sp_valuation x))⟩,
    ?_, fun i => ⟨valuation_pair_norm_relations.equals_norm_of_s hC hM hG i, valuation_pair_norm_relations.equals_negative_sum_k hM Kv hs hG i⟩⟩
  have hfin : (Function.support fun x : valuation_subring_data_reduced_basis_valuation Ω F => -x.to_fin_conversion (G (M.sp x))).Finite := by
    simp [hz]
  ext x
  unfold gauss_valuation_on_polynomials
  rw [divisor_data.finite_support_sum_eval _ hfin, hz]
  simp

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
