import Proofs.sup_valuation_norm

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
open Matrix Finset basis_good_condition nat_le_mul_class
open L (parabolic_automorphism_structure ad_antisymmetric_simultaneous_diagonalization_lie ad_smul_linear_bilinear_symplectic_bounds dot_product_symmetry)
open LinearMap (range)
variable {n n' : ℕ} {L : structure_alt_jac n} (L' : structure_alt_jac n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (vec_2 n K)} (R : weight_space_structure L T)
  (e : sq_matrix n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : vec_2 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}

structure height_growth_structure : Prop where
  hy : good_element_structure_graded_factorization_step R e
  embed_to_r_vector : ψ * e = ψ ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
  combined_gauge_map : R.TransferData v e ψ B ∧ R.TransferData v e e B ∧ R.hypothesis_structure_nonzero_weights v ψ B ∧ ∀ k, lifting_condition_integrality_embedding_bounded v B (R.π k)
  nu : 1 ≤ B ∧ B < S ∧ 1 ≤ B * v.ν 2
  gp : ∀ k, S * trace_JAJA v (R.z k) < trace_JAJA v (ψ *ᵥ R.z k) → S ^ 3 * trace_JAJA v (R.z k) ≤ trace_JAJA v (ψ *ᵥ R.z k)
open Classical in
def U : Finset (Fin R.m) := univ.filter fun k => S * trace_JAJA v (R.z k) < trace_JAJA v (ψ *ᵥ R.z k)
def twisted_section : vec_2 n K := ∑ β ∈ U v R ψ S, R.c β
def P : Submodule K (vec_2 n K) := range e.mulVecLin ⊓ lo L (twisted_section v R ψ S) 0
variable {L' v R e ψ B S}
theorem mem_growth_index_set_iff : k ∈ U v R ψ S ↔ S * trace_JAJA v (R.z k) < trace_JAJA v (ψ *ᵥ R.z k) := by simp [U]
theorem sum_selected_in_T : twisted_section v R ψ S ∈ T := sum_mem fun β _ => c_k_in_T R β
theorem volume_bound_measure (k : Fin R.m) : R.α k (twisted_section v R ψ S) = (∑ β ∈ U v R ψ S, R.A β k : ℤ) := by simp only [twisted_section, map_sum, combined_param, Int.cast_sum]
theorem bounded_mem : bounded_representation_data L (n * n) (twisted_section v R ψ S) := (level_c_preservation R sum_selected_in_T).2 fun k => ⟨_, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (n : ℤ)
  fun β _ => ((R.co β).2.2 k).2).trans (by
    rw [nsmul_eq_mul]; push_cast; gcongr; exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le (nat_le_mul_class.card R)))), volume_bound_measure k⟩
theorem range_e_mulvec_iff_fixed (h : theta_function_properties_trace_identities_and_valuation_bounds L e) : y ∈ range e.mulVecLin ↔ e *ᵥ y = y :=
  ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, h.1], fun m => ⟨y, m⟩⟩
theorem ad_L_K_preserves_P (h : theta_function_properties_trace_identities_and_valuation_bounds L e) (a : x ∈ P v R e ψ S) : (∀ w ∈ range e.mulVecLin, ad L K x *ᵥ w ∈ range e.mulVecLin) ∧
    ∀ w ∈ P v R e ψ S, ad L K x *ᵥ w ∈ P v R e ψ S :=
  have := fun w m => (range_e_mulvec_iff_fixed h).2 (commutator_x (y := w) h ((range_e_mulvec_iff_fixed h).1 a.1) ((range_e_mulvec_iff_fixed h).1 m))
  ⟨this, fun w m => ⟨this w m.1, ad_action_preserves_lo a.2 m.2⟩⟩
variable [CharZero K]
theorem p_adic_main_theorem (σ : K ≃+* K) (i : ∀ x, v.ν (σ x) = v.ν x) (p : ψ.map σ = ψ) (t : ∀ s, σ ∘ s ∈ T ↔ s ∈ T) :
    σ ∘ twisted_section v R ψ S = twisted_section v R ψ S := by
  have b : ∀ x y, σ ∘ (ad L K x *ᵥ y) = ad L K (σ ∘ x) *ᵥ (σ ∘ y) := fun x y => by rw [map_mulVec_commute_spectral_height_and_semilinear_maps, map_ad_map]
  have u : ∀ s ∈ T, ∃ s' ∈ T, s = σ ∘ s' := fun s m =>
    have : s = σ ∘ σ.symm ∘ s := funext fun k => by simp
    ⟨_, (t _).1 (this ▸ m), this⟩
  have a : ∀ k, ∀ s ∈ T, ad L K (σ ∘ s) *ᵥ (σ ∘ R.z k) = σ (R.α k s) • (σ ∘ R.z k) := fun k s m => by
    rw [← b, ((R.span_covers_top s m).2 k).1, pure_shimura_bounds_composite_structure.f_comp_smul]
  have o : ∀ k, σ ∘ R.z k ≠ 0 := fun k z => (R.existence_of_commuting_projection k).1 (pure_shimura_bounds_composite_structure.comp_injective_on_functions σ (z.trans (pure_shimura_bounds_composite_structure.f_comp_zero σ).symm))
  choose τ l w using fun k => (index_map_apply R (y := σ ∘ R.z k) fun s m => let ⟨s', m', q⟩ := u s m; ⟨_, q ▸ a k s' m'⟩).resolve_left
    fun m => (R.existence_of_commuting_projection k).1 ((R.existence_of_commuting_projection k).2.1.symm.trans ((R.existence_of_commuting_projection k).2.2.2 _ ((t _).1 m)))
  have c : ∀ k, ∀ s ∈ T, R.α (τ k) (σ ∘ s) = σ (R.α k s) := fun k s m => smul_left_injective K (o k) (show _ • _ = _ • _ by
    rw [← a k s m, ← w, mulVec_smul, ((R.span_covers_top _ ((t s).2 m)).2 _).1, smul_comm])
  have m : ∀ {n} (y : vec_2 n K), trace_JAJA v (σ ∘ y) = trace_JAJA v y := fun y => iSup_congr fun k => i _
  rw [show σ ∘ twisted_section v R ψ S = ∑ β ∈ U v R ψ S, σ ∘ R.c β from funext fun k => by simp [twisted_section]]
  refine sum_bijective τ (Finite.injective_iff_bijective.1 fun j k q => R.inj _ _ fun s m => σ.injective (by
    rw [← c j s m, q, c k s m])) (fun k => ?_) fun k _ => ?_
  · rw [mem_growth_index_set_iff, mem_growth_index_set_iff, ← m, ← m (ψ *ᵥ R.z k), map_mulVec_commute_spectral_height_and_semilinear_maps, p, ← w, mulVec_smul, sup_valuation_norm_smul, sup_valuation_norm_smul, mul_left_comm,
      mul_lt_mul_iff_right₀ (v.ν.pos fun z => o k (by rw [← w, z, zero_smul]))]
  · have q : σ ∘ R.c k = (l (R.star_pair_index k) * l k) • R.c (τ k) := by
      rw [weight_space_structure.c, b, ← w, ← w, R.inj (τ (R.star_pair_index k)) (R.star_pair_index (τ k)) fun s m => by
        obtain ⟨s, m', rfl⟩ := u s m
        rw [c _ s m', ((R.span_covers_top _ m).2 _).2, c k s m', ((R.span_covers_top s m').2 k).2, map_neg], mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_smul, weight_space_structure.c]
    have := c k _ (c_k_in_T R k)
    rw [q, map_smul, iterate_R_ge_two, iterate_R_ge_two, map_ofNat, smul_eq_mul, mul_eq_right₀ two_ne_zero] at this
    rw [q, this, one_smul]
variable (h : height_growth_structure L' v R e ψ B S)
include h
theorem height_growth_structure.prop_to_sign : (∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k) ∧ ∀ k, e *ᵥ R.z k = R.z k → (k ∈ U v R ψ S ↔ 0 < ∑ β ∈ U v R ψ S, R.A β k) := by
  obtain ⟨germ_valuation_axioms, existence_of_special_jets, etale_lifting⟩ := h.nu
  have S1 := germ_valuation_axioms.trans_lt existence_of_special_jets
  have a : ∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k := fun k m => (h.hy.int_weight_to_lie.2 k).resolve_right fun z => (mem_growth_index_set_iff.1 m).not_ge (bounded_by_G_intro (by
    rw [← h.embed_to_r_vector.1, ← mulVec_mulVec, z, mulVec_zero]
    exact fun i => v.ν.map_zero.trans_le (mul_nonneg (by positivity) sup_valuation_norm_nonneg)) (mul_nonneg (by positivity) sup_valuation_norm_nonneg))
  refine ⟨a, fun k => h.hy.prop_to_sign (fun k m => ⟨a k m, fun m' => ?_⟩) fun β k δ w w' q b c d => ?_⟩
  · have p := (mul_le_mul (h.gp k (mem_growth_index_set_iff.1 m)) (mem_growth_index_set_iff.1 m').le (mul_nonneg (by positivity) sup_valuation_norm_nonneg) sup_valuation_norm_nonneg).trans
      (sup_valuation_product (h.combined_gauge_map.1.1 k (a k m)) (by positivity))
    have q := etale_lifting.trans (mul_le_mul_of_nonneg_left (((congrArg v.ν (iterate_R_ge_two R k)).ge.trans (monotone_nat_index (c_k_in_T R k) k)).trans sup_valuation_norm_submultiplicative) (by positivity))
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ S ^ 4 by positivity)
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ B by positivity)
    have := pow_le_pow_right₀ S1.le (show 2 ≤ 4 by norm_num)
    nlinarith
  · obtain ⟨l, p, p'⟩ := h.hy.sl2_weight_integer w q
    have a1 : v.ν l * trace_JAJA v (ψ *ᵥ R.z δ) ≤ S * trace_JAJA v (R.z β) * (S * trace_JAJA v (R.z k)) := by
      rw [← sup_valuation_norm_smul, ← mulVec_smul, ← p, ← w, mulVec_mulVec, h.embed_to_r_vector.2, ← mulVec_mulVec, w]
      exact sup_valuation_norm_submultiplicative.trans (mul_le_mul (not_lt.1 (mt mem_growth_index_set_iff.2 b)) (not_lt.1 (mt mem_growth_index_set_iff.2 c)) sup_valuation_norm_nonneg (mul_nonneg (by positivity) sup_valuation_norm_nonneg))
    have a2 : trace_JAJA v (R.z k) ≤ v.ν l * (trace_JAJA v (R.z (R.star_pair_index β)) * trace_JAJA v (R.z δ)) := by
      rw [p', sup_valuation_norm_smul]; exact mul_le_mul_of_nonneg_left sup_valuation_norm_submultiplicative (v.ν.nonneg l)
    have a3 := sup_valuation_product (h.combined_gauge_map.2.1.1 β w) (by positivity)
    rw [w, (h.hy.star_pair_index β w).1] at a3
    have a_le_t_minus_invR_times_J_with_Q : 0 < S ^ 2 * (v.ν l * trace_JAJA v (R.z δ)) := mul_pos (by positivity) (mul_pos (v.ν.pos fun z => (R.existence_of_commuting_projection k).1 (by
      rw [p', z, zero_smul])) (sup_valuation_norm_pos (R.existence_of_commuting_projection δ).1))
    have := mul_le_mul_of_nonneg_left (h.gp δ (mem_growth_index_set_iff.1 d)) (v.ν.nonneg l)
    have := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg S) (sup_valuation_norm_nonneg (v := v) (y := R.z β)))
    have := mul_lt_mul_of_pos_left (a3.trans_lt existence_of_special_jets) a_le_t_minus_invR_times_J_with_Q
    nlinarith
theorem height_growth_structure.mulVec_single_diag : e *ᵥ twisted_section v R ψ S = twisted_section v R ψ S := by
  rw [twisted_section, mulVec_sum]; exact sum_congr rfl fun β m => commutator_x h.hy.submatrix_2 (h.prop_to_sign.1 β m) (h.hy.star_pair_index β (h.prop_to_sign.1 β m)).1
theorem height_growth_structure.zeta_eval_pair (m : y ∈ P v R e ψ S) : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0 := fun k w => by_contra fun o =>
  ((h.prop_to_sign.2 k (h.prop_to_sign.1 k w)).1 w).not_ge (filtration_index_bound_graded_factorization_step sum_selected_in_T volume_bound_measure m.2 o)
theorem height_growth_structure.linear_map_lift : good_pair_structure_good_pair_approximation (P v R e ψ S) (e - ∑ β ∈ U v R ψ S, R.π β) := ⟨fun y => lift_zero_mem R ((P v R e ψ S).comap (mulVecLin _)) (by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec, sum_eq_zero (s := U v R ψ S)
      fun k _ => (R.existence_of_commuting_projection k).2.2.2 _ (R.dec y).1, sub_zero]
    exact ⟨⟨_, rfl⟩, wt_subset_lo le_rfl (w_is_grade_zero R sum_selected_in_T (h.hy.int_weight_to_lie.1 _ (R.dec y).1))⟩) fun k _ => by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec]
    by_cases m : k ∈ U v R ψ S
    · rw [sum_eq_single_of_mem k m fun j _ q => (R.existence_of_commuting_projection k).2.2.1 j q, (R.existence_of_commuting_projection k).2.1, h.prop_to_sign.1 k m, sub_self]; exact zero_mem _
    rw [sum_eq_zero fun j q => (R.existence_of_commuting_projection k).2.2.1 j fun z => m (z ▸ q), sub_zero]
    obtain w | w := h.hy.int_weight_to_lie.2 k <;> rw [w]
    exacts [⟨⟨_, w⟩, wt_subset_lo (not_lt.1 (mt (h.prop_to_sign.2 k w).2 m)) (zero_w_in_G_zero R sum_selected_in_T (volume_bound_measure k))⟩, zero_mem _],
  fun y m => by rw [sub_mulVec, sum_mulVec, sum_eq_zero (h.zeta_eval_pair m), sub_zero, (range_e_mulvec_iff_fixed h.hy.submatrix_2).1 m.1]⟩
omit [CharZero K] in
theorem height_growth_structure.low (m : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0) (p : 0 ≤ s) (a : OpSubgroupStructure v s y) : OpSubgroupStructure v (S * (B * s)) (ψ *ᵥ y) := by
  obtain ⟨germ_valuation_axioms, existence_of_special_jets, -⟩ := h.nu
  have S1 := germ_valuation_axioms.trans_lt existence_of_special_jets
  have := h.combined_gauge_map.1.2 _ (R.dec y).1 (B * s) (by positivity) fun k _ => (monotone_nat_index (R.dec y).1 k).trans
    (bounded_by_G_intro (valuation_product_scaling h.combined_gauge_map.2.2.2 germ_valuation_axioms p a) (by positivity))
  rw [mulVec_mulVec, h.embed_to_r_vector.1] at this
  rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_sum]
  refine (mem_filter_decreasing this (by gcongr)).add (valuation_sum_of_members _ (by positivity) fun k _ => mem_filter_decreasing sup_valuation_norm_attained ?_)
  by_cases w : k ∈ U v R ψ S
  · rw [m k w, mulVec_zero]; exact bounded_by_G_intro (fun i => v.ν.map_zero.trans_le (by positivity)) (by positivity)
  have := bounded_by_G_intro ((h.combined_gauge_map.2.2.2 k).fin_enum_to_poly_ring a (by positivity) p) (by positivity)
  obtain ⟨c, q⟩ := pi_k_spanning R k y
  rw [← q, sup_valuation_norm_smul] at this
  rw [← q, mulVec_smul, sup_valuation_norm_smul]
  exact (mul_le_mul_of_nonneg_left (not_lt.1 (mt mem_growth_index_set_iff.2 w)) (v.ν.nonneg c)).trans ((mul_left_comm _ _ _).trans_le (by gcongr))
theorem height_growth_structure.Z_satisfies_relation (l : Q ≤ range e.mulVecLin) (a : ∀ y ∈ Q, ∀ s, 0 ≤ s → OpSubgroupStructure v s y → OpSubgroupStructure v (S * (B * s)) (ψ *ᵥ y)) :
    witt_congruence_pair v ((B / S) ^ 2) Q (lo L (twisted_section v R ψ S) 0) ∧ Module.finrank K Q ≤ Module.finrank K (P v R e ψ S) := by
  obtain ⟨germ_valuation_axioms, existence_of_special_jets, -⟩ := h.nu
  have S1 := germ_valuation_axioms.trans_lt existence_of_special_jets
  have r : (B / S) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 existence_of_special_jets) two_ne_zero
  have b : ∀ y ∈ Q, ∀ s, 0 ≤ s → OpSubgroupStructure v s y → OpSubgroupStructure v ((B / S) ^ 2 * s) (y - (e - ∑ β ∈ U v R ψ S, R.π β) *ᵥ y) := fun y m s p q => by
    rw [sub_mulVec, (range_e_mulvec_iff_fixed h.hy.submatrix_2).1 (l m), sub_sub_cancel, sum_mulVec]
    refine valuation_sum_of_members _ (by positivity) fun k w => mem_filter_decreasing sup_valuation_norm_attained (le_of_mul_le_mul_left ?_ (show 0 < S ^ 3 by positivity))
    have := bounded_by_G_intro (h.combined_gauge_map.2.2.1 k y _ (by positivity) (a y m s p q)) (by positivity)
    obtain ⟨c, t⟩ := pi_k_spanning R k y
    rw [← t, mulVec_smul, sup_valuation_norm_smul] at this
    rw [← t, sup_valuation_norm_smul, mul_left_comm]
    exact ((mul_le_mul_of_nonneg_left (h.gp k (mem_growth_index_set_iff.1 w)) (v.ν.nonneg c)).trans this).trans_eq (by field_simp)
  refine ⟨fun y m s p q => ⟨_, (h.linear_map_lift.1 y).2, ?_, b y m s p q⟩, LinearMap.finrank_le_finrank_of_injective
    (f := (mulVecLin _).restrict fun y _ => h.linear_map_lift.1 y) ((injective_iff_map_eq_zero _).2 fun y z => Subtype.ext (by_contra fun o => ?_))⟩
  · simpa only [sub_sub_cancel] using valuation_rank_subtraction q (mem_filter_decreasing (b y m s p q) (mul_le_of_le_one_left p r.le))
  · have := b y y.2 _ sup_valuation_norm_nonneg sup_valuation_norm_attained
    rw [show _ *ᵥ y.1 = 0 from congrArg Subtype.val z, sub_zero] at this
    exact (mul_lt_of_lt_one_left (sup_valuation_norm_pos o) r).not_ge (bounded_by_G_intro this (mul_nonneg (sq_nonneg _) sup_valuation_norm_nonneg))
theorem height_growth_structure.lift_factorization_existence (m : k ∈ U v R ψ S) (a : x ∈ P v R e ψ S) : (∀ y ∈ P v R e ψ S, twisted_section v R ψ S ⬝ᵥ transpose_relation L K *ᵥ ad L K x *ᵥ y = 0) ∧
    ∀ g ∈ good_element_with_ideal_power L (range e.mulVecLin), g ∈ good_element_with_ideal_power L (P v R e ψ S) → twisted_section v R ψ S ⬝ᵥ transpose_relation L K *ᵥ g.1 *ᵥ x = twisted_section v R ψ S ⬝ᵥ transpose_relation L K *ᵥ x := by
  have t : ∀ y, twisted_section v R ψ S ⬝ᵥ transpose_relation L K *ᵥ y = ceil_t_pow R k * ((ad L K y * e).trace - (ad L K y * (e - ∑ β ∈ U v R ψ S, R.π β)).trace) :=
    fun y => by
      rw [mul_sub (ad L K y), trace_sub, sub_sub_cancel, Finset.mul_sum, trace_sum, Finset.mul_sum, twisted_section, sum_dotProduct]
      exact sum_congr rfl fun β w => by rw [coefficient_trace_formula, h.hy.ceil_t_pow (h.prop_to_sign.1 β w) (h.prop_to_sign.1 k m)]
  have j : good_pair_structure_good_pair_approximation (range e.mulVecLin) e := ⟨fun y => ⟨y, rfl⟩, fun y => (range_e_mulvec_iff_fixed h.hy.submatrix_2).1⟩
  have b := ad_L_K_preserves_P h.hy.submatrix_2 a
  exact ⟨fun y w => by rw [t, j.commutator_x b.1 (ad_L_K_preserves_P h.hy.submatrix_2 w).1, h.linear_map_lift.commutator_x b.2 (ad_L_K_preserves_P h.hy.submatrix_2 w).2, sub_self, mul_zero],
    fun g p q => by rw [t, t, j.matrix_conjugate p b.1, h.linear_map_lift.matrix_conjugate q b.2]⟩
theorem height_growth_structure.coannihilator_map_to_series (d : (transpose_relation L K).det ≠ 0) (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, y ⬝ᵥ transpose_relation L K *ᵥ x = 0) :
    y ∈ lo L (- -twisted_section v R ψ S) (-1) := (neg_neg (twisted_section v R ψ S)).symm ▸ ad_injective_via_dot_product d sum_selected_in_T volume_bound_measure fun x w => by
  rw [← (range_e_mulvec_iff_fixed h.hy.submatrix_2).1 m, mulVec_mulVec, ← h.hy.submatrix_2.2.1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_product_symmetry]
  exact a _ ⟨⟨x, rfl⟩, intertwiner_preserves_lo (h.hy.submatrix_2.2.2.1 _ h.mulVec_single_diag).symm w⟩
theorem height_growth_structure.top_level_sigma_equals_base (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, ∀ w ∈ P v R e ψ S, y ⬝ᵥ transpose_relation L K *ᵥ ad L K x *ᵥ w = 0) :
    ∑ k, R.π k *ᵥ y ∈ range e.mulVecLin ∧ ∀ x ∈ P v R e ψ S, (∑ k, R.π k *ᵥ y) ⬝ᵥ transpose_relation L K *ᵥ x = 0 := by
  refine ⟨sum_mem fun k _ => ?_, fun x w => ?_⟩
  · obtain ⟨c, q⟩ := pi_k_spanning R k y
    by_cases o : R.π k *ᵥ y = 0
    · rw [o]; exact zero_mem _
    · rw [← q]; exact Submodule.smul_mem _ _ ⟨_, h.hy.scaling_factor_existence ((range_e_mulvec_iff_fixed h.hy.submatrix_2).1 m) o⟩
  rw [← (Function.Involutive.bijective (involution_is_involutive_spectral_height_and_semilinear_maps R)).sum_comp, sum_dotProduct]
  refine sum_eq_zero fun k _ => (conditional_select k y x).trans ?_
  by_cases o : R.π k *ᵥ x = 0
  · rw [o, mulVec_zero, dotProduct_zero]
  obtain ⟨c, q⟩ := pi_k_spanning R k x
  have b := h.hy.scaling_factor_existence ((range_e_mulvec_iff_fixed h.hy.submatrix_2).1 w.1) o
  have := a (R.c k) ⟨⟨_, commutator_x h.hy.submatrix_2 b (h.hy.star_pair_index k b).1⟩, wt_subset_lo le_rfl (w_is_grade_zero R sum_selected_in_T (c_k_in_T R k))⟩ _
    ⟨⟨_, b⟩, wt_subset_lo (filtration_index_bound_graded_factorization_step sum_selected_in_T volume_bound_measure w.2 o) (zero_w_in_G_zero R sum_selected_in_T (volume_bound_measure k))⟩
  rw [((R.span_covers_top _ (c_k_in_T R k)).2 k).1, iterate_R_ge_two, mulVec_smul, dotProduct_smul, smul_eq_zero] at this
  rw [← q, mulVec_smul, dotProduct_smul, this.resolve_left two_ne_zero, smul_zero]
omit h
theorem le_of_span_inclusion {c : ℕ} {r r' : ℝ} (p : submodule_extension_structure L v c Q x r g) (l : r ≤ r') : submodule_extension_structure L v c Q x r' g :=
  let ⟨s, a, b, q⟩ := p; ⟨s, a, b, fun g m => let ⟨y, m, t, w⟩ := q g m; ⟨y, m, mem_filter_decreasing t l, w⟩⟩

set_option maxHeartbeats 600000 in
theorem aeval_plus_one_bound (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) (combined_gauge_map : growth_bound_def) (fa : lie_ideal_chart_cover_axioms_bundle) (un : filtered_lifting_statement) (surjectivity_onto_X : unipotent_surjection_statement) : step_4_factorization_property := by
  intro n n'
  obtain ⟨c₀, combined_gauge_map⟩ := combined_gauge_map n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, combined_gauge_map⟩ := combined_gauge_map c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, surjectivity_onto_X⟩ := surjectivity_onto_X c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨index_three, d, ok⟩ := bound_iterated pd.ok.1
  replace ok := ok C₃
  have le_power_sum_bound : b ≤ b ^ (C₃ + 1) := le_self_pow₀ index_three C₃.succ_ne_zero
  have embed_left_real : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ index_three C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have germ_valuation_axioms := index_three.trans le_power_sum_bound
  have nat_poly_bound_growth_bound_predicates : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ germ_valuation_axioms
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have cartan_matrix_condition : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ germ_valuation_axioms).trans_lt cartan_matrix_condition).le
  obtain ⟨k, kl, gp⟩ := val_power_bound (Sum.elim (fun k => trace_JAJA v (ψ *ᵥ R.z k) / trace_JAJA v (R.z k)) fun k => trace_JAJA v (ψ *ᵥ R'.z k) / trace_JAJA v (R'.z k)) s1
  have sl2_triple_structure_matrix_determinant_diophantine_approximation : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := nat_le_mul_class.card R; have := nat_le_mul_class.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have eta_to_fourth : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace cartan_matrix_condition := cartan_matrix_condition.trans_le eta_to_fourth
  have existence_of_special_jets : B < S := (le_self_pow₀ germ_valuation_axioms (by omega)).trans_lt cartan_matrix_condition
  have S1 := germ_valuation_axioms.trans_lt existence_of_special_jets
  have submatrix_2 := pd.embed_to_r_vector.1.1
  have G : ∀ T T' (R : weight_space_structure L T) (R' : weight_space_structure L T'), subspace_data_structure L' R v R' c b e e' ψ → (∀ k, S < trace_JAJA v (ψ *ᵥ R.z k) / trace_JAJA v (R.z k) →
      S ^ 3 ≤ trace_JAJA v (ψ *ᵥ R.z k) / trace_JAJA v (R.z k)) → height_growth_structure L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (mod_p_ring_hom n n' L L' K T R e e' ψ d (bound_iterated pd.ok.2).2.1 pd.embed_to_r_vector.1 pd.embed_to_r_vector.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.TransferData v e φ (b ^ C₃) → R.TransferData v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans embed_left_real, fun s t r p q => mem_filter_decreasing (a.2 s t r p q) (by gcongr)⟩
    have := combined_gauge_map L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨submatrix_2, pd.embed_to_r_vector.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.embed_to_r_vector.1.2.2.1, pd.embed_to_r_vector.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => mem_filter_decreasing (pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => matrix_valuation_monotone_in_rank (pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.1 k) le_power_sum_bound⟩, ⟨germ_valuation_axioms, existence_of_special_jets, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (sup_valuation_norm_pos (R.existence_of_commuting_projection k).1)).1 (gp k ((lt_div_iff₀ (sup_valuation_norm_pos (R.existence_of_commuting_projection k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (pure_shimura_bounds_composite_structure.le_of_gen_le ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.embed_to_r_vector.1, pd.embed_to_r_vector.2.2, pd.embed_to_r_vector.2.1⟩, pd.extract_witness_from_existential_bounded_field_degree_framework.1, pd.extract_witness_from_existential_bounded_field_degree_framework.2.1, pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.1, pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.1, pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.2.2,
    pd.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.2.1⟩ fun k => gp (.inr k)
  have complex_norm_bound : bounded_representation_data L c (twisted_section v R ψ S) := pure_shimura_bounds_composite_structure.bounded_weight_widen bounded_mem (by omega)
  have la := mem_filter_decreasing ((combined_gauge_map L L' K T T' R R' v b e e' ψ pd).2.2 _ sum_selected_in_T complex_norm_bound) embed_left_real
  have la' := mem_filter_decreasing la (le_self_pow₀ germ_valuation_axioms (Nat.succ_ne_zero 1))
  replace surjectivity_onto_X := (surjectivity_onto_X n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (range_e_mulvec_iff_fixed submatrix_2).2 (commutator_x submatrix_2 ((range_e_mulvec_iff_fixed submatrix_2).1 p) ((range_e_mulvec_iff_fixed submatrix_2).1 q))
  have binomial_transform_element := (range_e_mulvec_iff_fixed submatrix_2).2 h.mulVec_single_diag
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have multiply_by_function_linear_map : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (nat_poly_bound_growth_bound_predicates (by omega)).trans cartan_matrix_condition.le
  have beta_representation_prop := (un n L K v _ ((bound_iterated ok).2.2 1) _ _ S⁻¹ complex_norm_bound la' sub binomial_transform_element (by positivity) (r1.le.trans (one_le_pow₀ germ_valuation_axioms))).2
  have derivation_integrality := (un n L K v _ ((bound_iterated ok).2.2 1) _ _ _ (cone_negation complex_norm_bound) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem binomial_transform_element)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} complex_norm_bound la sub binomial_transform_element (sq_nonneg _) (multiply_by_function_linear_map.trans_lt r1) rfl
  clear combined_gauge_map un G gp mod_p_ring_hom
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (sl2_triple_structure_matrix_determinant_diophantine_approximation.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, submodule_extension_structure L v c (range e.mulVecLin) (twisted_section v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → OpSubgroupStructure v s y → OpSubgroupStructure v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((matrix_valuation_monotone_in_rank (beta_representation_prop u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((nat_poly_bound_growth_bound_predicates (by omega)).trans cartan_matrix_condition.le))
      (by positivity))).add identity_matrix_degree_zero).fin_enum_to_poly_ring t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → OpSubgroupStructure v s y →
      OpSubgroupStructure v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ good_element_with_ideal_power L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ OpSubgroupStructure v B (u.1 *ᵥ twisted_section v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, OpSubgroupStructure v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ twisted_section v R ψ S - a') ⬝ᵥ transpose_relation L K *ᵥ y = 0) →
        ∃ u u', submodule_extension_structure L v c (range e.mulVecLin) (twisted_section v R ψ S) S⁻¹ u ∧ submodule_extension_structure L v c (range e.mulVecLin) (-twisted_section v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ twisted_section v R ψ S := fun Q a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.Z_satisfies_relation a1 a3).1, a_le_t_minus_invR_times_J_with_Q⟩
    replace p := le_of_span_inclusion p multiply_by_function_linear_map
    have p' := (beta_representation_prop u p).2.2.1
    have t : u ∈ good_element_with_ideal_power L (range e.mulVecLin) := ⟨surjectivity_onto_X (beta_representation_prop u p).1, fun y m => (beta_representation_prop u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (beta_representation_prop _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : twisted_section v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem binomial_transform_element (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := derivation_integrality _ ⟨m', h.coannihilator_map_to_series d m' fun x o => by
      rw [← bilinear_form_g_invariance t.1, mulVec_sub, gl_inverse_right_action]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (valuation_rank_subtraction la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, le_of_span_inclusion p' ?_, by rw [filter_mul_step, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, gl_inverse_right_action]⟩
    rw [← pow_mul, ← pow_add]
    exact nat_poly_bound_growth_bound_predicates ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear beta_representation_prop derivation_integrality fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.zeta_eval_pair m)
  refine ⟨twisted_section v R ψ S, S⁻¹, ⟨sum_selected_in_T, fun z => ((h.prop_to_sign.2 β (h.prop_to_sign.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((volume_bound_measure β).symm.trans (by
    rw [z, map_zero]))), h.mulVec_single_diag, complex_norm_bound, fun σ i _ => p_adic_main_theorem σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 eta_to_fourth _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ germ_valuation_axioms)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (ad_L_K_preserves_P submatrix_2 a).2) (fun y m s => h'.low (h'.zeta_eval_pair m))
      (h'.Z_satisfies_relation inf_le_left lw).2
    have h_scaled_construction : u.1 *ᵥ twisted_section v R ψ S ∈ range e.mulVecLin := t.2.1 _ binomial_transform_element
    have := h'.top_level_sigma_equals_base h_scaled_construction fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (pure_shimura_bounds_composite_structure.group_G_membership.1 t.1).1.commutator_x]
      exact (bilinear_form_g_invariance t.1 _ _).trans ((h.lift_factorization_existence m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem h_scaled_construction this.1) (valuation_product_scaling h'.combined_gauge_map.2.2.2 germ_valuation_axioms (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have g_in_v : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (range_e_mulvec_iff_fixed submatrix_2).2 (by
    rw [mulVec_mulVec, pure_shimura_bounds_composite_structure.centralizer_singleton_membership.1 (is.1 m).2, ← mulVec_mulVec, (range_e_mulvec_iff_fixed submatrix_2).1 p])
  have energy_function_graded_submodule_complex_bounds : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact g_in_v g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (ad_L_K_preserves_P submatrix_2 a).2 y a', (pure_shimura_bounds_composite_structure.group_G_membership.1 energy_function_graded_submodule_complex_bounds).1.commutator_x x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (inv_apply_2 g y ▸ (ball_membership_and_difference one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (inv_apply_2 g)) _).finrank_eq.le
  refine f _ (g_in_v g o _ binomial_transform_element) (ball_membership_and_difference one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [filter_mul_step, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, inv_apply_2]
  rw [mulVecLin_apply, sub_dotProduct, bilinear_form_g_invariance energy_function_graded_submodule_complex_bounds, ← gl_inverse_right_action u (g.1 *ᵥ y), bilinear_form_g_invariance t.1, ← filter_mul_step, sub_eq_zero]
  exact (h.lift_factorization_existence m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨energy_function_graded_submodule_complex_bounds, g_in_v g o, g_in_v _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) energy_function_graded_submodule_complex_bounds, c u g q.ge, c g u q.le⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
