import Proofs.gl_action_weight_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
open Matrix Finset basis_good_condition nat_le_mul_class
open L (parabolic_automorphism_structure ad_antisymmetric_simultaneous_diagonalization_lie ad_antisymmetry_lie_algebra_adjoint_properties ad_negation_simultaneous_diagonalization_lie ad_smul_linear_bilinear_symplectic_bounds dot_product_symmetry ad_skew_orthogonality)

theorem val_power_bound {ι : Type} [Fintype ι] (x : ι → ℝ) {s : ℝ} (h : 1 ≤ s) :
    ∃ k ≤ Fintype.card ι, ∀ i, s ^ 3 ^ k < x i → (s ^ 3 ^ k) ^ 3 ≤ x i := by
  by_contra! w
  choose f a b using fun k : Fin (Fintype.card ι + 1) => w k k.is_le
  have : ∀ k k', k < k' → f k ≠ f k' := fun k k' l e => ((b k).trans_le ((pow_mul s _ 3).ge.trans
    (pow_le_pow_right₀ h (Nat.pow_le_pow_right three_pos (show k + 1 ≤ k'.1 from l))))).not_gt (e ▸ a k')
  simpa using Fintype.card_le_of_injective f fun k k' e => le_antisymm (not_lt.1 fun l => this _ _ l e.symm)
    (not_lt.1 fun l => this _ _ l e)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K} {T W : Submodule K (vec_2 n K)} {R : weight_space_structure L T} {e p : sq_matrix n K}
  {s x y : vec_2 n K} {k β δ : Fin R.m} {r t : ℝ} {g : GL (Fin n) K}
def trace_JAJA (v : Val K) (y : vec_2 n K) : ℝ := ⨆ i, v.ν (y i)
theorem sup_valuation_norm_nonneg : 0 ≤ trace_JAJA v y := Real.iSup_nonneg fun _ => v.ν.nonneg _
theorem sup_valuation_norm_attained : OpSubgroupStructure v (trace_JAJA v y) y := le_ciSup (f := fun i => v.ν (y i)) (Finite.bddAbove_range _)
theorem bounded_by_G_intro (h : OpSubgroupStructure v r y) (p : 0 ≤ r) : trace_JAJA v y ≤ r := Real.iSup_le h p
theorem sup_valuation_norm_smul (c : K) : trace_JAJA v (c • y) = v.ν c * trace_JAJA v y := by
  simp only [trace_JAJA, Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (v.ν.nonneg c)]
theorem sup_valuation_norm_pos (h : y ≠ 0) : 0 < trace_JAJA v y := let ⟨i, o⟩ := Function.ne_iff.1 h; (v.ν.pos o).trans_le (sup_valuation_norm_attained i)
theorem sup_valuation_norm_submultiplicative : trace_JAJA v (ad L K x *ᵥ y) ≤ trace_JAJA v x * trace_JAJA v y := bounded_by_G_intro (lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring (fun i j => by
  rw [ad, Matrix.sum_apply]
  exact sum_bounded_by _ sup_valuation_norm_nonneg fun k _ => (map_mul v.ν _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _)
    (valuation_filtration_and_conjugate_bounds.integer_matrix_valuation_rank_one (L.c k) i j)).trans (sup_valuation_norm_attained k))) sup_valuation_norm_attained sup_valuation_norm_nonneg sup_valuation_norm_nonneg) (mul_nonneg sup_valuation_norm_nonneg sup_valuation_norm_nonneg)
theorem sup_valuation_product (h : ∀ j k, v.ν (x j) * v.ν (y k) ≤ r) (p : 0 ≤ r) : trace_JAJA v x * trace_JAJA v y ≤ r := by
  rw [trace_JAJA, Real.iSup_mul_of_nonneg sup_valuation_norm_nonneg]
  exact Real.iSup_le (fun j => by rw [trace_JAJA, Real.mul_iSup_of_nonneg (v.ν.nonneg _)]; exact Real.iSup_le (h j) p) p
theorem monotone_nat_index (m : s ∈ T) (k : Fin R.m) : v.ν (R.α k s) ≤ trace_JAJA v s := le_of_mul_le_mul_right (by
  rw [← sup_valuation_norm_smul, ← ((R.span_covers_top s m).2 k).1]; exact sup_valuation_norm_submultiplicative) (sup_valuation_norm_pos (R.existence_of_commuting_projection k).1)
theorem valuation_sum_of_members {ι : Type} (S : Finset ι) {f : ι → vec_2 n K} (p : 0 ≤ r) (h : ∀ i ∈ S, OpSubgroupStructure v r (f i)) : OpSubgroupStructure v r (∑ i ∈ S, f i) :=
  fun j => by rw [Finset.sum_apply]; exact sum_bounded_by _ p fun i m => h i m j
theorem valuation_product_scaling (b : ∀ k, lifting_condition_integrality_embedding_bounded v r (R.π k)) (p : 1 ≤ r) (q : 0 ≤ t) (h : OpSubgroupStructure v t y) : OpSubgroupStructure v (r * t) (y - ∑ k, R.π k *ᵥ y) :=
  valuation_rank_subtraction (mem_filter_decreasing h (le_mul_of_one_le_left q p)) (valuation_sum_of_members _ (by positivity) fun k _ => (b k).fin_enum_to_poly_ring h (by positivity) q)
theorem bilinear_form_g_invariance (m : g ∈ G L K) (x y : vec_2 n K) : (g.1 *ᵥ x) ⬝ᵥ transpose_relation L K *ᵥ g.1 *ᵥ y = x ⬝ᵥ transpose_relation L K *ᵥ y := by
  rw [← vecMul_transpose g.1 x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (pure_shimura_bounds_composite_structure.group_G_membership.1 m).1.transpose_relation g.mul_inv]
def good_pair_structure_good_pair_approximation (W : Submodule K (vec_2 n K)) (p : sq_matrix n K) : Prop := (∀ y, p *ᵥ y ∈ W) ∧ ∀ y ∈ W, p *ᵥ y = y
theorem good_pair_structure_good_pair_approximation.matrix_conjugate (h : good_pair_structure_good_pair_approximation W p) (m : g ∈ good_element_with_ideal_power L W) (a : ∀ y ∈ W, ad L K x *ᵥ y ∈ W) :
    (ad L K (g.1 *ᵥ x) * p).trace = (ad L K x * p).trace := by
  have b : p * (g⁻¹.1 * p * g.1) = g⁻¹.1 * p * g.1 := eigenvector_separation fun y => by
    simp only [← mulVec_mulVec]; exact h.2 _ (m.2.2 _ (h.1 _))
  have c : g⁻¹.1 * p * g.1 * (ad L K x * p) = ad L K x * p := eigenvector_separation fun y => by
    simp only [← mulVec_mulVec]; rw [h.2 (g.1 *ᵥ _) (m.2.1 _ (a _ (h.1 y))), inv_apply_2]
  rw [(pure_shimura_bounds_composite_structure.group_G_membership.1 m.1).1.ad_linear_expansion g.mul_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, ← b, ← mul_assoc, trace_mul_comm, c]
theorem good_pair_structure_good_pair_approximation.commutator_x (h : good_pair_structure_good_pair_approximation W p) (a : ∀ w ∈ W, ad L K x *ᵥ w ∈ W) (b : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) :
    (ad L K (ad L K x *ᵥ y) * p).trace = 0 := by
  have c : ∀ x y, (∀ w ∈ W, ad L K y *ᵥ w ∈ W) → ad L K x * ad L K y * p = ad L K x * p * (ad L K y * p) := fun x y b =>
    eigenvector_separation fun w => by simp only [← mulVec_mulVec]; rw [h.2 _ (b _ (h.1 w))]
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mul, trace_sub, c x y b, c y x a, trace_mul_comm, sub_self]
variable [CharZero K]
theorem conditional_select (k : Fin R.m) (a b : vec_2 n K) : (R.π (R.star_pair_index k) *ᵥ a) ⬝ᵥ transpose_relation L K *ᵥ b = a ⬝ᵥ transpose_relation L K *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← transpose_projection_relation, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem filtration_index_bound_graded_factorization_step (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k) {i : ℤ} (a : y ∈ lo L s i) (o : R.π k *ᵥ y ≠ 0) : u k ≤ i :=
  not_lt.1 fun l => o (lo_le_of_wt_le (LinearMap.ker (R.π k).mulVecLin) (fun _ b _ c => pi_k_vanishes_on_other_weight_spaces R k m c fun z =>
    (b.trans_lt l).ne' (Int.cast_injective ((q k).symm.trans z))) a)
theorem ad_injective_via_dot_product (d : (transpose_relation L K).det ≠ 0) (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k)
    (a : ∀ x ∈ lo L s 0, x ⬝ᵥ transpose_relation L K *ᵥ y = 0) : y ∈ lo L s (-1) := by
  have z : ∀ w, (∀ x, x ⬝ᵥ transpose_relation L K *ᵥ w = 0) → w = 0 := fun w h => eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero_iff.1 fun x =>
    (dotProduct_comm _ _).trans (h x))
  refine lift_zero_mem R _ ((congrArg (· ∈ lo L s (-1)) (z _ fun x => ?_)).mpr (zero_mem _)) fun k o => wt_subset_lo (not_lt.1 fun l => o (z _ fun x => ?_)) (zero_w_in_G_zero R m (q k))
  · have := a _ (wt_subset_lo le_rfl (w_is_grade_zero R m (R.dec x).1))
    rwa [sub_dotProduct, sum_dotProduct, ← (Function.Involutive.bijective (involution_is_involutive_spectral_height_and_semilinear_maps R)).sum_comp, sum_congr rfl fun k _ => conditional_select k x y,
      ← dotProduct_sum, ← mulVec_sum, ← dotProduct_sub, ← mulVec_sub] at this
  · obtain ⟨c, w⟩ := pi_k_spanning R (R.star_pair_index k) x
    rw [← conditional_select, ← w]
    exact a _ (Submodule.smul_mem _ _ (wt_subset_lo (j := -u k) (by omega) (zero_w_in_G_zero R m (by rw [((R.span_covers_top s m).2 k).2, q, Int.cast_neg]))))
def ceil_t_pow (R : weight_space_structure L T) (k : Fin R.m) : K := R.z (R.star_pair_index k) ⬝ᵥ transpose_relation L K *ᵥ R.z k
omit [CharZero K] in
theorem derivation_vanishes_on_k0 (k : Fin R.m) (y : vec_2 n K) : R.c k ⬝ᵥ transpose_relation L K *ᵥ y = R.z (R.star_pair_index k) ⬝ᵥ transpose_relation L K *ᵥ ad L K y *ᵥ R.z k := by
  rw [weight_space_structure.c, ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, dotProduct_neg, neg_neg]
theorem coefficient_trace_formula (k : Fin R.m) (y : vec_2 n K) : R.c k ⬝ᵥ transpose_relation L K *ᵥ y = ceil_t_pow R k * (ad L K y * R.π k).trace := by
  have : ceil_t_pow R k • R.π k = vecMulVec (R.z k) (R.z (R.star_pair_index k) ᵥ* transpose_relation L K) := eigenvector_separation fun w => by
    obtain ⟨c, q⟩ := pi_k_spanning R k w
    rw [vecMulVec_mulVec, ← dotProduct_mulVec, ← (R.existence_of_commuting_projection (R.star_pair_index k)).2.1, conditional_select, smul_mulVec, ← q, mulVec_smul, dotProduct_smul, smul_smul,
      op_smul_eq_smul, smul_eq_mul, mul_comm, ceil_t_pow]
  rw [← smul_eq_mul, ← trace_smul, ← mul_smul_comm, this, mul_vecMulVec, trace_vecMulVec, dotProduct_comm (_ *ᵥ _),
    ← dotProduct_mulVec, derivation_vanishes_on_k0]
theorem coefficient_zero_on_inr (a : ∀ s ∈ T, R.α k s = 0) : False := two_ne_zero ((iterate_R_ge_two R k).symm.trans (a _ (c_k_in_T R k)))
theorem additivity_of_A_matrix (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) (j : Fin R.m) : R.A j δ = R.A j k + R.A j β :=
  Int.cast_injective (α := K) (by rw [Int.cast_add, ← combined_param, ← combined_param, ← combined_param, a _ (c_k_in_T R j)])
variable (h : good_element_structure_graded_factorization_step R e)
include h
theorem good_element_structure_graded_factorization_step.coeff_map_ideal_image (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) :
    (k = β ∧ R.A β k = 2) ∨ (k = R.star_pair_index β ∧ R.A β k = -2) ∨ (-1 ≤ R.A β k ∧ R.A β k ≤ 1 ∧ β ≠ k ∧ β ≠ R.star_pair_index k) := by
  obtain rfl | d := eq_or_ne k β
  · exact .inl ⟨rfl, (R.co k).2.1⟩
  obtain rfl | d' := eq_or_ne k (R.star_pair_index β)
  · exact .inr (.inl ⟨rfl, by rw [(matrix_entrywise_analytic_complex_structure_analytic_matrices β β).2, (R.co β).2.1]⟩)
  have := abs_le.1 ((h.star_pair_index β w).2.2 k d d')
  exact .inr (.inr ⟨this.1, this.2, d.symm, fun q => d' (by rw [q, involution_is_involutive_spectral_height_and_semilinear_maps])⟩)
theorem good_element_structure_graded_factorization_step.identity_map_ofReal (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : R.A β k = -1 := by
  have := additivity_of_A_matrix a β
  rw [(R.co β).2.1] at this
  obtain ⟨rfl, -⟩ | ⟨-, b⟩ | ⟨-, b, -⟩ := h.coeff_map_ideal_image w δ
  · exact (coefficient_zero_on_inr fun s m => right_eq_add.1 (a s m)).elim
  all_goals obtain ⟨-, c⟩ | ⟨rfl, c⟩ | ⟨c, -⟩ := h.coeff_map_ideal_image w k
  any_goals omega
  exact (coefficient_zero_on_inr fun s m => by rw [a s m, ((R.span_covers_top s m).2 β).2, neg_add_cancel]).elim
theorem good_element_structure_graded_factorization_step.ev_z_eval_one (w : e *ᵥ R.z β = R.z β) (a : 0 ≤ R.A β k) : ad L K (R.z β) *ᵥ R.z k = 0 := by_contra fun o => by
  obtain ⟨δ, d, -⟩ := h.up w o fun q => by rw [q, (matrix_entrywise_analytic_complex_structure_analytic_matrices β β).2, (R.co β).2.1] at a; omega
  have := h.identity_map_ofReal w d
  omega
theorem good_element_structure_graded_factorization_step.sl2_weight_integer (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : ∃ c : K,
    ad L K (R.z β) *ᵥ R.z k = c • R.z δ ∧ R.z k = c • ad L K (R.z (R.star_pair_index β)) *ᵥ R.z δ := by
  have b : ad L K (R.z (R.star_pair_index β)) *ᵥ ad L K (R.z β) *ᵥ R.z k = R.z k := by
    rw [b_jacobi_identity, h.ev_z_eval_one (k := k) (h.star_pair_index β w).1 (by rw [(matrix_entrywise_analytic_complex_structure_analytic_matrices β k).1, h.identity_map_ofReal w a]; norm_num), mulVec_zero, add_zero, ad_antisymmetric_simultaneous_diagonalization_lie (R.z _), ad_negation_simultaneous_diagonalization_lie, neg_mulVec,
      ((R.span_covers_top _ (R.co β).1).2 k).1, ((R.co β).2.2 k).1, h.identity_map_ofReal w a]
    simp
  have c : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = R.α δ s • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [b_jacobi_identity, ((R.span_covers_top s t).2 k).1, ((R.span_covers_top s t).2 β).1, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, a s t, add_smul, add_comm]
  have o : ad L K (R.z β) *ᵥ R.z k ≠ 0 := fun o => (R.existence_of_commuting_projection k).1 (by rw [← b, o, mulVec_zero])
  obtain t | ⟨j, l, t⟩ := index_map_apply R fun s t => ⟨_, c s t⟩
  · exact (coefficient_zero_on_inr fun s m => (smul_eq_zero.1 ((c s m).symm.trans ((R.span_covers_top s m).1 _ t))).resolve_right o).elim
  obtain rfl : j = δ := R.inj _ _ fun s m => smul_left_injective K o (show _ • _ = _ • _ by
    rw [← c s m, ← t, mulVec_smul, ((R.span_covers_top s m).2 j).1, smul_comm])
  exact ⟨l, t.symm, by rw [← mulVec_smul, t, b]⟩
theorem good_element_structure_graded_factorization_step.sym (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : R.A β k = R.A k β := by
  have := (h.mem_open_map_mul w (c_k_in_T R k) (combined_param R k)).symm.trans ((congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)).trans
    (h.mem_open_map_mul w' (c_k_in_T R β) (combined_param R β)))
  have m := (M_bounds w).1
  have m' := (M_bounds w').1
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨a, b, c, d⟩ := h.coeff_map_ideal_image w k
  · rfl
  · rw [(matrix_entrywise_analytic_complex_structure_analytic_matrices β β).1, (matrix_entrywise_analytic_complex_structure_analytic_matrices β β).2]
  obtain ⟨a', b'⟩ := abs_le.1 ((h.star_pair_index k w').2.2 β c d)
  generalize R.A β k = x at *
  generalize R.A k β = y at *
  interval_cases x <;> interval_cases y <;> omega
theorem good_element_structure_graded_factorization_step.ceil_t_pow (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : ceil_t_pow R β = ceil_t_pow R k :=
  h.exp_nilpotent_mem_group (structure_ambient_group_axioms.ceil_t_pow R · = structure_ambient_group_axioms.ceil_t_pow R k) w' rfl (fun β γ a b p q => h.ev_z_eval_one a (Eq.ge (by_contra fun o => p (Eq.trans (by
    have := dot_product_symmetry (L := L) (R.c β) (R.c γ)
    rw [derivation_vanishes_on_k0, derivation_vanishes_on_k0, ((R.span_covers_top _ (c_k_in_T R γ)).2 β).1, ((R.span_covers_top _ (c_k_in_T R β)).2 γ).1, combined_param, combined_param, h.sym b a] at this
    simp only [mulVec_smul, dotProduct_smul] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 o) this) q)))) w
theorem good_element_structure_graded_factorization_step.prop_to_sign {U : Finset (Fin R.m)} (u0 : ∀ k ∈ U, e *ᵥ R.z k = R.z k ∧ R.star_pair_index k ∉ U) (u1 : ∀ β k δ, e *ᵥ R.z β = R.z β →
    e *ᵥ R.z k = R.z k → (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) → β ∉ U → k ∉ U → δ ∉ U) (w : e *ᵥ R.z k = R.z k) :
    k ∈ U ↔ 0 < ∑ β ∈ U, R.A β k := by
  have a : ∀ k, e *ᵥ R.z k = R.z k → R.star_pair_index k ∉ U → 0 ≤ ∑ β ∈ U, R.A β k ∧ (k ∈ U → 0 < ∑ β ∈ U, R.A β k) := fun k w o => by
    choose σ a b using h.zeta_norm_bounds w
    have c : ∀ j, R.A k (σ j) = -R.A k j := fun j => Int.cast_injective (α := K) (by
      rw [← combined_param, a j _ (c_k_in_T R k), combined_param, iterate_R_ge_two]; push_cast; ring)
    have d : ∀ j, σ (σ j) = j := fun j => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
    have p : ∀ j ∈ U.filter (σ · ∉ U), 0 ≤ R.A k j := fun j m => not_lt.1 fun l => by
      obtain ⟨m, m'⟩ := mem_filter.1 m
      obtain ⟨-, q⟩ | ⟨rfl, -⟩ | ⟨q, -⟩ := h.coeff_map_ideal_image w j
      exacts [by omega, o m, u1 _ _ j (h.star_pair_index k w).1 (b j (u0 j m).1) (fun s t => by
        rw [a j s t, ((R.span_covers_top s t).2 k).2, show R.A k j = -1 by omega]; push_cast; ring) o m' m]
    rw [sum_congr rfl fun β m => h.sym (u0 β m).1 w, ← sum_filter_add_sum_filter_not U (σ · ∈ U), sum_involution (fun j _ => σ j)
      (fun j _ => by rw [c, add_neg_cancel]) (fun j _ o z => o (by have := c j; rw [z] at this; omega))
      (fun j m => by simpa only [mem_filter, d, and_comm] using m) fun j _ => d j, zero_add]
    refine ⟨sum_nonneg p, fun m => sum_pos' p ⟨k, mem_filter.2 ⟨m, ?_⟩, by rw [(R.co k).2.1]; norm_num⟩⟩
    rwa [R.inj (σ k) (R.star_pair_index k) fun s t => by rw [a k s t, ((R.span_covers_top s t).2 k).2, (R.co k).2.1]; push_cast; ring]
  refine ⟨fun m => (a k w (u0 k m).2).2 m, fun l => by_contra fun o => l.not_ge ?_⟩
  have := (a _ (h.star_pair_index k w).1 (by rwa [involution_is_involutive_spectral_height_and_semilinear_maps])).1
  rwa [sum_congr rfl fun β _ => (matrix_entrywise_analytic_complex_structure_analytic_matrices k β).2, sum_neg_distrib, neg_nonneg] at this
end almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
