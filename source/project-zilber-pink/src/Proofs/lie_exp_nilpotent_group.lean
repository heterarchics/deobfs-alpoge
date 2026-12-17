import Proofs.valuation_filtration_conjugation
import Proofs.matrix_ring_hom_map
import Proofs.valuation_ball_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.graded_operator_exponential_and_filtration
open Matrix Finset almost_complex_lattice_automorphic.L pure_shimura_bounds_composite_structure valuation_filtration_and_conjugate_bounds
section
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : vec_2 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
theorem weight_zero_below_threshold (d : bounded_representation_data L c x) (m : y ∈ wt L x k) (o : c < |k|) : y = 0 :=
  Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ad L K x).mulVecLin k) y m (d.ge.trans (iSup₂_le fun j a =>
    le_iSup₂_of_le (j : K) (fun e => o.not_ge ((Int.cast_injective (α := K) e : j = k) ▸ abs_le.2 a)) le_rfl) trivial)
theorem nonzero_weight_implies_nilpotent_ad (d : bounded_representation_data L c x) (m : y ∈ wt L x k) (o : k ≠ 0) : IsNilpotent (ad L K y) := ⟨2 * c + 1, c_vertex_element d fun i a z p => by
  have : ∀ j : ℕ, ad L K y ^ j *ᵥ z ∈ wt L x (j * k + i) := fun j => by
    induction j with
    | zero => simpa using p
    | succ j q => rw [pow_succ', ← mulVec_mulVec, show ((j + 1 : ℕ) : ℤ) * k + i = k + (j * k + i) by push_cast; ring]; exact ad_eigenspace_add m q
  rw [zero_mulVec]
  refine weight_zero_below_threshold d (this _) ?_
  push_cast
  rcases o.lt_or_gt with o | o
  · exact lt_abs.2 (Or.inr (by nlinarith [a.2]))
  · exact lt_abs.2 (Or.inl (by nlinarith [a.1]))⟩
theorem submodule_closure_under_ad_joint (e : root_system_parameters L y g) (W : Submodule K (vec_2 n K)) (s : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) (p : ad L K y *ᵥ ad L K y *ᵥ z ∈ W) :
    g.1 *ᵥ z - (z + ad L K y *ᵥ z) ∈ W := by
  obtain ⟨j, hj⟩ := e.1
  rw [e.2, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right j 2) hj), sum_range_succ', sum_range_succ']
  simp only [add_mulVec, sum_mulVec, smul_mulVec, zero_add, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, one_mulVec, add_assoc, add_comm z, add_sub_cancel_right]
  refine sum_mem fun i m => W.smul_of_tower_mem _ ?_
  clear m
  rw [pow_add, ← mulVec_mulVec]
  induction i with
  | zero => rwa [pow_zero, one_mulVec, pow_succ, pow_one, ← mulVec_mulVec]
  | succ i q => rw [pow_succ' _ i, ← mulVec_mulVec]; exact s _ q
theorem ad_squared_zero_identity (e : root_system_parameters L y g) (p : ad L K y *ᵥ ad L K y *ᵥ z = 0) : g.1 *ᵥ z = z + ad L K y *ᵥ z :=
  sub_eq_zero.1 (submodule_closure_under_ad_joint e ⊥ (fun w m => by rw [m]; exact mulVec_zero _) p)
theorem ad_zero_implies_group_membership (e : root_system_parameters L y g) (p : ad L K y *ᵥ z = 0) : g ∈ of_lb_and z := stabilizer_membership.2 (by rw [ad_squared_zero_identity e (by rw [p, mulVec_zero]), p, add_zero])
theorem ex_eq_ad_exp (e : root_system_parameters L y g) (e' : root_system_parameters L y g') : g = g' := Units.ext (e.2.trans e'.2.symm)
theorem exp_addition_formula (e : root_system_parameters L y g) (e' : root_system_parameters L y' g') (p : ad L K y *ᵥ y' = 0) : root_system_parameters L (y + y') (g * g') := by
  have : Commute (ad L K y) (ad L K y') := sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, p, ad_zero_simultaneous_diagonalization_lie])
  rw [root_system_parameters, ad_additive_adjoint_structure_constants, Units.val_mul, e.2, e'.2]
  exact ⟨this.isNilpotent_add e.1 e'.1, (IsNilpotent.exp_add_of_commute this e.1 e'.1).symm⟩
theorem exp_of_zero : root_system_parameters L (0 : vec_2 n K) 1 := by rw [root_system_parameters, ad_zero_simultaneous_diagonalization_lie]; exact ⟨.zero, IsNilpotent.exp_zero.symm⟩
theorem exp_maps_into_group (e : root_system_parameters L y g) : g ∈ G L K := exp_ad_mem_G e.1 e.2
theorem theta_proportionality (p : IsNilpotent (ad L K y)) : ∃ X : K → GL (Fin n) K, ∀ s, root_system_parameters L (s • y) (X s) ∧ ∀ s', (X s')⁻¹ * X s = X (s - s') := by
  have k : ∀ s : K, ∃ g, root_system_parameters L (s • y) g := fun s => have : IsNilpotent (ad L K (s • y)) := ad_smul_linear_bilinear_symplectic_bounds (L := L) s y ▸ p.smul s
    ⟨exp_ad_to_GL this, this, rfl⟩
  choose X hX using k
  refine ⟨X, fun s => ⟨hX s, fun s' => inv_mul_eq_of_eq_mul (ex_eq_ad_exp (hX s) ?_)⟩⟩
  have := exp_addition_formula (hX s') (hX (s - s')) (by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, ad_self_zero, smul_zero, smul_zero])
  rwa [← add_smul, add_sub_cancel] at this
omit [CharZero K]
theorem centralizer_commutes_adjoint (a : g ∈ G L K) (f : g ∈ of_lb_and h) : g.1 * ad L K h = ad L K h * g.1 := by rw [(group_G_membership.1 a).1, stabilizer_membership.1 f]
theorem weight_preservation_under_centralizer (p : 0 ≤ r) (a : g ∈ bounded_kernel_set L v r) (f : g ∈ of_lb_and h) : g ∈ peirce_condition L v h r' := by
  have k : ∀ g ∈ bounded_kernel_set L v r, g ∈ of_lb_and h → lifting_condition_integrality_embedding_bounded v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → OpSubgroupStructure v s x → ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧
      OpSubgroupStructure v (|r'| * s) (g.1 *ᵥ x - y) := fun g a f => have := ((group_membership_valuation_characterization p).1 a).2.1.1
    ⟨this, fun i x m s q u => ⟨_, intertwiner_preserves_lower_space (centralizer_commutes_adjoint a.1 f) m, one_mul s ▸ this.fin_enum_to_poly_ring u one_pos.le q, fun j => by simp; positivity⟩⟩
  exact ⟨k g a f, k _ (inv_mem a) (inv_mem f)⟩
theorem ball_subset_of_nonneg_radius (p : 0 ≤ r) (a : g ∈ bounded_kernel_set L v r) : g ∈ peirce_condition L v h r := by
  have k : ∀ g ∈ bounded_kernel_set L v r, lifting_condition_integrality_embedding_bounded v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → OpSubgroupStructure v s x → ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧
      OpSubgroupStructure v (|r| * s) (g.1 *ᵥ x - y) := fun g a => ⟨a.2.1.1, fun i x m s q u => ⟨x, m, u, by
    simpa only [sub_mulVec, one_mulVec] using lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring (A := g.1 - 1) a.2.1.2 u (abs_nonneg r) q⟩⟩
  exact ⟨k g a, k _ (inv_mem a)⟩
theorem ball_smul_mul_radius {ι : Type} {x : ι → K} {s : K} (a : v.ν s ≤ r) (p : OpSubgroupStructure v r' x) : OpSubgroupStructure v (r * r') (s • x) := fun j =>
  (map_mul _ _ _).trans_le (mul_le_mul a (p j) (v.ν.nonneg _) ((v.ν.nonneg _).trans a))
theorem ball_mono_radius {ι : Type} {x : ι → K} (p : OpSubgroupStructure v r x) (l : r ≤ r') : OpSubgroupStructure v r' x := fun j => (p j).trans l
theorem ball_neg {ι : Type} {x : ι → K} (p : OpSubgroupStructure v r x) : OpSubgroupStructure v r (-x) := fun j => (v.ν.map_neg _).trans_le (p j)
theorem exists_scaled_unit_entry (v : Val K) (d : y ≠ 0) : ∃ (s : K) (j : Fin n), (s • y) j = 1 ∧ OpSubgroupStructure v 1 (s • y) := by
  obtain ⟨j₀, h₀⟩ := Function.ne_iff.1 d
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => v.ν (y j)) ⟨j₀, mem_univ _⟩
  have p := (v.ν.pos h₀).trans_le (hj j₀ (mem_univ _))
  exact ⟨(y j)⁻¹, j, inv_mul_cancel₀ (v.ν.pos_iff.1 p), fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact hj i (mem_univ _)⟩
theorem det_nonzero_under_condition (o : base_change_data L v c b) : (transpose_relation L K).det ≠ 0 := fun e => by simpa [e, not_le.2 one_pos] using o.2
end
theorem padic_norm_separation {l : ℕ} [Fact l.Prime] {a u p j j' : ℕ} (h : j < l ^ (a - u)) (h' : j' < l ^ (a - u)) (pu : p ≤ u)
    (d : ‖(j : ℚ_[l]) - j'‖ * l ^ a ≤ l ^ p) : j = j' := by
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt
  rcases le_total a u with o | o
  · rw [Nat.sub_eq_zero_of_le o, pow_zero] at h h'; omega
  have := (Padic.norm_int_le_pow_iff_dvd (p := l) (j - j') (a - u)).1 (by
    rw [Nat.cast_sub o, neg_sub, zpow_sub₀ (one_pos.trans l1).ne', zpow_natCast, zpow_natCast, le_div_iff₀ (by positivity)]
    push_cast
    exact d.trans (pow_le_pow_right₀ l1.le pu))
  have := Int.eq_zero_of_abs_lt_dvd this (by rw [← Nat.cast_pow, abs_lt]; omega)
  omega
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : degree_bound_transfer n l} (d : bounded_valuation_data L l c a β B δ w t)
  {y : vec_2 n ℚ_[l]}
theorem one_le_pow_2 (k : ℕ) : (1 : ℝ) ≤ l ^ k := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
theorem pow_le_pow_of_le_graded_operator_exponential_and_filtration {j k : ℕ} (h : j ≤ k) : (l : ℝ) ^ j ≤ l ^ k := pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) h
theorem inv_pow_anti_mono {j k : ℕ} (h : j ≤ k) : ((l : ℝ) ^ k)⁻¹ ≤ ((l : ℝ) ^ j)⁻¹ := inv_anti₀ (one_pos.trans_le (one_le_pow_2 j)) (pow_le_pow_of_le_graded_operator_exponential_and_filtration h)
theorem coordinate_cell (k : ℤ) : (p_adic_val l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := Padic.norm_p_zpow k
include d in
theorem degree_triple {k : ℕ} (h : k ≤ 3) (j : ℕ) (m : j ∣ k.factorial) : ((l : ℝ) ^ β)⁻¹ ≤ ‖(j : ℚ_[l])‖ := by
  obtain ⟨i, e⟩ := m
  have := (factorial_valuation_bound _ L d.ok.1).2 k (by have := d.ok.1.1; omega)
  rw [e, Nat.cast_mul, map_mul] at this
  exact (inv_le_iff_one_le_mul₀' (one_pos.trans_le (one_le_pow_2 β))).2 (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ((p_adic_val l).ν.nonneg _) (nat_valuation_le_one_weight_decomposition_proximity_2 _ i)) (by positivity)))
include d in
theorem unit_shift_lemma {k : ℕ} (h : β ≤ k) : bounded_kernel_set L (p_adic_val l) (l ^ k)⁻¹ ≤ base_case_prop L l := filtration_monotone_in_rank (by positivity) ((inv_pow_anti_mono h).trans (degree_triple d le_rfl 3 ⟨2, rfl⟩))
theorem eigenvalue_membership_conditions (e : root_system_parameters L y g) (m : d.e *ᵥ y = y) : g ∈ monotone_sub {d.e, w.1} ∧ g ∈ of_lb_and (d.x - d.e *ᵥ d.x) ∧ g ∈ of_lb_and d.h' ∧
    (y ∈ wt L d.h 0 → g ∈ of_lb_and d.h ∧ g ∈ monotone_sub {δ.1, w.1}) := by
  have k : ad L _ y * (1 - d.e₁) = 0 := by
    rw [mul_sub, ← d.cut.1, ← ad_mulVec_eq_mul_ad d.cut.1, ← m, mulVec_mulVec, d.cut.2.2.1, mul_one, sub_self]
  have matrix_to_complex : w.1 * g.1 = g.1 * w.1 := e.2 ▸ commute_nilpotent_exp e.1 (centralizer_commutes_adjoint d.ww.1 (stabilizer_membership.2 (by rw [← m, mulVec_mulVec, d.ww.2.1])))
  refine ⟨mem_center_iff_commutes.2 (by rintro _ (rfl | rfl); exacts [e.2 ▸ commute_nilpotent_exp e.1 (d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 y m).1.symm, matrix_to_complex]), ad_zero_implies_group_membership e (by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← m, mulVec_mulVec, d.ty.1.mem.2.2.2.1, zero_mulVec, neg_zero]), ad_zero_implies_group_membership e (by
      simpa only [← mulVec_mulVec, sub_mulVec, one_mulVec, d.cut.2.2.2.2, sub_zero, zero_mulVec] using congrArg (· *ᵥ d.h') k),
    fun p => ?_⟩
  have f := ad_zero_implies_group_membership e (z := d.h) (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, weight_space_iff_ad_eigenvalue.1 p, Int.cast_zero, zero_smul, neg_zero])
  exact ⟨f, mem_center_iff_commutes.2 (by
    rintro _ (rfl | rfl)
    exacts [centralizer_singleton_membership.1 ((d.ww.2.2 g (exp_maps_into_group e)).1 (eigenvector_separation fun z => (mulVec_mulVec _ _ _).symm.trans
      (stabilizer_membership.1 (ad_zero_implies_group_membership e (by rw [mulVec_mulVec, k, zero_mulVec])))) f), matrix_to_complex])⟩
theorem galois_elem_in_meet (a : g ∈ G L ℚ_[l]) (m : g ∈ monotone_sub {δ.1, w.1}) : g ∈ of_lb_and d.h ⊓ of_lb_and d.h' :=
  (d.ww.2.2 g a).2.1 (centralizer_singleton_membership.2 (mem_center_iff_commutes.1 m _ (Or.inl rfl)))
theorem t0_action_on_weight {i : ℤ} (m : y ∈ wt L d.x i) : d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-(a * i)) • y := by
  rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)), ← mulVec_smul,
    ← d.tt.2.2 i y m, mulVec_mulVec, Units.inv_mul, one_mulVec]
theorem idempotent_commutes_with_ad : d.e * ad L _ d.x = ad L _ d.x * d.e := by
  have k := d.ty.1.mem.2.2.2.1
  have : d.e * ad L _ (d.x - d.e *ᵥ d.x) = 0 := (isUnit_iff_isUnit_det _ |>.2 (det_nonzero_under_condition d.ok.1).isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.1, mul_assoc, ← neg_eq_zero, ← mul_neg, ← ad_transpose_anti_commute, ← mul_assoc, ← transpose_mul, k,
      transpose_zero, zero_mul])
  rw [ad_subtractive_simultaneous_diagonalization_lie, mul_sub, sub_eq_zero] at this
  rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mul, sub_eq_zero] at k
  rw [this, k, (d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 _ (by rw [mulVec_mulVec, d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.1])).1]
theorem existence_of_partition_of_unity_graded_operator_exponential_and_filtration (diag_weight_shift : axiom_set_for_main_theorem) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
    (d : bounded_valuation_data L l c a β B δ w t), ∃ π : ℤ → sq_matrix n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, diag_weight_shift⟩ := diag_weight_shift c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.level_c_preservation.2.1
  choose π p1 p2 two_pow_le_ack_three using fun k => diag_weight_shift _ L _ _ _ d.ok.1 d.x (bounded_weight_widen z (by have := d.ok.1.1; omega)) (d.extract_witness_from_existential_bounded_field_degree_framework.1 _ (by simp)) {k}
  refine ⟨π, c_vertex_element z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨weight_space_determination_of_homomorphism z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (idempotent_commutes_with_ad d)).eq, ← mulVec_mulVec, m],
    fun i => intertwiner_preserves_weight_space (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← ad_antisymmetry_lie_algebra_adjoint_properties, weight_space_iff_ad_eigenvalue.1 d.ty.1.level_c_preservation.2.2.1, Int.cast_zero, zero_smul, ad_zero_simultaneous_diagonalization_lie]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (two_pow_le_ack_three k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (two_pow_le_ack_three i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(two_pow_le_ack_three k j y q).1 o, ← o]
    · rw [(two_pow_le_ack_three k j y q).2 o]; exact zero_mem _
theorem conjugation_and_level_bound (surjectivity_onto_X : unipotent_surjection_statement) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {β : ℕ}, base_change_data L (p_adic_val l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], root_system_parameters L y g → root_system_parameters L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), root_system_parameters L y g → OpSubgroupStructure (p_adic_val l) (l ^ (C * β + j))⁻¹ y → g ∈ bounded_kernel_set L (p_adic_val l) (l ^ j)⁻¹ := by
  obtain ⟨C, surjectivity_onto_X⟩ := surjectivity_onto_X c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (surjectivity_onto_X _ L _ _ _ o).2.1 y g k⁻¹ e (group_G_membership.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, root_system_parameters L y g → OpSubgroupStructure (p_adic_val l) (l ^ (C * β + j))⁻¹ y → root_system_parameters L (-y) g⁻¹ ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ j)⁻¹ (g.1 - 1) ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (surjectivity_onto_X _ L _ _ _ o).2.2 y e.1
      obtain rfl := ex_eq_ad_exp e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (one_le_pow_2 _)).trans (one_le_pow_2 β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (one_le_pow_2 _)).ne'] at this
      exact ⟨a, this, by simpa using (valuation_rank_monotone this (inv_le_one_of_one_le₀ (one_le_pow_2 j))).add identity_matrix_degree_zero⟩
  exact (group_membership_valuation_characterization (by positivity)).2 ⟨exp_maps_into_group e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (ball_neg p)).2.2⟩, (k y g e p).2.1⟩

end almost_complex_lattice_automorphic.weight_decomposition_proximity.graded_operator_exponential_and_filtration
