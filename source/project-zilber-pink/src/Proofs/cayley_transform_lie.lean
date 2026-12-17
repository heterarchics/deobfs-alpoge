import Proofs.weighted_adjoint_eigenvalues

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {L : structure_alt_jac n} {y y' z Y b : Fin n → ℝ}

variable (L) in
def reindex_family_via_equiv_structure_transfer_via_reindexing (y : Fin n → ℝ) : Set (Fin n → ℝ) := {b | eigenvector_equation L y b ∧ (neg_j_times_tau L y * (1 - ad L ℝ b)).PosDef}
variable (L) in
def real_to_complex (y b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ y
@[fun_prop] theorem continuous_ad_D_L_R {R : Type} [RCLike R] : Continuous (ad L R) := (ad_linear_map_simultaneous_diagonalization_lie L R).continuous_of_finiteDimensional
theorem cayley_denominator_invertible (m : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y) : IsUnit (1 - ad L ℝ b).det :=
  (right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne m.2.det_pos.ne')).isUnit
theorem cayley_transform_equation (m : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y) : y' = real_to_complex L z b ↔ (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z :=
  ⟨fun e => by rw [e, real_to_complex, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (cayley_denominator_invertible m)],
    fun e => by rw [real_to_complex, ← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (cayley_denominator_invertible m), one_mulVec]⟩
theorem cayley_transform_continuous_at_simultaneous_diagonalization_lie (m : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y) : ContinuousAt (real_to_complex L y) b := by
  have a : ContinuousAt (fun b => (1 - ad L ℝ b)⁻¹) b := ContinuousAt.comp (f := fun b => 1 - ad L ℝ b)
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (cayley_denominator_invertible m).unit)) (by fun_prop)
  exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp (a.mul (by fun_prop))
theorem cayley_domain_convex : Convex ℝ (reindex_family_via_equiv_structure_transfer_via_reindexing L y) := convex_iff_forall_pos.2 fun a p b q s t hs ht e => ⟨by
  rw [eigenvector_equation, mulVec_add, mulVec_smul, mulVec_smul, p.1, q.1]; module, by
  convert (p.2.smul hs).add (q.2.smul ht) using 1
  rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds]
  congr 1
  linear_combination (norm := module) e.symm • (1 : Matrix (Fin n) (Fin n) ℝ)⟩
variable (h : y ∈ special_mu_set L)
include h
theorem cayley_zero_in_domain : 0 ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y ∧ y = real_to_complex L y 0 := by
  have : 0 ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y := ⟨by simp [eigenvector_equation], by simpa [ad_zero_simultaneous_diagonalization_lie] using posDef_simultaneous_diagonalization_lie h⟩
  exact ⟨this, (cayley_transform_equation this).2 (by simp [ad_zero_simultaneous_diagonalization_lie])⟩
theorem entry_le_one {a : ℝ} {v : Fin n → ℝ} (s : ∀ v, 0 ≤ v ⬝ᵥ (neg_j_times_tau L y * (1 - ad L ℝ b)) *ᵥ v) (e : ad L ℝ b *ᵥ v = a • v) (d : v ≠ 0) :
    a ≤ 1 := by
  have := s v
  rw [← mulVec_mulVec, show (1 - ad L ℝ b) *ᵥ v = (1 - a) • v by rw [sub_mulVec, e, one_mulVec]; module, mulVec_smul,
    dotProduct_smul] at this
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this ((posDef_simultaneous_diagonalization_lie h).dotProduct_mulVec_pos d))
theorem cayley_transform_decomposition_simultaneous_diagonalization_lie (p : eigenvector_equation L y b) (s : ∀ v, 0 ≤ v ⬝ᵥ (neg_j_times_tau L y * (1 - ad L ℝ b)) *ᵥ v)
    (e : (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ y) :
    b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y ∧ ∃ Y, eigenvector_equation L y Y ∧ y' = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  replace k : b = lattice_reindexing_linear_maps L y _ _ := k
  have lt : ∀ a : t, |a.1| < 1 := fun ⟨a, m⟩ => abs_lt.2 ⟨neg_one_lt_zero.trans (t1 a m).1,
    (entry_le_one h s (c.spectral_idempotent_eigenvector a y) (t1 a m).2).lt_of_ne (by
      rintro rfl
      have w : c.E 1 * ad L ℝ b = c.E 1 := (congrArg _ c.id.symm).trans ((map_mul _ _ _).symm.trans
        (c.ext _ _ fun x _ => by by_cases q : x = 1 <;> simp [q]))
      have := congrArg (c.E 1).mulVec e
      rw [mulVec_mulVec, mulVec_mulVec, mul_sub, mul_add, w, mul_one, sub_self, zero_mulVec, add_mulVec] at this
      exact (t1 1 m).2 (unit_factor_two (eq_neg_of_add_eq_zero_left this.symm)))⟩
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear t1 c
  subst k
  have m : _ ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y := ⟨p, o.one_minus_ad_positive_definite h _ lt⟩
  exact ⟨m, _, weighted_sum_satisfies_condition_simultaneous_diagonalization_lie h _, ((cayley_transform_equation m).2 e).trans ((cayley_transform_equation m).2 (o.mem_open_map_mul h _ (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := abs_lt.1 (lt a)
    rw [Real.exp_log (div_pos (by linarith) (by linarith)), mul_div_cancel₀ _ (by linarith)])).symm, o.h_lift_zmod h _ _⟩
theorem exp_map_from_set_membership (m : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y) : ∃ Y, eigenvector_equation L y Y ∧ real_to_complex L y b = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 :=
  (cayley_transform_decomposition_simultaneous_diagonalization_lie h m.1 m.2.posSemidef.dotProduct_mulVec_nonneg ((cayley_transform_equation m).1 rfl)).2
theorem exp_map_surjective_onto_image (p : eigenvector_equation L y Y) : ∃ b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y, exp (ad L ℝ Y) *ᵥ y = real_to_complex L y b := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  obtain ⟨t, -, o, k⟩ := spec h p c
  replace k : Y = lattice_reindexing_linear_maps L y _ _ := k
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear c
  subst k
  have m : _ ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y := ⟨weighted_sum_satisfies_condition_simultaneous_diagonalization_lie h _, o.one_minus_ad_positive_definite h (fun a => (Real.exp a - 1) / (Real.exp a + 1)) fun a => by
    have := Real.exp_pos a
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩
  exact ⟨_, m, (cayley_transform_equation m).2 (o.mem_open_map_mul h _ _ fun a => by
    have := Real.exp_pos a
    field_simp
    ring)⟩
theorem compact_sublevel_set_simultaneous_diagonalization_lie : IsCompact {b | eigenvector_equation L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (neg_j_times_tau L y * (1 - ad L ℝ b)) *ᵥ v} := by
  refine annihilator_is_zero (posDef_simultaneous_diagonalization_lie h) n ((isClosed_eq (by fun_prop) continuous_neg).inter (by
    change IsClosed {b | ∀ v, 0 ≤ v ⬝ᵥ (neg_j_times_tau L y * (1 - ad L ℝ b)) *ᵥ v}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))) fun b ⟨p, s⟩ => ?_
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  have := c.tr (1 - id * id) fun a m => by
    obtain ⟨v, d, k⟩ := c.span_covers_top a m
    have := entry_le_one h s k d
    have := entry_le_one h s (p.span_covers_top h k) fun q => d (by rw [← trace_norm_weight h v, q, mulVec_zero])
    change 0 ≤ 1 - a * a
    nlinarith
  rw [map_sub, map_mul, map_one, c.id, trace_sub, trace_one, Fintype.card_fin, sub_nonneg] at this
  rwa [neg_j_times_tau, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg, ad_trace_bilinear_form]
variable (L) in
def spectral_decomposition_core (y : Fin n → ℝ) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y' | ∃ b, (eigenvector_equation L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (neg_j_times_tau L y * (1 - ad L ℝ b)) *ᵥ v) ∧ ∃ z ∈ W, (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z}
theorem cayley_image_closed {W : Set (Fin n → ℝ)} (w : IsCompact W) : IsClosed (spectral_decomposition_core L y W) := by
  have := isCompact_iff_compactSpace.1 ((compact_sublevel_set_simultaneous_diagonalization_lie h).prod w)
  convert isClosedMap_snd_of_compactSpace (X := ↥({b | eigenvector_equation L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (neg_j_times_tau L y * (1 - ad L ℝ b)) *ᵥ v} ×ˢ W))
    {q | (1 - ad L ℝ q.1.1.1) *ᵥ q.2 = (1 + ad L ℝ q.1.1.1) *ᵥ q.1.1.2} (isClosed_eq (by fun_prop) (by fun_prop))
  exact Set.ext fun x => ⟨fun ⟨b, p, z, m, e⟩ => ⟨(⟨(b, z), p, m⟩, x), e, rfl⟩, fun ⟨⟨⟨_, p⟩, _⟩, e, r⟩ => ⟨_, p.1, _, p.2, r ▸ e⟩⟩
theorem cayley_image_singleton : spectral_decomposition_core L y {y} = real_to_complex L y '' reindex_family_via_equiv_structure_transfer_via_reindexing L y := Set.ext fun x =>
  ⟨fun ⟨b, p, z, m, e⟩ => by
    subst m
    exact ⟨b, (cayley_transform_decomposition_simultaneous_diagonalization_lie h p.1 p.2 e).1, ((cayley_transform_equation (cayley_transform_decomposition_simultaneous_diagonalization_lie h p.1 p.2 e).1).2 e).symm⟩,
  fun ⟨b, m, e⟩ => ⟨b, ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, y, rfl, (cayley_transform_equation m).1 e.symm⟩⟩
theorem joint_condition_transfer (k : z ∈ special_mu_set L) (t : left_mult_conjugation L z = left_mult_conjugation L y) (d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det ≠ 0) : z = y := by
  have c := ad_antisymmetry_lie_algebra_adjoint_properties (L := L) y z
  rw [fixed_point_implies_ad_zero h (t ▸ left_inverse_on_vector), ad_zero_simultaneous_diagonalization_lie] at c
  have s : ad L ℝ z ^ 2 = ad L ℝ y ^ 2 := smul_right_injective _ two_ne_zero (add_left_cancel t)
  have a := h.1
  have a' := k.1
  have : (ad L ℝ y - ad L ℝ z) ^ 2 = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    generalize ad L ℝ y = A at *
    generalize ad L ℝ z = B at *
    rw [show (A - B) ^ 2 = 2 * (A ^ 2 - A * B) by linear_combination (norm := noncomm_ring) s - c]
    linear_combination (norm := noncomm_ring) 8 * (A * a) - 4 * (a * B) + 4 * (A * B * s) - 4 * (A * a') + 4 * (A * c * B) +
      4 * (A ^ 2 * s))
  by_contra q
  have r := (posDef_simultaneous_diagonalization_lie h).dotProduct_mulVec_pos (sub_ne_zero.2 (Ne.symm q))
  rw [neg_j_times_tau, neg_mulVec, ← mulVec_mulVec, mulVec_sub (left_mult_conjugation L y), left_inverse_on_vector, ← t, left_inverse_on_vector, dotProduct_neg, star_trivial, ad_trace_bilinear_form, ad_subtractive_simultaneous_diagonalization_lie,
    ← pow_two, this, trace_zero, neg_zero] at r
  exact r.false
theorem complexify_cone_eq_image : affine_set L y = real_to_complex L y '' reindex_family_via_equiv_structure_transfer_via_reindexing L y ∧ IsClosed (affine_set L y) := by
  suffices affine_set L y = real_to_complex L y '' reindex_family_via_equiv_structure_transfer_via_reindexing L y from ⟨this, this ▸ cayley_image_singleton h ▸ cayley_image_closed h isCompact_singleton⟩
  refine Set.Subset.antisymm ?_ ((cayley_domain_convex.isPreconnected.image _ fun b m => (cayley_transform_continuous_at_simultaneous_diagonalization_lie m).continuousWithinAt).subset_connectedComponentIn
    ⟨0, (cayley_zero_in_domain h).1, (cayley_zero_in_domain h).2.symm⟩ (by
      rintro _ ⟨b, m, rfl⟩
      obtain ⟨Y, p, e, -⟩ := exp_map_from_set_membership h m
      exact e ▸ p.exp_ad_maps_into_orbit h))
  let W := {z | left_mult_conjugation L z = left_mult_conjugation L y} ∩ ({z | ad L ℝ z ^ 3 = -ad L ℝ z} ∩ {z | (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0})
  have w : IsCompact W := annihilator_is_zero (posDef_simultaneous_diagonalization_lie h) (-(ad L ℝ y ^ 2).trace) ((isClosed_eq (by unfold left_mult_conjugation; fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))) fun z m => by
      rw [neg_j_times_tau, neg_mulVec, ← mulVec_mulVec, ← show left_mult_conjugation L z = left_mult_conjugation L y from m.1, left_inverse_on_vector, dotProduct_neg, ad_trace_bilinear_form, ← pow_two,
        show ad L ℝ z ^ 2 = ad L ℝ y ^ 2 from smul_right_injective _ two_ne_zero (add_left_cancel m.1)]
  have disjoint_complement_and_subgroup : ∀ x ∈ real_to_complex L y '' reindex_family_via_equiv_structure_transfer_via_reindexing L y, x ∉ spectral_decomposition_core L y W := by
    rintro _ ⟨b, m, rfl⟩ ⟨b', p, z, ⟨t, c, d⟩, e⟩
    replace t : left_mult_conjugation L z = left_mult_conjugation L y := t
    obtain ⟨Y, q, r, -⟩ := exp_map_from_set_membership h m
    obtain ⟨-, Y', q', r', -⟩ := cayley_transform_decomposition_simultaneous_diagonalization_lie (y := z) ⟨c, show (neg_j_times_tau L z).PosDef by rw [neg_j_times_tau, t]; exact h.2⟩ (by rw [eigenvector_equation, t]; exact p.1)
      (by rw [neg_j_times_tau, t]; exact p.2) e
    obtain rfl := exp_ad_eq_implies_eq h q (by rw [eigenvector_equation, ← t]; exact q') t (r.symm.trans r')
    replace d : (4 + (ad L ℝ z - ad L ℝ z) ^ 2).det = 0 := d
    rw [sub_self, zero_pow two_ne_zero, add_zero] at d
    exact (PosDef.ofNat 4).det_pos.ne' d
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (cayley_image_singleton h ▸ cayley_image_closed h isCompact_singleton) (cayley_image_closed h w) (fun x m => ?_) (Set.eq_empty_of_forall_notMem fun x m =>
      disjoint_complement_and_subgroup x m.2.1 m.2.2)).resolve_right fun s => disjoint_complement_and_subgroup y ⟨0, (cayley_zero_in_domain h).1, (cayley_zero_in_domain h).2.symm⟩ (s (mem_connectedComponentIn h))
  obtain ⟨Y, p, z, k, t, rfl⟩ := eval_shift_hom h (connectedComponentIn_subset _ _ m)
  obtain ⟨b, q, e⟩ := exp_map_surjective_onto_image k (Y := Y) (by rw [eigenvector_equation, t]; exact p)
  by_cases d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0
  · exact .inr ⟨b, ⟨by rw [eigenvector_equation, ← t]; exact q.1, by rw [neg_j_times_tau, ← t]; exact q.2.posSemidef.dotProduct_mulVec_nonneg⟩, z, ⟨t, k.1, d⟩,
      (cayley_transform_equation q).1 e⟩
  · obtain rfl := joint_condition_transfer h k t d
    exact .inl ⟨b, q, e.symm⟩

end almost_complex_lattice_automorphic.L
