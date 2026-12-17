import Proofs.adjoint_trace_form
import Proofs.simultaneous_diagonalization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Finset
variable {n : ℕ} {L : structure_alt_jac n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (L) in
def neg_j_times_tau (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(kernel_span_preserved L ℝ * left_mult_conjugation L y)
variable (L) in
def eigenvector_equation (y H : Fin n → ℝ) : Prop := left_mult_conjugation L y *ᵥ H = -H
theorem ad_mul_eigenvalue_sum (a : ad L ℝ H *ᵥ u = m • u) (c : ad L ℝ H *ᵥ v = μ • v) :
    ad L ℝ H *ᵥ ad L ℝ u *ᵥ v = (m + μ) • ad L ℝ u *ᵥ v := by rw [to_matrix, a, c, ad_smul_rational_to_real_matrix_lie_algebra, smul_mulVec, mulVec_smul, add_smul]
theorem pair_of_fin2 {M : Type} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
theorem anti_commutation_iff : eigenvector_equation L y H ↔ ad L ℝ y *ᵥ ad L ℝ y *ᵥ H = -H := by
  rw [eigenvector_equation, left_mult_conjugation, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec]
  exact ⟨fun h => by linear_combination (norm := module) (2 : ℝ)⁻¹ • h, fun h => by rw [h]; module⟩
variable (h : y ∈ matrix_factorization_consequence L)
include h
theorem posDef_simultaneous_diagonalization_lie : (neg_j_times_tau L y).PosDef := h.2
theorem tower_monotonicity_hilbert_irreducibility_nullstellensatz (v : Fin n → ℝ) : left_mult_conjugation L y *ᵥ left_mult_conjugation L y *ᵥ v = v := by rw [mulVec_mulVec, left_mult_involution h.1, one_mulVec]
theorem commutes_simultaneous_diagonalization_lie : (left_mult_conjugation L y)ᵀ * kernel_span_preserved L ℝ = kernel_span_preserved L ℝ * left_mult_conjugation L y := by
  linear_combination (norm := noncomm_ring) (left_mult_matrix_is_invertible h.1).kernel_span_preserved (left_mult_involution h.1) * left_mult_conjugation L y - (left_mult_conjugation L y)ᵀ * kernel_span_preserved L ℝ * left_mult_involution h.1
theorem fixed_point_implies_ad_zero (e : left_mult_conjugation L y *ᵥ w = w) : ad L ℝ y *ᵥ w = 0 := pair_of_fin2 (by rw [← neg_mulVec, ← ad_left_anticommutes_left_mult h.1, ← mulVec_mulVec, e])
theorem ad_y_in_range (w : Fin n → ℝ) : eigenvector_equation L y (ad L ℝ y *ᵥ w) := by rw [eigenvector_equation, mulVec_mulVec, left_mult_anticommutes_ad_left h.1, neg_mulVec]
theorem eigenvector_equation.P_monotone_decreasing (p : eigenvector_equation L y H) : left_mult_conjugation L y * ad L ℝ H = -(ad L ℝ H * left_mult_conjugation L y) := by rw [left_mult_matrix_is_invertible h.1, p, ad_negation_simultaneous_diagonalization_lie, neg_mul]
theorem eigenvector_equation.sym (p : eigenvector_equation L y H) : (ad L ℝ H)ᵀ * neg_j_times_tau L y = neg_j_times_tau L y * ad L ℝ H := by
  rw [neg_j_times_tau]
  linear_combination (norm := noncomm_ring) kernel_span_preserved L ℝ * p.P_monotone_decreasing h - ad_transpose_anti_commute (L := L) H * left_mult_conjugation L y
theorem eigenvector_equation.eigenvector_derivation (p : eigenvector_equation L y H) (e : ad L ℝ H *ᵥ v = m • v) : ad L ℝ H *ᵥ left_mult_conjugation L y *ᵥ v = -m • left_mult_conjugation L y *ᵥ v := by
  rw [mulVec_mulVec, ← neg_eq_iff_eq_neg.2 (p.P_monotone_decreasing h), neg_mulVec, ← mulVec_mulVec, e, mulVec_smul, neg_smul]
theorem eigenvector_equation.le (p : eigenvector_equation L y H) (z : 0 ≤ μ) (k : y ∈ Submodule.span ℝ {w | ∃ a, -μ ≤ a ∧ ad L ℝ H *ᵥ w = a • w})
    (e : ad L ℝ H *ᵥ v = m • v) (o : v ≠ 0) : m ≤ μ := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  have W : ∀ t x, x ∈ Submodule.span ℝ {w | ∃ a, t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} →
      ad L ℝ y *ᵥ x ∈ Submodule.span ℝ {w | ∃ a, -μ + t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} := fun t x q =>
    ((Submodule.map₂_span_span ℝ (mulVecBilin ℝ ℝ ∘ₗ polar_linear_map L ℝ) _ _).le.trans (Submodule.span_mono (by
      rintro _ ⟨u, ⟨a, a1, a2⟩, w, ⟨a', box_power, box_scalar_multiple⟩, rfl⟩
      exact ⟨_, add_le_add a1 box_power, ad_mul_eigenvalue_sum a2 box_scalar_multiple⟩))) (Submodule.apply_mem_map₂ _ k q)
  by_contra g
  have q := (Submodule.span_le (p := LinearMap.ker (mulVecLin (c.E (-m))))).2
    (by rintro w ⟨a, a1, a2⟩; exact c.spectral_idempotent_kills_other_eigenvector a2 (by linarith : -m < a).ne') (W _ _ (W m v (Submodule.subset_span ⟨m, le_rfl, e⟩)))
  have r := c.spectral_idempotent_fixes_eigenvector (p.eigenvector_derivation h e)
  nth_rw 1 [left_mult_conjugation] at r
  rw [add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, show c.E (-m) *ᵥ _ = 0 from q,
    c.spectral_idempotent_kills_other_eigenvector e (by linarith : -m < m).ne', smul_zero, add_zero] at r
  exact o (by rw [← tower_monotonicity_hilbert_irreducibility_nullstellensatz h v, ← r, mulVec_zero])

omit h
variable (L) in
def approximation_from_matrix_structure_homogeneous_approximation_4 (y e : Fin n → ℝ) : Fin n → ℝ := (-2 : ℝ) • ad L ℝ e *ᵥ left_mult_conjugation L y *ᵥ e
variable (L) in
structure sl2_triple_structure_simultaneous_diagonalization_lie (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  double_commutator_map : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ left_mult_conjugation L y *ᵥ e j = 0)
  epsilon_index : ∀ i, ad L ℝ (y - ∑ j, (e j + left_mult_conjugation L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ left_mult_conjugation L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
theorem construct_H_satisfies_anti_commutation (e : Fin n → ℝ) : eigenvector_equation L y (approximation_from_matrix_structure_homogeneous_approximation_4 L y e) := by
  rw [eigenvector_equation, approximation_from_matrix_structure_homogeneous_approximation_4, mulVec_smul, (left_mult_matrix_is_invertible h.1).single_element, tower_monotonicity_hilbert_irreducibility_nullstellensatz h, ad_antisymmetric_simultaneous_diagonalization_lie, smul_neg]

theorem spec (p : eigenvector_equation L y H) (c : simultaneous_diagonalization_data (neg_j_times_tau L y) (ad L ℝ H)) : ∃ t : Finset ℝ, (∀ a ∈ t, 0 < a ∧ c.E a *ᵥ y ≠ 0) ∧
    sl2_triple_structure_simultaneous_diagonalization_lie L y (fun a : t => c.E a *ᵥ y) ∧ H = ∑ a : t, a.1 • approximation_from_matrix_structure_homogeneous_approximation_4 L y (c.E a *ᵥ y) := by
  classical
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : ℝ → Fin n → ℝ, ∀ a, c.E a *ᵥ y = J a := ⟨_, fun _ => rfl⟩
  simp only [left_kernel_of_one_minus_eps]
  have f1 : ∀ a, ad L ℝ H *ᵥ J a = a • J a := fun a => left_kernel_of_one_minus_eps a ▸ c.spectral_idempotent_eigenvector a y
  have f2 : ∀ a, left_mult_conjugation L y *ᵥ J a = J (-a) := fun a => by
    have := congrArg (· *ᵥ y) (c.iterated_power_tower_bounded_height_finiteness c (φ := Neg.neg) (fun _ _ _ e => p.eigenvector_derivation h e) fun x => if x = -a then 1 else 0)
    simp only [← mulVec_mulVec, left_inverse_on_vector, Function.comp_def, neg_inj] at this
    rw [← left_kernel_of_one_minus_eps, ← left_kernel_of_one_minus_eps]; exact this.symm
  have pair_four_eq_and : ∀ w β ν, ad L ℝ H *ᵥ w = β • w → c.E ν *ᵥ ad L ℝ w *ᵥ y = ad L ℝ w *ᵥ J (ν - β) := fun w β ν e => by
    have := congrArg (· *ᵥ y) (c.iterated_power_tower_bounded_height_finiteness c (φ := (β + ·)) (fun _ _ _ e' => ad_mul_eigenvalue_sum e e') fun x => if x = ν then 1 else 0)
    simp only [← mulVec_mulVec, Function.comp_def, ← eq_sub_iff_add_eq'] at this
    rw [← left_kernel_of_one_minus_eps]; exact this
  have pair_zero_eq_eq : ∀ a, a ∉ c.s → J a = 0 := fun a m => by rw [← left_kernel_of_one_minus_eps, c.spectral_idempotent_zero_outside_spectrum m, zero_mulVec]
  have g : ∀ a a', a + a' ≠ 0 → ad L ℝ (J a) *ᵥ J a' = 0 := fun a a' z => by
    obtain ⟨ν, rfl⟩ : ∃ ν, a' = ν - a := ⟨a + a', by ring⟩
    replace z : ν ≠ 0 := by simpa using z
    have k : ∀ i : ℕ, ad L ℝ (J a) *ᵥ J (ν - a) = ad L ℝ (J (a + i * ν)) *ᵥ J (ν - (a + i * ν)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have := congrArg (c.E ν *ᵥ ·) (fixed_point_implies_ad_zero h (w := J (a + i * ν) + J (-(a + i * ν))) (by rw [mulVec_add, f2, f2, neg_neg, add_comm]))
        simp only [ad_antisymmetric_simultaneous_diagonalization_lie y, ad_add_rational_to_real_matrix_lie_algebra, add_mulVec, mulVec_neg, mulVec_add, pair_four_eq_and _ _ _ (f1 _), mulVec_zero] at this
        rw [ih, show a + (i + 1 : ℕ) * ν = ν - -(a + i * ν) by push_cast; ring, sub_sub_cancel, ad_antisymmetric_simultaneous_diagonalization_lie (J (ν - _))]
        linear_combination (norm := module) -this
    obtain ⟨_, ⟨i, rfl⟩, m⟩ := (Set.infinite_range_of_injective (f := fun i : ℕ => a + i * ν) fun i j e =>
      Nat.cast_injective (mul_right_cancel₀ z (add_left_cancel e))).exists_notMem_finset c.s
    rw [k i, pair_zero_eq_eq _ m, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
  have pair_six_eq_bind : ∀ a, ad L ℝ (J a) *ᵥ y = ad L ℝ (J a) *ᵥ J (-a) := fun a => by
    rw [← c.spectral_decomposition_identity y, mulVec_sum]
    simp only [left_kernel_of_one_minus_eps]
    exact sum_eq_single _ (fun a' _ e => g _ _ fun z => e (eq_neg_of_add_eq_zero_right z)) fun m => by rw [pair_zero_eq_eq _ m, mulVec_zero]
  have G_property_7 : ∀ a, ad L ℝ y *ᵥ (J a - J (-a)) = approximation_from_matrix_structure_homogeneous_approximation_4 L y (J a) := fun a => by
    rw [approximation_from_matrix_structure_homogeneous_approximation_4, f2, mulVec_sub, ad_antisymmetric_simultaneous_diagonalization_lie y, ad_antisymmetric_simultaneous_diagonalization_lie y, pair_six_eq_bind, pair_six_eq_bind, neg_neg a, ad_antisymmetric_simultaneous_diagonalization_lie (J (-a))]; module
  let t := c.s.filter fun a => 0 < a ∧ J a ≠ 0
  have dec : ∀ f : ℝ → ℝ, c.F f *ᵥ y = f 0 • J 0 + ∑ a : t, (f a • J a + f (-a) • J (-a)) := fun f => by
    have n0 : ∀ a, J a ≠ 0 → J (-a) ≠ 0 := fun a z e => z (by rw [← neg_neg a, ← f2, e, mulVec_zero])
    rw [sum_coe_sort t fun a => f a • J a + f (-a) • J (-a), sum_add_distrib, ← sum_image (s := t) (g := Neg.neg)
      (f := fun a => f a • J a) neg_injective.injOn, ← sum_union, ← sum_insert (f := fun a => f a • J a),
      ← congrArg (c.F f).mulVec (c.spectral_decomposition_identity y), mulVec_sum]
    · simp only [left_kernel_of_one_minus_eps, c.primrec_fst_of_tuple (f1 _)]
      refine sum_congr_of_eq_on_inter (fun a m q => smul_eq_zero_of_right _ (by_contra fun z => q ?_))
        (fun a _ m => smul_eq_zero_of_right _ (pair_zero_eq_eq a m)) fun _ _ _ => rfl
      rcases lt_trichotomy a 0 with l | rfl | l
      exacts [mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨-a, mem_filter.2 ⟨by_contra fun m => n0 a z (pair_zero_eq_eq _ m), neg_pos.2 l,
        n0 a z⟩, neg_neg a⟩)), mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨m, l, z⟩))]
    · simp [t]
    · refine disjoint_left.2 fun a m q => ?_
      obtain ⟨a', q', rfl⟩ := mem_image.1 q
      linarith [(mem_filter.1 m).2.1, (mem_filter.1 q').2.1]
  have substitution_hom : ∀ a : t, 0 < a.1 := fun a => (mem_filter.1 a.2).2.1
  refine ⟨t, fun a m => (mem_filter.1 m).2, ⟨fun i j => ⟨g _ _ (add_pos (substitution_hom i) (substitution_hom j)).ne', fun z => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [f2]; exact g _ _ fun e => z (Subtype.ext (add_neg_eq_zero.1 e))
  · have := dec 1
    simp only [map_one, one_mulVec, Pi.one_apply, one_smul] at this
    simp only [f2, sub_eq_of_eq_add this]
    exact g _ _ (by rw [zero_add]; exact (substitution_hom i).ne')
  · have k := pair_four_eq_and (approximation_from_matrix_structure_homogeneous_approximation_4 L y (J i)) 0 i (by rw [approximation_from_matrix_structure_homogeneous_approximation_4, f2, mulVec_smul, ad_mul_eigenvalue_sum (f1 _) (f1 _), add_neg_cancel, smul_comm])
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← G_property_7, anti_commutation_iff.1 (show eigenvector_equation L y (J i - J (-i)) by rw [eigenvector_equation, mulVec_sub, f2, f2, neg_neg, neg_sub]), neg_neg, mulVec_sub,
      c.spectral_idempotent_fixes_eigenvector (f1 _), c.spectral_idempotent_kills_other_eigenvector (f1 _) (by linarith [substitution_hom i] : -i.1 < i.1).ne, sub_zero, sub_zero, G_property_7, approximation_from_matrix_structure_homogeneous_approximation_4, ad_smul_rational_to_real_matrix_lie_algebra, smul_mulVec] at k
    linear_combination (norm := module) (2 : ℝ)⁻¹ • k
  · have := congrArg (ad L ℝ y *ᵥ ·) (dec id)
    simp only [c.id, ad_antisymmetric_simultaneous_diagonalization_lie H, mulVec_neg, anti_commutation_iff.1 p, neg_neg, id, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mulVec_sum, mulVec_smul, G_property_7] at this
    exact this

end almost_complex_lattice_automorphic.L
