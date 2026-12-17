import Proofs.cardinality_eigenvalue_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
open Matrix Finset basis_good_condition nat_le_mul_class
open L (ad_antisymmetric_simultaneous_diagonalization_lie ad_antisymmetry_lie_algebra_adjoint_properties ad_smul_linear_bilinear_symplectic_bounds ad_zero_simultaneous_diagonalization_lie ad_linear_map_simultaneous_diagonalization_lie)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) {e : sq_matrix n K} {s y : vec_2 n K} {i : ℤ}
  {k β : Fin R.m}

theorem b_jacobi_identity (a b c : vec_2 n K) : ad L K a *ᵥ ad L K b *ᵥ c = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ ad L K a *ᵥ c := by
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
include R in
theorem w_is_grade_zero (t : s ∈ T) (m : y ∈ T) : y ∈ wt L s 0 := mem_wt_iff_eigenvalue.2 (by rw [(R.span_covers_top s t).1 y m, Int.cast_zero, zero_smul])
theorem zero_w_in_G_zero (t : s ∈ T) (h : R.α k s = i) : R.z k ∈ wt L s i := mem_wt_iff_eigenvalue.2 (h ▸ ((R.span_covers_top s t).2 k).1)
theorem level_c_preservation (t : s ∈ T) {c : ℕ} : bounded_representation_data L c s ↔ ∀ k, ∃ i : ℤ, |i| ≤ c ∧ R.α k s = i :=
  ⟨fun z k => by
    by_contra! o
    exact (R.existence_of_commuting_projection k).1 ((R.existence_of_commuting_projection k).2.1.symm.trans (pure_shimura_bounds_composite_structure.weight_space_determination_of_homomorphism z (R.π k *ᵥ · = 0) (mulVec_zero _)
      (fun x y a b => by rw [mulVec_add, a, b, add_zero]) (fun j m y b => pi_k_vanishes_on_other_weight_spaces R k t b (o j (abs_le.2 m))) _)),
  fun h => top_unique fun y _ => lift_zero_mem R _ (le_biSup (wt L s) (i := 0) (by simp) (w_is_grade_zero R t (R.dec y).1)) fun k _ =>
    let ⟨_, a, b⟩ := h k; le_biSup (wt L s) (abs_le.1 a) (zero_w_in_G_zero R t b)⟩
theorem is_rat_of (h : theta_function_properties_trace_identities_and_valuation_bounds L e) (w : e *ᵥ y = y) (z : ad L K y * e = 0) : y = 0 := by
  obtain v | v := h.2.2.2.2 (_ ⊓ LinearMap.ker (LinearMap.mulRight K e ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L K)) inf_le_left fun b y m => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, show ad L K y * e = 0 from m.2, zero_mulVec, neg_zero]; exact zero_mem _
  · exact v.le ⟨⟨y, w⟩, z⟩
  · obtain ⟨b, o⟩ := h.2.2.2.1
    exact (o (v.ge ⟨b, rfl⟩).2).elim
theorem commutator_x (h : theta_function_properties_trace_identities_and_valuation_bounds L e) (w : e *ᵥ s = s) (w' : e *ᵥ y = y) : e *ᵥ ad L K s *ᵥ y = ad L K s *ᵥ y := by
  rw [mulVec_mulVec, ← h.2.2.1 s w, ← mulVec_mulVec, w']
theorem c_k_in_T (k : Fin R.m) : R.c k ∈ T := (R.co k).1
theorem combined_param (k j : Fin R.m) : R.α j (R.c k) = R.A k j := ((R.co k).2.2 j).1
structure good_element_structure_graded_factorization_step (e : sq_matrix n K) : Prop where
  submatrix_2 : theta_function_properties_trace_identities_and_valuation_bounds L e
  sl : R.bounded_by_s_class e
  int_weight_to_lie : good_homomorphism_data R e
  star_pair_index : ∀ k, e *ᵥ R.z k = R.z k → e *ᵥ R.z (R.star_pair_index k) = R.z (R.star_pair_index k) ∧ bounded_representation_data L 2 (R.c k) ∧ ∀ j, j ≠ k → j ≠ R.star_pair_index k → |R.A k j| ≤ 1
open Classical in
def H (e : sq_matrix n K) : Finset (Fin R.m) := univ.filter fun k => e *ᵥ R.z k = R.z k
def M (e : sq_matrix n K) (β : Fin R.m) : ℕ := ∑ j ∈ H R e, (R.A β j).natAbs ^ 2
variable {R}
theorem mem_H_iff_fixed : k ∈ H R e ↔ e *ᵥ R.z k = R.z k := by simp [H]
theorem H_card_bound : (H R e).card ≤ n := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (nat_le_mul_class.card R))
theorem M_bounds (w : e *ᵥ R.z β = R.z β) : 0 < M R e β ∧ M R e β ≤ n * n ^ 2 :=
  ⟨sum_pos' (fun _ _ => zero_le) ⟨β, mem_H_iff_fixed.2 w, by rw [(R.co β).2.1]; norm_num⟩, (sum_le_card_nsmul _ _ (n ^ 2) fun j _ =>
    Nat.pow_le_pow_left (by have := abs_le.1 ((R.co β).2.2 j).2; omega) 2).trans (Nat.mul_le_mul_right _ H_card_bound)⟩
variable [CharZero K] (h : good_element_structure_graded_factorization_step R e)
theorem matrix_entrywise_analytic_complex_structure_analytic_matrices (k j : Fin R.m) : R.A (R.star_pair_index k) j = -R.A k j ∧ R.A j (R.star_pair_index k) = -R.A j k :=
  ⟨Int.cast_injective (α := K) (by rw [Int.cast_neg, ← combined_param, ← combined_param, weight_space_structure.c, involution_is_involutive_spectral_height_and_semilinear_maps, ad_antisymmetric_simultaneous_diagonalization_lie, map_neg, weight_space_structure.c]),
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← combined_param, ← combined_param, ((R.span_covers_top _ (c_k_in_T R j)).2 k).2])⟩
include h
theorem good_element_structure_graded_factorization_step.scaling_factor_existence (w : e *ᵥ y = y) (o : R.π k *ᵥ y ≠ 0) : e *ᵥ R.z k = R.z k := (h.int_weight_to_lie.2 k).resolve_right fun z => o (by
  obtain ⟨c, q⟩ := pi_k_spanning R k y
  rw [← w, mulVec_mulVec, map_complement R k (A := R.π k * e) fun a m => by
    rw [mul_assoc, ← h.sl.1 a m, ← mul_assoc, pi_k_left_eigenvalue R k m, smul_mul_assoc], ← mulVec_mulVec, ← q, mulVec_smul, ← mulVec_mulVec, z,
    mulVec_zero, smul_zero])
theorem good_element_structure_graded_factorization_step.ex (t : s ∈ T) (w : e *ᵥ y = y) (m : y ∈ wt L s i) (y0_in_domain_X : y ≠ 0) (i0 : i ≠ 0) : ∃ k, e *ᵥ R.z k = R.z k ∧
    ∀ s ∈ T, ∀ i j : ℤ, y ∈ wt L s i → R.α k s = j → i = j := by
  obtain ⟨k, o⟩ : ∃ k, R.π k *ᵥ y ≠ 0 := by
    by_contra! o
    exact smul_ne_zero (Int.cast_ne_zero.2 i0) y0_in_domain_X ((mem_wt_iff_eigenvalue.1 m).symm.trans
      ((R.span_covers_top s t).1 y (lift_zero_mem R T (R.dec y).1 fun k z => (z (o k)).elim)))
  exact ⟨k, h.scaling_factor_existence w o, fun s t i j m q => by_contra fun z => o (pi_k_vanishes_on_other_weight_spaces R k t m fun p => z (Int.cast_injective (p.symm.trans q)))⟩
omit [CharZero K] in
theorem good_element_structure_graded_factorization_step.mulVec_single_diag (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) : R.α k (e *ᵥ s) = R.α k s := by
  have := congrArg (· *ᵥ s) (h.submatrix_2.2.2.1 _ w)
  simp only [← mulVec_mulVec] at this
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ((R.span_covers_top _ (h.int_weight_to_lie.1 s t)).2 k).1, ad_antisymmetric_simultaneous_diagonalization_lie (R.z k), ((R.span_covers_top s t).2 k).1, mulVec_neg, mulVec_smul, w, neg_inj] at this
  exact smul_left_injective K (R.existence_of_commuting_projection k).1 this
omit [CharZero K] in
theorem good_element_structure_graded_factorization_step.c_i_nonzero (t : s ∈ T) (q : ∀ k, e *ᵥ R.z k = R.z k → R.α k s = 0) : ad L K s * e = 0 := eigenvector_separation fun y => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact ad_mul_vec_swap_right R h.int_weight_to_lie (LinearMap.ker (ad L K s).mulVecLin) (R.span_covers_top s t).1
    (fun k w => ((R.span_covers_top s t).2 k).1.trans (by rw [q k w, zero_smul])) y
theorem good_element_structure_graded_factorization_step.up (w : e *ᵥ R.z β = R.z β) (o : ad L K (R.z β) *ᵥ R.z k ≠ 0) (d : k ≠ R.star_pair_index β) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have a : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = (R.α k s + R.α β s) • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [b_jacobi_identity, ((R.span_covers_top s t).2 k).1, ((R.span_covers_top s t).2 β).1, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, add_smul, add_comm]
  obtain ⟨δ, z⟩ : ∃ δ, R.π δ *ᵥ ad L K (R.z β) *ᵥ R.z k ≠ 0 := by
    by_contra! z
    exact d (R.inj _ _ fun s t => (eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 ((a s t).symm.trans ((R.span_covers_top s t).1 _
      (lift_zero_mem R T (R.dec _).1 fun k w => (w (z k)).elim)))).resolve_right o)).trans ((R.span_covers_top s t).2 β).2.symm)
  exact ⟨δ, fun s t => smul_left_injective K z ((prime_in_base_ring R t δ _).symm.trans (by rw [a s t, mulVec_smul])),
    fun w' => h.scaling_factor_existence (commutator_x h.submatrix_2 w w') z⟩
theorem good_element_structure_graded_factorization_step.up' (w : e *ᵥ R.z β = R.z β) (a : R.A β k = -1) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have d : k ≠ R.star_pair_index β := fun q => by rw [q, (matrix_entrywise_analytic_complex_structure_analytic_matrices β β).2, (R.co β).2.1] at a; omega
  refine h.up w (fun o => (R.existence_of_commuting_projection k).1 ?_) d
  have c : ad L K (R.c β) *ᵥ R.z k = -R.z k := by rw [((R.span_covers_top _ (c_k_in_T R β)).2 k).1, combined_param, a]; simp
  have b : ad L K (R.z β) *ᵥ ad L K (R.z (R.star_pair_index β)) *ᵥ R.z k = -R.z k := by rw [b_jacobi_identity, o, mulVec_zero, add_zero, ← c, weight_space_structure.c]
  have := congrArg (ad L K (R.z β) *ᵥ ·) (h.sl.2.1 _ k (h.star_pair_index β w).1 d fun q => by rw [q, involution_is_involutive_spectral_height_and_semilinear_maps, (R.co β).2.1] at a; omega)
  rw [b_jacobi_identity, b, ← weight_space_structure.c, b_jacobi_identity, c, ((R.span_covers_top _ (c_k_in_T R β)).2 _).1, ((R.span_covers_top _ (c_k_in_T R β)).2 _).2, iterate_R_ge_two, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_neg,
    mulVec_zero] at this
  have : (4 : K) • ad L K (R.z (R.star_pair_index β)) *ᵥ R.z k = 0 := by linear_combination (norm := module) -this
  rwa [(smul_eq_zero.1 this).resolve_left (by norm_num), mulVec_zero, zero_eq_neg] at b
theorem good_element_structure_graded_factorization_step.zeta_norm_bounds (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) : ∃ δ, (∀ s ∈ T, R.α δ s = R.α k s - R.A β k * R.α β s) ∧
    (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  obtain rfl | d := eq_or_ne k β
  · exact ⟨R.star_pair_index k, fun s t => by rw [((R.span_covers_top s t).2 k).2, (R.co k).2.1]; push_cast; ring, fun _ => (h.star_pair_index k w).1⟩
  obtain rfl | d' := eq_or_ne k (R.star_pair_index β)
  · exact ⟨β, fun s t => by rw [((R.span_covers_top s t).2 β).2, (matrix_entrywise_analytic_complex_structure_analytic_matrices β β).2, (R.co β).2.1]; push_cast; ring, fun _ => w⟩
  obtain a | a | a : R.A β k = -1 ∨ R.A β k = 0 ∨ R.A β k = 1 := by have := abs_le.1 ((h.star_pair_index β w).2.2 k d d'); omega
  · exact (h.up' w a).imp fun δ q => ⟨fun s t => by rw [q.1 s t, a]; push_cast; ring, q.2⟩
  · exact ⟨k, fun s t => by rw [a]; simp, id⟩
  · exact (h.up' (h.star_pair_index β w).1 (by rw [(matrix_entrywise_analytic_complex_structure_analytic_matrices β k).1, a])).imp fun δ q =>
      ⟨fun s t => by rw [q.1 s t, a, ((R.span_covers_top s t).2 β).2]; push_cast; ring, q.2⟩
theorem good_element_structure_graded_factorization_step.mem_open_map_mul (w : e *ᵥ R.z β = R.z β) (t : s ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k s = v k) :
    2 * ∑ j ∈ H R e, R.A β j * v j = v β * M R e β := by
  choose σ a b using h.zeta_norm_bounds w
  have c : ∀ j, R.A β (σ j) = -R.A β j := fun j => Int.cast_injective (α := K) (by
    rw [← combined_param, a j _ (c_k_in_T R β), combined_param, iterate_R_ge_two]; push_cast; ring)
  have d : ∀ j, v (σ j) = v j - R.A β j * v β := fun j => Int.cast_injective (α := K) (by rw [← q, a j s t, q, q]; push_cast; rfl)
  have := sum_involution (s := H R e) (f := fun j => R.A β j * (2 * v j - R.A β j * v β)) (fun j _ => σ j)
    (fun j _ => by simp only [c, d]; ring) (fun j _ o z => o (by
      have := c j; rw [z] at this; simp only [show R.A β j = 0 by omega, zero_mul])) (fun j m => mem_H_iff_fixed.2 (b j (mem_H_iff_fixed.1 m)))
    fun j _ => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
  rw [← sub_eq_zero, ← this, M, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_pow, Int.natAbs_sq]; ring
theorem good_element_structure_graded_factorization_step.exp_nilpotent_mem_group (P : Fin R.m → Prop) (w : e *ᵥ R.z k = R.z k) (p : P k) (q : ∀ β γ, e *ᵥ R.z β = R.z β → e *ᵥ R.z γ = R.z γ →
    ¬ P β → P γ → ad L K (R.z β) *ᵥ R.z γ = 0) (w' : e *ᵥ R.z β = R.z β) : P β := by_contra fun o => by
  have m : ∀ y, y ∈ ⨅ β, ⨅ _ : e *ᵥ R.z β = R.z β ∧ ¬ P β, LinearMap.ker (ad L K (R.z β)).mulVecLin ↔
      ∀ β, e *ᵥ R.z β = R.z β ∧ ¬ P β → ad L K y *ᵥ R.z β = 0 := fun y => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie y, neg_eq_zero]
  obtain v | v := h.submatrix_2.2.2.2.2 (_ ⊓ _) inf_le_left fun b y ⟨⟨x, u⟩, z⟩ => ⟨⟨_, commutator_x h.submatrix_2 (by rw [mulVec_mulVec, h.submatrix_2.1])
      (by rw [← u, mulVecLin_apply, mulVec_mulVec, h.submatrix_2.1])⟩, (m _).2 fun β p => by
    replace z := (m y).1 z
    have : ∀ x, (ad L K (R.z β) * ad L K y).mulVecLin x = ad L K y *ᵥ ad L K (R.z β) *ᵥ x := fun x => by
      rw [b_jacobi_identity, z β p, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, zero_add, mulVec_mulVec, mulVecLin_apply]
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie _ y, mulVec_neg, neg_neg, mulVec_mulVec]
    refine ad_mul_vec_swap_right R h.int_weight_to_lie (LinearMap.ker (mulVecLin _)) (fun s t => (this s).trans ?_) (fun γ w => ?_) b
    · rw [ad_antisymmetric_simultaneous_diagonalization_lie _ s, ((R.span_covers_top s t).2 β).1, mulVec_neg, mulVec_smul, z β p, smul_zero, neg_zero]
    · by_cases c : P γ
      · exact (this _).trans (by rw [q β γ p.1 w p.2 c, mulVec_zero])
      · rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, z γ ⟨w, c⟩, mulVec_zero]⟩
  · exact (R.existence_of_commuting_projection k).1 (v.le ⟨⟨_, w⟩, (m _).2 fun β c => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, q β k c.1 w c.2 p, neg_zero]⟩)
  · have := (m _).1 (v.ge ⟨_, commutator_x h.submatrix_2 w' (h.star_pair_index β w').1⟩).2 β ⟨w', o⟩
    rw [((R.span_covers_top _ (R.co β).1).2 β).1, smul_eq_zero] at this
    exact this.elim (fun z => two_ne_zero ((iterate_R_ge_two R β).symm.trans z)) (R.existence_of_commuting_projection β).1
theorem good_element_structure_graded_factorization_step.int_to_real_matrix_map (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) :
    ∃ β, e *ᵥ R.z β = R.z β ∧ u β = 0 := by
  by_contra! o
  have a := fun β => h.exp_nilpotent_mem_group (β := β) (fun j => j = k ∨ j = R.star_pair_index k) w (.inl rfl) fun β γ b c p p' => by_contra fun z => by
    obtain ⟨δ, d, d'⟩ := h.up b z fun r => p (by
      rw [← involution_is_involutive_spectral_height_and_semilinear_maps R β, ← r]; exact p'.elim (fun x => .inr (by rw [x])) fun x => .inl (by rw [x, involution_is_involutive_spectral_height_and_semilinear_maps]))
    have : u δ = u γ + u β := Int.cast_injective (α := K) (by rw [Int.cast_add, ← (q δ).2, d s t, (q γ).2, (q β).2])
    have := abs_le.1 (q δ).1; have := abs_le.1 (q γ).1; have := abs_le.1 (q β).1
    have := o δ (d' c); have := o γ c; have := o β b
    omega
  have := LinearMap.finrank_le_finrank_of_injective (f := R.α k ∘ₗ (LinearMap.range e.mulVecLin ⊓ T).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨x, ⟨b, m⟩, t⟩ z => Subtype.ext (is_rat_of h.submatrix_2
      (show e *ᵥ x = x by rw [← m, mulVecLin_apply, mulVec_mulVec, h.submatrix_2.1]) (h.c_i_nonzero t fun j w => (a j w).elim (· ▸ z) fun r => by
        rw [r, ((R.span_covers_top x t).2 k).2, neg_eq_zero]; exact z)))
  have := h.sl.2.2.trans this
  simp at this
theorem good_element_structure_graded_factorization_step.top {μ a : vec_2 n K} (t : μ ∈ T) (z : bounded_representation_data L 1 μ) (o : e *ᵥ μ ≠ 0) (ta : a ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k a = v k) :
    ∃ x ∈ T, ∃ u : Fin R.m → ℤ, x - e *ᵥ x = μ - e *ᵥ μ ∧ (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧
      (∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0) ∧ ∀ k, e *ᵥ R.z k = R.z k → 0 ≤ v k * u k := by
  obtain ⟨u, ⟨x, t, a1, a2, a3⟩, m⟩ := Set.exists_max_image {u : Fin R.m → ℤ | ∃ x ∈ T, x - e *ᵥ x = μ - e *ᵥ μ ∧
      (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧ ∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0} (fun u => ∑ j ∈ H R e, u j * v j)
    ((Set.finite_Icc (fun _ => -1) fun _ => 1).subset fun u ⟨_, _, _, a, _⟩ =>
      ⟨fun k => (abs_le.1 (a k).1).1, fun k => (abs_le.1 (a k).1).2⟩) (by
      choose u a using (level_c_preservation R t).1 z
      refine ⟨u, μ, t, rfl, a, ?_⟩
      by_contra! w
      exact o (is_rat_of h.submatrix_2 (by rw [mulVec_mulVec, h.submatrix_2.1]) (h.c_i_nonzero (h.int_weight_to_lie.1 μ t) fun k p => by
        rw [h.mulVec_single_diag p t, (a k).2, w k p, Int.cast_zero])))
  refine ⟨x, t, u, a1, a2, a3, fun β w => by_contra fun l => ?_⟩
  have := m (fun j => u j - R.A β j * u β) ⟨x - (u β : K) • R.c β, sub_mem t (T.smul_mem _ (c_k_in_T R β)), by
    rw [mulVec_sub, mulVec_smul, weight_space_structure.c, commutator_x h.submatrix_2 w (h.star_pair_index β w).1, sub_sub_sub_cancel_right, a1], fun k => ⟨by
      obtain ⟨δ, d, -⟩ := h.zeta_norm_bounds w k
      have : u δ = u k - R.A β k * u β := Int.cast_injective (α := K) (by
        rw [← (a2 δ).2, d x t, (a2 k).2, (a2 β).2]; push_cast; rfl)
      exact (congrArg abs this).ge.trans (a2 δ).1, by rw [map_sub, map_smul, (a2 k).2, combined_param, smul_eq_mul]; push_cast; ring⟩, β, w, fun z => l (by
      simp only [(R.co β).2.1] at z; rw [show u β = 0 by omega, mul_zero])⟩
  simp only [sub_mul, sum_sub_distrib, mul_right_comm _ (u β), ← sum_mul] at this
  have k := congrArg (· * u β) (h.mem_open_map_mul w ta q)
  have p := mul_neg_of_neg_of_pos (not_le.1 l) (Int.natCast_pos.2 (M_bounds w).1)
  nlinarith
theorem good_element_structure_graded_factorization_step.mul (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) : ∃ g ∈ T, e *ᵥ g = g ∧
    bounded_representation_data L (n * (2 * (n * n ^ 2).factorial * n)) g ∧ ∀ k, e *ᵥ R.z k = R.z k → R.α k g = ((n * n ^ 2).factorial * u k : ℤ) := by
  choose! w hw using fun β (m : β ∈ H R e) => Nat.dvd_factorial (M_bounds (mem_H_iff_fixed.1 m)).1 (M_bounds (mem_H_iff_fixed.1 m)).2
  have g : ∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β ∈ T := sum_mem fun β _ => T.smul_mem _ (c_k_in_T R β)
  have a : ∀ k, R.α k (∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β) = (∑ β ∈ H R e, 2 * w β * u β * R.A β k : ℤ) := fun k => by
    simp only [map_sum, map_smul, combined_param, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine ⟨_, g, by
    rw [mulVec_sum]
    exact sum_congr rfl fun β m => by rw [mulVec_smul, weight_space_structure.c, commutator_x h.submatrix_2 (mem_H_iff_fixed.1 m) (h.star_pair_index β (mem_H_iff_fixed.1 m)).1], (level_c_preservation R g).2 fun k => ⟨_,
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * (n * n ^ 2).factorial * 1 * n : ℤ) fun β m => ?_).trans ?_), a k⟩,
    fun k p => (a k).trans (congrArg _ (mul_right_cancel₀ (Int.natCast_pos.2 (M_bounds p).1).ne' ?_))⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_two, Nat.abs_cast]
    gcongr
    exacts [Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ (hw β m).symm), (q β).1, ((R.co β).2.2 k).2]
  · rw [nsmul_eq_mul, mul_one]; push_cast; gcongr; exact H_card_bound
  · rw [← h.mem_open_map_mul p g a, mul_assoc, ← h.mem_open_map_mul p t fun k => (q k).2]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun β m => ?_
    have := congrArg (2 * w β * u β * ·) (h.mem_open_map_mul (mem_H_iff_fixed.1 m) (c_k_in_T R k) (combined_param R k))
    simp only [mul_sum] at this
    rw [hw β m, Nat.cast_mul]
    exact ((sum_congr rfl fun j _ => by ring).trans this).trans (by ring)
omit h

theorem affine_set (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) : weight_inclusion := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d submatrix_2 sl t z o ta a0 idempotent_commutes_with_a complex_norm_bound => by
  have := (mod_p_ring_hom n n L L K T R e e e d d ⟨submatrix_2, submatrix_2, submatrix_2.1, rfl, fun a => (submatrix_2.2.2.1 _ (by rw [mulVec_mulVec, submatrix_2.1])).symm⟩ sl).2.2
  have h : good_element_structure_graded_factorization_step R e := ⟨submatrix_2, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * transpose_relation L K = transpose_relation L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨submatrix_2.1, submatrix_2.2.1, fun a w => ⟨submatrix_2.2.2.1 a w, is_rat_of submatrix_2 w⟩⟩
  choose v _ q using (level_c_preservation R ta).1 complex_norm_bound
  obtain ⟨x, commutator_defect_with_ab, u, ex, rational_units_to_U_map, ⟨k, w, h_pi_val_discrete⟩, good_dim⟩ := h.top t z o ta q
  have star_pair_index : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.star_pair_index k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.span_covers_top s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, index_three, bound_iterated⟩ := A
    have m := zero_w_in_G_zero R ta (index_three ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨idempotent_commutes_with_a, b, b, h.c_i_nonzero (sub_mem commutator_defect_with_ab (h.int_weight_to_lie.1 x commutator_defect_with_ab)) fun k p => by rw [map_sub, h.mulVec_single_diag p commutator_defect_with_ab, sub_self], a0,
      (R.existence_of_commuting_projection β).1⟩, ⟨complex_norm_bound, (level_c_preservation R commutator_defect_with_ab).2 fun k => ⟨_, (rational_units_to_U_map k).1.trans (by norm_num), (rational_units_to_U_map k).2⟩, w_is_grade_zero R ta commutator_defect_with_ab, m, m⟩,
      fun y i j p p1 p2 y0_in_domain_X i0 => ?_, fun _ => zero_w_in_G_zero R commutator_defect_with_ab (bound_iterated ▸ (rational_units_to_U_map β).2), False.elim⟩, ⟨ta, commutator_defect_with_ab, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, idempotent_commutes_with_a, a0, complex_norm_bound⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => wt_subset_lo l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 y0_in_domain_X i0
    rw [f a ta i _ p1 (q k), f x commutator_defect_with_ab j _ p2 (rational_units_to_U_map k).2]
    exact ⟨(rational_units_to_U_map k).1, fun _ => good_dim k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b index_three => by
    have : u β ≠ 1 := fun z => A ⟨β, b, index_three, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.star_pair_index β b).1, by rw [star_pair_index a ta v q, index_three, neg_zero], (star_pair_index x commutator_defect_with_ab u (fun k => (rational_units_to_U_map k).2) β).trans z⟩
    have := abs_le.1 (rational_units_to_U_map β).1
    omega
  obtain ⟨β, b, index_three⟩ := h.int_to_real_matrix_map w commutator_defect_with_ab rational_units_to_U_map
  obtain ⟨g, tg, eg, choose_approximation_element_filtration_pair_tov_chain, h_nhds_self⟩ := h.mul commutator_defect_with_ab rational_units_to_U_map
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have g_at_base : g ≠ 0 := fun z => mul_ne_zero N.ne' h_pi_val_discrete (Int.cast_eq_zero.1 ((h_nhds_self k w).symm.trans (by rw [z, map_zero])))
  have b' := h.star_pair_index β b
  have bound_iterated : u (R.star_pair_index β) = 0 := by rw [star_pair_index x commutator_defect_with_ab u fun k => (rational_units_to_U_map k).2, index_three, neg_zero]
  have e_map_i_idempotent : e *ᵥ R.c β = R.c β := commutator_x submatrix_2 b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => zero_w_in_G_zero R tg (by rw [h_nhds_self k w, z, mul_zero])
  replace choose_approximation_element_filtration_pair_tov_chain := pure_shimura_bounds_composite_structure.bounded_weight_widen choose_approximation_element_filtration_pair_tov_chain hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [e_map_i_idempotent, sub_self, ad_zero_simultaneous_diagonalization_lie, zero_mul], g_at_base, (R.existence_of_commuting_projection β).1⟩,
    ⟨choose_approximation_element_filtration_pair_tov_chain, b'.2.1, w_is_grade_zero R tg (c_k_in_T R β), z0 β b index_three, z0 _ b'.1 bound_iterated⟩, fun y i j p p1 p2 y0_in_domain_X i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨e_map_i_idempotent, zero_w_in_G_zero R (c_k_in_T R β) ((R.co β).2.1 ▸ combined_param R β β), zero_w_in_G_zero R (c_k_in_T R β) (by
      rw [combined_param, (matrix_entrywise_analytic_complex_structure_analytic_matrices β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 y0_in_domain_X => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, c_k_in_T R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr e_map_i_idempotent⟩, tg, eg, g_at_base, choose_approximation_element_filtration_pair_tov_chain⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 y0_in_domain_X i0
    rw [f g tg i _ p1 (h_nhds_self k w)] at i0
    rw [f _ (c_k_in_T R β) j _ p2 (combined_param R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, index_three, mul_zero])) fun r => i0 (by rw [r, bound_iterated, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 y0_in_domain_X i0
    rw [f g tg i _ p1 (h_nhds_self k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (rational_units_to_U_map k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (pi_k_vanishes_on_other_weight_spaces R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => lift_zero_mem R _ (w_is_grade_zero R tg (R.dec y).1) fun k o => z0 k (h.scaling_factor_existence p o) (B k (h.scaling_factor_existence p o) ((f k o).trans z)),
      fun l => lift_zero_mem R _ (wt_subset_lo le_rfl (w_is_grade_zero R tg (R.dec y).1)) fun k o => wt_subset_lo (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.scaling_factor_existence p o) z).le)
          (nonpos_of_mul_nonneg_right (good_dim k (h.scaling_factor_existence p o))))) (zero_w_in_G_zero R tg (h_nhds_self k (h.scaling_factor_existence p o)))⟩⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
