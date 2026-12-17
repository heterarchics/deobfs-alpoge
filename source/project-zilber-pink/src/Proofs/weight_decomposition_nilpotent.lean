import Mathlib
import Proofs.nonarchimedean_matrix_bounds
import Proofs.weight_space_norm_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open L (parabolic_automorphism_structure)

section decidable_eq_a
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K]

theorem nondegenerate_bilinear_implies_zero (hk : (transpose_relation L K).det ≠ 0) {M : sq_matrix n K} (hM : ∀ x y, M *ᵥ (ad L K x *ᵥ y) = 0) : M = 0 := by
  let D : Submodule K (vec_2 n K) := Submodule.span K (Set.range fun p : vec_2 n K × vec_2 n K => ad L K p.1 *ᵥ p.2)
  have hD : D = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨f, rational_in_zmultiples_implies_zero, nat_degree_eq_d⟩ := D.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 kernel_nonzero)
    let w : vec_2 n K := fun i => f (Pi.single i 1)
    have hfw : ∀ v, f v = w ⬝ᵥ v := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk)
    let a : vec_2 n K := (transpose_relation L K)⁻¹ *ᵥ w
    have hka : transpose_relation L K *ᵥ a = w := by
      simp only [a]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hk), one_mulVec]
    have haf : ∀ v, a ⬝ᵥ transpose_relation L K *ᵥ v = f v := fun v => by
      rw [almost_complex_lattice_automorphic.L.dot_product_symmetry, hfw, dotProduct_comm, hka]
    have h_trace_zero : ∀ x y, a ⬝ᵥ transpose_relation L K *ᵥ (ad L K x *ᵥ y) = 0 := fun x y => by
      rw [haf]; exact nat_degree_eq_d (Submodule.subset_span ⟨(x, y), rfl⟩)
    have hxa : ∀ x, ad L K x *ᵥ a = 0 := fun x => by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := almost_complex_lattice_automorphic.L.ad_skew_orthogonality (L := L) x a (Pi.single i 1)
      rw [h_trace_zero, neg_zero, almost_complex_lattice_automorphic.L.dot_product_symmetry] at this
      simpa [single_dotProduct] using this
    have h_ad_expand : ad L K a = 0 := matrix_mul_vec_ext fun y => by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie, hxa, neg_zero, zero_mulVec]
    have ha0 : a = 0 := by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := almost_complex_lattice_automorphic.L.ad_trace_bilinear_form (L := L) (Pi.single i 1) a
      rw [h_ad_expand, mul_zero, trace_zero, single_dotProduct, one_mul] at this
      simpa using this
    apply rational_in_zmultiples_implies_zero
    refine LinearMap.ext fun v => ?_
    rw [← haf, ha0, zero_dotProduct]; rfl
  have hle : D ≤ LinearMap.ker M.mulVecLin := Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
    rw [← hp]; simp [hM]
  apply matrix_mul_vec_ext
  intro y
  have : y ∈ LinearMap.ker M.mulVecLin := hle (hD ▸ Submodule.mem_top)
  simpa using this

theorem commutativity_in_subalgebra (hk : (transpose_relation L K).det ≠ 0) {z z' : sq_matrix n K} (hz : z ∈ exists_commute L K) (hz' : z' ∈ exists_commute L K) :
    z * z' = z' * z := by
  have coeff_complex_height_bound : ∀ x, z * ad L K x = ad L K x * z := hz
  have reverse_direction : ∀ x, z' * ad L K x = ad L K x * z' := hz'
  have : z * z' - z' * z = 0 := nondegenerate_bilinear_implies_zero hk fun x y => by
    have e1 : z' *ᵥ (ad L K x *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ y := by rw [mulVec_mulVec, ← ad_of_matrix_vector_product hz']
    have e2 : z *ᵥ (ad L K (z' *ᵥ x) *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by
      rw [mulVec_mulVec, coeff_complex_height_bound, ← mulVec_mulVec]
    have g_inverse_lipschitz : z *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, coeff_complex_height_bound, ← mulVec_mulVec]
    have eventually_property_c_at_top : z' *ᵥ (ad L K x *ᵥ (z *ᵥ y)) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, ← ad_of_matrix_vector_product hz']
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, sub_self]
  exact sub_eq_zero.1 this

theorem weight_negation_symmetry {h y : vec_2 n K} {i : ℤ} : y ∈ wt L (-h) i ↔ y ∈ wt L h (-i) := by
  rw [weight_space_eigenvalue_char, weight_space_eigenvalue_char, almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul]; push_cast; rfl

theorem weight_negation_preservation {c : ℕ} {h : vec_2 n K} (hz : bounded_representation_data L c h) : bounded_representation_data L c (-h) := by
  unfold bounded_representation_data at *
  refine eq_top_iff.2 (hz ▸ iSup₂_le fun i hi y hy => ?_)
  have hi' : -i ∈ Set.Icc (-c : ℤ) c := ⟨by linarith [hi.2], by linarith [hi.1]⟩
  exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (-h) j) (-i) hi') (weight_negation_symmetry.2 (by simpa using hy))

variable [CharZero K]
theorem nilpotent_left_annihilator_exp {N P : sq_matrix n K} (hN : IsNilpotent N) (h : N * P = 0) : IsNilpotent.exp N * P = P := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : sq_matrix n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem nilpotent_right_annihilator_exp {N P : sq_matrix n K} (hN : IsNilpotent N) (h : P * N = 0) : P * IsNilpotent.exp N = P := by
  unfold IsNilpotent.exp
  rw [Finset.mul_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : sq_matrix n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem adjoin_element_preserves_submodule_weight_decomposition_proximity {A p : sq_matrix n K} (hp : p ∈ Algebra.adjoin ℚ {A}) (S : Submodule K (vec_2 n K))
    (hS : ∀ z ∈ S, A *ᵥ z ∈ S) : ∀ z ∈ S, p *ᵥ z ∈ S := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact hS
  | algebraMap r =>
    intro z hz; rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact S.smul_of_tower_mem r hz
  | add x y _ _ hx hy => intro z hz; rw [add_mulVec]; exact S.add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy => intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

end decidable_eq_a

section section_name_79
variable {R : Type} [Ring R]
theorem idempotent_unit_product {g g' e : R} (h1 : g * g' = 1) (h4 : e * g' = g' * e) (h5 : e * e = e) :
    (g * e + (1 - e)) * (g' * e + (1 - e)) = 1 := by
  linear_combination (norm := noncomm_ring) g * h4 * e + h1 * e * e + h5 + h5 - g * h5 - g' * h5 - h4 * e
theorem idempotent_conjugation_identity_weight_decomposition_proximity {g g' e A : R} (h1 : g' * g = 1) (h2 : e * A = A * e) (h3 : e * g = g * e) (h4 : e * g' = g' * e)
    (h5 : e * e = e) : (g * e + (1 - e)) * A = (g * e * A * g' + (1 - e) * A) * (g * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) g * h2 - g * e * A * h1 * e - g * h2 * e - g * A * h5 - g * e * A * h4 +
    g * A * h5 * g' - g * h2 * (1 - e) * g' + A * g * h5 + A * h3 * e + h2 * g * e - A * h5 - h2 * e
theorem commute_idempotent_convex_combination {g e z : R} (h_z_pow_mem : z * g = g * z) (h_pos_im : z * e = e * z) :
    z * (g * e + (1 - e)) = (g * e + (1 - e)) * z := by
  linear_combination (norm := noncomm_ring) h_z_pow_mem * e + g * h_pos_im - h_pos_im
end section_name_79

section h_section_26
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

theorem range_mulVecLin_fixed_point {y : vec_2 n ℚ_[l]} : y ∈ LinearMap.range d.e.mulVecLin ↔ d.e *ᵥ y = y := by
  constructor
  · rintro ⟨z, rfl⟩; simp only [Matrix.mulVecLin_apply]; rw [mulVec_mulVec, d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.1]
  · intro h; exact ⟨y, by simpa using h⟩

theorem range_mulVecLin_is_sub_ideal : Lie.Sub L (LinearMap.range d.e.mulVecLin) := fun x hx y hy => by
  rw [range_mulVecLin_fixed_point] at hx hy ⊢
  show d.e *ᵥ (ad L ℚ_[l] x *ᵥ y) = ad L ℚ_[l] x *ᵥ y
  rw [mulVec_mulVec, ← (d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 x hx).1, ← mulVec_mulVec, hy]

theorem range_mulVecLin_no_center : ∀ a ∈ LinearMap.range d.e.mulVecLin,
    (∀ y ∈ LinearMap.range d.e.mulVecLin, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := fun a ha h => by
  rw [range_mulVecLin_fixed_point] at ha
  refine (d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 a ha).2 (matrix_mul_vec_ext fun z => ?_)
  rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩

theorem fixed_point_e_implies_fixed_point_e1 {y : vec_2 n ℚ_[l]} (hy : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by
  rw [← hy, mulVec_mulVec, d.cut.2.2.1]

theorem fixed_point_annihilates_one_minus_e1 {y : vec_2 n ℚ_[l]} (hy : d.e *ᵥ y = y) :
    ad L ℚ_[l] y * (1 - d.e₁) = 0 ∧ (1 - d.e₁) * ad L ℚ_[l] y = 0 := by
  have h1 : ad L ℚ_[l] y = d.e₁ * ad L ℚ_[l] y := by
    conv_lhs => rw [← fixed_point_e_implies_fixed_point_e1 d hy]
    exact ad_of_matrix_vector_product d.cut.1 y
  have hc : d.e₁ * ad L ℚ_[l] y = ad L ℚ_[l] y * d.e₁ := d.cut.1 y
  exact ⟨by rw [mul_sub, mul_one, ← hc, ← h1, sub_self], by rw [sub_mul, one_mul, ← h1, sub_self]⟩

theorem conjugate_commutes_one_minus_e1 {y : vec_2 n ℚ_[l]} {g : degree_bound_transfer n l} (hy : d.e *ᵥ y = y) (hg : root_system_parameters L y g) :
    g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁ := by
  rw [hg.2]; exact ⟨nilpotent_left_annihilator_exp hg.1 (fixed_point_annihilates_one_minus_e1 d hy).1, nilpotent_right_annihilator_exp hg.1 (fixed_point_annihilates_one_minus_e1 d hy).2⟩

theorem list_prod_commutes_one_minus_e1 (s : List (degree_bound_transfer n l))
    (hs : ∀ g ∈ s, g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁) :
    s.prod.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * s.prod.1 = 1 - d.e₁ := by
  induction s with
  | nil => simp
  | cons g s ih =>
    have hg := hs g (by simp)
    have ih' := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons, Units.val_mul, mul_assoc, ih'.1, hg.1]
    · rw [List.prod_cons, Units.val_mul, ← mul_assoc, hg.2, ih'.2]

theorem decomposition_element_commutes_one_minus_e1 {c' : ℕ} {h : vec_2 n ℚ_[l]} {r : ℝ} {u : degree_bound_transfer n l}
    (hu : submodule_extension_structure L (p_adic_val l) c' (LinearMap.range d.e.mulVecLin) h r u) :
    u.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * u.1 = 1 - d.e₁ := by
  obtain ⟨s, -, rfl, hs⟩ := hu
  exact list_prod_commutes_one_minus_e1 d s fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    exact conjugate_commutes_one_minus_e1 d ((range_mulVecLin_fixed_point d).1 (Submodule.mem_inf.1 hy).1) hex

theorem conjugate_unique {y : vec_2 n ℚ_[l]} {g g' : degree_bound_transfer n l} (h1 : root_system_parameters L y g) (h2 : root_system_parameters L y g') : g = g' :=
  Units.ext (h1.2.trans h2.2.symm)

theorem decomposition_element_commutes_w (hconj : ∀ y g (k : degree_bound_transfer n l), root_system_parameters L y g → parabolic_automorphism_structure L k.1 → root_system_parameters L (k.1 *ᵥ y) (k * g * k⁻¹))
    {c' : ℕ} {h : vec_2 n ℚ_[l]} {r : ℝ} {u : degree_bound_transfer n l}
    (hu : submodule_extension_structure L (p_adic_val l) c' (LinearMap.range d.e.mulVecLin) h r u) : w * u = u * w := by
  have hwG := (group_element_diagonalizable_and_commutes d.ww.1).1.1
  obtain ⟨s, -, rfl, hs⟩ := hu
  have theta_series_eq : ∀ g ∈ s, w * g = g * w := fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    have hwy : w.1 *ᵥ y = y := by
      rw [← (range_mulVecLin_fixed_point d).1 (Submodule.mem_inf.1 hy).1, mulVec_mulVec, d.ww.2.1]
    have h3 := hconj y g w hex hwG
    rw [hwy] at h3
    have := conjugate_unique h3 hex
    calc w * g = w * g * w⁻¹ * w := by group
      _ = g * w := by rw [this]
  clear hs
  induction s with
  | nil => simp
  | cons g s ih =>
    have ih' := ih fun x hx => theta_series_eq x (List.mem_cons_of_mem _ hx)
    calc w * (g :: s).prod = (w * g) * s.prod := by rw [List.prod_cons, mul_assoc]
      _ = g * (w * s.prod) := by rw [theta_series_eq g (by simp), mul_assoc]
      _ = g * (s.prod * w) := by rw [ih']
      _ = (g :: s).prod * w := by rw [List.prod_cons, mul_assoc]

end h_section_26

section h_decidable_eq
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {v : Val K}

theorem approx_one_from_approx_identity {M : sq_matrix n K} {ε : ℝ} (h : lifting_condition_integrality_embedding_bounded v ε (M - 1)) (hε : ε ≤ 1) : lifting_condition_integrality_embedding_bounded v 1 M := by
  have := lifting_condition_integrality_embedding_bounded.add (matrix_norm_bound_monotone h hε) (identity_matrix_degree_zero (v := v))
  simpa using this

theorem approx_product_bound {A B : sq_matrix n K} {ε ε' : ℝ} (hA : lifting_condition_integrality_embedding_bounded v 1 A) (hB : lifting_condition_integrality_embedding_bounded v ε (B - 1)) (hA' : lifting_condition_integrality_embedding_bounded v ε' (A - 1))
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : lifting_condition_integrality_embedding_bounded v (max ε ε') (A * B - 1) := by
  have e : A * B - 1 = A * (B - 1) + (A - 1) := by noncomm_ring
  rw [e]
  exact lifting_condition_integrality_embedding_bounded.add (matrix_norm_bound_monotone (by simpa using hA.mul hB zero_le_one hε) (le_max_left _ _)) (matrix_norm_bound_monotone hA' (le_max_right _ _))

theorem group_element_proximity_bound {r : ℝ} {g : GL (Fin n) K} (h : g ∈ bounded_kernel_set L v r) : lifting_condition_integrality_embedding_bounded v |r| (g.1 - 1) ∧ lifting_condition_integrality_embedding_bounded v |r| (g⁻¹.1 - 1) := by
  obtain ⟨-, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨b.1.2, b.2.2⟩

theorem proximity_implies_group_membership {r : ℝ} {g : GL (Fin n) K} (hG : g ∈ G L K) (h1 : lifting_condition_integrality_embedding_bounded v 1 g.1) (h2 : lifting_condition_integrality_embedding_bounded v 1 g⁻¹.1)
    (h3 : lifting_condition_integrality_embedding_bounded v |r| (g.1 - 1)) (h4 : lifting_condition_integrality_embedding_bounded v |r| (g⁻¹.1 - 1)) : g ∈ bounded_kernel_set L v r :=
  Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

theorem approx_contraction_implies_membership {h : vec_2 n K} {r : ℝ} {g : GL (Fin n) K} (h1 : lifting_condition_integrality_embedding_bounded v 1 g.1) (h2 : lifting_condition_integrality_embedding_bounded v 1 g⁻¹.1)
    (a1 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → OpSubgroupStructure v s x → ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧ OpSubgroupStructure v (|r| * s) (g.1 *ᵥ x - y))
    (a2 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → OpSubgroupStructure v s x → ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧ OpSubgroupStructure v (|r| * s) (g⁻¹.1 *ᵥ x - y)) :
    g ∈ peirce_condition L v h r := (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩

theorem approximate_weight_projection_exists {h : vec_2 n K} {M : sq_matrix n K} {i : ℤ} {x y : vec_2 n K} {s ε : ℝ} (hM : lifting_condition_integrality_embedding_bounded v 1 M) (hs : 0 ≤ s)
    (hx : OpSubgroupStructure v s x) (hy : y ∈ lo L h i) (he : OpSubgroupStructure v (ε * s) (M *ᵥ x - y)) (hε : ε ≤ 1) (hε0 : 0 ≤ ε) :
    ∃ y ∈ lo L h i, OpSubgroupStructure v s y ∧ OpSubgroupStructure v (ε * s) (M *ᵥ x - y) := by
  refine ⟨y, hy, ?_, he⟩
  have h1 : OpSubgroupStructure v s (M *ᵥ x) := by simpa using hM.fin_enum_to_poly_ring hx zero_le_one hs
  have h2 : OpSubgroupStructure v s (M *ᵥ x - y) := vector_norm_bound_monotone he (by nlinarith)
  have := vector_norm_bound_sub h1 h2
  simpa using this

theorem group_action_preserves_weight_space {g g' : sq_matrix n K} (hg : parabolic_automorphism_structure L g) {h y : vec_2 n K} {i : ℤ} (hy : y ∈ wt L h i) :
    g *ᵥ y ∈ wt L (g *ᵥ h) i := by
  rw [weight_space_eigenvalue_char] at *
  rw [mulVec_mulVec, ← hg, ← mulVec_mulVec, hy, mulVec_smul]

theorem group_action_preserves_lower_weight_space {g : sq_matrix n K} (hg : parabolic_automorphism_structure L g) {h y : vec_2 n K} {i : ℤ} (hy : y ∈ lo L h i) :
    g *ᵥ y ∈ lo L (g *ᵥ h) i := by
  have : lo L h i ≤ (lo L (g *ᵥ h) i).comap g.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact weight_le_implies_lo hj (group_action_preserves_weight_space (g' := g) hg hz)
  exact this hy

theorem group_action_preserves_height_bound {c : ℕ} {g : GL (Fin n) K} (hg : parabolic_automorphism_structure L g.1) {h : vec_2 n K} (hz : bounded_representation_data L c h) : bounded_representation_data L c (g.1 *ᵥ h) := by
  unfold bounded_representation_data at *
  refine eq_top_iff.2 fun z _ => ?_
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i).comap g.1.mulVecLin :=
    iSup₂_le fun i hi y hy => by
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ h) j) i hi) (group_action_preserves_weight_space (g' := g.1) hg hy)
  have := hle (by rw [hz]; exact Submodule.mem_top (x := g⁻¹.1 *ᵥ z))
  simpa [Submodule.mem_comap, mulVec_mulVec] using this

end h_decidable_eq

section section_name_43
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

include d in
theorem transition_matrix_nonsingular_weight_decomposition_proximity : (transpose_relation L ℚ_[l]).det ≠ 0 := by
  intro h0
  have := d.ok.1.2
  rw [h0, mul_zero, AbsoluteValue.map_zero, mul_zero] at this
  exact absurd this (by norm_num)

include d in
theorem beta_zero_implies_l_ne_three (h0 : β = 0) : l ≠ 3 := by
  rintro rfl
  have h := d.ok.1.2
  have hc : n + 2 ≤ c := d.ok.1.1
  rw [h0, pow_zero, one_mul] at h
  have e : (transpose_relation L ℚ_[3]).det = (((transpose_relation L ℤ).det : ℤ) : ℚ_[3]) := (Int.cast_det (transpose_relation L ℤ)).symm
  have e2 : ((2 * c).factorial : ℚ_[3]) * (transpose_relation L ℚ_[3]).det = ((((2 * c).factorial : ℤ) * (transpose_relation L ℤ).det : ℤ) : ℚ_[3]) := by
    rw [e]; push_cast; ring
  have hd : ((3 : ℕ) : ℤ) ∣ ((2 * c).factorial : ℤ) * (transpose_relation L ℤ).det :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by norm_num) (by omega))) _
  have hlt := (Padic.norm_intCast_lt_one_iff (p := 3)).2 hd
  change (1 : ℝ) ≤ ‖((2 * c).factorial : ℚ_[3]) * (transpose_relation L ℚ_[3]).det‖ at h
  rw [e2] at h
  linarith

theorem norm_of_three_bounded : (l : ℝ)⁻¹ ≤ ‖(3 : ℚ_[l])‖ ∧ ‖(3 : ℚ_[l])‖ ≤ 1 := by
  have hl := (Fact.out : l.Prime)
  have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
  by_cases e : l = 3
  · subst e; rw [h3, Padic.norm_p]; constructor
    · push_cast; rfl
    · norm_num
  · have : ‖(3 : ℚ_[l])‖ = 1 := by
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    rw [this]
    exact ⟨inv_le_one_of_one_le₀ l_at_least_one_weight_decomposition_proximity_2, le_rfl⟩

include d in
theorem exponential_decay_bound_weight_decomposition_proximity (D C : ℕ) (hC : D + 1 ≤ C) : ((l : ℝ) ^ β) ^ D / (l : ℝ) ^ (C * β) ≤ ‖(3 : ℚ_[l])‖ := by
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rcases Nat.eq_zero_or_pos β with h0 | hβ
  · subst h0
    have : ‖(3 : ℚ_[l])‖ = 1 := by
      have e := beta_zero_implies_l_ne_three d rfl
      have hl := (Fact.out : l.Prime)
      have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    simp [this]
  · refine le_trans ?_ (norm_of_three_bounded (l := l)).1
    rw [div_le_iff₀ (pow_pos h_last_bound_4 _), le_inv_mul_iff₀ h_last_bound_4]
    calc (l : ℝ) * ((l : ℝ) ^ β) ^ D ≤ (l : ℝ) ^ β * ((l : ℝ) ^ β) ^ D := by
          gcongr; exact le_self_pow₀ l_at_least_one_weight_decomposition_proximity_2 (by omega)
      _ = (l : ℝ) ^ ((D + 1) * β) := by ring
      _ ≤ (l : ℝ) ^ (C * β) := pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by nlinarith)

theorem element_in_multiple_constraints {C : ℕ} {k : degree_bound_transfer n l} (hk : k ∈ d.P C) : k ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ ∧
    k ∈ monotone_sub {d.e, w.1} ∧ k ∈ of_lb_and (d.x - d.e *ᵥ d.x) ∧ k ∈ peirce_condition L (p_adic_val l) d.h ((l : ℝ) ^ (a + C * β))⁻¹ ∧
    k ∈ peirce_condition L (p_adic_val l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ := by
  simp only [bounded_valuation_data.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.1.1.2, hk.1.2, hk.2⟩

end section_name_43

section h_section_67
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K]

theorem ad_commutes_on_annihilated_pair {a b : vec_2 n K} (h : ad L K a *ᵥ b = 0) : ad L K a * ad L K b = ad L K b * ad L K a := by
  have := almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties (L := L) a b
  rw [h, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie] at this
  exact sub_eq_zero.1 this.symm

theorem projection_into_weight_space {c : ℕ} {h : vec_2 n K} (hz : bounded_representation_data L c h) (ρ : ℤ → sq_matrix n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (i : ℤ) (z : vec_2 n K) :
    ρ i *ᵥ z ∈ wt L h i := by
  have : ad L K h * ρ i = (i : K) • ρ i := matrix_equality_from_weight_agreement hz fun j _ y hy => by
    rw [← mulVec_mulVec, smul_mulVec]
    by_cases hji : j = i
    · subst hji; rw [((hρ j j y hy).1 rfl)]; exact weight_space_eigenvalue_char.1 hy
    · rw [(hρ i j y hy).2 hji, mulVec_zero, smul_zero]
  rw [weight_space_eigenvalue_char, mulVec_mulVec, this, smul_mulVec]

theorem weight_space_decomposition_sum {c : ℕ} {h : vec_2 n K} (hz : bounded_representation_data L c h) (ρ : ℤ → sq_matrix n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (z : vec_2 n K) :
    z = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i *ᵥ z := by
  have h1 : (1 : sq_matrix n K) = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i := matrix_equality_from_weight_agreement hz fun j hj y hy => by
    rw [one_mulVec, Matrix.sum_mulVec, Finset.sum_eq_single j]
    · exact ((hρ j j y hy).1 rfl).symm
    · intro i _ hij; exact (hρ i j y hy).2 (Ne.symm hij)
    · intro hj'; exact absurd (Finset.mem_Icc.2 hj) hj'
  conv_lhs => rw [← one_mulVec z, h1]
  rw [Matrix.sum_mulVec]
end h_section_67

section h_section_3
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

theorem ad_dx_ad_h_commute : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h = ad L ℚ_[l] d.h * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.h *ᵥ d.x = 0 := by simpa [weight_space_eigenvalue_char] using d.ty.1.level_c_preservation.2.2.1
  exact (ad_commutes_on_annihilated_pair h0).symm

theorem ad_dx_preserves_range {y : vec_2 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.x *ᵥ y ∈ LinearMap.range d.e.mulVecLin := by
  rw [range_mulVecLin_fixed_point] at hy ⊢
  have : ad L ℚ_[l] d.x *ᵥ y = d.e *ᵥ (ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ y) := by
    conv_lhs => rw [← hy]
    rw [mulVec_mulVec, adjoint_x_times_e_identity d, ← mulVec_mulVec]
  rw [this, mulVec_mulVec, d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.1]

theorem ad_dh_preserves_range {y : vec_2 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.h *ᵥ y ∈ LinearMap.range d.e.mulVecLin :=
  range_mulVecLin_is_sub_ideal d d.h ((range_mulVecLin_fixed_point d).2 d.ty.1.mem.1) y hy

theorem large_weight_implies_zero {shifted_distance_log_sum_bound : ℕ} (hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c) {y : vec_2 n ℚ_[l]} {k : ℤ}
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (opaque_theorem_in_namespace_Y : y ∈ lo L (-d.h) (-1)) (hyx : y ∈ wt L d.x k)
    (hk : ¬ |k| ≤ 1) : y = 0 := by
  have hb : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) d.h := d.extract_witness_from_existential_bounded_field_degree_framework.1 d.h (by simp)
  choose ρ hρ using fun i : ℤ => hg d.h d.ty.1.level_c_preservation.1 hb {i}
  have h_one_le_rho_2 : ∀ i j, ∀ y ∈ wt L d.h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0) := fun i j y hy =>
    ⟨fun e => ((hρ i).2.2 j y hy).1 (by simp [e]), fun e => ((hρ i).2.2 j y hy).2 (by simpa using e)⟩
  rw [weight_space_decomposition_sum d.ty.1.level_c_preservation.1 ρ h_one_le_rho_2 y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ρ i *ᵥ y ∈ LinearMap.range d.e.mulVecLin := adjoin_element_preserves_submodule_weight_decomposition_proximity (hρ i).1 _ (fun z hz => ad_dh_preserves_range d hz) y hyV
  have h2 : ρ i *ᵥ y ∈ wt L d.x k :=
    adjoin_element_preserves_submodule_weight_decomposition_proximity (hρ i).1 (wt L d.x k) (fun z hz => commuting_matrix_preserves_weight_space_weight_decomposition_proximity_2 (ad_dx_ad_h_commute d).symm hz) y hyx
  have h3 := projection_into_weight_space d.ty.1.level_c_preservation.1 ρ h_one_le_rho_2 i y
  by_cases hi : i = 0
  · subst hi
    have hle : lo L (-d.h) (-1) ≤ LinearMap.ker (ρ 0).mulVecLin := iSup₂_le fun j hj z hz => by
      have := (h_one_le_rho_2 0 (-j) z (weight_negation_symmetry.1 hz)).2 (by omega)
      simpa using this
    simpa using hle opaque_theorem_in_namespace_Y
  · by_contra kernel_nonzero
    exact hk (d.ty.1.scale_factor _ i k ((range_mulVecLin_fixed_point d).1 h1) h3 h2 kernel_nonzero hi).1

theorem val_scaled_by_conjugated_t0 {shifted_distance_log_sum_bound : ℕ} (hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c) {y : vec_2 n ℚ_[l]} {r : ℝ} (hr : 0 ≤ r)
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (opaque_theorem_in_namespace_Y : y ∈ lo L (-d.h) (-1)) (hy : OpSubgroupStructure (p_adic_val l) r y) :
    OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound * r)) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨π, hπ⟩ := exists_orthogonal_idempotents_for_x d hg
  have hπ' : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) :=
    fun i j y hy => (hπ i).2.2 j y hy
  have hs := decompose_matrix_via_idempotents d π hπ' (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => t0_inv_acts_as_scalar_on_weight_i d hy)
  have hxh : ad L ℚ_[l] d.x * ad L ℚ_[l] (-d.h) = ad L ℚ_[l] (-d.h) * ad L ℚ_[l] d.x := by
    rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie, mul_neg, neg_mul, ad_dx_ad_h_commute d]
  have hB : (0 : ℝ) ≤ (l : ℝ) ^ a * (((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound * r) := mul_nonneg (by positivity) (mul_nonneg (by positivity) hr)
  rw [hs, Matrix.sum_mulVec]
  intro p
  rw [Finset.sum_apply]
  refine sum_bounded_by _ hB fun i _ => ?_
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]
  by_cases hk : |i| ≤ 1
  · have h1 : ‖(l : ℚ_[l]) ^ (-((a : ℤ) * i))‖ ≤ (l : ℝ) ^ a := by
      rw [Padic.norm_p_zpow, neg_neg, ← zpow_natCast]
      apply zpow_le_zpow_right₀ l_at_least_one_weight_decomposition_proximity_2
      have := abs_le.1 hk
      have ha : (0 : ℤ) ≤ a := by positivity
      nlinarith
    exact mul_le_mul h1 ((hπ i).2.1.fin_enum_to_poly_ring hy (by positivity) hr p) ((p_adic_val l).ν.nonneg _) (by positivity)
  · have h0 : π i *ᵥ y = 0 := large_weight_implies_zero d hg
      (adjoin_element_preserves_submodule_weight_decomposition_proximity (hπ i).1 _ (fun z hz => ad_dx_preserves_range d hz) y hyV)
      (adjoin_element_preserves_submodule_weight_decomposition_proximity (hπ i).1 (lo L (-d.h) (-1)) (fun z hz => commuting_matrix_preserves_low_space hxh (-1) hz) y opaque_theorem_in_namespace_Y)
      (projection_into_weight_space d.ty.1.level_c_preservation.2.1 π hπ' i y) hk
    rw [h0, Pi.zero_apply, AbsoluteValue.map_zero, mul_zero]; exact hB

end h_section_3

section section_name_21
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

theorem commute_conjugated_element {z : vec_2 n ℚ_[l]} {M : sq_matrix n ℚ_[l]} (hz : Commute (ad L ℚ_[l] z) M) {G' : degree_bound_transfer n l} (hG' : root_system_parameters L z G') :
    Commute G'.1 M := by
  rw [hG'.2]; unfold IsNilpotent.exp
  exact Commute.sum_left _ _ _ fun i _ => (hz.pow_left i).smul_left _

theorem t_inv_commutes_ad_h_prime : t⁻¹.1 * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * t⁻¹.1 := by
  obtain ⟨g_le_t, h_log_height_bound_2⟩ := t_in_G_and_fixes_h_prime d
  obtain ⟨⟨-, h_commutes_2⟩, -, -⟩ := group_element_diagonalizable_and_commutes g_le_t
  have log_height_from_proj : t⁻¹.1 *ᵥ d.h' = d.h' := by
    conv_lhs => rw [← h_log_height_bound_2]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [h_commutes_2, log_height_from_proj]

theorem conjugated_q_in_K_prime {shifted_distance_log_sum_bound extend_graph_with_multiplicities complex_valued_function C : ℕ} (hC : extend_graph_with_multiplicities + shifted_distance_log_sum_bound + complex_valued_function + 2 ≤ C) (hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c)
    (hgu : unipotent_radical_subgroup L ℚ_[l] ≤ G L ℚ_[l])
    (hconj : ∀ y g (k : degree_bound_transfer n l), root_system_parameters L y g → parabolic_automorphism_structure L k.1 → root_system_parameters L (k.1 *ᵥ y) (k * g * k⁻¹))
    (exp_nilpotent_intertiner : ∀ y, IsNilpotent (ad L ℚ_[l] y) → ∃ g, root_system_parameters L y g ∧ root_system_parameters L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ (l : ℝ) ^ β →
      OpSubgroupStructure (p_adic_val l) r y → lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ extend_graph_with_multiplicities * r) (g.1 - 1))
    {q : degree_bound_transfer n l} {y : vec_2 n ℚ_[l]} (hyV : y ∈ LinearMap.range d.e.mulVecLin) (opaque_theorem_in_namespace_Y : y ∈ lo L (-d.h) (-1))
    (hy : OpSubgroupStructure (p_adic_val l) (((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹) y) (hq : root_system_parameters L y q) :
    t⁻¹ * q * t ∈ d.K' := by
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_z : (l : ℝ) ≠ 0 := h_last_bound_4.ne'
  have corollary_Q : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨g_le_t, h_log_height_bound_2⟩ := t_in_G_and_fixes_h_prime d
  obtain ⟨⟨h_def_eq_2, h_commutes_2⟩, -, -⟩ := group_element_diagonalizable_and_commutes g_le_t
  have hQ : root_system_parameters L (t⁻¹.1 *ᵥ y) (t⁻¹ * q * t) := by simpa using hconj y q t⁻¹ hq h_commutes_2
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have norm_nonneg_z : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound * (((l : ℝ) ^ β) ^ complex_valued_function *
      ((l : ℝ) ^ (a + C * β))⁻¹)))) (t⁻¹.1 *ᵥ y) := by
    rw [hti, ← mulVec_mulVec]
    exact d.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.2.fin_enum_to_poly_ring (val_scaled_by_conjugated_t0 d hg hr0 hyV opaque_theorem_in_namespace_Y hy) corollary_Q (by positivity)
  have e1 : (l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound * (((l : ℝ) ^ β) ^ complex_valued_function *
      ((l : ℝ) ^ (a + C * β))⁻¹))) = ((l : ℝ) ^ β) ^ (shifted_distance_log_sum_bound + complex_valued_function + 1) / (l : ℝ) ^ (C * β) := by
    rw [pow_add (l : ℝ) a]; field_simp; ring
  have hz : OpSubgroupStructure (p_adic_val l) (((l : ℝ) ^ β) ^ (shifted_distance_log_sum_bound + complex_valued_function + 1) / (l : ℝ) ^ (C * β)) (t⁻¹.1 *ᵥ y) := e1 ▸ norm_nonneg_z
  have num_den_bound : ((l : ℝ) ^ β) ^ (shifted_distance_log_sum_bound + complex_valued_function + 1) / (l : ℝ) ^ (C * β) ≤ (l : ℝ) ^ β := by
    rw [div_le_iff₀ (pow_pos h_last_bound_4 _)]
    calc ((l : ℝ) ^ β) ^ (shifted_distance_log_sum_bound + complex_valued_function + 1) = (l : ℝ) ^ β * (l : ℝ) ^ ((shifted_distance_log_sum_bound + complex_valued_function) * β) := by ring
      _ ≤ (l : ℝ) ^ β * (l : ℝ) ^ (C * β) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by nlinarith)) corollary_Q
  have h_delta_bound_3 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (shifted_distance_log_sum_bound + complex_valued_function + 1) / (l : ℝ) ^ (C * β) := by positivity
  obtain ⟨g', h_g_prime_one, hg_at_two, g_prime_le_g3⟩ := exp_nilpotent_intertiner _ hQ.1
  have h_mem_univ : t⁻¹ * q * t = g' := conjugate_unique hQ h_g_prime_one
  obtain ⟨g'', exp_nilpotent_exists, -, h_nilpotent_intertiner⟩ := exp_nilpotent_intertiner (-(t⁻¹.1 *ᵥ y)) (by rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]; exact hQ.1.neg)
  have hQi : (t⁻¹ * q * t)⁻¹ = g'' := by rw [h_mem_univ]; exact conjugate_unique hg_at_two exp_nilpotent_exists
  have hε : ((l : ℝ) ^ β) ^ extend_graph_with_multiplicities * (((l : ℝ) ^ β) ^ (shifted_distance_log_sum_bound + complex_valued_function + 1) / (l : ℝ) ^ (C * β)) ≤ ‖(3 : ℚ_[l])‖ := by
    rw [← mul_div_assoc, ← pow_add]; exact exponential_decay_bound_weight_decomposition_proximity d _ C (by omega)
  have hn3 := norm_of_three_bounded (l := l)
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have h_q_plus_one_bound : lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t).1 - 1) := by
    rw [h3a, h_mem_univ]; exact matrix_norm_bound_monotone (g_prime_le_g3 _ h_delta_bound_3 num_den_bound hz) hε
  have card_lower_bound_3 : lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t)⁻¹.1 - 1) := by
    rw [h3a, hQi]; exact matrix_norm_bound_monotone (h_nilpotent_intertiner _ h_delta_bound_3 num_den_bound (fun i => by simpa using hz i)) hε
  have aeval_val_le_one : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (t⁻¹ * q * t).1 := approx_one_from_approx_identity h_q_plus_one_bound (by rw [h3a]; exact hn3.2)
  have h_two_le_q : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (t⁻¹ * q * t)⁻¹.1 := approx_one_from_approx_identity card_lower_bound_3 (by rw [h3a]; exact hn3.2)
  have group_decomp_witness : q ∈ G L ℚ_[l] := hgu (Subgroup.subset_closure ⟨y, hq⟩)
  have term_osxqzu : t⁻¹ * q * t ∈ G L ℚ_[l] := mul_mem (mul_mem (inv_mem g_le_t) group_decomp_witness) g_le_t
  have h_quotient_prop : t⁻¹ * q * t ∈ base_case_prop L l := show _ ∈ bounded_kernel_set L (p_adic_val l) ‖(3 : ℚ_[l])‖ from
    proximity_implies_group_membership term_osxqzu aeval_val_le_one h_two_le_q h_q_plus_one_bound card_lower_bound_3
  have h_action_zero : ad L ℚ_[l] d.h' *ᵥ (t⁻¹.1 *ᵥ y) = 0 := by
    have hy1 : d.e₁ *ᵥ y = y := fixed_point_e_implies_fixed_point_e1 d ((range_mulVecLin_fixed_point d).1 hyV)
    rw [mulVec_mulVec, ← t_inv_commutes_ad_h_prime d, ← mulVec_mulVec, ← hy1, mulVec_mulVec (M := ad L ℚ_[l] d.h'), h_prime_orthogonal_e1 d,
      zero_mulVec, mulVec_zero]
  have c1 : Commute (t⁻¹ * q * t).1 (ad L ℚ_[l] d.h') :=
    commute_conjugated_element (show Commute (ad L ℚ_[l] d.h') _ from ad_commutes_on_annihilated_pair h_action_zero).symm hQ
  have inv_mul_eq_one_2 : root_system_parameters L (-(t⁻¹.1 *ᵥ y)) (t⁻¹ * q * t)⁻¹ := by rw [h_mem_univ]; exact hg_at_two
  have ad_mul_vec_zero : ad L ℚ_[l] d.h' *ᵥ (-(t⁻¹.1 *ᵥ y)) = 0 := by rw [mulVec_neg, h_action_zero, neg_zero]
  have c2 : Commute (t⁻¹ * q * t)⁻¹.1 (ad L ℚ_[l] d.h') :=
    commute_conjugated_element (show Commute (ad L ℚ_[l] d.h') _ from ad_commutes_on_annihilated_pair ad_mul_vec_zero).symm inv_mul_eq_one_2
  have h_eta_3 : t⁻¹ * q * t ∈ peirce_condition L (p_adic_val l) d.h' ((l : ℝ) ^ a)⁻¹ := approx_contraction_implies_membership aeval_val_le_one h_two_le_q
    (fun i x hx s hs hxs => ⟨_, commuting_matrix_preserves_low_space c1.eq i hx, by simpa using aeval_val_le_one.fin_enum_to_poly_ring hxs zero_le_one hs,
      by rw [sub_self]; exact zero_vector_norm_bound (mul_nonneg (abs_nonneg _) hs)⟩)
    (fun i x hx s hs hxs => ⟨_, commuting_matrix_preserves_low_space c2.eq i hx, by simpa using h_two_le_q.fin_enum_to_poly_ring hxs zero_le_one hs,
      by rw [sub_self]; exact zero_vector_norm_bound (mul_nonneg (abs_nonneg _) hs)⟩)
  exact Subgroup.mem_inf.2 ⟨h_quotient_prop, h_eta_3⟩

end section_name_21

section w_section_2
variable {R : Type} [Ring R]
theorem product_idempotent_inverse_eq_one {k k' e : R} (h1 : k * k' = 1) (h3 : e * k = k * e) (h5 : e * e = e) :
    (e + (1 - e) * k) * (e + (1 - e) * k') = 1 := by
  linear_combination (norm := noncomm_ring) h5 - h5 * k' - k * h5 - h3 * e + (1 - e) * h1 + h5 * k * k' +
    (1 - e) * h3 * k'
theorem left_mul_idempotent_decomp {g g' e k : R} (h1 : g' * g = 1) (h3 : e * g = g * e) (hE : (1 - e) * g = (1 - e) * k) :
    (g' * e + (1 - e)) * g = e + (1 - e) * k := by
  linear_combination (norm := noncomm_ring) h1 * e + g' * h3 + hE
theorem commute_idempotent_decomp {u k e : R} (hu1 : e * u = u * e) (h_k_le_card : (1 - e) * k = k * (1 - e)) (trunc_error_bound_2 : (1 - e) * u = 1 - e)
    (u_exists_x : u * (1 - e) = 1 - e) : (e + (1 - e) * k) * u = u * (e + (1 - e) * k) := by
  linear_combination (norm := noncomm_ring) hu1 + h_k_le_card * u + k * trunc_error_bound_2 - u_exists_x * k - h_k_le_card
theorem mul_idempotent_times_complement {g e : R} (h5 : e * e = e) : (g * e + (1 - e)) * (1 - e) = 1 - e := by
  linear_combination (norm := noncomm_ring) h5 - g * h5
end w_section_2

section section_name_96
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

theorem commute_t0_inv_t_ad_h_prime : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') ∧ Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by
  obtain ⟨g_le_t, h_log_height_bound_2⟩ := t_in_G_and_fixes_h_prime d
  obtain ⟨⟨h_def_eq_2, -⟩, -, -⟩ := group_element_diagonalizable_and_commutes g_le_t
  have e_bound : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_def_eq_2, h_log_height_bound_2]
  have t_inv_commutes : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := t_inv_commutes_ad_h_prime d
  have commutes_t0 := commuting_with_x_implies_commutes_t0 d (M := ad L ℚ_[l] d.h') (commute_x_and_h_prime d).symm
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact commutes_t0.2.mul_left e_bound
  · rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]; exact t_inv_commutes.mul_left commutes_t0.1

theorem conjugate_list_prod (s : List (degree_bound_transfer n l)) (x : degree_bound_transfer n l) : x⁻¹ * s.prod * x = (s.map fun q => x⁻¹ * q * x).prod := by
  induction s with
  | nil => simp
  | cons q s ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; group

theorem valuation_bound_monotone_weight_decomposition_proximity_4 {c' : ℕ} {V : Submodule ℚ_[l] (vec_2 n ℚ_[l])} {h : vec_2 n ℚ_[l]} {r r' : ℝ} {u : degree_bound_transfer n l}
    (hu : submodule_extension_structure L (p_adic_val l) c' V h r u) (hr : r ≤ r') : submodule_extension_structure L (p_adic_val l) c' V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu
  exact ⟨s, h1, h2, fun g hg => by obtain ⟨y, hy, hyr, hex⟩ := h3 g hg; exact ⟨y, hy, vector_norm_bound_monotone hyr hr, hex⟩⟩

end section_name_96

section h_section_16
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

theorem conjugated_element_valuation_properties {C : ℕ} (hC : 4 ≤ C) {κ Y : degree_bound_transfer n l} (h_field_prop : κ ∈ peirce_condition L (p_adic_val l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹)
    (h_kappa_ge_one : lifting_condition_integrality_embedding_bounded (p_adic_val l) |((l : ℝ) ^ (C * β))⁻¹| (κ.1 - 1))
    (hY : Y.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ.1) * (d.t₀⁻¹ * t).1) :
    lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 Y.1 ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) ∧
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → OpSubgroupStructure (p_adic_val l) s x → ∃ y ∈ lo L d.h' i, OpSubgroupStructure (p_adic_val l) s y ∧
      OpSubgroupStructure (p_adic_val l) (|((l : ℝ) ^ a)⁻¹| * s) (Y.1 *ᵥ x - y) := by
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hb1 := l_pow_at_least_one (l := l) β
  have corollary_Q : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hm := d.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.1
  have hmi := d.extract_witness_from_existential_bounded_field_degree_framework.2.2.2.2
  have h_sum_elim_comp : lifting_condition_integrality_embedding_bounded (p_adic_val l) ((l : ℝ) ^ β) (1 - d.e₁) := norm_sub_closed (matrix_norm_bound_monotone identity_matrix_degree_zero hb1) d.extract_witness_from_existential_bounded_field_degree_framework.2.2.1
  have h_r_ne_zero : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 (pow_pos h_last_bound_4 _))
  have h_r_bound_le_qy : Y.1 - 1 = (d.t₀⁻¹ * t)⁻¹.1 * ((1 - d.e₁) * (κ.1 - 1)) * (d.t₀⁻¹ * t).1 := by
    rw [hY, show d.e₁ + (1 - d.e₁) * κ.1 = 1 + (1 - d.e₁) * (κ.1 - 1) by noncomm_ring, mul_add, add_mul, mul_one,
      Units.inv_mul, add_sub_cancel_left]
  have h_growth_bound_12 : ((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (pow_pos h_last_bound_4 _), one_mul, ← pow_mul]
    exact pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by nlinarith)
  have continuous_on_ball : lifting_condition_integrality_embedding_bounded (p_adic_val l) ((l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β) (Y.1 - 1) := by
    rw [h_r_bound_le_qy]; exact (hmi.mul (h_sum_elim_comp.mul h_kappa_ge_one corollary_Q (abs_nonneg _)) corollary_Q (by positivity)).mul hm (by positivity) corollary_Q
  have h3 := exponential_decay_bound_weight_decomposition_proximity d 3 C (by omega)
  have h_trdeg_mono : (l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    rw [h_r_ne_zero]; refine le_trans (le_of_eq ?_) h3; rw [div_eq_mul_inv]; ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have destructured_component : lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) := by rw [h3a]; exact matrix_norm_bound_monotone continuous_on_ball h_trdeg_mono
  have h_diag_nonneg : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 Y.1 := approx_one_from_approx_identity destructured_component (by rw [h3a]; exact (norm_of_three_bounded (l := l)).2)
  refine ⟨h_diag_nonneg, destructured_component, fun i x hx s hs hxs => ?_⟩
  obtain ⟨commute_t0_inv, commute_t0_inv_2⟩ := commute_t0_inv_t_ad_h_prime d
  have h_deriv_on_ratfunc := commuting_matrix_preserves_low_space commute_t0_inv.eq i hx
  obtain ⟨y₁, hy₁, -, nonzero_cond⟩ := contraction_approximation_in_low_space h_field_prop i _ h_deriv_on_ratfunc ((l : ℝ) ^ β * s) (mul_nonneg corollary_Q hs) (hm.fin_enum_to_poly_ring hxs corollary_Q hs)
  have ce : d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := d.cut.1 d.h'
  have c_i_in_E : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hy₀ : (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) ∈ lo L d.h' i :=
    commuting_matrix_preserves_low_space commute_t0_inv_2.eq i (Submodule.add_mem _ (commuting_matrix_preserves_low_space ce i h_deriv_on_ratfunc) (commuting_matrix_preserves_low_space c_i_in_E i hy₁))
  have h_sum_bound_4 : Y.1 *ᵥ x - (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) =
      (d.t₀⁻¹ * t)⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) - y₁)) := by
    rw [hY]; simp only [← mulVec_mulVec, add_mulVec, mulVec_sub, mulVec_add]; abel
  have h_alg_map_nonzero := hmi.fin_enum_to_poly_ring (h_sum_elim_comp.fin_enum_to_poly_ring nonzero_cond corollary_Q (mul_nonneg (abs_nonneg _) (mul_nonneg corollary_Q hs))) corollary_Q
    (mul_nonneg corollary_Q (mul_nonneg (abs_nonneg _) (mul_nonneg corollary_Q hs)))
  have hra : |((l : ℝ) ^ a)⁻¹| = ((l : ℝ) ^ a)⁻¹ := abs_of_pos (inv_pos.2 (pow_pos h_last_bound_4 _))
  have h_range_eq : |((l : ℝ) ^ (a + C * β))⁻¹| = ((l : ℝ) ^ a)⁻¹ * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (pow_pos h_last_bound_4 _)), pow_add, mul_inv]
  have hfin : (l : ℝ) ^ β * ((l : ℝ) ^ β * (|((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s))) ≤
      |((l : ℝ) ^ a)⁻¹| * s := by
    rw [h_range_eq, hra]
    calc _ = (((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹) * (((l : ℝ) ^ a)⁻¹ * s) := by ring
      _ ≤ 1 * (((l : ℝ) ^ a)⁻¹ * s) := mul_le_mul_of_nonneg_right h_growth_bound_12 (mul_nonneg (inv_nonneg.2 (by positivity)) hs)
      _ = _ := one_mul _
  rw [← h_sum_bound_4] at h_alg_map_nonzero
  exact approximate_weight_projection_exists h_diag_nonneg hs hxs hy₀ (vector_norm_bound_monotone h_alg_map_nonzero hfin)
    (by rw [hra]; exact inv_le_one_of_one_le₀ (one_le_pow₀ l_at_least_one_weight_decomposition_proximity_2)) (abs_nonneg _)

end h_section_16

section section_label_3
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}
  (d : bounded_valuation_data L l c a β B δ w t)

theorem exists_m1_in_intersection {g : degree_bound_transfer n l} (h_g_dominates : g ∈ G L ℚ_[l]) (hgh : g.1 *ᵥ d.h = d.h) (h_approx_bound_19 : w * g = g * w) {ε : ℝ}
    (hε0 : 0 ≤ ε) (h1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) ε (g.1 - 1)) (h2 : lifting_condition_integrality_embedding_bounded (p_adic_val l) ε (g⁻¹.1 - 1))
    (hε : ε * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖) :
    ∃ m₁ : degree_bound_transfer n l, m₁ ∈ base_case_prop L l ⊓ monotone_sub {δ.1, w.1} ∧ m₁⁻¹.1 = g⁻¹.1 * d.e₁ + (1 - d.e₁) := by
  obtain ⟨⟨h_prod_nonneg_2, h_alg_elem⟩, alg_elem_in_bot_over_alg_closed, g_continuous_at⟩ := group_element_diagonalizable_and_commutes h_g_dominates
  have he : d.e₁ * d.e₁ = d.e₁ := d.cut.2.1
  have c1 : d.e₁ * g.1 = g.1 * d.e₁ := alg_elem_in_bot_over_alg_closed _ d.cut.1
  have c2 : d.e₁ * g⁻¹.1 = g⁻¹.1 * d.e₁ := g_continuous_at _ d.cut.1
  let m₁ : degree_bound_transfer n l := ⟨g.1 * d.e₁ + (1 - d.e₁), g⁻¹.1 * d.e₁ + (1 - d.e₁), idempotent_unit_product (Units.mul_inv g) c2 he,
    idempotent_unit_product (Units.inv_mul g) c1 he⟩
  have h_in_ker : (1 - d.e₁) ∈ exists_commute L ℚ_[l] := by
    intro x; rw [sub_mul, mul_sub, one_mul, mul_one, d.cut.1 x]
  have h_log_height_bound_5 : parabolic_automorphism_structure L m₁.1 := fun x => by
    have hx : ad L ℚ_[l] (m₁.1 *ᵥ x) = g.1 * d.e₁ * ad L ℚ_[l] x * g⁻¹.1 + (1 - d.e₁) * ad L ℚ_[l] x := by
      show ad L ℚ_[l] ((g.1 * d.e₁ + (1 - d.e₁)) *ᵥ x) = _
      rw [add_mulVec, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, ← mulVec_mulVec, h_prod_nonneg_2.ad_linear_expansion (Units.mul_inv g), ad_of_matrix_vector_product d.cut.1, ad_of_matrix_vector_product h_in_ker]
      simp only [mul_assoc]
    rw [hx]
    exact idempotent_conjugation_identity_weight_decomposition_proximity (Units.inv_mul g) (d.cut.1 x) c1 c2 he
  have h_parabolic_automorphism : parabolic_automorphism_structure L m₁⁻¹.1 := h_log_height_bound_5.action_preserves_membership (Units.mul_inv m₁)
  have hcz : ∀ z ∈ exists_commute L ℚ_[l], z * m₁.1 = m₁.1 * z := fun z hz =>
    commute_idempotent_convex_combination (alg_elem_in_bot_over_alg_closed z hz) (commutativity_in_subalgebra (transition_matrix_nonsingular_weight_decomposition_proximity d) hz d.cut.1)
  have comm_in_ker : ∀ z ∈ exists_commute L ℚ_[l], z * m₁⁻¹.1 = m₁⁻¹.1 * z := fun z hz =>
    commute_idempotent_convex_combination (g_continuous_at z hz) (commutativity_in_subalgebra (transition_matrix_nonsingular_weight_decomposition_proximity d) hz d.cut.1)
  have subgroup_index_finite : m₁ ∈ G L ℚ_[l] := Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨h_log_height_bound_5, h_parabolic_automorphism⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 hcz, Submonoid.mem_centralizer_iff.2 comm_in_ker⟩⟩
  have corollary_Q : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_sum_elim_comp := d.extract_witness_from_existential_bounded_field_degree_framework.2.2.1
  have hm1 : m₁.1 - 1 = (g.1 - 1) * d.e₁ := by show g.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have exponential_inverse_for_level_two : m₁⁻¹.1 - 1 = (g⁻¹.1 - 1) * d.e₁ := by show g⁻¹.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have bound_iterated : lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(3 : ℚ_[l])‖| (m₁.1 - 1) := by rw [hm1, h3a]; exact matrix_norm_bound_monotone (h1.mul h_sum_elim_comp hε0 corollary_Q) hε
  have k_leq_R_bound : lifting_condition_integrality_embedding_bounded (p_adic_val l) |‖(3 : ℚ_[l])‖| (m₁⁻¹.1 - 1) := by rw [exponential_inverse_for_level_two, h3a]; exact matrix_norm_bound_monotone (h2.mul h_sum_elim_comp hε0 corollary_Q) hε
  have degree_triple := (norm_of_three_bounded (l := l)).2
  have h_one_le_pow : m₁ ∈ base_case_prop L l := show _ ∈ bounded_kernel_set L (p_adic_val l) ‖(3 : ℚ_[l])‖ from
    proximity_implies_group_membership subgroup_index_finite (approx_one_from_approx_identity bound_iterated (by rw [h3a]; exact degree_triple)) (approx_one_from_approx_identity k_leq_R_bound (by rw [h3a]; exact degree_triple)) bound_iterated k_leq_R_bound
  have tau_eval_bound : m₁.1 * (1 - d.e₁) = 1 - d.e₁ := mul_idempotent_times_complement he
  have e1_fixes_h : d.e₁ *ᵥ d.h = d.h := fixed_point_e_implies_fixed_point_e1 d d.ty.1.mem.1
  have h_inv_mul_vec : g⁻¹.1 *ᵥ d.h = d.h := by
    conv_lhs => rw [← hgh]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hfx : m₁ ∈ of_lb_and d.h := (Submonoid.mem_units_iff _ _).2
    ⟨by show (g.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, e1_fixes_h, hgh, sub_mulVec, one_mulVec, e1_fixes_h, sub_self, add_zero],
     by show (g⁻¹.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, e1_fixes_h, h_inv_mul_vec, sub_mulVec, one_mulVec, e1_fixes_h, sub_self, add_zero]⟩
  have hδ : m₁ ∈ monotone_sub {δ.1} := (d.ww.2.2 m₁ subgroup_index_finite).1 tau_eval_bound hfx
  have hwG := (group_element_diagonalizable_and_commutes d.ww.1).2
  have hwe : w.1 * d.e₁ = d.e₁ * w.1 := (hwG.1 _ d.cut.1).symm
  have h_weight_eq : w.1 * g.1 = g.1 * w.1 := by rw [← Units.val_mul, h_approx_bound_19, Units.val_mul]
  have comm_g_inv : w.1 * g⁻¹.1 = g⁻¹.1 * w.1 := by
    have : w * g⁻¹ = g⁻¹ * w := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, h_approx_bound_19, inv_mul_cancel_left]
    rw [← Units.val_mul, this, Units.val_mul]
  have hw1 : w.1 * m₁.1 = m₁.1 * w.1 := commute_idempotent_convex_combination h_weight_eq hwe
  have exists_lift_with_decomposition : w.1 * m₁⁻¹.1 = m₁⁻¹.1 * w.1 := commute_idempotent_convex_combination comm_g_inv hwe
  have h_local_choice := centralizer_of_set_element_commutes hδ
  have preservation : m₁ ∈ monotone_sub {δ.1, w.1} := (Submonoid.mem_units_iff _ _).2
    ⟨Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact h_local_choice.1 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hw1,
    Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact h_local_choice.2 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact exists_lift_with_decomposition⟩
  exact ⟨m₁, Subgroup.mem_inf.2 ⟨h_one_le_pow, preservation⟩, rfl⟩

end section_label_3

theorem main_conclusion_weight_decomposition_proximity (h_witness_74 : frobenius_lift_theta_axioms_bundle) (hU : filtered_lifting_statement) (hE : unipotent_surjection_statement) (hG : axiom_set_for_main_theorem) : step_5_property := by
  intro c
  obtain ⟨complex_valued_function, hCF⟩ := h_witness_74 c
  obtain ⟨closure_weighted_set, h_approx_9⟩ := hU c
  obtain ⟨extend_graph_with_multiplicities, hCE⟩ := hE c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := hG c
  refine ⟨2 * (extend_graph_with_multiplicities + shifted_distance_log_sum_bound + complex_valued_function + closure_weighted_set + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (p_adic_val l) _ d.ok.1
  have hU' := h_approx_9 n L ℚ_[l] (p_adic_val l) _ d.ok.1
  have h_k_exists_3 := hCE n L ℚ_[l] (p_adic_val l) _ d.ok.1
  have hg : spectral_decomposition_property_weight_decomposition_proximity L l β shifted_distance_log_sum_bound c := h_obtained_16 n L ℚ_[l] (p_adic_val l) _ d.ok.1
  intro k hk
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_l_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := l_pow_at_least_one β
  have corollary_Q : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_pow_bound_27 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos h_last_bound_4 _
  obtain ⟨h_ker_finrank_eq, h_second_constraint, -, h_multiple_constraint, multiple_constraints⟩ := element_in_multiple_constraints d hk
  obtain ⟨h_alg_map_mem, from_membership, hki⟩ := contraction_group_element_properties h_ker_finrank_eq
  obtain ⟨h_proximity_bound, h_proximity_3⟩ := group_element_proximity_bound h_ker_finrank_eq
  obtain ⟨⟨l_maps_to_zero, h_pair_5⟩, orthogonality_condition, commutes_result⟩ := group_element_diagonalizable_and_commutes h_alg_map_mem
  have hce := centralizer_of_set_element_commutes h_second_constraint
  have h_commute_10 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have h_nk_plus_k_bound : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have b_is_homogeneous : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) d.h := d.extract_witness_from_existential_bounded_field_degree_framework.1 d.h (by simp)
  have h_not_in_ideal_2 : d.h ∈ LinearMap.range d.e.mulVecLin := (range_mulVecLin_fixed_point d).2 d.ty.1.mem.1
  have hz := d.ty.1.level_c_preservation.1
  have h_r_ne_zero : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 h_pow_bound_27)
  have hz2 : bounded_representation_data L c (k⁻¹.1 *ᵥ d.h) := group_action_preserves_height_bound (g := k⁻¹) h_pair_5 hz
  have h_in_range : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (range_mulVecLin_fixed_point d).2 (by
    rw [mulVec_mulVec, h_commute_10, ← mulVec_mulVec, d.ty.1.mem.1])
  have degree_le_x : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h_fderiv_dot : OpSubgroupStructure (p_adic_val l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := h_proximity_3.fin_enum_to_poly_ring b_is_homogeneous (abs_nonneg _) corollary_Q
    rw [h_r_ne_zero, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ h_pow_bound_27 (pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have quadratic_form_bound_by_rank : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left corollary_Q (inv_le_one_of_one_le₀ (one_le_pow₀ l_at_least_one_weight_decomposition_proximity_2))
  have h_pow_le_pow_14 : ((l : ℝ) ^ β) ^ complex_valued_function ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have commutator_in_r : ((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos h_last_bound_4 _), one_mul]
    exact h_pow_le_pow_14.trans_lt (pow_lt_pow_right₀ h_l_ne_one (by have := d.ok.2; omega))
  have h_last_intro_3 : ∀ i, witt_congruence_pair (p_adic_val l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := group_action_preserves_lower_weight_space l_maps_to_zero (Submodule.mem_inf.1 hx).2; rwa [degree_le_x] at this
      obtain ⟨y, hy, unique_derivation_implies_homogeneous_irreducibility, h_y_decomp⟩ := contraction_approximation_in_low_space (inv_mem h_multiple_constraint) i _ hkx s hs (by simpa using from_membership.fin_enum_to_poly_ring hxs zero_le_one hs)
      refine ⟨y, hy, unique_derivation_implies_homogeneous_irreducibility, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at h_y_decomp; exact h_y_decomp
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(range_mulVecLin_fixed_point d).2 ?_, group_action_preserves_lower_weight_space h_pair_5 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, h_commute_10, ← mulVec_mulVec, (range_mulVecLin_fixed_point d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', h_infimum⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz b_is_homogeneous (range_mulVecLin_is_sub_ideal d) h_not_in_ideal_2 hr0 hrs quadratic_form_bound_by_rank).1
    (range_mulVecLin_no_center d) hz2 h_in_range h_fderiv_dot commutator_in_r h_last_intro_3

  have h_power_bound_17 : ((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := commutator_in_r.le.trans hb1
  have h_coeff_eq_11 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have r_le_lambda_sq : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ complex_valued_function * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have h_valuation_bound_13 : ((l : ℝ) ^ β) ^ complex_valued_function * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left corollary_Q (by rw [mul_inv_le_iff₀ h_pow_bound_27, one_mul]; exact h_pow_le_pow_14)
  have growth_parameters_bound : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using b_is_homogeneous i
  have map_cast_mul := (hU' _ d.h _ hz b_is_homogeneous (range_mulVecLin_is_sub_ideal d) h_not_in_ideal_2 h_coeff_eq_11 h_power_bound_17).2 u hu
  have h_prob_indep_4 := (hU' _ (-d.h) _ (weight_negation_preservation hz) growth_parameters_bound (range_mulVecLin_is_sub_ideal d) (neg_mem h_not_in_ideal_2) r_le_lambda_sq h_valuation_bound_13).2 u' hu'
  have h_preimage_mem := (hU' _ d.h _ hz b_is_homogeneous (range_mulVecLin_is_sub_ideal d) h_not_in_ideal_2 h_coeff_eq_11 h_power_bound_17).2 u⁻¹ map_cast_mul.2.2.1
  have unitary_apply := (hU' _ (-d.h) _ (weight_negation_preservation hz) growth_parameters_bound (range_mulVecLin_is_sub_ideal d) (neg_mem h_not_in_ideal_2) r_le_lambda_sq h_valuation_bound_13).2 u'⁻¹ h_prob_indep_4.2.2.1
  have huG : u ∈ G L ℚ_[l] := h_k_exists_3.1 map_cast_mul.1
  have h_u_in_gal : u' ∈ G L ℚ_[l] := h_k_exists_3.1 h_prob_indep_4.1
  have h_g_dominates : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem h_alg_map_mem huG) h_u_in_gal
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← h_infimum, degree_le_x]
  have hwk : w * k = k * w := Units.ext (by simpa using h_nk_plus_k_bound)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [decomposition_element_commutes_w d h_k_exists_3.2.1 hu]; group
  have g_inverse_lipschitz : k * u * (w * u') = k * u * u' * w := by rw [decomposition_element_commutes_w d h_k_exists_3.2.1 hu']; group
  have h_approx_bound_19 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans g_inverse_lipschitz)
  have w_nhds_subset : ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := exponential_decay_bound_weight_decomposition_proximity d (closure_weighted_set + complex_valued_function + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have epsilon_n_eq_one : ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (w_nhds_subset.trans (norm_of_three_bounded (l := l)).2)
  have epsilon_minus_one_mem : ((l : ℝ) ^ β) ^ closure_weighted_set * (((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ closure_weighted_set * (((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ h_pow_bound_27 (pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ closure_weighted_set * (((l : ℝ) ^ β) ^ complex_valued_function * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ closure_weighted_set * (((l : ℝ) ^ β) ^ complex_valued_function * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have h_eps_cubed_le_eps : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [h_r_ne_zero]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := matrix_norm_bound_monotone map_cast_mul.2.1 epsilon_minus_one_mem
  have unit_factorization_cond : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := h_prob_indep_4.2.1; rw [hε2] at this; exact this
  have h_one_le_k := matrix_norm_bound_monotone h_proximity_bound h_eps_cubed_le_eps
  have hku : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using approx_product_bound from_membership hu1 h_one_le_k hε0 hε0
  have hg1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using approx_product_bound (approx_one_from_approx_identity hku epsilon_n_eq_one) unit_factorization_cond hku hε0 hε0
  have hv1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := unitary_apply.2.1; rw [hε2] at this; exact this
  have global_presentation_existence_conjecture_trivial := matrix_norm_bound_monotone h_preimage_mem.2.1 epsilon_minus_one_mem
  have h_projection := matrix_norm_bound_monotone h_proximity_3 h_eps_cubed_le_eps
  have hvu : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using approx_product_bound (approx_one_from_approx_identity hv1 epsilon_n_eq_one) global_presentation_existence_conjecture_trivial hv1 hε0 hε0
  have h_delta_index_eq_one : lifting_condition_integrality_embedding_bounded (p_adic_val l) (((l : ℝ) ^ β) ^ (closure_weighted_set + complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using approx_product_bound (approx_one_from_approx_identity hvu epsilon_n_eq_one) h_projection hvu hε0 hε0
  obtain ⟨m₁, hm₁, h_m1_intersection⟩ := exists_m1_in_intersection d h_g_dominates hgh h_approx_bound_19 hε0 hg1 h_delta_index_eq_one w_nhds_subset
  have power_ineq : ((l : ℝ) ^ β) ^ complex_valued_function * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (complex_valued_function + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (complex_valued_function + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ l_at_least_one_weight_decomposition_proximity_2 (by
        calc C / 2 * β + β * (complex_valued_function + 1) = (C / 2 + (complex_valued_function + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (complex_valued_function + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ h_pow_bound_27, le_inv_mul_iff₀ (pow_pos h_last_bound_4 _)]; exact key
  have h_u_nonempty := valuation_bound_monotone_weight_decomposition_proximity_4 h_prob_indep_4.2.2.1 power_ineq

  obtain ⟨g_le_t, -⟩ := t_in_G_and_fixes_h_prime d
  have alg_elem_in_bot_over_alg_closed := (group_element_diagonalizable_and_commutes h_g_dominates).2.1
  have h_k_le_card : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, orthogonality_condition _ d.cut.1]
  have commute_mul : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, commutes_result _ d.cut.1]
  have trunc_error_bound_2 := (decomposition_element_commutes_one_minus_e1 d hu).2
  have h_transfer_witness := decomposition_element_commutes_one_minus_e1 d hu'
  have h_eval_factorization : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, h_k_le_card, mul_assoc k.1, trunc_error_bound_2, mul_assoc, h_transfer_witness.2]
  obtain ⟨k₂, h_degree_transfer, degree_transfer_eq⟩ : ∃ k₂ : degree_bound_transfer n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, product_idempotent_inverse_eq_one (Units.mul_inv k) (orthogonality_condition _ d.cut.1) d.cut.2.1, product_idempotent_inverse_eq_one (Units.inv_mul k) (commutes_result _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have h_two_g_le_km : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, h_m1_intersection, h_degree_transfer]; exact left_mul_idempotent_decomp (Units.inv_mul _) (alg_elem_in_bot_over_alg_closed _ d.cut.1) h_eval_factorization)
  have k_commutes : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, h_degree_transfer]
    exact commute_idempotent_decomp ((group_element_diagonalizable_and_commutes h_u_in_gal).2.1 _ d.cut.1) h_k_le_card h_transfer_witness.2 h_transfer_witness.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [h_two_g_le_km, ← k_commutes, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have counting_bound_for_subgroup_set := (commuting_with_x_implies_commutes_t0 d (d.cut.1 d.x)).1
  have h_32 := (t0_fixes_complement_e1 d).1
  have h_e_le_t : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left counting_bound_for_subgroup_set.symm).eq.trans h_32
  have commute_idempotent : ∀ κ : sq_matrix n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ h_kappa_agrees => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, counting_bound_for_subgroup_set.eq, h_32]
    have choice_q_H_pi_bound : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, h_kappa_agrees, mul_assoc, h_e_le_t]
    have h_scale_identity : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, choice_q_H_pi_bound, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [h_scale_identity]
  have boolean_component_weight : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, h_degree_transfer]; exact commute_idempotent _ h_k_le_card
  have tendsto_v : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, degree_transfer_eq]
    exact commute_idempotent _ commute_mul
  have A1 := conjugated_element_valuation_properties d (C := C) (by omega) multiple_constraints h_proximity_bound boolean_component_weight
  have A2 := conjugated_element_valuation_properties d (C := C) (by omega) (κ := k⁻¹) (inv_mem multiple_constraints) h_proximity_3 tendsto_v
  have h_m_le_gm : m₁ ∈ G L ℚ_[l] := (contraction_group_element_properties (Subgroup.mem_inf.1 hm₁).1).1
  have h_k2_mem : k₂ ∈ G L ℚ_[l] := h_two_g_le_km ▸ mul_mem (inv_mem h_m_le_gm) h_g_dominates
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ bounded_kernel_set L (p_adic_val l) ‖(3 : ℚ_[l])‖ from
      proximity_implies_group_membership (mul_mem (mul_mem (inv_mem g_le_t) h_k2_mem) g_le_t) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     approx_contraction_implies_membership A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, h_unit_valuation⟩ := map_cast_mul.2.2.1
    rw [hs, conjugate_list_prod]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := h_unit_valuation q hq
    exact conjugated_q_in_K_prime d (by omega) hg h_k_exists_3.1 h_k_exists_3.2.1 h_k_exists_3.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, h_u_nonempty, ?_⟩
  rw [hX]; exact mul_mem hA hB

end almost_complex_lattice_automorphic.weight_decomposition_proximity
