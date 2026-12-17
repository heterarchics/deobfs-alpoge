import Proofs.kronecker_product_matrix
import Proofs.exp_conjugation_automorphism
import Proofs.simultaneous_diagonalization
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
open Matrix Complex Filter Topology Metric
open almost_complex_lattice_automorphic.L NormedSpace
theorem exp_mul_vec_eq_implies_kernel {a : Type} [Fintype a] [DecidableEq a] {M x : Matrix a a ℝ} (hM : M.PosDef) (h : xᵀ * M = M * x)
    {v : a → ℝ} (e : exp x *ᵥ v = v) : x *ᵥ v = 0 := by
  by_contra h0
  have hd := exp_of_nilpotent_truncated_series x (M *ᵥ x *ᵥ v) v
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (f := fun s : ℝ => (M *ᵥ x *ᵥ v) ⬝ᵥ exp (s • x) *ᵥ v) one_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, one_smul, e]) fun t _ => hd t
  have h1 : exp (t • x) = exp ((t / 2) • x) * exp ((t / 2) • x) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have h2 : (exp ((t / 2) • x))ᵀ * M = M * exp ((t / 2) • x) := by
    rw [← Matrix.exp_transpose, show ((t / 2) • x)ᵀ = M * ((t / 2) • x) * M⁻¹ by
      rw [Matrix.mul_smul, ← h, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ hM.det_pos.ne'.isUnit, transpose_smul],
      Matrix.exp_conj _ _ hM.isUnit, nonsing_inv_mul_cancel_right _ _ hM.det_pos.ne'.isUnit]
  have h4 := mulVec_injective_iff_isUnit.2 (Matrix.isUnit_exp ((t / 2) • x))
  rw [h1] at ht
  clear hd h1 e
  generalize exp ((t / 2) • x) = g at h2 h4 ht
  generalize x *ᵥ v = w at h0 ht
  have h3 := hM.dotProduct_mulVec_pos (x := g *ᵥ w) fun h5 => h0 (h4 (h5.trans (mulVec_zero _).symm))
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, ← mulVec_mulVec, dotProduct_comm] at ht
  exact h3.ne' ht
variable {n : ℕ} {L : structure_alt_jac n} {x y h u v : Fin n → ℝ} {a b : ℝ}
variable (L) in
abbrev p_adic_condition (h : Fin n → ℝ) (a : ℝ) : Submodule ℝ (Fin n → ℝ) := Module.End.eigenspace (ad L ℝ h).mulVecLin a
theorem mem_wt_iff_eigenvalue : v ∈ p_adic_condition L h a ↔ ad L ℝ h *ᵥ v = a • v := Module.End.mem_eigenspace_iff
theorem ad_eigenspace_add (hu : u ∈ p_adic_condition L h a) (boolean_component_weight : v ∈ p_adic_condition L h b) : ad L ℝ u *ᵥ v ∈ p_adic_condition L h (a + b) := by
  rw [mem_wt_iff_eigenvalue] at *
  rw [twisted_discriminant, hu, boolean_component_weight, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, add_smul]
theorem ad_eigenspace_orthogonality (hu : u ∈ p_adic_condition L h a) (boolean_component_weight : v ∈ p_adic_condition L h b) (e : a + b ≠ 0) : u ⬝ᵥ transpose_relation L ℝ *ᵥ v = 0 := by
  have := ad_skew_orthogonality (L := L) h u v
  rw [mem_wt_iff_eigenvalue.1 hu, mem_wt_iff_eigenvalue.1 boolean_component_weight, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left e
theorem isometry_null_implies_zero (hy : y ∈ special_mu_set L) (e : v ⬝ᵥ transpose_relation L ℝ *ᵥ left_mult_conjugation L y *ᵥ v = 0) : v = 0 := by_contra fun h0 => by
  have := hy.2.dotProduct_mulVec_pos h0
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at this
  exact this.ne' (neg_eq_zero.2 e)
theorem existence_of_commuting_projection (hy : y ∈ special_mu_set L) (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    ∃ w ∈ W, ∀ u ∈ W, u ⬝ᵥ transpose_relation L ℝ *ᵥ left_mult_conjugation L y *ᵥ (v - w) = 0 := by
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := (Matrix.toLinearMap₂' ℝ (transpose_relation L ℝ * left_mult_conjugation L y)).flip
  have hB : ∀ w u, B w u = u ⬝ᵥ transpose_relation L ℝ *ᵥ left_mult_conjugation L y *ᵥ w := fun w u => by
    rw [mulVec_mulVec]; exact Matrix.toLinearMap₂'_apply' (transpose_relation L ℝ * left_mult_conjugation L y) u w
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.domRestrict₁₂ W W)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w hw =>
      Subtype.ext (isometry_null_implies_zero hy ((hB _ _).symm.trans (LinearMap.congr_fun hw w)))) ((B v).domRestrict W)
  exact ⟨w, w.2, fun u hu => by
    rw [← hB, map_sub, LinearMap.sub_apply, sub_eq_zero]; exact (LinearMap.congr_fun hw ⟨u, hu⟩).symm⟩
theorem involution_squared_is_identity (hy : y ∈ special_mu_set L) (v : Fin n → ℝ) : left_mult_conjugation L y *ᵥ left_mult_conjugation L y *ᵥ v = v := by
  rw [mulVec_mulVec, left_mult_involution hy.1, one_mulVec]
theorem adjoint_anti_commute (hy : y ∈ special_mu_set L) (e : left_mult_conjugation L y *ᵥ h = -h) :
    (ad L ℝ h)ᵀ * -(transpose_relation L ℝ * left_mult_conjugation L y) = -(transpose_relation L ℝ * left_mult_conjugation L y) * ad L ℝ h := by
  rw [mul_neg, neg_mul, ← mul_assoc, ad_transpose_anti_commute, mul_assoc (transpose_relation L ℝ) (left_mult_conjugation L y), left_mult_matrix_is_invertible hy.1 h, e, ad_negation_simultaneous_diagonalization_lie]
  simp only [neg_mul, mul_neg, mul_assoc]
theorem eigenspace_neg_eigenvalue (hy : y ∈ special_mu_set L) (e : left_mult_conjugation L y *ᵥ h = -h) (boolean_component_weight : v ∈ p_adic_condition L h a) : left_mult_conjugation L y *ᵥ v ∈ p_adic_condition L h (-a) := by
  have := (left_mult_matrix_is_invertible hy.1).commutator_x h v
  rw [mem_wt_iff_eigenvalue.1 boolean_component_weight, e, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_smul] at this
  rw [mem_wt_iff_eigenvalue, neg_smul, this, neg_neg]

theorem exp_conjugation_identity_lie_algebra_matrix_bounds (hy : y ∈ special_mu_set L) (e : left_mult_conjugation L y *ᵥ v = -v) : left_mult_conjugation L y * exp (-ad L ℝ v) * left_mult_conjugation L y = exp (ad L ℝ v) := by
  have h2 := left_mult_involution hy.1
  have := Matrix.exp_conj (left_mult_conjugation L y) (-ad L ℝ v) (IsUnit.of_mul_eq_one _ h2)
  rw [inv_eq_right_inv h2] at this
  rw [← this, ← ad_negation_simultaneous_diagonalization_lie, ← (left_mult_matrix_is_invertible hy.1).ad_linear_expansion h2, mulVec_neg, e, neg_neg]

variable (L) in
structure principal_element_conditions (x h : Fin n → ℝ) : Prop where
  mem : x ∈ special_mu_set L
  p : left_mult_conjugation L x *ᵥ h = -h
  three_way_shifted_sum : ad L ℝ h ^ 3 *ᵥ x = ad L ℝ h *ᵥ x
  scale_factor : ad L ℝ h * (ad L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad L ℝ h ^ 2 - 1) = 0
variable (L) in
def twist_unit (h : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {w | ∃ u ∈ p_adic_condition L h 1, ∃ z, w = ad L ℝ u *ᵥ z}
namespace principal_element_conditions
variable (t : principal_element_conditions L x h)
include t
theorem up (boolean_component_weight : v ∈ p_adic_condition L h a) (ha : 0 < a) : v = 0 ∨ a = 1 ∨ a = 2⁻¹ := by
  have h1 := congrArg (· *ᵥ v) t.scale_factor
  have h2 : (a * (a + 1) * (2 * a + 1) * ((a - 1) * (2 * a - 1))) • v = 0 := by
    simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, sq, one_mulVec, mem_wt_iff_eigenvalue.1 boolean_component_weight, mulVec_smul, mulVec_sub,
      zero_mulVec] at h1
    rw [← h1]
    module
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Or.inr ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))).imp (fun h => by linarith)
      fun h => by linarith)
  · exact Or.inl h3
theorem tower_one_lower_bound (boolean_component_weight : v ∈ p_adic_condition L h a) (ha : 1 < a) : v = 0 :=
  (t.up boolean_component_weight (by linarith)).resolve_right (by rintro (h | h) <;> linarith)
theorem eigenspace_decomposition_ad_eigenspace_trichotomy (boolean_component_weight : v ∈ p_adic_condition L h a) (ha : 0 < a) : v ∈ p_adic_condition L h 1 ⊔ p_adic_condition L h 2⁻¹ := by
  rcases t.up boolean_component_weight ha with rfl | rfl | rfl
  exacts [zero_mem _, Submodule.mem_sup_left boolean_component_weight, Submodule.mem_sup_right boolean_component_weight]
theorem e_is_idempotent : ad L ℝ x *ᵥ ad L ℝ h *ᵥ x = h := by
  have := t.p
  rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie x h, mulVec_neg] at this
  linear_combination (norm := module) (-2⁻¹ : ℝ) • this
theorem threshold_count : ∃ p ∈ p_adic_condition L h 1, ∃ m ∈ p_adic_condition L h (-1), ad L ℝ h *ᵥ x = p + m ∧ h = (2 : ℝ) • ad L ℝ p *ᵥ m := by
  have h1 := t.three_way_shifted_sum
  have h2 := t.e_is_idempotent
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  set r := ad L ℝ h *ᵥ x with hr
  have hp : (2⁻¹ : ℝ) • (r + ad L ℝ h *ᵥ r) ∈ p_adic_condition L h 1 := by
    rw [mem_wt_iff_eigenvalue, mulVec_smul, mulVec_add, h1]; module
  have hm : (2⁻¹ : ℝ) • (r - ad L ℝ h *ᵥ r) ∈ p_adic_condition L h (-1) := by
    rw [mem_wt_iff_eigenvalue, mulVec_smul, mulVec_sub, h1]; module
  refine ⟨_, hp, _, hm, by module, ?_⟩
  have h3 := twisted_discriminant (L := L) h x r
  rw [h2, ← hr, ad_self_zero, ad_self_zero, zero_add] at h3
  have h4 := twisted_discriminant (L := L) h x (ad L ℝ h *ᵥ r)
  rw [← h3, mulVec_zero, h1, h2, ← hr] at h4
  simp only [ad_smul_linear_bilinear_symplectic_bounds, ad_additive_adjoint_structure_constants, smul_mulVec, add_mulVec, mulVec_smul, mulVec_sub, ad_self_zero, ad_antisymmetric_simultaneous_diagonalization_lie (ad L ℝ h *ᵥ r) r]
  linear_combination (norm := module) (-1 : ℝ) • h4
theorem unit_factor_two (boolean_component_weight : v ∈ p_adic_condition L h 2⁻¹) : v ∈ twist_unit L h := by
  obtain ⟨p, hp, m, hm, -, e⟩ := t.threshold_count
  have h1 := twisted_discriminant (L := L) p m v
  have h2 := mem_wt_iff_eigenvalue.1 boolean_component_weight
  rw [t.tower_one_lower_bound (ad_eigenspace_add hp boolean_component_weight) (by norm_num), mulVec_zero, add_zero] at h1
  rw [e, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ← h1] at h2
  exact (Submodule.smul_mem_iff _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)).1
    (h2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, _, rfl⟩))
theorem p_adic_norm_formula (hy : y ∈ special_mu_set L) (e : ad L ℝ h *ᵥ left_mult_conjugation L y *ᵥ h = 0) : left_mult_conjugation L y *ᵥ h = -h := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists t.mem.2 (adjoint_anti_commute t.mem t.p)
  refine ad_L_injective_char_zero hy ((c.ext' fun a _ v boolean_component_weight => ?_).trans (ad_negation_simultaneous_diagonalization_lie h).symm)
  rw [neg_mulVec, boolean_component_weight, ← add_eq_zero_iff_eq_neg]
  have h1 : ad L ℝ (left_mult_conjugation L y *ᵥ h) *ᵥ v + a • v ∈ p_adic_condition L h a := add_mem
    (by simpa using ad_eigenspace_add (mem_wt_iff_eigenvalue.2 (e.trans (zero_smul ℝ _).symm)) (mem_wt_iff_eigenvalue.2 boolean_component_weight)) (Submodule.smul_mem _ _ (mem_wt_iff_eigenvalue.2 boolean_component_weight))
  refine isometry_null_implies_zero hy ?_
  have h2 := ad_skew_orthogonality (L := L) h (ad L ℝ (left_mult_conjugation L y *ᵥ h) *ᵥ v + a • v) (left_mult_conjugation L y *ᵥ v)
  rw [mem_wt_iff_eigenvalue.1 h1, smul_dotProduct] at h2
  rw [mulVec_add, (left_mult_matrix_is_invertible hy.1).commutator_x, involution_squared_is_identity hy, mulVec_smul, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h2,
    add_neg_cancel]
theorem co_exp_ad_eq_xi (hy : y ∈ affine_set L x) : ∃ b ∈ twist_unit L h, ∃ a ∈ twist_unit L h, ∃ y' ∈ affine_set L x, left_mult_conjugation L y' *ᵥ h = -h ∧
    y = exp (ad L ℝ b) *ᵥ exp (ad L ℝ a) *ᵥ y' := by
  have hy0 : y ∈ special_mu_set L := connectedComponentIn_subset _ _ hy
  obtain ⟨c⟩ := simultaneous_diagonalization_exists t.mem.2 (adjoint_anti_commute t.mem t.p)
  obtain ⟨_, hw, hk⟩ := existence_of_commuting_projection hy0 (p_adic_condition L h 1 ⊔ p_adic_condition L h 2⁻¹) h
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  set k := left_mult_conjugation L y *ᵥ (h - (b + a)) with hk'
  have h1 : ∀ s, s < 0 → c.E s *ᵥ k = 0 := fun s hs => isometry_null_implies_zero t.mem (by
    have h2 := eigenspace_neg_eigenvalue t.mem t.p (mem_wt_iff_eigenvalue.2 (c.spectral_idempotent_eigenvector s k))
    have h3 := hk _ (t.eigenspace_decomposition_ad_eigenspace_trichotomy h2 (neg_pos.2 hs))
    rw [← c.spectral_decomposition_identity k, mulVec_sum (transpose_relation L ℝ), dotProduct_sum, c.spectral_decomposition_identity, Finset.sum_eq_single s
      (fun s' _ e => ad_eigenspace_orthogonality h2 (mem_wt_iff_eigenvalue.2 (c.spectral_idempotent_eigenvector s' k)) fun h => e (by linarith))
      fun e => by rw [c.spectral_idempotent_zero_outside_spectrum e, zero_mulVec, mulVec_zero (transpose_relation L ℝ), dotProduct_zero]] at h3
    rwa [dot_product_symmetry])
  have h2 : ad L ℝ (h - (b + a)) *ᵥ k ∈ p_adic_condition L h 1 ⊔ p_adic_condition L h 2⁻¹ := by
    rw [← c.spectral_decomposition_identity k, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h3 := mem_wt_iff_eigenvalue.2 (c.spectral_idempotent_eigenvector s k)
    rcases lt_or_ge s 0 with hs | hs
    · rw [h1 s hs, mulVec_zero]
      exact zero_mem _
    rw [ad_subtractive_simultaneous_diagonalization_lie, ad_additive_adjoint_structure_constants, sub_mulVec, add_mulVec, c.spectral_idempotent_eigenvector]
    refine sub_mem ?_ (add_mem (t.eigenspace_decomposition_ad_eigenspace_trichotomy (ad_eigenspace_add hb h3) (by linarith)) (t.eigenspace_decomposition_ad_eigenspace_trichotomy (ad_eigenspace_add ha h3) (by linarith)))
    rcases hs.eq_or_lt with rfl | hs
    exacts [by rw [zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (t.eigenspace_decomposition_ad_eigenspace_trichotomy h3 hs)]
  have h3 : ad L ℝ (h - (b + a)) *ᵥ k = 0 := isometry_null_implies_zero hy0 (by
    rw [(left_mult_matrix_is_invertible hy0.1).commutator_x, ← hk', show left_mult_conjugation L y *ᵥ k = _ from involution_squared_is_identity hy0 _, ad_antisymmetric_simultaneous_diagonalization_lie k]
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h2
    rw [← e]
    simp only [mulVec_neg, dotProduct_neg, mulVec_add, add_dotProduct, dotProduct_add, ad_eigenspace_orthogonality hp hp (by norm_num),
      ad_eigenspace_orthogonality hp hq (by norm_num), ad_eigenspace_orthogonality hq hp (by norm_num), ad_eigenspace_orthogonality hq hq (by norm_num), add_zero, neg_zero])
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_smul, mem_wt_iff_eigenvalue.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.tower_one_lower_bound (ad_eigenspace_add hb ha) (by norm_num), ad_antisymmetric_simultaneous_diagonalization_lie, mem_wt_iff_eigenvalue.1 hb]; module
  have g_inverse_lipschitz : (exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a))) *ᵥ h = h - (b + a) := by
    rw [← mulVec_mulVec, exp_le_two_pow (v := h) (by rw [e1, mulVec_neg, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ad_self_zero]; simp), e1,
      exp_le_two_pow (by rw [e2, mulVec_neg, ad_self_zero, neg_zero]), e2]
    abel
  have hν := (exp_conjugation_formula (L := L) b).mul (exp_conjugation_formula ((2 : ℝ) • a))
  have eventually_property_c_at_top : exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a)) * (exp (ad L ℝ (-((2 : ℝ) • a))) * exp (ad L ℝ (-b))) = 1 := by
    rw [ad_negation_simultaneous_diagonalization_lie, ad_negation_simultaneous_diagonalization_lie, mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), exp_delta_mul_exp_neg_delta, one_mul, exp_delta_mul_exp_neg_delta]
  have hy' := exp_ad_preserves_set (-((2 : ℝ) • a)) (exp_ad_preserves_set (-b) hy)
  have hy1 := connectedComponentIn_subset _ _ hy'
  refine ⟨b, Submodule.subset_span ⟨b, hb, -h, by rw [mulVec_neg, ad_antisymmetric_simultaneous_diagonalization_lie, mem_wt_iff_eigenvalue.1 hb]; module⟩, _,
    Submodule.smul_mem _ 2 (t.unit_factor_two ha), _, hy', t.p_adic_norm_formula hy1 ?_, by simp only [mulVec_mulVec, ← mul_assoc] at eventually_property_c_at_top ⊢; rw [eventually_property_c_at_top, one_mulVec]⟩
  have bounded_height_and_index_main_implication := mul_eq_one_comm.1 eventually_property_c_at_top
  have nonzero_weight_existence_main_implication_chains_2 := (hν.action_preserves_membership eventually_property_c_at_top).commutator_x (h - (b + a)) k
  rw [h3, mulVec_zero, ← g_inverse_lipschitz, mulVec_mulVec h, bounded_height_and_index_main_implication, one_mulVec] at nonzero_weight_existence_main_implication_chains_2
  rw [mulVec_mulVec y, (hν.action_preserves_membership eventually_property_c_at_top).left_mult_conjugation bounded_height_and_index_main_implication, ← mulVec_mulVec h, ← mulVec_mulVec, g_inverse_lipschitz, ← hk', ← nonzero_weight_existence_main_implication_chains_2]
theorem Iwasawa_decomposition (hc : ∀ y ∈ affine_set L x, ∃ Y, left_mult_conjugation L x *ᵥ Y = -Y ∧ y = exp (ad L ℝ Y) *ᵥ x) (hy : y ∈ affine_set L x) :
    ∃ b ∈ twist_unit L h, ∃ a ∈ twist_unit L h, ∃ l ∈ twist_unit L h, ∃ Y, left_mult_conjugation L x *ᵥ Y = -Y ∧ (∀ u ∈ p_adic_condition L h 1, ad L ℝ Y *ᵥ u = 0) ∧
      ad L ℝ Y *ᵥ h = 0 ∧ ad L ℝ Y *ᵥ ad L ℝ h *ᵥ x = 0 ∧
      y = (exp (ad L ℝ b) * exp (ad L ℝ a) * exp (ad L ℝ l) * exp (ad L ℝ Y)) *ᵥ x := by
  obtain ⟨b, hb, a, ha, y', hy', e, rfl⟩ := t.co_exp_ad_eq_xi hy
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩ := hc y' hy'
  have hθ := left_mult_matrix_is_invertible t.mem.1
  have h_theta_bound_2 := left_mult_involution t.mem.1
  have h1 := exp_conjugation_identity_lie_algebra_matrix_bounds t.mem one_point_weighted_sum_probabilistic_independence_bounds
  have h2 : Z ∈ p_adic_condition L h 0 := by
    have h3 := exp_mul_vec_eq_implies_kernel t.mem.2 (x := ad L ℝ (Z + Z)) (v := h) (adjoint_anti_commute t.mem (by rw [mulVec_add, one_point_weighted_sum_probabilistic_independence_bounds, neg_add])) (by
      rw [ad_additive_adjoint_structure_constants, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
      nth_rw 2 [← h1]
      rw [← mul_assoc, ← mul_assoc, ← (exp_conjugation_formula Z).left_mult_conjugation (exp_delta_mul_exp_neg_delta _), ← mulVec_mulVec, t.p, mulVec_neg, e, neg_neg])
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_add] at h3
    rw [mem_wt_iff_eigenvalue]
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h3
  let 𝔩 := Submodule.span ℝ {w | ∃ u ∈ p_adic_condition L h 1, ∃ z ∈ p_adic_condition L h 1, w = ad L ℝ u *ᵥ left_mult_conjugation L x *ᵥ z}
  have l1 : 𝔩 ≤ 𝔩.comap (left_mult_conjugation L x).mulVecLin ⊓ (p_adic_condition L h 0 ⊓ twist_unit L h) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    refine ⟨?_, by simpa using ad_eigenspace_add hu (eigenspace_neg_eigenvalue t.mem t.p hz), Submodule.subset_span ⟨u, hu, _, rfl⟩⟩
    show left_mult_conjugation L x *ᵥ _ ∈ 𝔩
    rw [hθ.commutator_x, involution_squared_is_identity t.mem, ad_antisymmetric_simultaneous_diagonalization_lie]
    exact neg_mem (Submodule.subset_span ⟨z, hz, u, hu, rfl⟩))
  obtain ⟨l, hl, h3⟩ := existence_of_commuting_projection t.mem 𝔩 Z
  have h_theta_prop : ∀ u v, (left_mult_conjugation L x *ᵥ u) ⬝ᵥ transpose_relation L ℝ *ᵥ left_mult_conjugation L x *ᵥ v = u ⬝ᵥ transpose_relation L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hθ.transpose_relation h_theta_bound_2]
  have h4 : ∀ u ∈ 𝔩, u ⬝ᵥ transpose_relation L ℝ *ᵥ (Z - l) = 0 := fun u hu => (h_theta_prop _ _).symm.trans (h3 _ (l1 hu).1)
  have h5 : left_mult_conjugation L x *ᵥ (Z - l) = -(Z - l) := eq_neg_of_add_eq_zero_left (isometry_null_implies_zero t.mem (by
    have hm : left_mult_conjugation L x *ᵥ (Z - l) + (Z - l) ∈ 𝔩 := by
      rw [mulVec_sub, one_point_weighted_sum_probabilistic_independence_bounds, show -Z - left_mult_conjugation L x *ᵥ l + (Z - l) = -(left_mult_conjugation L x *ᵥ l + l) by abel]
      exact neg_mem (add_mem (l1 hl).1 hl)
    rw [mulVec_add, involution_squared_is_identity t.mem, mulVec_add, dotProduct_add, h4 _ hm, h3 _ hm, add_zero]))
  have reduction_coordinate_height_dichotomy : ∀ u ∈ p_adic_condition L h 1, ad L ℝ (Z - l) *ᵥ u = 0 := fun u hu => isometry_null_implies_zero t.mem (by
    have h7 := h4 _ (Submodule.subset_span ⟨u, hu, _, zero_add (1 : ℝ) ▸ ad_eigenspace_add (sub_mem h2 (l1 hl).2.1) hu, rfl⟩)
    rw [ad_skew_orthogonality, dot_product_symmetry, ad_antisymmetric_simultaneous_diagonalization_lie u, neg_dotProduct, neg_neg] at h7
    exact h7)
  have h7 : ∀ u ∈ p_adic_condition L h 1, ad L ℝ (Z - l) *ᵥ left_mult_conjugation L x *ᵥ u = 0 := fun u hu => by
    have := hθ.commutator_x (Z - l) u
    rwa [reduction_coordinate_height_dichotomy u hu, mulVec_zero, h5, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, eq_comm, neg_eq_zero] at this
  have z_sub_x_ne_zero : ad L ℝ (Z - l) *ᵥ l = 0 := Submodule.span_le (p := LinearMap.ker (ad L ℝ (Z - l)).mulVecLin) |>.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    show ad L ℝ (Z - l) *ᵥ _ = 0
    rw [twisted_discriminant, reduction_coordinate_height_dichotomy u hu, h7 z hz, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]) hl
  obtain ⟨p, hp, m, hm, e1, -⟩ := t.threshold_count
  refine ⟨b, hb, a, ha, l, (l1 hl).2.2, Z - l, h5, reduction_coordinate_height_dichotomy, ?_, ?_, ?_⟩
  · rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_wt_iff_eigenvalue.1 (sub_mem h2 (l1 hl).2.1), zero_smul, neg_zero]
  · rw [e1, mulVec_add, reduction_coordinate_height_dichotomy p hp, ← involution_squared_is_identity t.mem m, h7 _ (neg_neg (1 : ℝ) ▸ eigenspace_neg_eigenvalue t.mem t.p hm), add_zero]
  · rw [mul_assoc _ (exp (ad L ℝ l)), ← Matrix.exp_add_of_commute _ _
      (sub_eq_zero.1 ((ad_antisymmetry_lie_algebra_adjoint_properties (Z - l) l).symm.trans (by rw [z_sub_x_ne_zero, ad_zero_simultaneous_diagonalization_lie]))).symm, ← ad_additive_adjoint_structure_constants, add_sub_cancel, mulVec_mulVec,
      mulVec_mulVec]
end principal_element_conditions

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
