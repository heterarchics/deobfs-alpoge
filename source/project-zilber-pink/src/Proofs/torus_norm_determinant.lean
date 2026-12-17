import Proofs.poincare_kernel_distance
import Proofs.posdef_matrix_determinant_bounds
import Proofs.group_action_period_domain
import Proofs.tau_matrix_decomposition
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace automorphic_forms.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds automorphic_forms.is_regular_zero Filter Topology Metric
variable {g : ℕ}

instance group_mul_action_instance (g : ℕ) : MulAction (multiplicative_submultiplicative g) (symm_implies g) where
  smul γ τ := ⟨multiplicative_action_instance γ.1 τ.1, group_action_preserves_subset γ τ.2⟩
  one_smul _ := Subtype.ext gl_rep_one
  mul_smul a b τ := Subtype.ext (action_composition_group_action_height_bounds_2 a b τ.2)
def mul_preservation (τ σ : triplet_structure g) : ℂ := (-I • (τ - conjugate_tau σ)).det
def q_nonneg (τ : triplet_structure g) : ℝ := √(2 ^ g * (τ.map im).det)
def apply_group_element_at_index (τ : triplet_structure g) : matrix_over g ℂ := fromCols (extract_row_from_torus τ) (extract_row_from_torus (conjugate_tau τ))
theorem norm_positive_and_squared {τ : triplet_structure g} (h : τ ∈ symm_implies g) : 0 < q_nonneg τ ∧ q_nonneg τ * q_nonneg τ = 2 ^ g * (τ.map im).det :=
  have p : 0 < 2 ^ g * (τ.map im).det := mul_pos (by positivity) h.2.det_pos
  ⟨Real.sqrt_pos.2 p, Real.mul_self_sqrt p.le⟩
theorem self_pair_equals_norm_squared {τ : triplet_structure g} (h : τ ∈ symm_implies g) : mul_preservation τ τ = (q_nonneg τ * q_nonneg τ : ℝ) := by
  have e : -I • (τ - conjugate_tau τ) = ofRealHom.mapMatrix ((2 : ℝ) • τ.map im) := by
    ext i j
    apply Complex.ext <;> simp [conjugate_tau, two_mul]
  rw [mul_preservation, e, ← RingHom.map_det, det_smul, Fintype.card_fin, (norm_positive_and_squared h).2]
  rfl
theorem pair_height_add {a b : triplet_structure g} {s t : ℂ} {A B : matrix_over g ℂ} (ha : A * extract_row_from_torus a = s • extract_row_from_torus a) (hb : B * extract_row_from_torus b = t • extract_row_from_torus b)
    (hA : (J (Fin g) ℂ * A)ᵀ = J (Fin g) ℂ * A) (h : aᵀ = a) :
    (extract_row_from_torus a)ᵀ * ((2 : ℂ)⁻¹ • (-(J (Fin g) ℂ * B) + -(J (Fin g) ℂ * A))) * extract_row_from_torus b = (2⁻¹ * (s - t)) • (b - a) := by
  have e : (extract_row_from_torus a)ᵀ * (J (Fin g) ℂ * extract_row_from_torus b) = b - a := by
    simp [extract_row_from_torus, J, transpose_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows, h, sub_eq_neg_add]
  have e1 : (extract_row_from_torus a)ᵀ * (J (Fin g) ℂ * A) = -(s • ((extract_row_from_torus a)ᵀ * J (Fin g) ℂ)) := by
    rw [← hA, ← transpose_mul, Matrix.mul_assoc, ha, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
      Matrix.mul_neg, smul_neg]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, e1]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hb, Matrix.mul_smul, e]
  module
theorem conjugate_matrix_map (τ : triplet_structure g) : (extract_row_from_torus τ).map (starRingEnd ℂ) = extract_row_from_torus (conjugate_tau τ) := by
  ext (i | i) j <;> simp [extract_row_from_torus, conjugate_tau, one_apply, apply_ite (starRingEnd ℂ)]
theorem conjugate_involution (τ : triplet_structure g) : conjugate_tau (conjugate_tau τ) = τ := Matrix.ext fun _ _ => Complex.conj_conj _
theorem eigenvalue_and_symmetry_properties {τ : triplet_structure g} (h : τ ∈ symm_implies g) : toC (cast_to_complex τ) * extract_row_from_torus τ = I • extract_row_from_torus τ ∧
    toC (cast_to_complex τ) * extract_row_from_torus (conjugate_tau τ) = -I • extract_row_from_torus (conjugate_tau τ) ∧ toC (neg_j_times_tau τ) = -(J (Fin g) ℂ * toC (cast_to_complex τ)) ∧
    (J (Fin g) ℂ * toC (cast_to_complex τ))ᵀ = J (Fin g) ℂ * toC (cast_to_complex τ) := by
  obtain ⟨-, -, h1, -, h2⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h
  have e : toC (cast_to_complex τ) * extract_row_from_torus τ = I • extract_row_from_torus τ := (h2 _).2 rfl
  have left_kernel_of_one_minus_eps : (J (Fin g) ℝ).map ofRealHom = J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  have g_inverse_lipschitz : toC (neg_j_times_tau τ) = -(J (Fin g) ℂ * toC (cast_to_complex τ)) := by
    rw [← left_kernel_of_one_minus_eps]
    exact (Matrix.map_neg _ (map_neg ofRealHom) _).trans (congrArg Neg.neg (Matrix.map_mul (f := ofRealHom)))
  refine ⟨e, ?_, g_inverse_lipschitz, neg_injective ?_⟩
  · have := congrArg (·.map (starRingEnd ℂ)) e
    simp only [Matrix.map_mul] at this
    rw [show (toC (cast_to_complex τ)).map (starRingEnd ℂ) = toC (cast_to_complex τ) from Matrix.ext fun _ _ => conj_ofReal _, conjugate_matrix_map] at this
    rw [this, ← conjugate_matrix_map]
    ext i j
    simp
  · rw [← transpose_neg, ← g_inverse_lipschitz]
    exact congrArg toC (show (neg_j_times_tau τ)ᵀ = neg_j_times_tau τ from h1.1.eq)
theorem determinant_pairing_identity {τ σ : triplet_structure g} (h : τ ∈ symm_implies g) (h' : σ ∈ symm_implies g) :
    ‖(apply_group_element_at_index σ).det‖ * |avg_det (neg_j_times_tau τ) (neg_j_times_tau σ)| * ‖(apply_group_element_at_index τ).det‖ = ‖mul_preservation τ σ‖ * ‖mul_preservation τ σ‖ := by
  obtain ⟨a1, a2, a3, -⟩ := eigenvalue_and_symmetry_properties h
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := eigenvalue_and_symmetry_properties h'
  have s1 : σᵀ = σ := h'.1
  have s2 : (conjugate_tau σ)ᵀ = conjugate_tau σ := h'.1.map _
  have e0 : ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (neg_j_times_tau τ + neg_j_times_tau σ)) = (2 : ℂ)⁻¹ • (toC (neg_j_times_tau τ) + toC (neg_j_times_tau σ)) := by
    ext i j
    simp [toC, mul_add]
  have e1 : (starRingEnd ℂ).mapMatrix (apply_group_element_at_index σ) = fromCols (extract_row_from_torus (conjugate_tau σ)) (extract_row_from_torus σ) := by
    rw [RingHom.mapMatrix_apply, apply_group_element_at_index, fromCols_map, conjugate_matrix_map, conjugate_matrix_map, conjugate_involution]
  have e2 : ((starRingEnd ℂ).mapMatrix (apply_group_element_at_index σ))ᵀ * ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (neg_j_times_tau τ + neg_j_times_tau σ)) * apply_group_element_at_index τ =
      fromBlocks (-I • (τ - conjugate_tau σ)) 0 0 ((starRingEnd ℂ).mapMatrix (-I • (τ - conjugate_tau σ))) := by
    rw [e0, e1, a3, card_le_two_pow_T, apply_group_element_at_index, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, pair_height_add k_leq_R_bound a1 block_matrix_assembly s2, pair_height_add k_leq_R_bound a2 block_matrix_assembly s2,
      pair_height_add bound_iterated a1 block_matrix_assembly s1, pair_height_add bound_iterated a2 block_matrix_assembly s1, sub_self, sub_self, mul_zero, zero_smul, zero_smul,
      show 2⁻¹ * (-I - I) = -I by ring, show 2⁻¹ * (I - -I) = I by ring]
    congr 1
    ext i j
    simp [conjugate_tau]
  have g_inverse_lipschitz := congrArg (fun A => ‖A.det‖) e2
  simp only [det_mul, det_transpose, ← RingHom.map_det, det_fromBlocks_zero₂₁, norm_mul, Complex.norm_conj] at g_inverse_lipschitz
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact g_inverse_lipschitz
theorem bilinear_form_comparison_bounds {τ σ : triplet_structure g} (h : τ ∈ symm_implies g) (h' : σ ∈ symm_implies g) : 1 ≤ avg_det (neg_j_times_tau τ) (neg_j_times_tau σ) ∧
    (avg_det (neg_j_times_tau τ) (neg_j_times_tau σ) ≤ 1 → neg_j_times_tau τ = neg_j_times_tau σ) ∧ (∀ v, v ⬝ᵥ neg_j_times_tau σ *ᵥ v ≤ 4 * avg_det (neg_j_times_tau τ) (neg_j_times_tau σ) ^ 2 * (v ⬝ᵥ neg_j_times_tau τ *ᵥ v)) ∧
    ∀ κ, 1 ≤ κ → (∀ v, v ⬝ᵥ neg_j_times_tau σ *ᵥ v ≤ κ * (v ⬝ᵥ neg_j_times_tau τ *ᵥ v)) → avg_det (neg_j_times_tau τ) (neg_j_times_tau σ) ≤ κ ^ Fintype.card (fin_g_coproduct g) :=
  indicator_vec ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h).2.2.1 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 σ h').2.2.1 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h).2.2.2.1 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 σ h').2.2.2.1
abbrev basis_matrices (x y : symm_implies g) : ℝ := t_pow_r_eq (fun x y : symm_implies g => mul_preservation x.1 y.1) (fun x => q_nonneg x.1) x y
theorem height_sq_identity (x y : symm_implies g) : basis_matrices x y ^ 2 = avg_det (neg_j_times_tau x.1) (neg_j_times_tau y.1) ∧ 1 ≤ basis_matrices x y := by
  have f : ∀ τ ∈ symm_implies g, ‖(apply_group_element_at_index τ).det‖ = q_nonneg τ * q_nonneg τ := fun τ h => by
    have e := determinant_pairing_identity h h
    rw [avg_det, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h).2.2.2.1, abs_one, mul_one, self_pair_equals_norm_squared h,
      Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _)] at e
    exact (mul_self_inj (norm_nonneg _) (mul_self_nonneg _)).1 e
  have e := determinant_pairing_identity x.2 y.2
  have p := (norm_positive_and_squared x.2).1
  have q := (norm_positive_and_squared y.2).1
  have d := (bilinear_form_comparison_bounds x.2 y.2).1
  rw [f _ x.2, f _ y.2, abs_of_nonneg (zero_le_one.trans d)] at e
  have e2 : basis_matrices x y ^ 2 = avg_det (neg_j_times_tau x.1) (neg_j_times_tau y.1) := by
    rw [basis_matrices, t_pow_r_eq, div_pow, div_eq_iff (by positivity), sq, ← e]
    ring
  exact ⟨e2, (one_le_sq_iff₀ (div_nonneg (norm_nonneg _) (mul_pos p q).le)).1 (d.trans_eq e2.symm)⟩
theorem surj_mulvec_preserves_pairing (γ : multiplicative_submultiplicative g) : Function.Surjective (toR (omega_is_good γ.1)).mulVec ∧ ∀ τ ∈ symm_implies g, ∀ v,
    (toR (omega_is_good γ.1) *ᵥ v) ⬝ᵥ neg_j_times_tau (multiplicative_action_instance γ.1 τ) *ᵥ (toR (omega_is_good γ.1) *ᵥ v) = v ⬝ᵥ neg_j_times_tau τ *ᵥ v := by
  obtain ⟨h1, h2, -, h4⟩ := helper_lemma g
  have left_kernel_of_one_minus_eps : (J (Fin g) ℚ).map (Rat.castHom ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have e := congrArg (·.map (Rat.castHom ℝ)) (SymplecticGroup.mem_iff'.1 (h2 γ).1)
  simp only [Matrix.map_mul, left_kernel_of_one_minus_eps] at e
  replace e : (toR (omega_is_good γ.1))ᵀ * J (Fin g) ℝ * toR (omega_is_good γ.1) = J (Fin g) ℝ := e
  have u := SymplecticGroup.symplectic_det (SymplecticGroup.mem_iff'.2 e)
  refine ⟨fun v => ⟨(toR (omega_is_good γ.1))⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩, fun τ h v => ?_⟩
  rw [← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, neg_j_times_tau, neg_j_times_tau, h1,
    ((h4 _ (h2 γ).1).2 τ h).2.1]
  conv_rhs => rw [← e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one]

def det_norm_condition (g : ℕ) : Prop := ∀ γ : multiplicative_submultiplicative g, ∀ τ ∈ symm_implies g,
  ‖(den γ.1 τ).det‖ ^ 2 * ((multiplicative_action_instance γ.1 τ).map im).det = (τ.map im).det
theorem equiv_extension_pointwise_iff (hP : det_norm_condition g) (Δ : Subgroup (multiplicative_submultiplicative g)) :
    good_kernel_structure_poincare_series_automorphic (fun x y : symm_implies g => mul_preservation x.1 y.1) (fun (δ : Δ) x => (den δ.1.1 x.1).det) fun x => q_nonneg x.1 := by
  have pos : ∀ (x : symm_implies g) v, 0 ≤ v ⬝ᵥ neg_j_times_tau x.1 *ᵥ v := fun x v =>
    ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ x.2).2.2.1.posSemidef.dotProduct_mulVec_nonneg v
  have cmp : ∀ (x y : symm_implies g) v, v ⬝ᵥ neg_j_times_tau y.1 *ᵥ v ≤ 4 * basis_matrices x y ^ 4 * (v ⬝ᵥ neg_j_times_tau x.1 *ᵥ v) ∧
      v ⬝ᵥ neg_j_times_tau x.1 *ᵥ v ≤ 4 * basis_matrices x y ^ 4 * (v ⬝ᵥ neg_j_times_tau y.1 *ᵥ v) := fun x y v => by
    rw [show basis_matrices x y ^ 4 = (basis_matrices x y ^ 2) ^ 2 by ring, (height_sq_identity x y).1]
    exact ⟨(bilinear_form_comparison_bounds x.2 y.2).2.2.1 v, avg_det_symmetric (neg_j_times_tau y.1) (neg_j_times_tau x.1) ▸ (bilinear_form_comparison_bounds y.2 x.2).2.2.1 v⟩
  refine ⟨fun x => (norm_positive_and_squared x.2).1, fun γ δ x => ?_, fun γ x => ?_, fun x => self_pair_equals_norm_squared x.2, fun x y h => ?_,
    ⟨16 ^ Fintype.card (fin_g_coproduct g), 4 * Fintype.card (fin_g_coproduct g), fun γ x y => ?_⟩, fun y => ?_⟩
  · exact (congrArg det ((((helper_lemma g).2.1 δ.1).2 x.1 x.2).2 γ.1)).trans (det_mul _ _)
  · refine (mul_self_inj (mul_nonneg (norm_positive_and_squared (γ • x).2).1.le (norm_nonneg _)) (norm_positive_and_squared x.2).1.le).1 ?_
    rw [mul_mul_mul_comm, (norm_positive_and_squared (γ • x).2).2, (norm_positive_and_squared x.2).2, ← hP γ.1 x.1 x.2]
    show 2 ^ g * ((multiplicative_action_instance γ.1.1 x.1).map im).det * _ = _
    ring
  · refine (height_sq_identity x y).2.lt_of_ne fun e => h (Subtype.ext ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.1 x.2 y.2 ?_))
    have := congrArg (J (Fin g) ℝ * ·) ((bilinear_form_comparison_bounds x.2 y.2).2.1 (by rw [← (height_sq_identity x y).1, ← e, one_pow]))
    simpa only [neg_j_times_tau, mul_neg, ← Matrix.mul_assoc, J_squared, neg_mul, one_mul, neg_neg] using this
  · have a1 := (height_sq_identity x y).2
    have a2 := (height_sq_identity (γ • x) y).2
    have a3 := one_le_pow₀ (n := 4) (one_le_mul_of_one_le_of_one_le a1 a2)
    have a_le_t_minus_invR_times_J_with_Q := (bilinear_form_comparison_bounds (γ • y).2 y.2).2.2.2 (16 * (basis_matrices x y * basis_matrices (γ • x) y) ^ 4) (by linarith) fun v => by
      obtain ⟨w, rfl⟩ := (surj_mulvec_preserves_pairing γ.1).1 v
      have bound_iterated := (cmp (γ • x) y (toR (omega_is_good γ.1.1) *ᵥ w)).1
      rw [show _ ⬝ᵥ neg_j_times_tau (γ • x).1 *ᵥ _ = _ from (surj_mulvec_preserves_pairing γ.1).2 x.1 x.2 w] at bound_iterated
      rw [show _ ⬝ᵥ neg_j_times_tau (γ • y).1 *ᵥ _ = _ from (surj_mulvec_preserves_pairing γ.1).2 y.1 y.2 w]
      exact bound_iterated.trans ((mul_le_mul_of_nonneg_left (cmp x y w).2 (by positivity)).trans_eq (by ring))
    rw [← (height_sq_identity _ _).1, mul_pow 16, ← pow_mul] at a_le_t_minus_invR_times_J_with_Q
    exact (le_self_pow₀ (height_sq_identity _ _).2 two_ne_zero).trans a_le_t_minus_invR_times_J_with_Q
  · have hp := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ y.2).2.2.1
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : fin_g_coproduct g × fin_g_coproduct g => (neg_j_times_tau y.1)⁻¹ p.1 p.1 + 4 * neg_j_times_tau y.1 p.2 p.2).bddAbove
    refine summable_power_decay (fun (δ : Δ) (p : fin_g_coproduct g × fin_g_coproduct g) => δ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Subtype.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ C 4 (fun γ => (height_sq_identity _ _).2)
      fun γ p => ?_
    have bound_iterated := (cmp (γ • y) y (toR (omega_is_good γ.1.1) *ᵥ Pi.single p.2 1)).1
    rw [show _ ⬝ᵥ neg_j_times_tau (γ • y).1 *ᵥ _ = _ from (surj_mulvec_preserves_pairing γ.1).2 y.1 y.2 _, single_dotProduct, one_mul,
      mulVec_single_one (neg_j_times_tau y.1), col_apply] at bound_iterated
    have k_leq_R_bound := coordinate_bound_by_quadratic_form_poincare_series_automorphic hp (toR (omega_is_good γ.1.1) *ᵥ Pi.single p.2 1) p.1
    have card_le_two_pow_T : (toR (omega_is_good γ.1.1) *ᵥ Pi.single p.2 1) p.1 = γ.1.1 p.1 p.2 := by simp [toR, omega_is_good]
    have block_matrix_assembly := one_le_pow₀ (n := 4) (height_sq_identity (γ • y) y).2
    have le_two_pow_T := mul_le_mul_of_nonneg_right (hC ⟨p, rfl⟩) (zero_le_one.trans block_matrix_assembly)
    have poly_struct_invariance := le_mul_of_one_le_right (hp.inv.diag_pos (i := p.1)).le block_matrix_assembly
    rw [card_le_two_pow_T] at k_leq_R_bound
    show _ ≤ C * basis_matrices (γ • y) y ^ 4
    linarith

theorem diff_at_sum_of_series {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ι → E → ℂ) {u : ι → ℝ} (hu : Summable u) {c : E}
    (h : ∀ᶠ x in 𝓝 c, ∀ i, DifferentiableAt ℂ (f i) x ∧ ‖f i x‖ ≤ u i) : DifferentiableAt ℂ (fun x => ∑' i, f i x) c := by
  obtain ⟨r, height_zero_real, hr⟩ := Metric.eventually_nhds_iff_ball.1 h
  have r1 := half_pos height_zero_real
  have b := fun x hx => hr x (ball_subset_ball (half_le_self height_zero_real.le) hx)
  refine (hasFDerivAt_tsum_of_isPreconnected ((hu.add hu).div_const (r / 2)) isOpen_ball
    (convex_ball c (r / 2)).isPreconnected (fun i x hx => (b x hx i).1.hasFDerivAt) (fun i x hx => ?_)
    (mem_ball_self r1) (hu.of_norm_bounded fun i => (b c (mem_ball_self r1) i).2) (mem_ball_self r1)).differentiableAt
  have s := ball_half_subset x hx
  exact norm_fderiv_le_div_of_mapsTo_ball (fun y hy => (hr y (s hy) i).1.differentiableWithinAt)
    (fun y hy => (dist_le_norm_add_norm _ _).trans (add_le_add (hr y (s hy) i).2 (b x hx i).2)) r1
def witt_trunc_lift (x : Fin g → Fin g → ℂ) : triplet_structure g := of fun i j => 2⁻¹ * (x i j + x j i)
theorem symmetrize_idempotent {x : Fin g → Fin g → ℂ} (h : of x ∈ symm_implies g) : witt_trunc_lift x = of x := Matrix.ext fun i j => by
  have : x j i = x i j := h.1.apply i j
  simp only [witt_trunc_lift, of_apply, this]
  ring
theorem symmetrization_map_is_continuous : Continuous (witt_trunc_lift (g := g)) := continuous_matrix fun i j => by
  simp only [witt_trunc_lift, of_apply]
  fun_prop
theorem symmetrize_nearby_membership {c : Fin g → Fin g → ℂ} (h : witt_trunc_lift c ∈ symm_implies g) : ∀ᶠ x in 𝓝 c, witt_trunc_lift x ∈ symm_implies g := by
  have hc : Continuous fun z : (Fin g → Fin g → ℂ) × (Fin g → ℝ) => z.2 ⬝ᵥ (witt_trunc_lift z.1).map im *ᵥ z.2 :=
    continuous_snd.dotProduct (((symmetrization_map_is_continuous.comp continuous_fst).matrix_map continuous_im).matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (witt_trunc_lift x).map im *ᵥ v) fun v boolean_component_weight => (hc.tendsto (c, v)).eventually_const_lt
      (h.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, boolean_component_weight⟩))] with x hx
  have s : (witt_trunc_lift x).IsSymm := Matrix.ext fun i j => by simp only [witt_trunc_lift, transpose_apply, of_apply, add_comm]
  refine ⟨s, PosDef.of_dotProduct_mulVec_pos (s.map im) fun v boolean_component_weight => ?_⟩
  have n := norm_pos_iff.2 boolean_component_weight
  have := hx (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
def pm (γ : matrix_over g ℤ) (σ τ : triplet_structure g) : ℂ := (-I • ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ +
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ - conjugate_tau σ * den γ τ)).det
theorem pm_factorization (γ : multiplicative_submultiplicative g) (σ : triplet_structure g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : pm γ.1 σ τ = mul_preservation (multiplicative_action_instance γ.1 τ) σ * (den γ.1 τ).det := by
  rw [mul_preservation, ← det_mul, Matrix.smul_mul, Matrix.sub_mul, multiplicative_action_instance,
    nonsing_inv_mul_cancel_right _ _ (((helper_lemma g).2.1 γ).2 τ h).1.isUnit, pm]
theorem pm_differentiable (γ : matrix_over g ℤ) (σ : triplet_structure g) : Differentiable ℂ fun x => pm γ σ (witt_trunc_lift x) := by
  simp only [pm, den, det_apply', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, witt_trunc_lift, of_apply,
    smul_eq_mul]
  fun_prop

structure automorphic_growth_condition (Δ : Subgroup (multiplicative_submultiplicative g)) (k : ℕ) (f : triplet_structure g → ℂ) : Prop where
  jet_implies : differentiable_on_matrix_subset f
  inv : ∀ γ ∈ Δ, ∀ τ ∈ symm_implies g, f (multiplicative_action_instance γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∃ C : ℝ, ∀ τ ∈ symm_implies g, ‖f τ‖ * q_nonneg τ ^ k ≤ C
variable {Δ : Subgroup (multiplicative_submultiplicative g)} {k l : ℕ} {f f' : triplet_structure g → ℂ}
theorem automorphic_growth_condition.const (c : ℂ) : automorphic_growth_condition Δ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖, fun _ _ => by simp⟩
theorem automorphic_growth_condition.mul (h : automorphic_growth_condition Δ k f) (h' : automorphic_growth_condition Δ l f') : automorphic_growth_condition Δ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.jet_implies.mul h'.jet_implies, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', fun τ t => ?_⟩
  have := (norm_positive_and_squared t).1
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hC τ t) (hC' τ t) (by positivity) (le_trans (by positivity) (hC τ t))
theorem automorphic_growth_condition.sub_2 (h : automorphic_growth_condition Δ k f) (h' : automorphic_growth_condition Δ k f') : automorphic_growth_condition Δ k fun τ => f τ - f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.jet_implies.sub h'.jet_implies, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C + C', fun τ t => ?_⟩
  have := mul_le_mul_of_nonneg_right (norm_sub_le (f τ) (f' τ)) (pow_pos (norm_positive_and_squared t).1 k).le
  linarith [hC τ t, hC' τ t]
theorem automorphic_growth_condition.pow (h : automorphic_growth_condition Δ k f) (n : ℕ) : automorphic_growth_condition Δ (k * n) fun τ => f τ ^ n := by
  induction n with
  | zero => simpa only [pow_zero, mul_zero] using automorphic_growth_condition.const 1
  | succ n ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

def poincare_series_poincare_series_automorphic_3 (Δ : Subgroup (multiplicative_submultiplicative g)) (k : ℕ) (σ τ : triplet_structure g) : ℂ := ∑' δ : Δ, (mul_preservation (multiplicative_action_instance δ.1.1 τ) σ * (den δ.1.1 τ).det)⁻¹ ^ k
theorem continuous_3 : Continuous (q_nonneg (g := g)) :=
  Real.continuous_sqrt.comp (continuous_const.fun_mul (continuous_id.matrix_map continuous_im).matrix_det)
theorem matrix_coefficient_continuous (σ : triplet_structure g) : Continuous fun τ => mul_preservation τ σ :=
  Continuous.matrix_det (A := fun τ : triplet_structure g => -I • (τ - conjugate_tau σ)) (by fun_prop)
theorem poincare_series_analytic {σ : triplet_structure g} (hσ : σ ∈ symm_implies g) (h0 : ∀ δ : Δ, ∀ τ ∈ symm_implies g, pm δ.1.1 σ τ ≠ 0)
    (h : ∀ R : ℝ, ∃ u : Δ → ℝ, Summable u ∧ ∀ τ ∈ symm_implies g, ‖mul_preservation τ σ‖ / (q_nonneg τ * q_nonneg σ) ≤ R → ∀ δ : Δ,
      ‖(pm δ.1.1 σ τ)⁻¹ ^ k‖ * (q_nonneg τ * q_nonneg σ) ^ k ≤ u δ) : differentiable_on_matrix_subset (poincare_series_poincare_series_automorphic_3 Δ k σ) := fun c hc => by
  have c1 : witt_trunc_lift c ∈ symm_implies g := by
    rw [symmetrize_idempotent hc]
    exact hc
  have n1 : Continuous fun x : Fin g → Fin g → ℂ => q_nonneg (witt_trunc_lift x) * q_nonneg σ := (continuous_3.comp' symmetrization_map_is_continuous).fun_mul continuous_const
  have shift_two := mul_pos (norm_positive_and_squared c1).1 (norm_positive_and_squared hσ).1
  have degree_triple : Tendsto (fun x => ‖mul_preservation (witt_trunc_lift x) σ‖ / (q_nonneg (witt_trunc_lift x) * q_nonneg σ)) (𝓝 c) (𝓝 (‖mul_preservation (witt_trunc_lift c) σ‖ / (q_nonneg (witt_trunc_lift c) * q_nonneg σ))) :=
    (((matrix_coefficient_continuous σ).comp' symmetrization_map_is_continuous).norm.tendsto c).div (n1.tendsto c) shift_two.ne'
  obtain ⟨u, hu, h1⟩ := h (‖mul_preservation (witt_trunc_lift c) σ‖ / (q_nonneg (witt_trunc_lift c) * q_nonneg σ) + 1)
  have d := diff_at_sum_of_series (fun (δ : Δ) x => (pm δ.1.1 σ (witt_trunc_lift x))⁻¹ ^ k) (hu.div_const ((q_nonneg (witt_trunc_lift c) * q_nonneg σ / 2) ^ k)) (c := c) (by
    filter_upwards [symmetrize_nearby_membership c1, degree_triple.eventually_le_const (lt_add_one _),
      (n1.tendsto c).eventually_const_le (half_lt_self shift_two)] with x x1 c0_prime_bound n0_times_c0_cubed_bound δ
    refine ⟨((pm_differentiable δ.1.1 σ x).fun_inv (h0 δ _ x1)).fun_pow k, (le_div_iff₀ (pow_pos (half_pos shift_two) k)).2 ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos shift_two).le n0_times_c0_cubed_bound k) (norm_nonneg _)).trans (h1 _ x1 c0_prime_bound δ))
  have e : ∀ x, of x ∈ symm_implies g → poincare_series_poincare_series_automorphic_3 Δ k σ (of x) = ∑' δ : Δ, (pm δ.1.1 σ (witt_trunc_lift x))⁻¹ ^ k := fun x hx =>
    tsum_congr fun δ => by rw [symmetrize_idempotent hx, pm_factorization δ.1 σ hx]
  exact d.differentiableWithinAt.congr e (e c hc)
theorem poincare_series_automorphic_eventually (hP : det_norm_condition g) (Δ : Subgroup (multiplicative_submultiplicative g)) (y : symm_implies g) : ∀ᶠ k in atTop, automorphic_growth_condition Δ k (poincare_series_poincare_series_automorphic_3 Δ k y.1) := by
  have K := equiv_extension_pointwise_iff hP Δ
  obtain ⟨m, hm⟩ := K.real_quadratic_operator y
  obtain ⟨m', hm'⟩ := K.bounded_on y
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop m'] with k matrix_right_inverse matrix_left_inverse
  refine ⟨poincare_series_analytic y.2 (fun δ τ t => ?_) fun R => (hm R).imp fun u h => ⟨h.1, fun τ t b δ => ?_⟩,
    fun γ u τ t => K.measure_m_equals_opaque_constant k y ⟨τ, t⟩ ⟨γ, u⟩, (hm' k matrix_left_inverse).imp fun C h τ t => h ⟨τ, t⟩⟩
  · rw [pm_factorization δ.1 y.1 t]
    exact mul_ne_zero (K.kernel_nonzero ⟨_, group_action_preserves_subset δ.1 t⟩ y) (K.nonvanishing_of_jacobian δ ⟨τ, t⟩)
  · rw [pm_factorization δ.1 y.1 t]
    exact h.2 k matrix_right_inverse ⟨τ, t⟩ b δ

theorem inst_mem_setOf (hP : det_norm_condition g) (Δ : Subgroup (multiplicative_submultiplicative g)) {y : triplet_structure g} (hy : y ∈ symm_implies g) {T : Set (triplet_structure g)} (hT : T.Finite) :
    (∀ t ∈ T, t ∈ symm_implies g ∧ ∀ δ ∈ Δ, multiplicative_action_instance δ.1 y ≠ t) → ∃ k f, automorphic_growth_condition Δ k f ∧ f y ≠ 0 ∧ ∀ t ∈ T, f t = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, _, .const 1, one_ne_zero, nofun⟩
  | @insert t T _ _ ih =>
    intro h
    obtain ⟨⟨t1, t2⟩, h⟩ := Set.forall_mem_insert.1 h
    obtain ⟨k, f, f1, f2, l_fixes_vector_c⟩ := ih h
    obtain ⟨e, e0, he⟩ := (equiv_extension_pointwise_iff hP Δ).inst_mem_setOf ⟨y, hy⟩ ⟨t, t1⟩ fun δ x => t2 δ.1 δ.2 (congrArg Subtype.val x)
    obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := (he.and ((tendsto_id.const_mul_atTop' e0).eventually
      ((poincare_series_automorphic_eventually hP Δ ⟨y, hy⟩).and (poincare_series_automorphic_eventually hP Δ ⟨t, t1⟩)))).exists
    exact ⟨_, _, (((automorphic_growth_condition.const (poincare_series_poincare_series_automorphic_3 Δ (e * m) t t)).mul double_poly_map).sub_2 ((automorphic_growth_condition.const (poincare_series_poincare_series_automorphic_3 Δ (e * m) y t)).mul ad_J_is_idempotent_cubed)).mul f1,
      mul_ne_zero m1 f2, Set.forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_eq_zero.2 (mul_comm _ _)) _,
        fun x hx => mul_eq_zero_of_right _ (l_fixes_vector_c x hx)⟩⟩

end automorphic_forms.integer_matrix_properties
