import Mathlib
import Proofs.idempotent_filtration_decomposition
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.lie_adjugation_intertwining
open almost_complex_lattice_automorphic.Lie (is_good_transform commutator_x)

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K]

theorem eigenbasis_from_full_decomposition (h : vec_2 n K) (hfx : ⨆ i : ℤ, Module.End.eigenspace (ad L K h).mulVecLin (i : K) = ⊤) :
    ∃ (v : Module.Basis (Fin n) K (vec_2 n K)) (w : Fin n → ℤ),
      ∀ b, v b ∈ Module.End.eigenspace (ad L K h).mulVecLin (w b : K) := by
  classical
  set S0 : Set (vec_2 n K) := ⋃ i : ℤ, (Module.End.eigenspace (ad L K h).mulVecLin (i : K) : Set (vec_2 n K)) with hS0
  obtain ⟨b, h_lin_indep_5, h_deformation, hli⟩ := exists_linearIndependent K S0
  have htop : Submodule.span K S0 = ⊤ := by
    rw [hS0, ← Submodule.iSup_eq_span]; exact hfx
  have hle : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → vec_2 n K)) := by
    rw [Subtype.range_coe, h_deformation, htop]
  let v0 := Module.Basis.mk hli hle
  let v := v0.reindex (v0.indexEquiv (Pi.basisFun K (Fin n)))
  have boolean_component_weight : ∀ c, v c ∈ S0 := fun c => by
    simp only [v, Module.Basis.reindex_apply, v0, Module.Basis.mk_apply]
    exact h_lin_indep_5 (Subtype.mem _)
  choose w hw using fun c => Set.mem_iUnion.1 (boolean_component_weight c)
  exact ⟨v, w, hw⟩

theorem ad_smul_linear_e7_padic_matrix_and_dense_action (c : K) (x : vec_2 n K) : ad L K (c • x) = c • ad L K x := by
  rw [almost_complex_lattice_automorphic.L.ad_eq_linear_map, almost_complex_lattice_automorphic.L.ad_eq_linear_map, map_smul]

theorem ad_add_linear (x y : vec_2 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  rw [almost_complex_lattice_automorphic.L.ad_eq_linear_map, almost_complex_lattice_automorphic.L.ad_eq_linear_map, almost_complex_lattice_automorphic.L.ad_eq_linear_map, map_add]

theorem if_pos_eq {α : Type} {p : Prop} [Decidable p] {x y : α} (h : p) : (if p then x else y) = x := by simp [h]
theorem ite_false_eq_else {α : Type} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) : (if p then x else y) = y := by simp [h]

def matrix_respects_weight (w : Fin n → ℤ) (M : sq_matrix n K) : Prop := ∀ a b, w a < w b → M a b = 0

def matrix_weight_projection (w : Fin n → ℤ) (M : sq_matrix n K) : sq_matrix n K := Matrix.of fun a b => if w a = w b then M a b else 0

theorem weight_respecting_mul_closed {w : Fin n → ℤ} {M N : sq_matrix n K} (hM : matrix_respects_weight w M) (hN : matrix_respects_weight w N) :
    matrix_respects_weight w (M * N) := by
  intro a b hab
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (w a) (w c) with h | h
  · rw [hM a c h, zero_mul]
  · rw [hN c b (lt_of_le_of_lt h hab), mul_zero]

theorem weight_projection_mul_compat {w : Fin n → ℤ} {M N : sq_matrix n K} (hM : matrix_respects_weight w M) (hN : matrix_respects_weight w N) :
    matrix_weight_projection w (M * N) = matrix_weight_projection w M * matrix_weight_projection w N := by
  ext a b
  simp only [matrix_weight_projection, of_apply, mul_apply]
  by_cases hab : w a = w b
  · rw [if_pos_eq hab]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (w a) (w c) with h | h | h
    · rw [hM a c h, zero_mul, ite_false_eq_else h.ne, zero_mul]
    · rw [if_pos_eq h, if_pos_eq (h.symm.trans hab)]
    · rw [hN c b (h.trans_eq hab), mul_zero, ite_false_eq_else (h.trans_eq hab).ne, mul_zero]
  · rw [ite_false_eq_else hab]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : w a = w c
    · by_cases h2 : w c = w b
      · exact absurd (h1.trans h2) hab
      · rw [ite_false_eq_else h2, mul_zero]
    · rw [ite_false_eq_else h1, zero_mul]

theorem weight_projection_additive (w : Fin n → ℤ) (M N : sq_matrix n K) : matrix_weight_projection w (M + N) = matrix_weight_projection w M + matrix_weight_projection w N := by
  ext a b; simp only [matrix_weight_projection, of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem weight_projection_identity (w : Fin n → ℤ) (c : K) : matrix_weight_projection w (c • (1 : sq_matrix n K)) = c • 1 := by
  ext a b; simp only [matrix_weight_projection, of_apply, Matrix.smul_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem scalar_identity_respects_weight (w : Fin n → ℤ) (c : K) : matrix_respects_weight w (c • (1 : sq_matrix n K)) := by
  intro a b hab
  have : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  simp [Matrix.smul_apply, one_apply, this]

theorem conjugation_multiplicative_e7_padic_matrix_and_dense_action {Q bounded_ideal : sq_matrix n K} (hQ : Q * bounded_ideal = 1) (X Y : sq_matrix n K) :
    bounded_ideal * (X * Y) * Q = (bounded_ideal * X * Q) * (bounded_ideal * Y * Q) := by
  calc bounded_ideal * (X * Y) * Q = bounded_ideal * X * (Q * bounded_ideal) * Y * Q := by rw [hQ, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem conjugation_inverse {Q bounded_ideal : sq_matrix n K} (hQ : Q * bounded_ideal = 1) (X : sq_matrix n K) : Q * (bounded_ideal * X * Q) * bounded_ideal = X := by
  calc Q * (bounded_ideal * X * Q) * bounded_ideal = (Q * bounded_ideal) * X * (Q * bounded_ideal) := by simp only [mul_assoc]
    _ = X := by rw [hQ, one_mul, mul_one]

def weight_conjugation_subalgebra {Q bounded_ideal : sq_matrix n K} (hQ : Q * bounded_ideal = 1) (hQ' : bounded_ideal * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (vec_2 n K)) : Subalgebra K (sq_matrix n K) where
  carrier := {X | matrix_respects_weight w (bounded_ideal * X * Q) ∧ ∀ v ∈ s, (Q * matrix_weight_projection w (bounded_ideal * X * Q) * bounded_ideal) *ᵥ v ∈ s}
  mul_mem' := by
    intro X Y hX hY
    refine ⟨?_, fun v boolean_component_weight => ?_⟩
    · rw [conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ]; exact weight_respecting_mul_closed hX.1 hY.1
    · rw [conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, weight_projection_mul_compat hX.1 hY.1]
      have e : Q * (matrix_weight_projection w (bounded_ideal * X * Q) * matrix_weight_projection w (bounded_ideal * Y * Q)) * bounded_ideal =
          (Q * matrix_weight_projection w (bounded_ideal * X * Q) * bounded_ideal) * (Q * matrix_weight_projection w (bounded_ideal * Y * Q) * bounded_ideal) := by
        calc _ = Q * matrix_weight_projection w (bounded_ideal * X * Q) * (bounded_ideal * Q) * matrix_weight_projection w (bounded_ideal * Y * Q) * bounded_ideal := by
                rw [hQ', mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact hX.2 _ (hY.2 v boolean_component_weight)
  add_mem' := by
    intro X Y hX hY
    have e : bounded_ideal * (X + Y) * Q = bounded_ideal * X * Q + bounded_ideal * Y * Q := by rw [mul_add, add_mul]
    refine ⟨?_, fun v boolean_component_weight => ?_⟩
    · intro a b hab; rw [e, Matrix.add_apply, hX.1 a b hab, hY.1 a b hab, add_zero]
    · rw [e, weight_projection_additive, mul_add, add_mul, add_mulVec]
      exact s.add_mem (hX.2 v boolean_component_weight) (hY.2 v boolean_component_weight)
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    have e : bounded_ideal * (c • (1 : sq_matrix n K)) * Q = c • 1 := by
      rw [mul_smul_comm, mul_one, smul_mul_assoc, hQ']
    refine ⟨?_, fun v boolean_component_weight => ?_⟩
    · rw [e]; exact scalar_identity_respects_weight w c
    · rw [e, weight_projection_identity, mul_smul_comm, mul_one, smul_mul_assoc, hQ, smul_mulVec, one_mulVec]
      exact s.smul_mem c boolean_component_weight

theorem eigenvector_conjugation_diagonal {Q bounded_ideal : sq_matrix n K} (hQ' : bounded_ideal * Q = 1) (A : sq_matrix n K) (c : Fin n → K)
    (h : ∀ b, A *ᵥ (fun i => Q i b) = c b • fun i => Q i b) : bounded_ideal * A * Q = diagonal c := by
  have e : A * Q = Q * diagonal c := by
    ext i b
    have := congrFun (h b) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, this, mul_diagonal, mul_comm]
  rw [mul_assoc, e, ← mul_assoc, hQ', one_mul]

theorem weight_shift_under_ad [CharZero K] {Q bounded_ideal : sq_matrix n K} (hQ : Q * bounded_ideal = 1) (w : Fin n → ℤ) (h : vec_2 n K)
    (hD : bounded_ideal * ad L K h * Q = diagonal fun b => (w b : K)) (i : ℤ) (x : vec_2 n K)
    (hx : ad L K h *ᵥ x = (i : K) • x) :
    ∀ a b, (bounded_ideal * ad L K x * Q) a b ≠ 0 → w a = w b + i := by
  have e := almost_complex_lattice_automorphic.L.ad_antisymmetry_lie_algebra_adjoint_properties (L := L) h x
  rw [hx, ad_smul_linear_e7_padic_matrix_and_dense_action] at e
  have e' := congrArg (fun X => bounded_ideal * X * Q) e
  simp only [mul_sub, sub_mul, conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, hD, smul_mul_assoc, mul_smul_comm] at e'
  intro a b kernel_nonzero
  by_contra hc
  apply kernel_nonzero
  have := congrFun (congrFun e' a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
  have h0 : ((w a - w b - i : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have h1 : ((w a - w b - i : ℤ) : K) * (bounded_ideal * ad L K x * Q) a b = 0 := by
    push_cast; linear_combination -this
  exact (mul_eq_zero.1 h1).resolve_left h0

end

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K]

def commutes_with_ad_action (X : sq_matrix n K) : Prop := ∀ x, X * ad L K x = ad L K (X *ᵥ x) * X

theorem ad_commutation_mul_closed {X Y : sq_matrix n K} (hX : commutes_with_ad_action L X) (hY : commutes_with_ad_action L Y) : commutes_with_ad_action L (X * Y) := by
  intro x
  rw [mul_assoc, hY x, ← mul_assoc, hX, mul_assoc, mulVec_mulVec]

theorem identity_commutes_with_ad_e7_padic_matrix_and_dense_action : commutes_with_ad_action L (1 : sq_matrix n K) := fun x => by rw [one_mul, one_mulVec, mul_one]

theorem is_integral_element_pow {X : sq_matrix n K} (hX : commutes_with_ad_action L X) (m : ℕ) : commutes_with_ad_action L (X ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact identity_commutes_with_ad_e7_padic_matrix_and_dense_action L
  | succ m ih => rw [pow_succ]; exact ad_commutation_mul_closed L ih hX

theorem is_integral_element_inverse {X Y : sq_matrix n K} (hX : commutes_with_ad_action L X) (h1 : X * Y = 1) (h2 : Y * X = 1) : commutes_with_ad_action L Y := by
  intro x
  have e : X *ᵥ (Y *ᵥ x) = x := by rw [mulVec_mulVec, h1, one_mulVec]
  calc Y * ad L K x = Y * (ad L K (X *ᵥ (Y *ᵥ x)) * X) * Y := by
          rw [e]; simp only [mul_assoc, h1, mul_one]
    _ = Y * (X * ad L K (Y *ᵥ x)) * Y := by rw [hX]
    _ = ad L K (Y *ᵥ x) * Y := by rw [← mul_assoc Y X, h2, one_mul]

theorem exists_integral_conjugate_of_basis (v : Module.Basis (Fin n) K (vec_2 n K)) :
    ∃ Q bounded_ideal : sq_matrix n K, Q * bounded_ideal = 1 ∧ bounded_ideal * Q = 1 ∧ ∀ b, (fun i => Q i b) = v b :=
  ⟨(Pi.basisFun K (Fin n)).toMatrix v, v.toMatrix (Pi.basisFun K (Fin n)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    fun b => by ext i; simp [Module.Basis.toMatrix_apply]⟩

theorem conjugate_inverse_identity {Q bounded_ideal : sq_matrix n K} (hQ' : bounded_ideal * Q = 1) (D : sq_matrix n K) : bounded_ideal * (Q * D * bounded_ideal) * Q = D := by
  rw [show bounded_ideal * (Q * D * bounded_ideal) * Q = (bounded_ideal * Q) * D * (bounded_ideal * Q) by simp only [mul_assoc], hQ', one_mul, mul_one]

theorem integral_diagonalizable_implies_integral [CharZero K] (v : Module.Basis (Fin n) K (vec_2 n K)) (w : Fin n → ℤ) (h : vec_2 n K)
    (boolean_component_weight : ∀ b, ad L K h *ᵥ v b = (w b : K) • v b) (t : K) (ht : t ≠ 0) (lm : sq_matrix n K)
    (hlm : ∀ b, lm *ᵥ v b = (t ^ (w b)) • v b) : commutes_with_ad_action L lm := by
  obtain ⟨Q, bounded_ideal, hQ, hQ', hcol⟩ := exists_integral_conjugate_of_basis v
  have hD : bounded_ideal * ad L K h * Q = diagonal fun b => (w b : K) :=
    eigenvector_conjugation_diagonal hQ' _ _ fun b => by rw [hcol]; exact boolean_component_weight b
  have hL : bounded_ideal * lm * Q = diagonal fun b => t ^ (w b) :=
    eigenvector_conjugation_diagonal hQ' _ _ fun b => by rw [hcol]; exact hlm b
  have key : ∀ c, lm * ad L K (v c) = ad L K (lm *ᵥ v c) * lm := by
    intro c
    rw [hlm c, ad_smul_linear_e7_padic_matrix_and_dense_action, ← conjugation_inverse hQ (lm * ad L K (v c)), ← conjugation_inverse hQ ((t ^ w c • ad L K (v c)) * lm)]
    congr 2
    rw [conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, hL]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    have total_coeff_degree := weight_shift_under_ad L hQ w h hD (w c) (v c) (boolean_component_weight c)
    ext a b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hM : (bounded_ideal * ad L K (v c) * Q) a b = 0
    · simp [hM]
    · rw [total_coeff_degree a b hM, zpow_add₀ ht]; ring
  let f : vec_2 n K →ₗ[K] sq_matrix n K := LinearMap.mulLeft K lm ∘ₗ almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L K -
    (LinearMap.mulRight K lm ∘ₗ almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L K) ∘ₗ lm.mulVecLin
  have hf : f = 0 := v.ext fun c => by
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← almost_complex_lattice_automorphic.L.ad_eq_linear_map, key c, sub_self, LinearMap.zero_apply]
  intro x
  have := LinearMap.congr_fun hf x
  simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← almost_complex_lattice_automorphic.L.ad_eq_linear_map, LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this

end

section
open Filter Topology
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [NormedField K]

theorem continuous_adjoint_action (x : vec_2 n K) : Continuous fun M : sq_matrix n K => ad L K (M *ᵥ x) := by
  have e : ∀ v : vec_2 n K, ad L K v = ∑ i, v i • (L.c i).map (Int.cast : ℤ → K) := fun v => rfl
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).smul continuous_const

theorem integral_truncation_bound {Q bounded_ideal : sq_matrix n K} (hQ : Q * bounded_ideal = 1) (hQ' : bounded_ideal * Q = 1) (w : Fin n → ℤ) (t : K) (ht : t ≠ 0)
    (main_hypothesis_bundle_instance : ‖t‖ < 1) (lm : sq_matrix n K) (hL : bounded_ideal * lm * Q = diagonal fun b => t ^ (w b)) (hlm : commutes_with_ad_action L lm)
    (Y : sq_matrix n K) (hY : commutes_with_ad_action L Y) (bound_monotone_exponent : matrix_respects_weight w (bounded_ideal * Y * Q)) :
    commutes_with_ad_action L (Q * matrix_weight_projection w (bounded_ideal * Y * Q) * bounded_ideal) := by
  set d : Fin n → K := fun b => t ^ (w b) with hd
  have moller_character_formula : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ ht
  let Λ : ℕ → sq_matrix n K := fun m => Q * diagonal (fun b => (d b ^ m)⁻¹) * bounded_ideal
  have lm_eq_conjugation : lm = Q * diagonal d * bounded_ideal := by rw [← hL, conjugation_inverse hQ]
  have derivation_comb_zero : ∀ D1 D2 : Fin n → K, Q * diagonal D1 * bounded_ideal * (Q * diagonal D2 * bounded_ideal) = Q * diagonal (D1 * D2) * bounded_ideal := by
    intro D1 D2
    rw [show Q * diagonal D1 * bounded_ideal * (Q * diagonal D2 * bounded_ideal) = Q * (diagonal D1 * (bounded_ideal * Q) * diagonal D2) * bounded_ideal by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have house_pow_le_pow_house : ∀ m : ℕ, lm ^ m = Q * diagonal (fun b => d b ^ m) * bounded_ideal := by
    intro m
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [pow_succ, ih, lm_eq_conjugation, derivation_comb_zero]
      have e : ((fun b => d b ^ m) * d) = fun b => d b ^ (m + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [e]
  have h1 : ∀ m, lm ^ m * Λ m = 1 := by
    intro m
    rw [house_pow_le_pow_house, derivation_comb_zero]
    have : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : K) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (moller_character_formula b))
    rw [this, diagonal_one, mul_one, hQ]
  have h2 : ∀ m, Λ m * lm ^ m = 1 := by
    intro m
    rw [house_pow_le_pow_house, derivation_comb_zero]
    have : ((fun b => (d b ^ m)⁻¹) * fun b => d b ^ m) = fun _ => (1 : K) := by
      funext b; exact inv_mul_cancel₀ (pow_ne_zero _ (moller_character_formula b))
    rw [this, diagonal_one, mul_one, hQ]
  have hX : ∀ m, commutes_with_ad_action L (lm ^ m * Y * Λ m) := fun m =>
    ad_commutation_mul_closed L (ad_commutation_mul_closed L (is_integral_element_pow L hlm m) hY) (is_integral_element_inverse L (is_integral_element_pow L hlm m) (h1 m) (h2 m))
  have hpr : ∀ m, bounded_ideal * (lm ^ m * Y * Λ m) * Q =
      diagonal (fun b => d b ^ m) * (bounded_ideal * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    intro m
    rw [conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, house_pow_le_pow_house, conjugate_inverse_identity hQ']
    simp only [Λ]
    rw [conjugate_inverse_identity hQ']
  have hT : Tendsto (fun m => bounded_ideal * (lm ^ m * Y * Λ m) * Q) atTop (𝓝 (matrix_weight_projection w (bounded_ideal * Y * Q))) := by
    simp only [hpr]
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [diagonal_mul, mul_diagonal, matrix_weight_projection, of_apply]
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · rw [ite_false_eq_else hab.ne, bound_monotone_exponent a b hab]
      simp only [mul_zero, zero_mul]
      exact tendsto_const_nhds
    · rw [if_pos_eq hab]
      have e : ∀ m : ℕ, d a ^ m * (bounded_ideal * Y * Q) a b * (d b ^ m)⁻¹ = (bounded_ideal * Y * Q) a b := by
        intro m
        have : d a = d b := by simp only [hd, hab]
        rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (moller_character_formula b)), one_mul]
      simp only [e]
      exact tendsto_const_nhds
    · rw [ite_false_eq_else hab.ne']
      obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
      have e : ∀ m : ℕ, d a ^ m * (bounded_ideal * Y * Q) a b * (d b ^ m)⁻¹ = (t ^ (k + 1)) ^ m * (bounded_ideal * Y * Q) a b := by
        intro m
        have : d a = d b * t ^ (k + 1) := by simp only [hd, hk, zpow_add₀ ht, zpow_natCast]
        rw [this, mul_pow]
        field_simp [pow_ne_zero m (moller_character_formula b)]
      simp only [e]
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := t ^ (k + 1))
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) main_hypothesis_bundle_instance (Nat.succ_ne_zero k))).mul_const ((bounded_ideal * Y * Q) a b)
      simpa using this
  have hc : Continuous fun M : sq_matrix n K => Q * M * bounded_ideal :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hX' : Tendsto (fun m => lm ^ m * Y * Λ m) atTop (𝓝 (Q * matrix_weight_projection w (bounded_ideal * Y * Q) * bounded_ideal)) := by
    have := (hc.tendsto _).comp hT
    simpa only [Function.comp_def, conjugation_inverse hQ] using this
  intro x
  have hFc : Continuous fun M : sq_matrix n K => M * ad L K x - ad L K (M *ᵥ x) * M :=
    (continuous_id.matrix_mul continuous_const).sub ((continuous_adjoint_action L x).matrix_mul continuous_id)
  have h_deriv_tendsto := (hFc.tendsto _).comp hX'
  have h_tendsto_7 : Tendsto (fun m => (lm ^ m * Y * Λ m) * ad L K x - ad L K ((lm ^ m * Y * Λ m) *ᵥ x) * (lm ^ m * Y * Λ m))
      atTop (𝓝 0) := by
    simp only [fun m => sub_eq_zero.2 (hX m x)]
    exact tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique h_deriv_tendsto h_tendsto_7)

end

section
variable {n : ℕ} {K : Type} [NormedField K]

theorem nonneg_real_mul_nat {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (n : ℝ) * (a * b) :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha hb)

theorem norm_mul_bound_e7_padic_matrix_and_dense_action {a b : ℝ} {X Y : sq_matrix n K} (ha : 0 ≤ a) (hX : abs_val_le_pow a X) (hY : abs_val_le_pow b Y) :
    abs_val_le_pow ((n : ℝ) * (a * b)) (X * Y) := by
  intro i j
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖X i k * Y k j‖ ≤ ∑ _k : Fin n, a * b := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha
    _ = (n : ℝ) * (a * b) := by simp

theorem norm_add_bound_e7_padic_matrix_and_dense_action {a b : ℝ} {X Y : sq_matrix n K} (hX : abs_val_le_pow a X) (hY : abs_val_le_pow b Y) : abs_val_le_pow (a + b) (X + Y) := fun i j => by
  rw [Matrix.add_apply]; exact (norm_add_le _ _).trans (add_le_add (hX i j) (hY i j))

theorem norm_monotone_bound {a b : ℝ} {X : sq_matrix n K} (hX : abs_val_le_pow a X) (hab : a ≤ b) : abs_val_le_pow b X := fun i j => (hX i j).trans hab

theorem norm_le_sum_abs_entries (X : sq_matrix n K) : abs_val_le_pow (∑ i, ∑ j, ‖X i j‖) X := fun i j =>
  (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem sum_abs_entries_nonneg (X : sq_matrix n K) : 0 ≤ ∑ i, ∑ j, ‖X i j‖ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_truncation_bound (w : Fin n → ℤ) {c : ℝ} {M : sq_matrix n K} (hc : 0 ≤ c) (hM : abs_val_le_pow c M) : abs_val_le_pow c (matrix_weight_projection w M) := fun a b => by
  simp only [matrix_weight_projection, of_apply]
  split_ifs with h
  · exact hM a b
  · simpa using hc

theorem norm_sum_bound_e7_padic_matrix_and_dense_action {ι : Type} (s : Finset ι) (c : ι → ℝ) (X : ι → sq_matrix n K) (h : ∀ i ∈ s, abs_val_le_pow (c i) (X i)) :
    abs_val_le_pow (∑ i ∈ s, c i) (∑ i ∈ s, X i) := fun a b => by
  rw [Matrix.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi a b)

theorem nilpotent_pow_dim {F : Type} [Field F] (A : sq_matrix n F) (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have h3 := Matrix.aeval_self_charpoly A
  rw [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3
  exact h3

theorem nilpotent_matrix_exponential_bound [CharZero K] (A : sq_matrix n K) (hA : A ^ n = 0) : ∃ extend_graph_with_multiplicities : ℝ, 0 ≤ extend_graph_with_multiplicities ∧ ∀ (R : ℝ) (s : K), 1 ≤ R →
    ‖s‖ ≤ R → abs_val_le_pow (extend_graph_with_multiplicities * R ^ n) (IsNilpotent.exp (s • A)) := by
  let c : ℕ → ℝ := fun i => ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * ∑ p, ∑ q, ‖(A ^ i) p q‖
  have hc : ∀ i, 0 ≤ c i := fun i => mul_nonneg (norm_nonneg _) (sum_abs_entries_nonneg _)
  refine ⟨∑ i ∈ Finset.range n, c i, Finset.sum_nonneg fun i _ => hc i, fun R s hR hs => ?_⟩
  have hsn : (s • A) ^ n = 0 := by rw [smul_pow, hA, smul_zero]
  rw [IsNilpotent.exp_eq_sum hsn, Finset.sum_mul]
  refine norm_sum_bound_e7_padic_matrix_and_dense_action _ _ _ fun i hi => ?_
  intro p q
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul, norm_mul, norm_mul, norm_pow]
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  have h1 : ‖s‖ ^ i ≤ R ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) hs i).trans (pow_le_pow_right₀ hR hi')
  have h2 : ‖(A ^ i) p q‖ ≤ ∑ p, ∑ q, ‖(A ^ i) p q‖ := norm_le_sum_abs_entries _ p q
  calc ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (‖s‖ ^ i * ‖(A ^ i) p q‖)
      ≤ ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (R ^ n * ∑ p, ∑ q, ‖(A ^ i) p q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _))
          (norm_nonneg _)
    _ = c i * R ^ n := by simp only [c]; ring

theorem diagonal_conjugation_height_bound (w : Fin n → ℤ) (t : K) (ht : t ≠ 0) (main_hypothesis_bundle_instance : ‖t‖ ≤ 1) (M : sq_matrix n K) (bound_monotone_exponent : matrix_respects_weight w M) (c : ℝ)
    (hc : abs_val_le_pow c M) (m : ℕ) :
    abs_val_le_pow (‖t‖ ^ m * c) (diagonal (fun b => (t ^ (w b)) ^ m) * M * diagonal (fun b => ((t ^ (w b)) ^ m)⁻¹) -
      matrix_weight_projection w M) := by
  intro a b
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc a b)
  have hm0 : 0 ≤ ‖t‖ ^ m * c := mul_nonneg (pow_nonneg (norm_nonneg _) _) hc0
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, matrix_weight_projection, of_apply]
  rcases lt_trichotomy (w a) (w b) with hab | hab | hab
  · rw [ite_false_eq_else hab.ne, bound_monotone_exponent a b hab]; simpa using hm0
  · rw [if_pos_eq hab, hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ ht)), one_mul,
      sub_self, norm_zero]
    exact hm0
  · rw [ite_false_eq_else hab.ne']
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
    have e : (t ^ w a) ^ m * M a b * ((t ^ w b) ^ m)⁻¹ = (t ^ (k + 1)) ^ m * M a b := by
      rw [hk, zpow_add₀ ht, zpow_natCast, mul_pow]
      field_simp [pow_ne_zero m (zpow_ne_zero (w b) ht)]
    rw [e, sub_zero, norm_mul, norm_pow, norm_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) main_hypothesis_bundle_instance (Nat.le_mul_of_pos_left m (Nat.succ_pos k)))
      (hc a b) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

end

section
variable {n : ℕ} (L : structure_alt_jac n)

theorem p_adic_conjugation_height_bound {l : ℕ} [Fact l.Prime] (h Z : vec_2 n ℚ_[l]) (𝔰 : Submodule ℚ_[l] (vec_2 n ℚ_[l])) (T lam : sq_matrix n ℚ_[l])
    (e : ℕ) (he : 0 < e) {Q bounded_ideal : sq_matrix n ℚ_[l]} (hQ : Q * bounded_ideal = 1) (hQ' : bounded_ideal * Q = 1) (w : Fin n → ℤ)
    (hD : bounded_ideal * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]))
    (hL : bounded_ideal * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b)) (is_homogeneous_2 : commutes_with_ad_action L lam)
    (hT : is_good_transform L T) (height_product_bound : T *ᵥ h = h) (hTs : ∀ a ∈ 𝔰, T *ᵥ a = a) (one_point_weighted_sum_probabilistic_independence_bounds : Z ∈ 𝔰)
    (w_closure_le : IsNilpotent (ad L ℚ_[l] Z)) :
    ∃ C : ℝ, ∀ ϑ : sq_matrix n ℚ_[l], is_good_transform L ϑ → abs_val_le_pow 1 ϑ → abs_val_le_pow 1 ϑ⁻¹ → ϑ ∈ weight_conjugation_subalgebra hQ hQ' w 𝔰 →
      ϑ⁻¹ ∈ weight_conjugation_subalgebra hQ hQ' w 𝔰 → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ (l : ℝ) ^ B →
      abs_val_le_pow C ((IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ) * T *
        (IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ)⁻¹) := by
  set t : ℚ_[l] := (l : ℚ_[l]) ^ e with t_def
  have l_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h_last_bound_4 : (0 : ℝ) < l := zero_lt_one.trans l_ne_one
  have hnl : ‖(l : ℚ_[l])‖ = (l : ℝ)⁻¹ := Padic.norm_p
  have hnt : ‖t‖ = ((l : ℝ)⁻¹) ^ e := by rw [t_def, norm_pow, hnl]
  have height_of_finite_family_nonneg : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have h_diag_product : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ l_ne_one
  have main_hypothesis_bundle_instance : ‖t‖ < 1 := by rw [hnt]; exact pow_lt_one₀ (inv_nonneg.2 h_last_bound_4.le) h_diag_product he.ne'
  have main_result_with_hypotheses_padic_matrix_lie_algebra : ‖t‖ ≤ (l : ℝ)⁻¹ := by
    rw [hnt]; exact pow_le_of_le_one (inv_nonneg.2 h_last_bound_4.le) h_diag_product.le he.ne'
  have rank_bound_inequality_2 : T * ad L ℚ_[l] h = ad L ℚ_[l] h * T := by have := hT.2 h; rwa [height_product_bound] at this
  have height_bound_result_2 : ∀ a b, w a ≠ w b → (bounded_ideal * T * Q) a b = 0 := by
    intro a b hab
    have e1 := congrArg (fun X => bounded_ideal * X * Q) rank_bound_inequality_2
    simp only [conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, hD] at e1
    have e2 := congrFun (congrFun e1 a) b
    simp only [mul_diagonal, diagonal_mul] at e2
    have h0 : ((w a : ℚ_[l]) - w b) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hab
    have g_inverse_lipschitz : ((w a : ℚ_[l]) - w b) * (bounded_ideal * T * Q) a b = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 g_inverse_lipschitz).resolve_left h0
  have h_replicate_linear_indep : matrix_respects_weight w (bounded_ideal * T * Q) := fun a b hab => height_bound_result_2 a b hab.ne
  have weight_proj_fixes : matrix_weight_projection w (bounded_ideal * T * Q) = bounded_ideal * T * Q := by
    ext a b; simp only [matrix_weight_projection, of_apply]
    split_ifs with hab
    · rfl
    · exact (height_bound_result_2 a b hab).symm
  obtain ⟨extend_graph_with_multiplicities, hCE, hE⟩ := nilpotent_matrix_exponential_bound (ad L ℚ_[l] Z) (nilpotent_pow_dim _ w_closure_le)
  have mat_vec_eq_delta := sum_abs_entries_nonneg Q
  have h_sum_abs_nonneg := sum_abs_entries_nonneg bounded_ideal
  have h_case := sum_abs_entries_nonneg T
  set box_theta_transform := ∑ i, ∑ j, ‖Q i j‖
  set bounded_ideal_sum := ∑ i, ∑ j, ‖bounded_ideal i j‖
  set c_k_in_T := ∑ i, ∑ j, ‖T i j‖
  have hc1 : 0 ≤ (n : ℝ) * (n * (n * (bounded_ideal_sum * 1) * c_k_in_T) * 1) :=
    nonneg_real_mul_nat (nonneg_real_mul_nat (nonneg_real_mul_nat h_sum_abs_nonneg zero_le_one) h_case) zero_le_one
  set discriminant_coeff : ℝ := (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (bounded_ideal_sum * 1) * c_k_in_T) * 1) * box_theta_transform)
  have linear_bound_4 : 0 ≤ discriminant_coeff := nonneg_real_mul_nat hc1 mat_vec_eq_delta
  set K1 : ℝ := (n : ℝ) * ((n : ℝ) * (box_theta_transform * discriminant_coeff) * bounded_ideal_sum)
  have hK1 : 0 ≤ K1 := nonneg_real_mul_nat (nonneg_real_mul_nat mat_vec_eq_delta linear_bound_4) h_sum_abs_nonneg
  refine ⟨K1 + (n : ℝ) * ((n : ℝ) * (extend_graph_with_multiplicities * K1) * extend_graph_with_multiplicities), ?_⟩
  intro ϑ h_threshold_pos hb1 hb2 h_theta_in_z h_theta_3 B s hs
  set R : ℝ := (l : ℝ) ^ B with r_def
  have hR : 1 ≤ R := one_le_pow₀ l_ne_one.le
  set m := 2 * n * B with hm
  set A := ad L ℚ_[l] Z
  have hAn : A ^ n = 0 := nilpotent_pow_dim _ w_closure_le
  have hnil : IsNilpotent (s • A) := ⟨n, by rw [smul_pow, hAn, smul_zero]⟩
  set E := IsNilpotent.exp (s • A)
  set E' := IsNilpotent.exp (-(s • A))
  have h_idempotent : E * E' = 1 := IsNilpotent.exp_mul_exp_neg_self hnil
  have h_sum_elim_comp : abs_val_le_pow (extend_graph_with_multiplicities * R ^ n) E := hE R s hR hs
  have matrix_approx : abs_val_le_pow (extend_graph_with_multiplicities * R ^ n) E' := by
    show abs_val_le_pow _ (IsNilpotent.exp (-(s • A)))
    rw [← neg_smul]; exact hE R (-s) hR (by rwa [norm_neg])
  have h_det_is_unit : IsUnit ϑ.det := (Matrix.isUnit_iff_isUnit_det ϑ).1 h_threshold_pos.1
  have mul_nonsing_inv_eq_one : ϑ * ϑ⁻¹ = 1 := Matrix.mul_nonsing_inv ϑ h_det_is_unit
  have h_bounded_dep_2 : ϑ⁻¹ * ϑ = 1 := Matrix.nonsing_inv_mul ϑ h_det_is_unit
  set d : Fin n → ℚ_[l] := fun b => t ^ (w b) with hd
  have moller_character_formula : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ height_of_finite_family_nonneg
  have lm_eq_conjugation : lam = Q * diagonal d * bounded_ideal := by rw [← hL, conjugation_inverse hQ]
  have derivation_comb_zero : ∀ D1 D2 : Fin n → ℚ_[l], Q * diagonal D1 * bounded_ideal * (Q * diagonal D2 * bounded_ideal) = Q * diagonal (D1 * D2) * bounded_ideal := by
    intro D1 D2
    rw [show Q * diagonal D1 * bounded_ideal * (Q * diagonal D2 * bounded_ideal) = Q * (diagonal D1 * (bounded_ideal * Q) * diagonal D2) * bounded_ideal by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have house_pow_le_pow_house : lam ^ m = Q * diagonal (fun b => d b ^ m) * bounded_ideal := by
    induction m with
    | zero => simp [hQ]
    | succ k ih =>
      rw [pow_succ, ih, lm_eq_conjugation, derivation_comb_zero]
      have eventually_property_c_at_top : ((fun b => d b ^ k) * d) = fun b => d b ^ (k + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [eventually_property_c_at_top]
  set Λ := Q * diagonal (fun b => (d b ^ m)⁻¹) * bounded_ideal
  have h1 : lam ^ m * Λ = 1 := by
    rw [house_pow_le_pow_house, derivation_comb_zero]
    have bounded_height_and_index_main_implication : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : ℚ_[l]) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (moller_character_formula b))
    rw [bounded_height_and_index_main_implication, diagonal_one, mul_one, hQ]
  have h_destruct_2 : (E * lam ^ m * ϑ)⁻¹ = ϑ⁻¹ * (Λ * E') := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h1, Matrix.inv_eq_right_inv h_idempotent]
  rw [h_destruct_2]
  set Y := ϑ * T * ϑ⁻¹ with h_y_def_4
  have e1 : E * lam ^ m * ϑ * T * (ϑ⁻¹ * (Λ * E')) = E * (lam ^ m * Y * Λ) * E' := by
    simp only [h_y_def_4, mul_assoc]
  rw [e1]
  have h_commutes_ad : commutes_with_ad_action L ϑ := h_threshold_pos.2
  have h_ad_action_commute : commutes_with_ad_action L ϑ⁻¹ := is_integral_element_inverse L h_commutes_ad mul_nonsing_inv_eq_one h_bounded_dep_2
  have commutes_ad_action : commutes_with_ad_action L Y := ad_commutation_mul_closed L (ad_commutation_mul_closed L h_commutes_ad hT.2) h_ad_action_commute
  have ideal_decomposition : bounded_ideal * Y * Q = (bounded_ideal * ϑ * Q) * (bounded_ideal * T * Q) * (bounded_ideal * ϑ⁻¹ * Q) := by
    simp only [h_y_def_4, conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ]
  have h_respects_weight : matrix_respects_weight w (bounded_ideal * Y * Q) := by
    rw [ideal_decomposition]; exact weight_respecting_mul_closed (weight_respecting_mul_closed h_theta_in_z.1 h_replicate_linear_indep) h_theta_3.1
  set covering_property_fast_growing_bounds_algebraic := Q * matrix_weight_projection w (bounded_ideal * Y * Q) * bounded_ideal with h_covering_property
  have h_commutes_ad_2 : commutes_with_ad_action L covering_property_fast_growing_bounds_algebraic := integral_truncation_bound L hQ hQ' w t height_of_finite_family_nonneg main_hypothesis_bundle_instance lam hL is_homogeneous_2 Y commutes_ad_action h_respects_weight
  set z := Q * matrix_weight_projection w (bounded_ideal * ϑ * Q) * bounded_ideal
  set z' := Q * matrix_weight_projection w (bounded_ideal * ϑ⁻¹ * Q) * bounded_ideal
  have y_zero_eq : covering_property_fast_growing_bounds_algebraic = z * T * z' := by
    have nonzero_weight_existence_main_implication_chains_2 : z * T * z' = Q * (matrix_weight_projection w (bounded_ideal * ϑ * Q) * (bounded_ideal * T * Q) * matrix_weight_projection w (bounded_ideal * ϑ⁻¹ * Q)) * bounded_ideal := by
      simp only [z, z', mul_assoc]
    rw [nonzero_weight_existence_main_implication_chains_2, h_covering_property, ideal_decomposition, weight_projection_mul_compat (weight_respecting_mul_closed h_theta_in_z.1 h_replicate_linear_indep) h_theta_3.1, weight_projection_mul_compat h_theta_in_z.1 h_replicate_linear_indep, weight_proj_fixes]
  have z_decomposition : z * z' = 1 := by
    have h_weight_2 : z * z' = Q * (matrix_weight_projection w (bounded_ideal * ϑ * Q) * matrix_weight_projection w (bounded_ideal * ϑ⁻¹ * Q)) * bounded_ideal := by
      calc z * z' = Q * matrix_weight_projection w (bounded_ideal * ϑ * Q) * (bounded_ideal * Q) * matrix_weight_projection w (bounded_ideal * ϑ⁻¹ * Q) * bounded_ideal := by
            simp only [z, z', mul_assoc]
        _ = _ := by rw [hQ', mul_one]; simp only [mul_assoc]
    have opaque_ten_hypothesis_implication_chain := weight_projection_identity w (1 : ℚ_[l])
    rw [one_smul] at opaque_ten_hypothesis_implication_chain
    rw [h_weight_2, ← weight_projection_mul_compat h_theta_in_z.1 h_theta_3.1, ← conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, mul_nonsing_inv_eq_one, mul_one, hQ', opaque_ten_hypothesis_implication_chain, mul_one, hQ]
  have h_covering_vmul : covering_property_fast_growing_bounds_algebraic *ᵥ Z = Z := by
    have z_definable : z' *ᵥ Z ∈ 𝔰 := h_theta_3.2 Z one_point_weighted_sum_probabilistic_independence_bounds
    rw [y_zero_eq, ← mulVec_mulVec, ← mulVec_mulVec, hTs _ z_definable, mulVec_mulVec, z_decomposition, one_mulVec]
  have hcomm : Commute covering_property_fast_growing_bounds_algebraic A := by
    show covering_property_fast_growing_bounds_algebraic * A = A * covering_property_fast_growing_bounds_algebraic
    rw [h_commutes_ad_2 Z, h_covering_vmul]
  have h_commute : Commute covering_property_fast_growing_bounds_algebraic E := by
    show Commute covering_property_fast_growing_bounds_algebraic (IsNilpotent.exp (s • A))
    rw [IsNilpotent.exp_eq_sum (k := n) (by rw [smul_pow, hAn, smul_zero])]
    exact Commute.sum_right _ _ _ fun i _ => ((hcomm.smul_right s).pow_right i).smul_right _
  set h_smoothness_2 := lam ^ m * Y * Λ with lam_y_lambda
  have hXm : h_smoothness_2 = covering_property_fast_growing_bounds_algebraic + Q * (bounded_ideal * h_smoothness_2 * Q - matrix_weight_projection w (bounded_ideal * Y * Q)) * bounded_ideal := by
    rw [mul_sub, sub_mul, conjugation_inverse hQ]; exact (add_sub_cancel _ _).symm
  have hsplit : E * h_smoothness_2 * E' = covering_property_fast_growing_bounds_algebraic + E * (Q * (bounded_ideal * h_smoothness_2 * Q - matrix_weight_projection w (bounded_ideal * Y * Q)) * bounded_ideal) * E' := by
    conv_lhs => rw [hXm]
    rw [mul_add, add_mul, ← h_commute.eq, mul_assoc covering_property_fast_growing_bounds_algebraic, h_idempotent, mul_one]
  rw [hsplit]
  have h_bounded_approx : abs_val_le_pow discriminant_coeff (bounded_ideal * Y * Q) := by
    rw [show bounded_ideal * Y * Q = bounded_ideal * ϑ * T * ϑ⁻¹ * Q by simp only [h_y_def_4, mul_assoc]]
    exact norm_mul_bound_e7_padic_matrix_and_dense_action hc1 (norm_mul_bound_e7_padic_matrix_and_dense_action (nonneg_real_mul_nat (nonneg_real_mul_nat h_sum_abs_nonneg zero_le_one) h_case)
      (norm_mul_bound_e7_padic_matrix_and_dense_action (nonneg_real_mul_nat h_sum_abs_nonneg zero_le_one) (norm_mul_bound_e7_padic_matrix_and_dense_action h_sum_abs_nonneg (norm_le_sum_abs_entries bounded_ideal) hb1) (norm_le_sum_abs_entries T)) hb2) (norm_le_sum_abs_entries Q)
  have h_approximation_10 : abs_val_le_pow K1 covering_property_fast_growing_bounds_algebraic :=
    norm_mul_bound_e7_padic_matrix_and_dense_action (nonneg_real_mul_nat mat_vec_eq_delta linear_bound_4) (norm_mul_bound_e7_padic_matrix_and_dense_action mat_vec_eq_delta (norm_le_sum_abs_entries Q) (norm_truncation_bound w linear_bound_4 h_bounded_approx)) (norm_le_sum_abs_entries bounded_ideal)
  have h_delta_bound_3 : 0 ≤ ‖t‖ ^ m := pow_nonneg (norm_nonneg _) _
  have hpr : bounded_ideal * h_smoothness_2 * Q = diagonal (fun b => d b ^ m) * (bounded_ideal * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    rw [lam_y_lambda, conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, conjugation_multiplicative_e7_padic_matrix_and_dense_action hQ, house_pow_le_pow_house, conjugate_inverse_identity hQ', conjugate_inverse_identity hQ']
  have h_param_power_bound : abs_val_le_pow (‖t‖ ^ m * discriminant_coeff) (bounded_ideal * h_smoothness_2 * Q - matrix_weight_projection w (bounded_ideal * Y * Q)) := by
    rw [hpr]; exact diagonal_conjugation_height_bound w t height_of_finite_family_nonneg main_hypothesis_bundle_instance.le _ h_respects_weight discriminant_coeff h_bounded_approx m
  have h_bound_96 := norm_mul_bound_e7_padic_matrix_and_dense_action (nonneg_real_mul_nat mat_vec_eq_delta (mul_nonneg h_delta_bound_3 linear_bound_4)) (norm_mul_bound_e7_padic_matrix_and_dense_action mat_vec_eq_delta (norm_le_sum_abs_entries Q) h_param_power_bound) (norm_le_sum_abs_entries bounded_ideal)
  have h_w_nonneg : 0 ≤ (n : ℝ) * ((n : ℝ) * (box_theta_transform * (‖t‖ ^ m * discriminant_coeff)) * bounded_ideal_sum) :=
    nonneg_real_mul_nat (nonneg_real_mul_nat mat_vec_eq_delta (mul_nonneg h_delta_bound_3 linear_bound_4)) h_sum_abs_nonneg
  have h_root_height_bound_3 : 0 ≤ extend_graph_with_multiplicities * R ^ n := mul_nonneg hCE (pow_nonneg (zero_le_one.trans hR) _)
  have norm_mul_bound := norm_mul_bound_e7_padic_matrix_and_dense_action (nonneg_real_mul_nat h_root_height_bound_3 h_w_nonneg) (norm_mul_bound_e7_padic_matrix_and_dense_action h_root_height_bound_3 h_sum_elim_comp h_bound_96) matrix_approx
  refine norm_monotone_bound (norm_add_bound_e7_padic_matrix_and_dense_action h_approximation_10 norm_mul_bound) (add_le_add le_rfl ?_)
  have h_matrix_eq : R ^ n * R ^ n = (l : ℝ) ^ m := by
    rw [r_def, ← pow_mul, ← pow_add, hm]; congr 1; ring
  have hρ : ‖t‖ ^ m * (R ^ n * R ^ n) ≤ 1 := by
    rw [h_matrix_eq]
    calc ‖t‖ ^ m * (l : ℝ) ^ m ≤ ((l : ℝ)⁻¹) ^ m * (l : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) main_result_with_hypotheses_padic_matrix_lie_algebra m) (pow_nonneg h_last_bound_4.le _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ h_last_bound_4.ne', one_pow]
  have hfac : 0 ≤ (n : ℝ) * ((n : ℝ) * (extend_graph_with_multiplicities * K1) * extend_graph_with_multiplicities) := nonneg_real_mul_nat (nonneg_real_mul_nat hCE hK1) hCE
  calc (n : ℝ) * ((n : ℝ) * (extend_graph_with_multiplicities * R ^ n * ((n : ℝ) * ((n : ℝ) * (box_theta_transform * (‖t‖ ^ m * discriminant_coeff)) * bounded_ideal_sum))) * (extend_graph_with_multiplicities * R ^ n))
      = (n : ℝ) * ((n : ℝ) * (extend_graph_with_multiplicities * K1) * extend_graph_with_multiplicities) * (‖t‖ ^ m * (R ^ n * R ^ n)) := by simp only [K1]; ring
    _ ≤ (n : ℝ) * ((n : ℝ) * (extend_graph_with_multiplicities * K1) * extend_graph_with_multiplicities) * 1 := mul_le_mul_of_nonneg_left hρ hfac
    _ = _ := mul_one _

end

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K]

theorem weight_submodule_membership_iff {Q bounded_ideal : sq_matrix n K} (hQ : Q * bounded_ideal = 1) (hQ' : bounded_ideal * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (vec_2 n K)) (X : sq_matrix n K) :
    X ∈ weight_conjugation_subalgebra hQ hQ' w s ↔ (matrix_respects_weight w (bounded_ideal * X * Q) ∧ ∀ v ∈ s, (Q * matrix_weight_projection w (bounded_ideal * X * Q) * bounded_ideal) *ᵥ v ∈ s) :=
  Iff.rfl

theorem eigenvector_zero_adjoint_in_weight_submodule {Q bounded_ideal : sq_matrix n K} (hQ : Q * bounded_ideal = 1) (hQ' : bounded_ideal * Q = 1) (w : Fin n → ℤ) (h : vec_2 n K)
    (hD : bounded_ideal * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (vec_2 n K)) (x : vec_2 n K)
    (hx : ad L K h *ᵥ x = ((0 : ℤ) : K) • x) (hxn : ∀ b ∈ s, ad L K b *ᵥ x ∈ s) :
    ad L K x ∈ weight_conjugation_subalgebra hQ hQ' w s := by
  have total_coeff_degree := weight_shift_under_ad L hQ w h hD 0 x hx
  have hm : matrix_weight_projection w (bounded_ideal * ad L K x * Q) = bounded_ideal * ad L K x * Q := by
    ext a b; simp only [matrix_weight_projection, of_apply]
    split_ifs with hab
    · rfl
    · by_contra kernel_nonzero
      exact hab (by have := total_coeff_degree a b (Ne.symm kernel_nonzero); omega)
  rw [weight_submodule_membership_iff]
  refine ⟨fun a b hab => ?_, fun v boolean_component_weight => ?_⟩
  · by_contra kernel_nonzero
    have := total_coeff_degree a b kernel_nonzero
    omega
  · rw [hm, conjugation_inverse hQ, almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie]
    exact s.neg_mem (hxn v boolean_component_weight)

theorem positive_eigenvector_adjoint_in_weight_submodule {Q bounded_ideal : sq_matrix n K} (hQ : Q * bounded_ideal = 1) (hQ' : bounded_ideal * Q = 1) (w : Fin n → ℤ) (h : vec_2 n K)
    (hD : bounded_ideal * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (vec_2 n K)) (i : ℤ) (hi : 0 < i)
    (x : vec_2 n K) (hx : ad L K h *ᵥ x = (i : K) • x) : ad L K x ∈ weight_conjugation_subalgebra hQ hQ' w s := by
  have total_coeff_degree := weight_shift_under_ad L hQ w h hD i x hx
  have hm : matrix_weight_projection w (bounded_ideal * ad L K x * Q) = 0 := by
    ext a b; simp only [matrix_weight_projection, of_apply, Matrix.zero_apply]
    split_ifs with hab
    · by_contra kernel_nonzero
      have := total_coeff_degree a b kernel_nonzero
      omega
    · rfl
  rw [weight_submodule_membership_iff]
  refine ⟨fun a b hab => ?_, fun v _ => ?_⟩
  · by_contra kernel_nonzero
    have := total_coeff_degree a b kernel_nonzero
    omega
  · rw [hm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec]
    exact s.zero_mem

end

theorem spectral_gap_inequality_holds_e7_padic_matrix_and_dense_action : spectral_gap_inequality := by
  intro n L l _ h Z 𝔰 T lam e he hfx is_homogeneous_2 hT hTs one_point_weighted_sum_probabilistic_independence_bounds w_closure_le
  obtain ⟨v, w, hw⟩ := eigenbasis_from_full_decomposition L h hfx
  have boolean_component_weight : ∀ b, ad L ℚ_[l] h *ᵥ v b = (w b : ℚ_[l]) • v b := fun b => Module.End.mem_eigenspace_iff.1 (hw b)
  obtain ⟨Q, bounded_ideal, hQ, hQ', hcol⟩ := exists_integral_conjugate_of_basis v
  have hD : bounded_ideal * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]) :=
    eigenvector_conjugation_diagonal hQ' _ _ fun b => by rw [hcol]; exact boolean_component_weight b
  have hlv : ∀ b, lam *ᵥ v b = ((l : ℚ_[l]) ^ e) ^ (w b) • v b := fun b => is_homogeneous_2 (w b) (v b) (hw b)
  have hL : bounded_ideal * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b) :=
    eigenvector_conjugation_diagonal hQ' _ _ fun b => by rw [hcol]; exact hlv b
  have h_commutes_ad_3 : commutes_with_ad_action L lam :=
    integral_diagonalizable_implies_integral L v w h boolean_component_weight _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) lam hlv
  have height_product_bound : T *ᵥ h = h := hTs h (Set.mem_insert _ _)
  have norm_t_sub_s_pos : ∀ a ∈ 𝔰, T *ᵥ a = a := fun a ha => hTs a (Set.mem_insert_of_mem _ ha)
  obtain ⟨C, hC⟩ := p_adic_conjugation_height_bound L h Z 𝔰 T lam e he hQ hQ' w hD hL h_commutes_ad_3 hT height_product_bound norm_t_sub_s_pos one_point_weighted_sum_probabilistic_independence_bounds w_closure_le
  have hS : (wt L h 0 ⊓ top_divides_y0 L 𝔰 ⊔ ⨆ i > 0, wt L h i) ≤
      (Subalgebra.toSubmodule (weight_conjugation_subalgebra hQ hQ' w 𝔰)).comap (almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l]) := by
    refine sup_le ?_ (iSup₂_le fun i hi => ?_)
    · intro x hx
      rw [Submodule.mem_inf] at hx
      have hx0 : ad L ℚ_[l] h *ᵥ x = ((0 : ℤ) : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx.1
      have hxn : ∀ b ∈ 𝔰, ad L ℚ_[l] b *ᵥ x ∈ 𝔰 := by
        intro b hb
        have h2 := hx.2
        simp only [top_divides_y0, Submodule.mem_iInf] at h2
        exact h2 b hb
      show almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l] x ∈ weight_conjugation_subalgebra hQ hQ' w 𝔰
      rw [← almost_complex_lattice_automorphic.L.ad_eq_linear_map]
      exact eigenvector_zero_adjoint_in_weight_submodule L hQ hQ' w h hD 𝔰 x hx0 hxn
    · intro x hx
      have hxi : ad L ℚ_[l] h *ᵥ x = (i : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx
      show almost_complex_lattice_automorphic.L.ad_linear_map_simultaneous_diagonalization_lie L ℚ_[l] x ∈ weight_conjugation_subalgebra hQ hQ' w 𝔰
      rw [← almost_complex_lattice_automorphic.L.ad_eq_linear_map]
      exact positive_eigenvector_adjoint_in_weight_submodule L hQ hQ' w h hD 𝔰 i hi x hxi
  have hsub : Algebra.adjoin ℚ_[l] (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ top_divides_y0 L 𝔰 ⊔ ⨆ i > 0, wt L h i)) ≤
      weight_conjugation_subalgebra hQ hQ' w 𝔰 := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h3 := hS hx
    rw [Submodule.mem_comap, ← almost_complex_lattice_automorphic.L.ad_eq_linear_map] at h3
    exact h3
  refine ⟨C, fun ϑ hK hadj B s hs => ?_⟩
  exact hC ϑ hK.1 hK.2.1 hK.2.2 (hsub (hadj ϑ (Set.mem_insert _ _)))
    (hsub (hadj ϑ⁻¹ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) B s (by exact_mod_cast hs)

end almost_complex_lattice_automorphic.E7
