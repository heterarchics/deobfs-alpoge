import Proofs.automorphic_transfer_framework

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.Q.conjugation_graded_scaling
open Matrix Complex almost_complex_lattice_automorphic automorphic_transfer_framework
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J extract_row_from_torus)
open theta_series_lie_algebra (g_inverse_lipschitz low)
variable {g r : ℕ}

def η (g r : ℕ) : Fin (g + r) → ℤ := Fin.append (fun _ => 0) fun _ => 1
def ω (g r : ℕ) : fin_g_coproduct (g + r) → ℤ := Sum.elim (η g r) fun i => -η g r i
theorem eta_castAdd_zero (i : Fin g) : η g r (Fin.castAdd r i) = 0 := Fin.append_left _ _ i
theorem eta_natAdd_one (j : Fin r) : η g r (Fin.natAdd g j) = 1 := Fin.append_right _ _ j
theorem omega_inl_eq_eta (i : Fin (g + r)) : ω g r (.inl i) = η g r i := rfl
theorem omega_inr_eq_neg_eta (i : Fin (g + r)) : ω g r (.inr i) = -η g r i := rfl
theorem omega_embed_inl_zero (i : fin_g_coproduct g) : ω g r (g_inverse_lipschitz g r (.inl i)) = 0 := by
  rcases i with i | i
  exacts [eta_castAdd_zero i, neg_eq_zero.2 (eta_castAdd_zero i)]
theorem omega_embed_inr_inl_one (j : Fin r) : ω g r (g_inverse_lipschitz g r (.inr (.inl j))) = 1 := eta_natAdd_one j
theorem omega_embed_inr_inr_neg_one (j : Fin r) : ω g r (g_inverse_lipschitz g r (.inr (.inr j))) = -1 := congrArg Neg.neg (eta_natAdd_one j)
theorem negative_shifted_sum_equals_diagonal_omega : -theta_series_lie_algebra.central_element g r = diagonal fun a => (ω g r a : ℚ) := by
  ext a b
  obtain ⟨a, rfl⟩ := (g_inverse_lipschitz g r).surjective a
  obtain ⟨b, rfl⟩ := (g_inverse_lipschitz g r).surjective b
  rw [diagonal_apply]
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [theta_series_lie_algebra.central_element, theta_series_lie_algebra.submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, omega_embed_inl_zero, omega_embed_inr_inl_one, omega_embed_inr_inr_neg_one, one_apply]
  split_ifs <;> simp

section
variable {K : Type} [Field K] {s t : K}
def h_lift_zmod (t : K) : matrix_over (g + r) K := diagonal fun a => t ^ ω g r a
theorem diag_conjugator_mul_inv (h : s * t = 1) : (h_lift_zmod s : matrix_over (g + r) K) * h_lift_zmod t = 1 := by
  simp only [h_lift_zmod, diagonal_mul_diagonal, ← mul_zpow, h, _root_.one_zpow, diagonal_one]
def matrix_conjugate (t : K) : matrix_over (g + r) K →ₗ[K] matrix_over (g + r) K := LinearMap.mulLeftRight K (h_lift_zmod t, h_lift_zmod t⁻¹)
theorem conjugation_map_apply (A : matrix_over (g + r) K) : matrix_conjugate t A = h_lift_zmod t * A * h_lift_zmod t⁻¹ := LinearMap.mulLeftRight_apply _ _ _
theorem left_kernel_of_one_minus_eps : (h_lift_zmod t : matrix_over (g + r) K) * J _ K = J _ K * h_lift_zmod t⁻¹ := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [h_lift_zmod, J, omega_inl_eq_eta, omega_inr_eq_neg_eta, one_apply, e]
theorem diag_conjugator_low_eigenvalue (j : Fin r) : h_lift_zmod t *ᵥ low K g j = t • low K g j := funext fun a => by
  rw [h_lift_zmod, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases e : a = .inl (Fin.natAdd g j)
  · rw [e, omega_inl_eq_eta, eta_natAdd_one, zpow_one]
  · rw [low, Pi.single_eq_of_ne e, mul_zero, mul_zero]
variable (h : t ≠ 0)
include h
theorem conj_ring_equiv_apply (A : matrix_over (g + r) K) (a b) : matrix_conjugate t A a b = t ^ (ω g r a - ω g r b) * A a b := by
  rw [conjugation_map_apply, h_lift_zmod, h_lift_zmod, mul_diagonal, diagonal_mul, zpow_sub₀ h, _root_.inv_zpow, div_eq_mul_inv, mul_right_comm]
theorem conj_map_sylvester (A C : matrix_over (g + r) K) : matrix_conjugate t (A * C) = matrix_conjugate t A * matrix_conjugate t C := by
  simp only [conjugation_map_apply, mul_assoc]
  rw [← mul_assoc (h_lift_zmod t⁻¹) (h_lift_zmod t), diag_conjugator_mul_inv (inv_mul_cancel₀ h), one_mul]
theorem ad_action_mul (A : matrix_over (g + r) K) : matrix_conjugate t⁻¹ (matrix_conjugate t A) = A := Matrix.ext fun a b => by
  rw [conj_ring_equiv_apply (inv_ne_zero h), conj_ring_equiv_apply h, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ h, _root_.one_zpow, one_mul]
end

theorem theta_proportionality {t : ℚ} (h : t ≠ 0) {A : matrix_over (g + r) ℚ} (p : theta_series_lie_algebra.is_block_upper_triangular A) : theta_series_lie_algebra.is_block_upper_triangular (matrix_conjugate t A) := by
  obtain ⟨a, c, b⟩ := p
  refine ⟨?_, c, fun j => ?_⟩
  · have u : ∀ s : ℚ, (h_lift_zmod s : matrix_over (g + r) ℚ)ᵀ = h_lift_zmod s := fun s => diagonal_transpose _
    have v := left_kernel_of_one_minus_eps (g := g) (r := r) (t := t⁻¹)
    have := congrArg (fun X => h_lift_zmod t⁻¹ * X * h_lift_zmod t⁻¹) a
    rw [inv_inv] at v
    simp only [mul_add, add_mul, mul_zero, zero_mul] at this
    rw [anti_commutes_with_J, conjugation_map_apply, transpose_mul, transpose_mul, u, u, ← this, mul_assoc, mul_assoc, left_kernel_of_one_minus_eps, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), ← v]
    simp only [mul_assoc]
  · rw [conjugation_map_apply, ← mulVec_mulVec, ← mulVec_mulVec, diag_conjugator_low_eigenvalue, mulVec_smul, b, mulVec_smul, mulVec_smul, diag_conjugator_low_eigenvalue, smul_comm c, inv_smul_smul₀ h]
theorem sandwich_to_complex_commutes {t : ℚ} (h : t ≠ 0) (A : matrix_over (g + r) ℚ) : theta_series_lie_algebra.toC (matrix_conjugate t A) = matrix_conjugate (t : ℂ) (theta_series_lie_algebra.toC A) := Matrix.ext fun a b => by
  rw [conj_ring_equiv_apply (Rat.cast_ne_zero.2 h), theta_series_lie_algebra.toC, theta_series_lie_algebra.toC, map_apply, map_apply, conj_ring_equiv_apply h]
  push_cast
  rfl

section
variable {s t : ℂ} {T : triplet_structure (g + r)}
def scaled_matrix (t : ℂ) (T : triplet_structure (g + r)) : triplet_structure (g + r) := of fun i j => t ^ η g r i * T i j * t ^ η g r j
theorem graded_scaling_inverse (h : s * t = 1) : scaled_matrix s (scaled_matrix t T) = T := Matrix.ext fun i j => by
  have e : ∀ k : ℤ, s ^ k * t ^ k = 1 := fun k => by rw [← mul_zpow, h, _root_.one_zpow]
  simp only [scaled_matrix, of_apply]
  linear_combination (T i j * (s ^ η g r j * t ^ η g r j)) * e (η g r i) + T i j * e (η g r j)
theorem convex_combination_probabilistic_independence_bounds_3 (m : T ∈ theta_series_lie_algebra.extended_siegel_domain g r) : scaled_matrix t T ∈ theta_series_lie_algebra.extended_siegel_domain g r := ⟨Matrix.ext fun i j => by
  simp only [scaled_matrix, transpose_apply, of_apply, m.1.apply i j]
  ring, by
  rw [show (scaled_matrix t T).submatrix (Fin.castAdd r) (Fin.castAdd r) = T.submatrix (Fin.castAdd r) (Fin.castAdd r) from
    Matrix.ext fun i j => by simp [scaled_matrix, eta_castAdd_zero]]
  exact m.2⟩
variable (h : t ≠ 0)
include h
theorem alternating_bilinear_form_siegel_parabolic_covering (a j) : extract_row_from_torus (scaled_matrix t T) a j = t ^ ω g r a * extract_row_from_torus T a j * t ^ η g r j := by
  rcases a with i | i
  · rfl
  · by_cases e : i = j <;> simp [extract_row_from_torus, omega_inr_eq_neg_eta, one_apply, e, zpow_ne_zero _ h]
theorem graded_scaling_conjugation_compatibility (u : star t = t) : theta_series_lie_algebra.to_onnf_abbrev (scaled_matrix t T) = matrix_conjugate t (theta_series_lie_algebra.to_onnf_abbrev T) := by
  have f : theta_series_lie_algebra.lifted_char_poly_eval (scaled_matrix t T) = h_lift_zmod t * theta_series_lie_algebra.lifted_char_poly_eval T * h_lift_zmod t := by
    ext a (j | j)
    · rw [h_lift_zmod, mul_diagonal, diagonal_mul]
      exact alternating_bilinear_form_siegel_parabolic_covering h a j
    · rw [h_lift_zmod, mul_diagonal, diagonal_mul, omega_inr_eq_neg_eta]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [theta_series_lie_algebra.lifted_char_poly_eval, fromCols_apply_inr, of_apply, Fin.addCases_left]
        rw [alternating_bilinear_form_siegel_parabolic_covering h, star_mul', star_mul', star_zpow₀, star_zpow₀, u, eta_castAdd_zero, neg_zero]
      · have := congrFun (diag_conjugator_low_eigenvalue (g := g) (t := t) j) a
        rw [h_lift_zmod, mulVec_diagonal] at this
        simp only [theta_series_lie_algebra.lifted_char_poly_eval, fromCols_apply_inr, of_apply, Fin.addCases_right]
        rw [this, eta_natAdd_one, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one, mul_right_comm, mul_inv_cancel₀ h, one_mul]
  have c : (h_lift_zmod t : matrix_over (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = fromBlocks (I • 1) 0 0 (-I • 1) * h_lift_zmod t := by
    ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [h_lift_zmod, one_apply, e, mul_comm]
  have i := diag_conjugator_mul_inv (g := g) (r := r) (mul_inv_cancel₀ h)
  rw [theta_series_lie_algebra.to_onnf_abbrev, theta_series_lie_algebra.to_onnf_abbrev, f, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i, conjugation_map_apply, mul_assoc _ (h_lift_zmod t), c]
  simp only [mul_assoc]
  rw [← mul_assoc (h_lift_zmod t) (h_lift_zmod t⁻¹), i, one_mul]
end

variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) {t : ℚ} (h : t ≠ 0)
include h in
theorem rho_commutes_with_smul {k : ℕ} {x : vec_2 n ℚ} (m : x ∈ to_onnf_abbrev D.L D.w ℚ k) : matrix_conjugate t (e.ρ x) = e.ρ (t ^ k • x) := Matrix.ext fun a b => by
  have q := (e.commutator_x D.w).2.2 x
  rw [show ad D.L ℚ D.w *ᵥ x = _ from m, map_smul, e.inj.2.2.1, negative_shifted_sum_equals_diagonal_omega] at q
  replace q := congrFun (congrFun q a) b
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at q
  rw [conj_ring_equiv_apply h, map_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases z : e.ρ x a b = 0
  · rw [z, mul_zero, mul_zero]
  · rw [show ω g r a - ω g r b = k from Int.cast_injective (α := ℚ) (mul_right_cancel₀ z (by push_cast; linear_combination -q)),
      zpow_natCast]
def val_eval_in_subring (i : t⁻¹.den = 1) : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲 where
  ρ := matrix_conjugate t ∘ₗ e.ρ
  α := e.α
  σ μ := (scaled_matrix t (e.σ μ).1, (e.σ μ).2)
  witt_trunc_lift := ⟨e.witt_trunc_lift.1, fun A => (e.witt_trunc_lift.2 A).trans ⟨fun ⟨x, m, q⟩ => have m' := D.u.smul_mem (t ^ 2)⁻¹ m
    ⟨_, m', q.trans (((rho_commutes_with_smul e h (D.low m')).trans (by rw [smul_inv_smul₀ (pow_ne_zero 2 h)])).symm)⟩,
    fun ⟨x, m, q⟩ => ⟨_, D.u.smul_mem (t ^ 2) m, q.trans (rho_commutes_with_smul e h (D.low m))⟩⟩⟩
  commutator_x x := ⟨theta_proportionality h (e.commutator_x x).1, (e.commutator_x x).2.1, fun y => by
    simp only [LinearMap.comp_apply]
    rw [(e.commutator_x x).2.2, map_sub, conj_map_sylvester h, conj_map_sylvester h]⟩
  inj := ⟨e.inj.1, fun x p => e.inj.2.1 x (by rw [← ad_action_mul h (e.ρ x), show matrix_conjugate t (e.ρ x) = 0 from p, map_zero]), by
    rw [LinearMap.comp_apply, e.inj.2.2.1, negative_shifted_sum_equals_diagonal_omega]
    ext a b
    rw [conj_ring_equiv_apply h]
    by_cases z : a = b <;> simp [z], e.inj.2.2.2⟩
  pt μ x := by
    have h' : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 h
    have k : matrix_conjugate (t : ℂ) ((2 * I) • ∑ i, μ i • theta_series_lie_algebra.toC (e.ρ (Pi.single i 1))) =
        (2 * I) • ∑ i, μ i • theta_series_lie_algebra.toC ((matrix_conjugate t ∘ₗ e.ρ) (Pi.single i 1)) := by
      simp only [map_smul, map_sum, LinearMap.comp_apply, sandwich_to_complex_commutes h]
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨m, rfl⟩
      exact ⟨⟨convex_combination_probabilistic_independence_bounds_3 a.1, a.2⟩, b, (graded_scaling_conjugation_compatibility h' (star_ratCast t)).trans ((congrArg _ c).trans k)⟩
    · rintro ⟨a, b, c⟩
      obtain ⟨m, q⟩ := (e.pt μ (scaled_matrix (t : ℂ)⁻¹ x.1, x.2)).2 ⟨⟨convex_combination_probabilistic_independence_bounds_3 a.1, a.2⟩, b,
        (graded_scaling_conjugation_compatibility (inv_ne_zero h') (by rw [star_inv₀, star_ratCast])).trans (by rw [c, ← k, ad_action_mul h'])⟩
      exact ⟨m, by rw [← q]; exact Prod.ext (graded_scaling_inverse (mul_inv_cancel₀ h')).symm rfl⟩
  col := ((MulAction.bijective₀ (α := fin_g_coproduct g → ℚ) h).bijOn_univ.comp e.col).congr fun v _ => funext fun i => by
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, conj_ring_equiv_apply h, omega_embed_inl_zero, omega_embed_inr_inr_neg_one, Finset.mul_sum]
    simp
  energy_vector s m p j := by
    have := e.energy_vector (t ^ 2 • s) (show _ *ᵥ _ = _ by rw [mulVec_smul, show _ *ᵥ s = _ from m, smul_comm]) (fun a b => rho_commutes_with_smul e h m ▸ p a b) j
    rw [show s j = ((t⁻¹.num ^ 2 * ((t ^ 2 • s) j).num : ℤ) : ℚ) by
      push_cast
      rw [(Rat.den_eq_one_iff _).1 i, (Rat.den_eq_one_iff _).1 this, Pi.smul_apply, smul_eq_mul]
      field_simp]
    exact Rat.den_intCast _

end diophantine_approximation_bounds_7.Q.conjugation_graded_scaling
