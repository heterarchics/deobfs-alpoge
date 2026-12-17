import Proofs.ad_nilpotent_identities
import Proofs.galois_descent_automorphism

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
open Matrix Polynomial almost_complex_lattice_automorphic.L
open Lie (commutator_x is_good_transform)
open NormedSpace (exp)
open p_adic_galois_framework (hermitian_complex_structure structure_special_element_closure_congruence)
open expressible_by_small_shifted_circuit (stabilizer_of_coloring One)
variable {D : data_bundle_almost_complex_lattice_automorphic} {μ : vec_2 D.n ℂ} {n k d : ℕ} {R : sq_matrix d (hermitian_complex_structure D.n ℂ)} {lifted_derivation_apply : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix d ℂ} {P P' W W' : sq_matrix D.n ℂ}

def trace_sequence (R : sq_matrix d (hermitian_complex_structure n ℂ)) (g : sq_matrix n ℂ) : ℕ ⊕ ℕ → ℂ := Sum.elim (fun j => (g ^ j).trace) fun j => (R.map (e_map_i_idempotent · g) ^ j).trace
def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (J : Fin d → Fin k → Fin n) : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ :=
  Sum.elim (fun j => ∑ i, .X i ^ j) fun j => ∑ s, (∏ l, .X (J s l)) ^ j
def rel (T : Set (Fin n → ℤ)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  .span {f | ∃ m m' : Fin n → ℕ, (fun i => (m i : ℤ) - m' i) ∈ T ∧ f = ∏ i, .X i ^ m i - ∏ i, .X i ^ m' i}
theorem trace_polynomial_representation_padic_matrix_lie_algebra (R : sq_matrix d (hermitian_complex_structure n ℂ)) (F : MvPolynomial (ℕ ⊕ ℕ) ℂ) : ∃ Q, ∀ g, e_map_i_idempotent Q g = F.eval (trace_sequence R g) :=
  have k : ∀ {d} (M : sq_matrix d (hermitian_complex_structure n ℂ)) g (j : ℕ), e_map_i_idempotent (M ^ j).trace g = (M.map (e_map_i_idempotent · g) ^ j).trace := fun M g j =>
    (AddMonoidHom.map_trace (MvPolynomial.eval _) _).trans (congrArg trace (map_pow (RingHom.mapMatrix _) M j))
  ⟨F.aeval (Sum.elim (fun j => (of (fun a b => .X (a, b)) ^ j).trace) fun j => (R ^ j).trace), fun g =>
    (MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval _) F).trans (congrArg (F.eval ·) (funext (Sum.forall.2
      ⟨fun j => (k _ g j).trans (congrArg (fun M : sq_matrix n ℂ => (M ^ j).trace) (Matrix.ext fun _ _ => by simp [e_map_i_idempotent])), k R g⟩)))⟩
theorem intertwining_preserves_conjugation {A : sq_matrix n ℂ} {B : sq_matrix d ℂ} {G : Matrix (Fin n) (Fin d) ℂ} (h : A * G = G * B) (z : ℂ) : over_implies A z * G = G * over_implies B z := by
  simp only [over_implies, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, intertwining_power h, h,
    Matrix.one_mul, Matrix.mul_one]
theorem negation_inverts_z_transform (A : sq_matrix n ℂ) (z : ℂ) : over_implies (-A) z = over_implies A z⁻¹ := by
  simp only [over_implies, neg_sq, inv_inv, sub_neg_eq_add, ← sub_eq_add_neg, add_right_comm]

section
variable (r : lie_algebra_data D.L μ k R lifted_derivation_apply)
include r
theorem map_one_eq_one_padic_matrix_lie_algebra : R.map (e_map_i_idempotent · 1) = 1 := by simpa only [ad_zero_simultaneous_diagonalization_lie, map_zero, NormedSpace.exp_zero] using r.ex 0
theorem conjugation_invariance_padic_matrix_lie_algebra (m : W ∈ admissible_automorphism D.L) (m' : W' ∈ admissible_automorphism D.L) (w : W * W' = 1) {g : sq_matrix D.n ℂ} (a : g ∈ admissible_automorphism D.L) : trace_sequence R (W' * g * W) = trace_sequence R g := by
  have k : ∀ {d} {W W' : sq_matrix d ℂ}, W * W' = 1 → ∀ g (j : ℕ), ((W' * g * W) ^ j).trace = (g ^ j).trace := fun w g j =>
    (congrArg trace (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ g j)).trans
      ((trace_mul_cycle _ _ _).trans (congrArg trace ((congrArg (· * _) w).trans (one_mul _))))
  refine funext (Sum.forall.2 ⟨k w g, fun j => ?_⟩)
  rw [trace_sequence, r.mul _ (mul_mem m' a), r.mul _ m']
  exact k ((r.mul _ m _).symm.trans (w ▸ map_one_eq_one_padic_matrix_lie_algebra r)) _ j
variable (u : P' * P = 1) {g : vec_2 D.n ℂ} (m : P * diagonal g * P' ∈ admissible_automorphism D.L)
include u m
theorem span_covers_top : ∃ (S S' : sq_matrix d ℂ) (J : Fin d → Fin k → Fin D.n), S' * S = 1 ∧
    R.map (e_map_i_idempotent · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S' ∧
    ∀ s, MvPolynomial.eval g (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition J s) = trace_sequence R (P * diagonal g * P') s := by
  obtain ⟨S, S', b, v, e, f⟩ := sup_of_scaled_elements (s := Finset.univ.image fun J : Fin k → Fin D.n => ∏ l, g (J l)) ((r.wt P P' g 0 _ 0 u m
    (ad_zero_simultaneous_diagonalization_lie.trans (map_zero (digit_weighted_with_piecewise_gamma u)).symm) fun J => (eval_prod _ _ _).trans ((Finset.prod_eq_zero (Finset.mem_image_of_mem _
      (Finset.mem_univ J)) (by simp [eval_prod])).trans (by simp))).trans (map_zero lifted_derivation_apply))
  choose J _ left_kernel_of_one_minus_eps using fun s => Finset.mem_image.1 (f s)
  obtain rfl := funext left_kernel_of_one_minus_eps
  refine ⟨S, S', J, v, e, Sum.forall.2 ⟨fun j => ?_, fun j => ?_⟩⟩ <;> simp [trace_sequence, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, e, trace_power_mul_index u, trace_power_mul_index v, trace_of_conjugated_diagonal u, trace_of_conjugated_diagonal v]
theorem scale_factor {S S' : sq_matrix d ℂ} {J : Fin d → Fin k → Fin D.n} (v : S' * S = 1)
    (e : R.map (e_map_i_idempotent · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S') {w : vec_2 D.n ℤ} {h : vec_2 D.n ℂ}
    (a : ad D.L ℂ h = P * diagonal (fun i => (w i : ℂ)) * P') (f : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i →
      ∏ i, Complex.exp (w i) ^ m i = ∏ i, Complex.exp (w i) ^ m' i) :
    (k : ℂ) ∈ spectrum ℂ (lifted_derivation_apply h) ↔ ∃ s, ∏ l, Complex.exp (w (J s l)) = Complex.exp k := by
  have amf_construction : (fun J : Fin k → Fin D.n => ∑ l, (w (J l) : ℂ)).FactorsThrough fun J => ∏ l, g (J l) := fun J J' e => by
    have := (monomial_two_var J).trans ((f _ _ ((monomial_two_var J).symm.trans (e.trans (monomial_two_var J')))).trans (monomial_two_var J').symm)
    simp only [← Complex.exp_sum, ← Int.cast_sum] at this ⊢
    rw [complex_exp_injective_on_integers this]
  obtain ⟨q, hq⟩ := interpolation_on_finset .univ (fun J : Fin k → Fin D.n => ∏ l, g (J l)) 
    (Function.extend (fun J : Fin k → Fin D.n => ∏ l, g (J l)) (fun J => ∑ l, (w (J l) : ℂ)) 0)
  replace hq := fun J => (hq J (Finset.mem_univ J)).trans (amf_construction.extend_apply _ J)
  rw [← r.wt P P' g _ q h u m a hq, e, ev_homogeneous_scaling v, spectrum_of_conjugated_diagonal v]
  simp only [hq, ← Complex.exp_sum, ← Int.cast_sum, ← Int.cast_natCast (R := ℂ) k]
  exact exists_congr fun s => ⟨congrArg _, fun e => congrArg _ (complex_exp_injective_on_integers e)⟩
theorem mem_open_map_mul (a : ad_cubed_eq_ad D.L μ) {N : ℕ} (t : ∀ m m' : Fin D.n → ℕ, (∏ i, g i ^ m i) ^ N = (∏ i, g i ^ m' i) ^ N →
    ∏ i, g i ^ m i = ∏ i, g i ^ m' i) : ∃ J : Fin d → Fin k → Fin D.n,
    (∀ s, MvPolynomial.eval g (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition J s) = trace_sequence R (P * diagonal g * P') s) ∧ ∀ x : vec_2 D.n ℂ, (∀ m m' : Fin D.n → ℕ,
      ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∏ i, x i ^ m i = ∏ i, x i ^ m' i) →
      (∀ s, MvPolynomial.eval x (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition J s) = trace_sequence R (exp (ad D.L ℂ μ)) s) → ∃ h, compatible_data (commutator_x D.L ℂ) μ h ∧ ∀ W W' Q,
        (∀ i, e_map_i_idempotent Q (W * ((P * diagonal g * P') ^ N) ^ i * W') = 0) → ∀ z, z ≠ 0 → e_map_i_idempotent Q (W * over_implies (ad D.L ℂ h) z * W') = 0 := by
  obtain ⟨S, S', J, v, e, f⟩ := span_covers_top r u m
  refine ⟨J, f, fun x b c => ?_⟩
  obtain ⟨P₀, box_finset_sum_val, w, u₀, e₀, w_of_EE_identity⟩ := cube_eq_self_diagonalization a
  have m₀ := exp_ad_in_group μ
  rw [e₀, exp_of_conjugated_diagonal u₀] at m₀ c
  obtain ⟨S₀, S₀', J₀, v₀, e₁, f₀⟩ := span_covers_top r u₀ m₀
  obtain ⟨p1, p2⟩ := power_sum_inverse (a := x) (b := fun i => Complex.exp (w i)) fun j => by simpa [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition] using (c (.inl j)).trans (f₀ _).symm
  choose π hπ using p2
  obtain rfl := funext hπ
  have z : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∑ i, m i * w (π i) = ∑ i, m' i * w (π i) := fun m m' k =>
    complex_exp_injective_on_integers (by simpa only [Int.cast_sum, Complex.exp_sum, Int.cast_mul, Int.cast_natCast, Complex.exp_nat_mul] using b m m' k)
  obtain ⟨h, paired_weight_bracket_h_e_o⟩ := tor u (c := fun i => w (π i)) (property_downward m).1 fun i j l k => by
    have := z (Pi.single i 1 + Pi.single j 1) (Pi.single l 1) (by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simpa [Pi.single_apply] using k)
    exact_mod_cast (by simpa [add_mul, Finset.sum_add_distrib, Pi.single_apply] using this : w (π i) + w (π j) = w (π l))
  refine ⟨h, r.top.2 h ?_ ?_ ((scale_factor r u m v e paired_weight_bracket_h_e_o.symm b).2 ?_), fun W W' Q k y y0_in_domain_X => ?_⟩
  · rw [ad_cubed_eq_ad, ← paired_weight_bracket_h_e_o, trace_power_mul_index u]
    exact congrArg (digit_weighted_with_piecewise_gamma u) (funext fun i => by rcases w_of_EE_identity (π i) with e | e | e <;> norm_num [e])
  · rw [← paired_weight_bracket_h_e_o, e₀, trace_power_mul_index u, trace_power_mul_index u₀, trace_of_conjugated_diagonal u, trace_of_conjugated_diagonal u₀]
    simpa only [complex_exp_injective_on_integers.extend_apply, Pi.pow_apply] using p1 (Function.extend (fun i : ℤ => Complex.exp i) (fun i => (i : ℂ) ^ 2) 0)
  · obtain ⟨s, e⟩ := (scale_factor r u₀ m₀ v₀ e₁ e₀ fun _ _ => id).1 r.top.1
    exact e ▸ (power_sum_inverse (a := fun s => ∏ l, Complex.exp (w (J₀ s l))) (b := fun s => ∏ l, Complex.exp (w (π (J s l)))) fun j => by
      simpa [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition] using (f₀ (.inr j)).trans (c _).symm).2 s
  have : over_implies (ad D.L ℂ h) y = P * diagonal (fun i => Complex.exp (w (π i) * Complex.log y)) * P' := by
    rw [← paired_weight_bracket_h_e_o, show P * _ * P' = digit_weighted_with_piecewise_gamma u fun i => w (π i) from rfl, over_implies, ← map_one (digit_weighted_with_piecewise_gamma u)]
    simp only [← map_pow, ← map_add, ← map_sub, ← map_smul]
    exact congrArg (digit_weighted_with_piecewise_gamma u) (funext fun i => by
      rcases w_of_EE_identity (π i) with e | e | e <;> simp [e, Complex.exp_neg, Complex.exp_log y0_in_domain_X] <;> ring)
  rw [this, ← mul_assoc, ← mul_assoc, mul_assoc _ P']
  refine relation_image_theta_series_lie_algebra (b := g ^ N) (fun m m' k => ?_) fun j => by
    simp only [trace_power_mul_index u] at k; simpa only [mul_assoc, e_map_i_idempotent] using k j
  simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, ← mul_assoc, ← Finset.sum_mul]
  exact_mod_cast congrArg (fun i : ℤ => Complex.exp (i * Complex.log y)) (z m m' (t m m' (by
    simpa only [← Finset.prod_pow, Pi.pow_apply, pow_right_comm _ N] using k)))
end

def ideal_map_preservation {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) : sq_matrix n ℤ_[p] →+* sq_matrix n ℂ := (j.comp PadicInt.Coe.ringHom).mapMatrix
theorem ad_intertwining_map {A : Type} [CommRing A] (φ : A →+* ℂ) {L : structure_alt_jac n} {L' : structure_alt_jac d} {g : Matrix (Fin d) (Fin n) A}
    (h : ∀ x, g * ad L A x = ad L' A (g *ᵥ x) * g) (x : vec_2 n ℂ) : g.map φ * ad L ℂ x = ad L' ℂ (g.map φ *ᵥ x) * g.map φ := by
  rw [← Finset.univ_sum_single x, mulVec_sum, ad_finset_sum, ad_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one (x i), ← smul_eq_mul, Pi.single_smul', mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  simpa [ad, Matrix.mul_apply, Matrix.sum_apply, Pi.single_apply] using congrArg φ (congrFun₂ (h (Pi.single i 1)) a b)

theorem aeval_evaluation_formula {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (F : MvPolynomial σ ℂ) :
    (F.aeval f).eval x = F.eval fun s => (f s).eval x := MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval x) F
theorem padic_lattice_preservation {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) {a : sq_matrix D.n ℤ_[p]} (h : is_good_transform D.L a) : is_good_transform D.L (reduce_mod_p_to_complex j a) :=
  show is_good_transform D.L (ideal_map_preservation j a) from ⟨h.1.map _, ad_intertwining_map _ h.2⟩
theorem main_hypothesis_bundle_instance : main_hypothesis_bundle_lie_algebra_padic_definitions := fun fin ty twisted_coeval_term tan partial_sum_mul_element ex rep inr cls matrix_eval_at_one S frobenius_ring_hom specialization_condition_convergence D ite_choice r₀ _ r2 y k submatrix_2 hk l fl j_invariant_like => by
  classical
  obtain ⟨c, r, k₁, height_zero_real, f1, frobenius_ring_hom⟩ := frobenius_ring_hom D ite_choice r₀ r2 y k submatrix_2 hk
  obtain ⟨p, h_nonvanish_subset, j, θ, ε, -, h1, h2⟩ := specialization_condition_convergence D ite_choice y k hk 1 one_pos
  obtain ⟨-, E, f2, hE⟩ := fin D _ k y hk (p ^ 2) (pow_pos h_nonvanish_subset.1.pos 2)
  obtain ⟨ρ, a1, a2⟩ := matrix_eval_at_one D _ k y p hk
  obtain ⟨ρ', a3, -⟩ := matrix_eval_at_one D _ k y l hk
  have f_i_nonzero := hk.2.1
  have c0 := divisibility_symmetry ((ex D).2.1 y hk.1).2
  obtain ⟨μ, e, eta2_over_eta3_cubed, sg⟩ : ∃ μ, ε • Complex.I • unit_conjugate D.y₀ = μ ∧ ad_cubed_eq_ad D.L μ ∧ (μ = filter_mul_step D.y₀ ∨ -μ = filter_mul_step D.y₀) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨_, by simp [filter_mul_step], neg_preserves_nilpotent_ad (adjoint_preserves_membership D.mem), .inr (neg_neg _)⟩, ⟨_, by simp [filter_mul_step], adjoint_preserves_membership D.mem, .inl rfl⟩]
  rw [e] at h1
  suffices ∃ h, compatible_data (commutator_x D.L ℂ) μ h ∧ ∀ Q, (∀ σ a, stabilizer_of_coloring k σ → structure_special_element_closure_congruence (S.C D) σ y y a → e_map_i_idempotent Q (reduce_mod_p_to_complex j_invariant_like a) = 0) → ∀ z, z ≠ 0 →
      e_map_i_idempotent Q (over_implies (ad D.L ℂ h) z) = 0 from let ⟨h, a, b⟩ := this; sg.elim (fun e => ⟨h, c0.trans (e ▸ a), b⟩) fun e =>
    ⟨-h, c0.trans (e ▸ bracket_equivalence_negation a), fun Q q z z0 => by rw [ad_negation_simultaneous_diagonalization_lie, negation_inverts_z_transform]; exact b Q q _ (inv_ne_zero z0)⟩
  obtain ⟨κ, d, R, lifted_derivation_apply, ad_scaling_real_extended⟩ := rep D μ eta2_over_eta3_cubed
  by_contra star_pair_index
  choose F solve_linear_system zmod_two using fun τ : Set (Fin D.n → ℤ) × (Fin d → Fin κ → Fin D.n) => show ∃ F : MvPolynomial _ ℂ,
      F.eval (trace_sequence R (exp (ad D.L ℂ μ))) ≠ 0 ∧ (F.aeval (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition τ.2) ∈ rel τ.1 ∨ ∃ x, (∀ f ∈ rel τ.1, MvPolynomial.eval x f = 0) ∧
        ∀ s, MvPolynomial.eval x (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition τ.2 s) = trace_sequence R (exp (ad D.L ℂ μ)) s) from by_contra fun z => z ⟨1, by simp, .inr
    (partial_sum_mul_element _ _ _ _ (fun _ => rfl) fun F a => by_contra fun b => z ⟨F, b, .inl a⟩)⟩
  obtain ⟨Q, hQ⟩ := trace_polynomial_representation_padic_matrix_lie_algebra R (∏ τ ∈ (ty D.n c).toFinset ×ˢ .univ, F τ)
  have le : k ≤ k ⊔ k₁ ⊔ E := le_sup_left.trans le_sup_left
  have A : ∀ q (v : frobenius_lift_framework.rule_entry q), ¬ q ∣ r * p * l → One v (k ⊔ k₁ ⊔ E) → e_map_i_idempotent Q (reduce_mod_p_to_complex j (ρ v.σ)) = 0 := fun q v nd o => by
    obtain ⟨e, N, δ, e0, triangular_action_conditions, d1, d2, d3, D4_vec_mul_injective⟩ := frobenius_ring_hom q v (fun h => nd ((h.mul_right _).mul_right _))
      (o.mono (le_sup_right.trans le_sup_left))
    have fx := (o.mono le).span_implies
    obtain ⟨bound_iterated, k_leq_R_bound, -, -⟩ := a1 _ fx
    obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := D4_vec_mul_injective p j _ (fun h => nd (h ▸ (dvd_mul_left p r).mul_right l)) ((bound_iterated _).2 rfl)
    obtain ⟨V, v1, v2⟩ := D4_vec_mul_injective l j_invariant_like _ (fun h => nd (h ▸ dvd_mul_left l _)) (((a3 _ fx).1 _).2 rfl)
    obtain ⟨-, ⟨W', W_cubed_zero, w⟩, -⟩ := property_downward w_of_EE_identity
    obtain ⟨v3, ⟨V', -, bound_g_by_beta_J⟩, height_one_spectrum_at_five⟩ := property_downward v1
    have twisted_coeval_term := twisted_coeval_term _ p j (ρ v.σ) fun a b => (two_p_dvd_p_squared_in_zp p).trans (by
      obtain ⟨u, m, c⟩ := (bound_iterated _).2 rfl
      simpa [one_apply] using dvd_add (c 2 a b) (Int.cast_dvd_cast (α := ℤ_[p]) _ _ (hE _ u (o.mono le_sup_right).span_implies m a b)))
    have m := inr D _ (padic_lattice_preservation j k_leq_R_bound) twisted_coeval_term
    generalize reduce_mod_p_to_complex j (ρ v.σ) = γ at *
    obtain ⟨P₀, box_finset_sum_val, a, u₀, e₀, submonoid_element_is_nonsingular⟩ := diagonalizable_from_separable_polynomial (A := le_pow_base_bound δ) (d2.map (f := algebraMap ℚ ℂ)) (by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans ((congrArg _ (minpoly.aeval ℚ δ)).trans (map_zero _)))
    have a0 : ∀ i, a i ^ e ≠ 0 := fun i => pow_ne_zero _ fun z => spectrum.zero_notMem ℂ d1.1 (e₀ ▸ (spectrum_of_conjugated_diagonal u₀ a).ge ⟨i, z⟩)
    have e1 : (W' * γ * W) ^ N = le_pow_base_bound δ ^ e := (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ γ N).trans
      (show W' * _ * W = _ by rw [mul_assoc, ← w_of_WEx_identity, ← mul_assoc, mul_eq_one_comm.1 w, one_mul])
    obtain ⟨P, P', g, u, e2, pa⟩ := factorization_exponent_stability_result u₀ triangular_action_conditions a0 (e1.trans (e₀ ▸ trace_power_mul_index u₀ a e))
    choose π hπ using pa
    have g_at_base : ∀ i, g i ≠ 0 := fun i z => a0 _ ((hπ i).trans (by rw [z, zero_pow triangular_action_conditions.ne']))
    have list_to_fin_function := torsion_free_product_is_one twisted_coeval_term g_at_base fun i => (spectrum.units_conjugate' (u := ⟨_, _, w, mul_eq_one_comm.1 w⟩)).le
      ((congrArg (spectrum ℂ) e2).ge ((spectrum_of_conjugated_diagonal u g).ge ⟨i, rfl⟩))
    have nat_poly_bound_growth_bound_predicates : ∀ (g : vec_2 D.n ℂ) (ν : vec_2 D.n ℤ) (N : ℕ), (∏ i, g i ^ ν i) ^ N = ∏ i, (g i ^ N) ^ ν i := fun g ν N => by
      rw [← Finset.prod_pow]; simp only [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]
    have box_projection_property : ∀ ν : vec_2 D.n ℤ, IsOfFinOrder (∏ i, a (π i) ^ ν i) ↔ ∏ i, g i ^ ν i = 1 := fun ν =>
      have e : (∏ i, a (π i) ^ ν i) ^ e = (∏ i, g i ^ ν i) ^ N := by simp only [nat_poly_bound_growth_bound_predicates, hπ]
      ⟨fun h => list_to_fin_function ν (.of_pow (e ▸ h.pow) triangular_action_conditions.ne'), fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, e0, by rw [e, h, one_pow]⟩⟩
    obtain ⟨J, delta_x_expansion_sum, delta_eq_difference⟩ := mem_open_map_mul ad_scaling_real_extended u (e2 ▸ mul_mem (mul_mem W_cubed_zero m) w_of_EE_identity) eta2_over_eta3_cubed (N := N) fun s s' h => (integer_exponent_product_cancellation g_at_base s s').1 (list_to_fin_function _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, triangular_action_conditions, (nat_poly_bound_growth_bound_predicates _ _ _).trans ((integer_exponent_product_cancellation (fun i => pow_ne_zero N (g_at_base i)) s s').2 (by
        simpa only [← Finset.prod_pow, pow_right_comm _ N] using h))⟩))
    rw [hQ, ← conjugation_invariance_padic_matrix_lie_algebra ad_scaling_real_extended w_of_EE_identity W_cubed_zero w m, e2, ← funext delta_x_expansion_sum, map_prod]
    have mem := (ty D.n c).mem_toFinset.2 ⟨q, minpoly ℚ δ, fun i => a (π i), v.hp.1, (natDegree_le_of_dvd (minpoly_dvd_charpoly δ)
      δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)), d3,
        fun i => mem_rootSet'.2 ((mem_roots'.1 (submonoid_element_is_nonsingular _)).imp_right (eval_map_algebraMap _ _).symm.trans), rfl⟩
    refine Finset.prod_eq_zero (Finset.mk_mem_product mem (Finset.mem_univ J)) ?_
    rcases zmod_two ({ν | IsOfFinOrder (∏ i, a (π i) ^ ν i)}, J) with h | ⟨x, x1, c0_prime_bound⟩
    · rw [← aeval_evaluation_formula]
      refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ h)
      rintro _ ⟨s, s', h, rfl⟩
      simpa [sub_eq_zero] using (integer_exponent_product_cancellation g_at_base s s').1 ((box_projection_property _).1 h)
    obtain ⟨h, c1, c2⟩ := delta_eq_difference x (fun s s' h => by
      simpa [sub_eq_zero] using x1 _ (Ideal.subset_span ⟨s, s', (box_projection_property _).2 ((integer_exponent_product_cancellation g_at_base s s').2 h), rfl⟩)) c0_prime_bound
    refine (star_pair_index ⟨_, c1.trans (height_one_spectrum_at_five h (bracket_equivalence_preserves_nilpotent_trace c1 eta2_over_eta3_cubed).1), fun Q q z z0 => ?_⟩).elim
    rw [← mul_one (over_implies _ z), ← bound_g_by_beta_J, ← mul_assoc, intertwining_preserves_conjugation (v3 h).symm]
    refine c2 V V' Q (fun i => ?_) z z0
    rw [← e2, e1, ← intertwining_power v2.symm, mul_assoc, bound_g_by_beta_J, mul_one, ← pow_mul]
    exact (congrArg _ (map_pow (ideal_map_preservation j_invariant_like) _ _).symm).trans (q _ _ ((expressible_by_small_shifted_circuit.of_lb_and k).pow_mem fx _)
      (((a3 _ ((expressible_by_small_shifted_circuit.of_lb_and k).pow_mem fx _)).1 _).2 ((a3 _ fx).2.2.1 _).symm))
  have B := (tan _ p j {a | ∃ σ, stabilizer_of_coloring (k ⊔ k₁ ⊔ E) σ ∧ structure_special_element_closure_congruence (S.C D) σ y y a} Q fun a ⟨σ, f, m⟩ => (tan _ p j
    {a | e_map_i_idempotent Q (reduce_mod_p_to_complex j a) = 0} Q fun _ => id).1 a fun i =>
      let ⟨q, v, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := a2 _ _ i σ inferInstance le (mul_pos (mul_pos height_zero_real h_nonvanish_subset.1.pos) fl.1.pos) f
      ⟨_, A q v bound_iterated k_leq_R_bound, ((a1 σ fun z h => f z (le h)).1 a).1 m ▸ card_le_two_pow_T⟩).2 _
    (fun Q' h => h2 _ Q' inferInstance fun σ a f m => h a ⟨σ, f, m⟩) 1
  rw [hQ, one_smul, show trace_sequence R _ = trace_sequence R (exp (ad D.L ℂ μ)) from funext (Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩), map_prod] at B
  · exact Finset.prod_ne_zero_iff.2 (fun τ _ => solve_linear_system τ) B
  · simpa only [trace_sequence, Sum.elim_inl, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, ad_eq_linear_map] using cls D _ (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ) θ μ ad_antisymmetry_lie_algebra_adjoint_properties h1 i
  simpa only [trace_sequence, Sum.elim_inr, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, ad_scaling_real_extended.ex] using cls D _ lifted_derivation_apply θ μ ad_scaling_real_extended.lie h1 i

end almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
