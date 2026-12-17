import Proofs.cayley_transform_lie_algebra
import Proofs.triangular_idempotent_map
import Proofs.exp_conjugation_automorphism
import Proofs.adjugate_matrix_idempotent

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
open Matrix Polynomial almost_complex_lattice_automorphic.L
open Lie (commutator_x is_good_transform)
open NormedSpace (exp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x x' y h Z : vec_2 D.n ℂ} {g g' P P' : sq_matrix D.n ℂ}

theorem ad_commutation_identity {c : ℂ} (e : ad D.L ℂ x *ᵥ Z = c • Z) : ad D.L ℂ x * ad D.L ℂ Z = ad D.L ℂ Z * (ad D.L ℂ x + c • 1) := by
  rw [mul_add, mul_smul_comm, mul_one, ← ad_smul_linear_bilinear_symplectic_bounds, ← e, ad_antisymmetry_lie_algebra_adjoint_properties, add_sub_cancel]
theorem ad_Z_nilpotent_and_orthogonality (a : ad_cubed_eq_ad D.L x) (e : ad D.L ℂ x *ᵥ Z = Z) :
    ad D.L ℂ Z ^ 3 = 0 ∧ ad D.L ℂ Z * filter_add_step (ad D.L ℂ x) = 0 ∧ filter_add_step (-ad D.L ℂ x) * ad D.L ℂ Z = 0 :=
  uniform_ball a (by simpa using ad_commutation_identity (c := 1) (e.trans (one_smul _ _).symm))
theorem neg_preserves_nilpotent_ad (a : ad_cubed_eq_ad D.L x) : ad_cubed_eq_ad D.L (-x) := by rw [ad_cubed_eq_ad, ad_negation_simultaneous_diagonalization_lie]; exact star_pair_index a
theorem galois_image_membership (a : parabolic_automorphism_structure D.L g) (e : g * g' = 1) (j : ℕ) : ad D.L ℂ (g *ᵥ x) ^ j = g * ad D.L ℂ x ^ j * g' :=
  (congrArg (· ^ j) (a.ad_linear_expansion e x)).trans (Units.conj_pow ⟨g, g', e, mul_eq_one_comm.1 e⟩ _ j)
theorem conjugation_preserves_nilpotent_and_trace (a : parabolic_automorphism_structure D.L g) (e : g * g' = 1) :
    (ad_cubed_eq_ad D.L x → ad_cubed_eq_ad D.L (g *ᵥ x)) ∧ (ad D.L ℂ (g *ᵥ x) ^ 2).trace = (ad D.L ℂ x ^ 2).trace :=
  ⟨fun b => (galois_image_membership a e 3).trans (by rw [b, a.ad_linear_expansion e]), by rw [galois_image_membership a e, trace_mul_cycle, mul_eq_one_comm.1 e, one_mul]⟩
theorem e2_product_nilpotent (e : ad D.L ℂ Z ^ 3 = 0) : D.e2 Z * D.e2 (-Z) = 1 := by
  have : ad D.L ℂ Z * (ad D.L ℂ Z * ad D.L ℂ Z) = 0 := (pow_three _).symm.trans e
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, ad_negation_simultaneous_diagonalization_lie, mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc, this, mul_one,
    one_mul, mul_zero]
  module
theorem map_submodule_by_linear (a : ad_cubed_eq_ad D.L x) (e : commutator_x D.L ℂ x y = y - x ∨ commutator_x D.L ℂ x y = x - y) :
    ∃ Z, (Z = x - y ∨ Z = y - x) ∧ ad D.L ℂ Z ^ 3 = 0 ∧ y = D.e2 Z *ᵥ x := by
  have k : ∀ Z (c : ℂ), ad D.L ℂ x *ᵥ Z = c • Z → D.e2 Z *ᵥ x = x - c • Z := fun Z c b => by
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie Z x, b, mulVec_neg, mulVec_smul, ad_self_zero,
      smul_zero, neg_zero, add_zero, sub_eq_add_neg]
  unfold commutator_x at e
  rcases e with e | e
  · have : ad D.L ℂ x *ᵥ (x - y) = x - y := by rw [mulVec_sub, ad_self_zero, e, zero_sub, neg_sub]
    exact ⟨_, .inl rfl, (ad_Z_nilpotent_and_orthogonality a this).1, by rw [k _ 1 (by rwa [one_smul]), one_smul, sub_sub_cancel]⟩
  have : ad D.L ℂ x *ᵥ (y - x) = -(y - x) := by rw [mulVec_sub, ad_self_zero, e, sub_zero, neg_sub]
  exact ⟨_, .inr rfl, (ad_Z_nilpotent_and_orthogonality (neg_preserves_nilpotent_ad a) (by rw [ad_negation_simultaneous_diagonalization_lie, neg_mulVec, this, neg_neg])).1, by
    rw [k _ (-1) (by rwa [neg_one_smul]), neg_one_smul, sub_neg_eq_add, add_sub_cancel]⟩
theorem bracket_equivalence_preserves_nilpotent_trace (c : compatible_data (commutator_x D.L ℂ) x x') (a : ad_cubed_eq_ad D.L x) : ad_cubed_eq_ad D.L x' ∧ (ad D.L ℂ x' ^ 2).trace = (ad D.L ℂ x ^ 2).trace := by
  induction c with
  | refl => exact ⟨a, rfl⟩
  | tail _ e i =>
    obtain ⟨Z, -, b, rfl⟩ := map_submodule_by_linear i.1 e
    exact (conjugation_preserves_nilpotent_and_trace (nilpotent_adjugate_in_group b) (e2_product_nilpotent b)).imp (· i.1) (·.trans i.2)
theorem divisibility_symmetry (c : compatible_data (commutator_x D.L ℂ) x x') : compatible_data (commutator_x D.L ℂ) x' x := by
  induction c with
  | refl => exact .refl
  | tail _ e i => exact .head (e.imp (fun e => (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans ((congrArg _ e).trans (neg_sub _ _)))
      fun e => (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans ((congrArg _ e).trans (neg_sub _ _))) i
theorem real_matrix_conjugation_identity {V W : Type} [Sub V] [Sub W] {B : V → V → V} {B' : W → W → W} (f : V → W) (φ : V → W) (s : ∀ a b, f a - f b = φ (a - b))
    (b : ∀ a b, B' (f a) (f b) = φ (B a b)) {x y : V} (c : compatible_data B x y) : compatible_data B' (f x) (f y) :=
  c.lift f fun _ _ e => by rw [Function.onFun, b, s, s]; exact e.imp (congrArg φ) (congrArg φ)
theorem group_action_preserves_bracket_equivalence (a : parabolic_automorphism_structure D.L g) (c : compatible_data (commutator_x D.L ℂ) x y) : compatible_data (commutator_x D.L ℂ) (g *ᵥ x) (g *ᵥ y) :=
  real_matrix_conjugation_identity _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (a.commutator_x _ _).symm) c
theorem bracket_equivalence_negation (c : compatible_data (commutator_x D.L ℂ) x y) : compatible_data (commutator_x D.L ℂ) (-x) (-y) := c.lift (- ·) fun _ _ e => by
  simpa only [Function.onFun, commutator_x, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg, neg_neg, neg_sub_neg] using e.symm
theorem val_adjugate (x : vec_2 D.n ℂ) : (filter_add_step (ad D.L ℂ x))ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * filter_add_step (-ad D.L ℂ x) :=
  .trans (by rw [filter_add_step, filter_add_step, transpose_smul, transpose_add, transpose_pow]) (triangular_map_intertwines ((ad_transpose_anti_commute x).trans (mul_neg _ _).symm))

theorem weight_inverse_exists (a : ad_cubed_eq_ad D.L x) (a' : ad_cubed_eq_ad D.L x') (t : (ad D.L ℂ x ^ 2).trace = (ad D.L ℂ x' ^ 2).trace) {S : sq_matrix D.n ℂ}
    (s : filter_add_step (ad D.L ℂ x') = S * (filter_add_step (ad D.L ℂ x) * filter_add_step (ad D.L ℂ x'))) : compatible_data (commutator_x D.L ℂ) x x' := by
  have u := (isUnit_iff_isUnit_det _).2 (M_nonsingular (R := ℂ) D.mem).isUnit
  obtain ⟨w, e⟩ := mulVec_surjective_iff_isUnit.2 u (Sᵀ *ᵥ transpose_relation D.L ℂ *ᵥ x)
  obtain ⟨ξ, e1, e2⟩ : ∃ ξ, ad D.L ℂ (-x) *ᵥ ξ = ξ ∧ filter_add_step (-ad D.L ℂ x') *ᵥ (x - ξ) = 0 := by
    refine ⟨filter_add_step (-ad D.L ℂ x) *ᵥ w, by rw [ad_negation_simultaneous_diagonalization_lie, mulVec_mulVec, left_idempotent_mul (star_pair_index a)], mulVec_injective_iff_isUnit.2 u ?_⟩
    rw [mulVec_zero, mulVec_mulVec, ← val_adjugate, mulVec_sub, mulVec_mulVec, mul_assoc, ← val_adjugate, ← mul_assoc, ← mulVec_mulVec w, e,
      mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← s, mulVec_mulVec, sub_self]
  have p := (ad_Z_nilpotent_and_orthogonality (neg_preserves_nilpotent_ad a) e1).2.2
  rw [ad_negation_simultaneous_diagonalization_lie, neg_neg] at p
  rw [ad_negation_simultaneous_diagonalization_lie, neg_mulVec, neg_eq_iff_eq_neg] at e1
  have c1 : compatible_data (commutator_x D.L ℂ) x (x - ξ) := .single (.inr (by rw [commutator_x, mulVec_sub, ad_self_zero, e1]; simp))
  replace p : filter_add_step (ad D.L ℂ x) * ad D.L ℂ (x - ξ) = filter_add_step (ad D.L ℂ x) := by rw [ad_subtractive_simultaneous_diagonalization_lie, mul_sub, p, sub_zero, triangular_map_idempotent_action a]
  generalize x - ξ = y at e2 c1 p
  obtain ⟨Z, z⟩ : ∃ Z, filter_add_step (ad D.L ℂ x') *ᵥ y = Z := ⟨_, rfl⟩
  have integer_matrix_one : ad D.L ℂ x' *ᵥ Z = Z := by rw [← z, mulVec_mulVec, left_idempotent_mul a']
  have cm := ad_commutation_identity (x := x') (Z := y - Z) (c := 0) (by
    rw [mulVec_sub, integer_matrix_one, ← triangular_map_odd_symmetry (ad D.L ℂ x'), sub_mulVec, e2, z, sub_zero, sub_self, zero_smul])
  rw [zero_smul, add_zero] at cm
  have q : ad D.L ℂ (y - Z) * filter_add_step (ad D.L ℂ x') = ad D.L ℂ y * filter_add_step (ad D.L ℂ x') := by rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mul, (ad_Z_nilpotent_and_orthogonality a' integer_matrix_one).2.1, sub_zero]
  have q_bracket_bound : filter_add_step (ad D.L ℂ x') * ad D.L ℂ (y - Z) = filter_add_step (ad D.L ℂ x') := (congrArg (· * _) s).trans (by
    rw [mul_assoc, mul_assoc, triangular_map_intertwines cm, q, ← mul_assoc (filter_add_step _), p, ← s])
  have c2 : compatible_data (commutator_x D.L ℂ) x (y - Z) := c1.tail (.inl (by
    rw [commutator_x, mulVec_sub, ad_self_zero, ← congrArg (_ *ᵥ ·) z, mulVec_mulVec, ← q, ← triangular_map_intertwines cm, q_bracket_bound, z]; simp))
  obtain ⟨b, t'⟩ := bracket_equivalence_preserves_nilpotent_trace c2 a
  have pm_identity : ad D.L ℂ (y - Z) * filter_add_step (-ad D.L ℂ x') = -filter_add_step (-ad D.L ℂ x') := u.mul_left_cancel (by
    rw [← mul_assoc, neg_eq_iff_eq_neg.1 (ad_transpose_anti_commute (L := D.L) (y - Z)).symm, neg_mul,
      mul_assoc, mul_neg, ← val_adjugate, ← mul_assoc, ← transpose_mul, q_bracket_bound])
  rw [triangular_map_intertwines cm] at q_bracket_bound
  have ev_negation_identity : ad D.L ℂ (y - Z) * ad D.L ℂ x' = ad D.L ℂ x' * ad D.L ℂ x' := by
    linear_combination (norm := noncomm_ring) q_bracket_bound - pm_identity - left_idempotent_mul a' - left_idempotent_mul (star_pair_index a') -
      (ad D.L ℂ (y - Z) - ad D.L ℂ x') * triangular_map_odd_symmetry (ad D.L ℂ x')
  refine ad_L_injective_char_zero D.mem (sub_eq_zero.1 ?_ : ad D.L ℂ (y - Z) = ad D.L ℂ x') ▸ c2
  rw [← t'] at t
  unfold ad_cubed_eq_ad at b a'
  generalize ad D.L ℂ (y - Z) = A, ad D.L ℂ x' = B at *
  have matrix_left_inverse : (A - B) ^ 2 = A ^ 2 - B ^ 2 := by linear_combination (norm := noncomm_ring) -(2 * ev_negation_identity + cm)
  have unit_shift_lemma : (A - B) * (A - B) ^ 2 = A - B := by
    rw [matrix_left_inverse]
    linear_combination (norm := noncomm_ring) b - a' - ev_negation_identity * B - (cm + ev_negation_identity) * A - B * (cm + ev_negation_identity)
  have := idempotent_trace_equals_rank_padic_matrix_lie_algebra (A := (A - B) ^ 2) (by linear_combination (norm := noncomm_ring) (A - B) * unit_shift_lemma)
  rw [congrArg trace matrix_left_inverse, trace_sub, t, sub_self, eq_comm, Nat.cast_eq_zero, rank, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at this
  rw [← unit_shift_lemma, toLin'.injective (this.trans (map_zero _).symm), mul_zero]

theorem exp_ad_in_group (a : vec_2 D.n ℂ) : exp (ad D.L ℂ a) ∈ admissible_automorphism D.L := by
  unfold admissible_automorphism; exact Submonoid.subset_closure (Set.mem_range_self a)
theorem existence_of_theta (a : vec_2 D.n ℂ) : exp (ad D.L ℂ a) * exp (ad D.L ℂ (-a)) = 1 := by
  rw [ad_negation_simultaneous_diagonalization_lie, ← Matrix.exp_add_of_commute _ _ (Commute.refl (ad D.L ℂ a)).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem exp_ad_preserves_bracket_equivalence (a : ad_cubed_eq_ad D.L x) (y : vec_2 D.n ℂ) : compatible_data (commutator_x D.L ℂ) x (exp (ad D.L ℂ y) *ᵥ x) := by
  obtain ⟨k, t, e, T, u⟩ := small (ad D.L ℂ y) (filter_add_step (ad D.L ℂ x))
  rw [← one_smul ℂ (ad D.L ℂ y), ← e, smul_assoc, Matrix.exp_nsmul]
  rw [← ad_smul_linear_bilinear_symplectic_bounds] at u ⊢
  have b := exp_conjugation_formula (L := D.L) (t • y)
  have i := existence_of_theta (t • y)
  generalize exp (ad D.L ℂ (t • y)) = g, exp (ad D.L ℂ (-(t • y))) = g' at *
  have c : compatible_data (commutator_x D.L ℂ) x (g *ᵥ x) := weight_inverse_exists a ((conjugation_preserves_nilpotent_and_trace b i).1 a) (conjugation_preserves_nilpotent_and_trace (x := x) b i).2.symm (S := g * T⁻¹.1) (by
    rw [show filter_add_step (ad D.L ℂ (g *ᵥ x)) = g * filter_add_step (ad D.L ℂ x) * g' by rw [← triangular_map_intertwines (b x).symm, mul_assoc, i, mul_one]]
    have := idempotent_padic_matrix_lie_algebra a
    generalize filter_add_step (ad D.L ℂ x) = π at u this
    linear_combination (norm := noncomm_ring) g * T⁻¹.1 * (u * π - this) * g' - g * T.inv_mul * π * g')
  induction k + 1 with
  | zero => rw [pow_zero, one_mulVec]; exact .refl
  | succ j i => rw [pow_succ', ← mulVec_mulVec]; exact c.trans (group_action_preserves_bracket_equivalence b i)
theorem property_downward (m : g ∈ admissible_automorphism D.L) : parabolic_automorphism_structure D.L g ∧ (∃ g' ∈ admissible_automorphism D.L, g * g' = 1) ∧ ∀ x, ad_cubed_eq_ad D.L x → compatible_data (commutator_x D.L ℂ) x (g *ᵥ x) := by
  induction m using Submonoid.closure_induction with
  | mem _ m => obtain ⟨a, rfl⟩ := m; exact ⟨exp_conjugation_formula a, ⟨_, exp_ad_in_group _, existence_of_theta a⟩, fun x b => exp_ad_preserves_bracket_equivalence b a⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one _⟩, fun x _ => (one_mulVec x).symm ▸ .refl⟩
  | mul g h _ _ a b =>
    obtain ⟨a1, ⟨g', a2, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := a
    obtain ⟨bound_iterated, ⟨h', k_leq_R_bound, card_le_two_pow_T⟩, block_matrix_assembly⟩ := b
    exact ⟨a1.mul bound_iterated, ⟨_, mul_mem k_leq_R_bound a2, by rw [mul_assoc, ← mul_assoc h, card_le_two_pow_T, one_mul, a3]⟩, fun x c =>
      mulVec_mulVec x g h ▸ (a_le_t_minus_invR_times_J_with_Q x c).trans (group_action_preserves_bracket_equivalence a1 (block_matrix_assembly x c))⟩
theorem ad_complex_lifts_real (y : vec_2 D.n ℝ) : ad D.L ℂ (unit_conjugate y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext i j; simp [ad, unit_conjugate, Matrix.sum_apply]
theorem adjoint_preserves_membership {y : vec_2 D.n ℝ} (m : y ∈ special_mu_set D.L) : ad_cubed_eq_ad D.L (filter_mul_step y) := by
  rw [ad_cubed_eq_ad, filter_mul_step, ad_smul_linear_bilinear_symplectic_bounds, _root_.smul_pow, ad_complex_lifts_real, ← map_pow, m.1, map_neg, smul_neg, ← neg_smul, Odd.neg_pow (by decide), neg_neg,
    Complex.I_pow_three]

theorem lie_algebra_consequence (hc : Lie.main_structural_properties) : group_action_symmetry_axiom := fun D => ⟨fun g m => let ⟨a, ⟨_, b, c⟩, d⟩ := property_downward m
  ⟨⟨.of_mul_eq_one _ c, a⟩, (inv_eq_right_inv c).symm ▸ b, d⟩, fun y m => ⟨adjoint_preserves_membership (connectedComponentIn_subset _ _ m), by
    obtain ⟨Y, -, -, rfl⟩ := (hc _ _ _ D.mem).2.2.2.2.2.1 y m
    convert exp_ad_preserves_bracket_equivalence (adjoint_preserves_membership D.mem) (unit_conjugate Y) using 1
    open scoped Matrix.Norms.Operator in
    rw [filter_mul_step, filter_mul_step, mulVec_smul, ad_complex_lifts_real, ← show _ = exp (Complex.ofRealHom.mapMatrix (ad D.L ℝ Y)) from
      NormedSpace.map_exp _ (continuous_id.matrix_map Complex.continuous_ofReal) _]
    exact congrArg _ (funext fun i => Complex.ofRealHom.map_mulVec _ _ i)⟩, fun _ _ c => ⟨divisibility_symmetry c, fun a => (bracket_equivalence_preserves_nilpotent_trace c a).1⟩⟩

theorem tor (u : P' * P = 1) {b c : vec_2 D.n ℂ} (a : parabolic_automorphism_structure D.L (P * diagonal b * P')) (r : ∀ i j l, b i * b j = b l → c i + c j = c l) :
    ∃ h, P * diagonal c * P' = ad D.L ℂ h := by
  have k : ∀ (c : vec_2 D.n ℂ) i, (P * diagonal c * P') *ᵥ P *ᵥ Pi.single i 1 = c i • P *ᵥ Pi.single i 1 := fun c i => by
    rw [mulVec_mulVec, mul_assoc, u, mul_one, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul']; rfl
  have k' : ∀ c w : vec_2 D.n ℂ, P' *ᵥ (P * diagonal c * P') *ᵥ w = fun l => c l * (P' *ᵥ w) l := fun c w => by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; exact funext (mulVec_diagonal _ _)
  refine derivation_is_inner_simultaneous_diagonalization_lie D.mem fun x => ?_
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 (.of_mul_eq_one_right _ u) x
  refine LinearMap.congr_fun (f := ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ mulVecLin _ ∘ₗ mulVecLin P) (g := (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ
    ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ mulVecLin P) (LinearMap.pi_ext' fun i => LinearMap.ext_ring ((IsUnit.of_mul_eq_one_right _ u).mul_right_cancel
      (toLin'.injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)))) x
  change (ad D.L ℂ (_ *ᵥ P *ᵥ Pi.single i 1) * P) *ᵥ Pi.single j 1 =
    ((_ * ad D.L ℂ (P *ᵥ Pi.single i 1) - ad D.L ℂ (P *ᵥ Pi.single i 1) * _) * P) *ᵥ Pi.single j 1
  have e := congrArg (P' *ᵥ ·) (a.commutator_x (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1))
  simp only [k, k', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul] at e
  rw [← mulVec_mulVec, ← mulVec_mulVec _ _ P, sub_mulVec, ← mulVec_mulVec _ _ (ad _ _ _), ← mulVec_mulVec _ (ad _ _ _), k, k, ad_smul_linear_bilinear_symplectic_bounds,
    smul_mulVec, mulVec_smul, eq_sub_iff_add_eq, ← add_smul]
  refine mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ u) ((mulVec_smul _ _ _).trans (.trans (funext fun l => ?_) (k' _ _).symm))
  exact mul_eq_mul_right_iff.2 ((mul_eq_mul_right_iff.1 (show b i * b j * _ = b l * _ by
    linear_combination (norm := skip) -congrFun e l; simp; ring)).imp_left (r i j l))

theorem exists_g_scalar_multiple (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) : invariance_axiom := fun D g a t => by
  obtain ⟨s, e, -, -, b, c, -, d, rfl, f, -⟩ := ideal_map_preservation _ D.L ℂ (M_nonsingular D.mem) g a
  refine mul_mem ?_ (nilpotent_exp_is_exp d ▸ exp_ad_in_group e)
  obtain ⟨P, P', v, u, rfl, -⟩ := diagonalizable_from_separable_polynomial (A := s) (PerfectField.separable_iff_squarefree.2 c.minpoly_squarefree)
    (by rw [minpoly_toLin', minpoly.aeval])
  have v0 : ∀ i, v i ≠ 0 := fun i z => spectrum.zero_notMem ℂ b.1 ((spectrum_of_conjugated_diagonal u v).ge ⟨i, z⟩)
  have cm : Commute (P * diagonal v * P') (IsNilpotent.exp (ad D.L ℂ e) - 1) := .sub_right (nilpotent_exp_is_exp d ▸ Commute.exp_right
    (show Commute _ _ from (b.2 e).trans (by rw [f]))) (.one_right _)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := theta_log_map (fun i => .mk0 _ (v0 i)) fun z m => t z (Subgroup.closure_mono (by
    rintro _ ⟨i, rfl⟩ k
    refine (spectrum_of_conjugated_diagonal u v).ge ⟨i, rfl⟩ (spectrum.mem_resolventSet_iff.2 ?_)
    have := ((Commute.refl _).mul_left cm.symm).add_right (.refl _)
    rw [← mul_one_add, add_sub_cancel] at this
    convert (cm.isNilpotent_mul_left d.isNilpotent_exp_sub_one).isUnit_add_left_of_commute k (.sub_right
      (Algebra.commute_algebraMap_right _ _) this) using 1
    simp [mul_sub]) m)
  obtain ⟨h, k⟩ := tor u b.2 fun i j l k => w_of_WEx_identity i j l (Units.ext k)
  exact (congrArg exp k).symm.trans ((exp_of_conjugated_diagonal u w).trans (congrArg (P * diagonal · * P') (funext w_of_EE_identity))) ▸ exp_ad_in_group h

end almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
