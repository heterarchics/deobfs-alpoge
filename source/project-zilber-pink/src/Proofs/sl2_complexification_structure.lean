import Proofs.galois_ring_automorphism
import Proofs.exp_conjugation_automorphism
import Proofs.adjugate_matrix_idempotent
import Proofs.cayley_diagonalization_lie

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex Filter Topology
open NormedSpace (exp)
variable {n r : ℕ} {L : structure_alt_jac n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

open scoped Matrix.Norms.Operator in
theorem exp_eigenvector_central_idempotent_decomposition {M : sq_matrix n ℝ} {v : vec_2 n ℝ} {a : ℝ} (h : M *ᵥ v = a • v) : exp M *ᵥ v = Real.exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Real.exp_eq_exp_ℝ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

theorem le_one_of_le_enum {y u k w : vec_2 n ℝ} {c μ : ℝ} (h : y ∈ special_mu_set L) (a1 : ad L ℝ y *ᵥ k = 0) (a2 : ad L ℝ u *ᵥ k = w)
    (a3 : ad L ℝ u *ᵥ w = (4 * c) • k) (a_le_t_minus_invR_times_J_with_Q : ad L ℝ u *ᵥ y = μ • w) (ackermann_bound_by_A : ad L ℝ y *ᵥ ad L ℝ y *ᵥ w = -w) (kappa_injective : k ≠ 0)
    (c0 : c ≠ 0) : 0 < c ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * c * q ^ 2 = 1 → y + μ • ((p - 1) • k + q • w) ∈ affine_set L y := by
  have c1 : 0 < c := by
    have bound_iterated := (posDef_simultaneous_diagonalization_lie h).dotProduct_mulVec_pos kappa_injective
    have k_leq_R_bound := (posDef_simultaneous_diagonalization_lie h).posSemidef.dotProduct_mulVec_nonneg w
    have card_le_two_pow_T := ad_skew_orthogonality (L := L) u k w
    rw [star_trivial, almost_complex_lattice_automorphic.L.neg_j_times_tau, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at bound_iterated k_leq_R_bound
    rw [show left_mult_conjugation L y *ᵥ w = -w from anti_commutation_iff.2 ackermann_bound_by_A, mulVec_neg, dotProduct_neg, neg_neg] at k_leq_R_bound
    rw [left_mult_conjugation, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, one_mulVec] at bound_iterated
    rw [a2, a3, mulVec_smul, dotProduct_smul, smul_eq_mul] at card_le_two_pow_T
    exact c0.symm.lt_of_le (by_contra fun z => by nlinarith [not_le.1 z])
  refine ⟨c1, fun p q p0 e => ?_⟩
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, a ≠ 0 ∧ 4 * c = a * a :=
    ⟨_, (Real.sqrt_pos.2 (by positivity)).ne', (Real.mul_self_sqrt (by positivity)).symm⟩
  rw [ha] at a3 e
  have ρ : 0 < p + a * q := by_contra fun z => by nlinarith [not_lt.1 z]
  have d := exp_ad_preserves_set ((Real.log (p + a * q) / a) • u) (mem_connectedComponentIn h : y ∈ affine_set L y)
  have f : ∀ (b : ℝ) v, ad L ℝ u *ᵥ v = (b * a) • v →
      exp (ad L ℝ ((Real.log (p + a * q) / a) • u)) *ᵥ v = Real.exp (b * Real.log (p + a * q)) • v := fun b v s =>
    exp_eigenvector_central_idempotent_decomposition (by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, s, smul_smul]; congr 1; field_simp)
  have f_i_nonzero := f 0 (y - μ • k) (by rw [mulVec_sub, mulVec_smul, a2, a_le_t_minus_invR_times_J_with_Q]; simp)
  have f1 := f 1 (a • k + w) (by rw [mulVec_add, mulVec_smul, a2, a3]; module)
  have f2 := f (-1) (a • k - w) (by rw [mulVec_sub, mulVec_smul, a2, a3]; module)
  rw [zero_mul, Real.exp_zero, mulVec_sub, mulVec_smul] at f_i_nonzero
  rw [one_mul, Real.exp_log ρ, mulVec_add, mulVec_smul] at f1
  rw [neg_one_mul, Real.exp_neg, Real.exp_log ρ, mulVec_sub, mulVec_smul,
    inv_eq_of_mul_eq_one_right (show (p + a * q) * (p - a * q) = 1 by linear_combination e)] at f2
  convert d using 1
  refine smul_right_injective _ a0 ?_
  beta_reduce
  linear_combination (norm := module) -(a • f_i_nonzero) - (μ / 2) • f1 - (μ / 2) • f2

theorem complexification_additive (x y : vec_2 n ℝ) : unit_conjugate (x + y) = unit_conjugate x + unit_conjugate y := funext fun _ => ofReal_add _ _
theorem embedding_is_odd (x : vec_2 n ℝ) : unit_conjugate (-x) = -unit_conjugate x := funext fun _ => ofReal_neg _
theorem complexification_scalar_compat (a : ℝ) (x : vec_2 n ℝ) : unit_conjugate (a • x) = (a : ℂ) • unit_conjugate x := funext fun _ => ofReal_mul _ _
theorem mixed_sub {y : vec_2 n ℝ} {e f h : vec_2 n ℂ} {c : ℝ} {μ : ℤ} (hy : y ∈ special_mu_set L) (eval_shifted : B L e f = h) (he : B L h e = (2 : ℂ) • e)
    (hf : B L h f = -(2 : ℂ) • f) (property_embedding_monotone_in_R : S matrix_conjugate e = (c : ℂ) • f) (sh : S matrix_conjugate h = -h) (ye : B L (unit_conjugate y) e = (I * μ) • e)
    (height_bound_from_derivations_weight_support_and_adic_conditions : B L (unit_conjugate y) f = -(I * μ) • f) (h0 : h ≠ 0) (c0 : c ≠ 0) (m0 : μ ≠ 0) : (μ : ℂ) ^ 2 = 1 ∧ 0 < c ∧ ∀ p q : ℝ, 0 < p →
      p ^ 2 - 4 * c * q ^ 2 = 1 → ∃ y' ∈ affine_set L y, unit_conjugate y' = unit_conjugate y + (μ * I / 2) • ((p - 1 : ℂ) • h - (2 * q : ℂ) • (e - (c : ℂ) • f)) := by
  have sf : S matrix_conjugate ((c : ℂ) • f) = e := by rw [← property_embedding_monotone_in_R, s_conj_involution]
  have m1 : (μ : ℂ) ^ 2 = 1 := by
    have := congrArg (· *ᵥ e) (ad_left_cubed_is_neg_self hy)
    simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ← b_eq_ad_mul_vec, ye, map_smul, smul_smul, ← neg_smul] at this
    have := smul_left_injective ℂ (fun z : e = 0 => h0 (by rw [← eval_shifted, z]; simp)) this
    exact mul_left_cancel₀ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0)) (by linear_combination -this + I * μ ^ 3 * I_sq)
  obtain ⟨u, hu⟩ := exp_action_on_X (x := e + (c : ℂ) • f) (by rw [map_add, property_embedding_monotone_in_R, sf, add_comm])
  obtain ⟨k, hk⟩ := exp_action_on_X (x := I • h) (by rw [s_smul_compat, sh, star_aut_is_star]; simp)
  obtain ⟨w, hw⟩ := exp_action_on_X (x := (-2 * I) • (e - (c : ℂ) • f)) (by rw [s_smul_compat, map_sub, property_embedding_monotone_in_R, sf, star_aut_is_star]; simp; module)
  have algebraic_extension_formally_etale : B L f e = -h := by rw [b_antisymmetric, eval_shifted]
  have paired_weight_bracket_h_e_o := (b_antisymmetric e h).trans (congrArg _ he)
  have paired_weight_bracket_h_e_op_o := (b_antisymmetric f h).trans (congrArg _ hf)
  have eval_mv_poly_map := (b_antisymmetric e _).trans (congrArg _ ye)
  have successor_x := (b_antisymmetric f _).trans (congrArg _ height_bound_from_derivations_weight_support_and_adic_conditions)
  have yh : B L (unit_conjugate y) h = 0 := by rw [← eval_shifted, b_jacobi_identity, ye, height_bound_from_derivations_weight_support_and_adic_conditions]; simp
  have := le_one_of_le_enum (u := u) (k := k) (w := w) (c := c) (μ := μ / 2) hy (real_embed_injective ?_) (real_embed_injective ?_) (real_embed_injective ?_) (real_embed_injective ?_) (real_embed_injective ?_)
    (fun z => smul_ne_zero I_ne_zero h0 (by rw [← hk, z]; rfl)) c0
  · refine ⟨m1, this.1, fun p q a b => ⟨_, this.2 p q a b, ?_⟩⟩
    simp only [complexification_additive, complexification_scalar_compat, hk, hw]
    push_cast; module
  all_goals simp only [real_embed_preserves_ad, complexification_scalar_compat, embedding_is_odd, hu, hk, hw, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, eval_shifted, algebraic_extension_formally_etale,
    paired_weight_bracket_h_e_o, paired_weight_bracket_h_e_op_o, eval_mv_poly_map, successor_x, ye, height_bound_from_derivations_weight_support_and_adic_conditions, yh, b_self_zero]
  · rw [smul_zero]; rfl
  · module
  · push_cast; module
  · push_cast; module
  · have : (I * μ) ^ 2 = -1 := by rw [mul_pow, m1, I_sq, mul_one]
    linear_combination (norm := module) this • ((-2 * I) • (e - (c : ℂ) • f))

variable (L) in
def X (w : vec_2 n ℂ) : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ := LinearMap.id + B L w + (2 : ℂ)⁻¹ • B L w ∘ₗ B L w
variable (L) in
def nilpotent_triple (w : vec_2 n ℂ) : Prop := ∀ v, B L w (B L w (B L w v)) = 0
section
variable {w z v : vec_2 n ℂ}
theorem X_apply_formula (w v : vec_2 n ℂ) : X L w v = v + B L w v + (2 : ℂ)⁻¹ • B L w (B L w v) := rfl
theorem X_preserves_bracket_under_nilpotency (N : nilpotent_triple L w) (u v : vec_2 n ℂ) : X L w (B L u v) = B L (X L w u) (X L w v) := by
  have d := b_jacobi_identity (L := L) w
  simp only [X_apply_formula]
  unfold nilpotent_triple at N
  generalize B L w = D at *
  have a := N (B L u v)
  simp only [d, map_add] at a
  simp only [N, map_zero, LinearMap.zero_apply] at a
  have b := congrArg D a
  simp only [d, map_add, N, map_zero, LinearMap.zero_apply] at b
  simp only [d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) -((6 : ℂ)⁻¹ • a) - (24 : ℂ)⁻¹ • b
theorem X_neg_inverse (N : nilpotent_triple L w) (v : vec_2 n ℂ) : X L w (X L (-w) v) = v := by
  simp only [X_apply_formula, map_add, map_neg, map_smul, LinearMap.neg_apply, N v, N (B L w v), map_zero]
  module
theorem S_commutes_with_X (σ : fixed_weight_structure) (w v : vec_2 n ℂ) : S σ (X L w v) = X L (S σ w) (S σ v) := by
  simp only [X_apply_formula, map_add, s_smul_compat, s_preserves_b, map_inv₀, map_ofNat]
theorem B_commutes_with_X_when_orthogonal (h : B L z w = 0) (v : vec_2 n ℂ) : B L z (X L w v) = X L w (B L z v) := by
  have : ∀ v, B L z (B L w v) = B L w (B L z v) := fun v => by rw [b_jacobi_identity, h]; simp
  simp only [X_apply_formula, map_add, map_smul, this]
theorem col_elem_in_span {W : Submodule ℂ (vec_2 n ℂ)} (s : Lie.Sub L W) (a : w ∈ W) (b : v ∈ W) : X L w v ∈ W :=
  add_mem (add_mem b (s _ a _ b)) (W.smul_mem _ (s _ a _ (s _ a _ b)))
theorem mem_submodule_smul (a : monotone_predicate_le E w) (b : monotone_predicate_le E v) : monotone_predicate_le E (X L w v) :=
  (b.add (a.commutator_x b)).add ((a.commutator_x (a.commutator_x b)).smul (inv_mem (ofNat_mem E 2)))
theorem nilpotent_triple.smul (N : nilpotent_triple L w) (c : ℂ) : nilpotent_triple L (c • w) := fun v => by simp only [map_smul, LinearMap.smul_apply, N v, smul_zero]
theorem nilpotent_triple.matrix_conjugate (N : nilpotent_triple L w) (σ : fixed_weight_structure) : nilpotent_triple L (S σ w) := fun v => by rw [← s_symm_inverse_left σ v, ← s_preserves_b, ← s_preserves_b, ← s_preserves_b, N, map_zero]
theorem mem_submodule_eigenvector {y : vec_2 n ℝ} (h : y ∈ special_mu_set L) (e : B L (unit_conjugate y) w = -I • w) : nilpotent_triple L w := fun v => by
  have k := adjugate_mul_smul_Leibniz (L := L) (unit_conjugate y) w
  rw [show adjoin_matrix L (unit_conjugate y) *ᵥ w = w by rw [adjoin_matrix, smul_mulVec, ← b_eq_ad_mul_vec, e, smul_smul]; simp] at k
  have c := real_vector_in_range h
  unfold triple_nesting_nilpotent at c
  have := (indicator_energy_bound (H := -adjoin_matrix L (unit_conjugate y)) (W := ad L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec, mulVec_mulVec, ← pow_three', this, zero_mulVec]
end

section
variable {e f h v : vec_2 n ℂ} {c x l : ℂ} (eval_shifted : B L e f = h) (hf : B L h f = -(2 : ℂ) • f) (hl : l * (1 - c * x ^ 2) = 1)
include eval_shifted hf hl
theorem cross_product_proportionality (N : nilpotent_triple L f) {m : ℂ} (ev : B L e v = 0) (boolean_component_weight : B L h v = m • v) :
    ∃ t : ℂ, X L (x • e) (X L ((x * l * c) • f) v) = t • X L ((c * x) • f) (X L ((x * l) • e) v) := by
  have w : ∀ (a : ℂ) u, B L h u = a • u → B L h (B L f u) = (a - 2) • B L f u := fun a u k => by
    rw [b_jacobi_identity, hf, k, map_smul, map_smul, LinearMap.smul_apply]; module
  have s1 : B L e (B L f v) = m • v := by rw [b_jacobi_identity, eval_shifted, boolean_component_weight, ev, map_zero, add_zero]
  have s2 : B L e (B L f (B L f v)) = (2 * m - 2) • B L f v := by rw [b_jacobi_identity, eval_shifted, w _ _ boolean_component_weight, s1, map_smul]; module
  have cancellation_mod_three : (3 * (m - 2)) • B L f (B L f v) = 0 := by
    rw [← map_zero (B L e), ← N v, b_jacobi_identity e, eval_shifted, w _ _ (w _ _ boolean_component_weight), s2, map_smul]; module
  simp only [X_apply_formula, map_add, map_smul, LinearMap.smul_apply, ev, s1, s2, map_zero, smul_zero, add_zero]
  by_cases a : m = 2
  · exact ⟨l ^ 2, by subst a; match_scalars <;> grind⟩
  have total_scale := (smul_eq_zero.1 cancellation_mod_three).resolve_left (mul_ne_zero three_ne_zero (sub_ne_zero.2 a))
  rw [total_scale, map_zero] at s2
  by_cases b : m = 1
  · exact ⟨l, by subst b; rw [total_scale]; match_scalars <;> grind⟩
  have integer_matrix_one := (smul_eq_zero.1 s2.symm).resolve_left fun k => b (by linear_combination k / 2)
  rw [integer_matrix_one, map_zero] at s1
  exact ⟨1, by simp only [integer_matrix_one, ← s1, map_zero, smul_zero, add_zero, one_smul]⟩
theorem graded_eigenvector_fixed (he : B L h e = (2 : ℂ) • e) :
    X L (x • e) (X L ((x * l * c) • f) f) = (1 - c * x ^ 2) ^ 2 • X L ((c * x) • f) (X L ((x * l) • e) f) ∧
    X L ((c * x) • f) (X L ((x * l) • e) h) = (2 * l - 1) • h - (2 * (x * l)) • (e - c • f) := by
  have algebraic_extension_formally_etale : B L f e = -h := by rw [b_antisymmetric, eval_shifted]
  have paired_weight_bracket_h_e_o := (b_antisymmetric e h).trans (congrArg _ he)
  have paired_weight_bracket_h_e_op_o := (b_antisymmetric f h).trans (congrArg _ hf)
  simp only [X_apply_formula, map_add, map_neg, map_smul, LinearMap.smul_apply, eval_shifted, algebraic_extension_formally_etale, paired_weight_bracket_h_e_o, paired_weight_bracket_h_e_op_o, b_self_zero, map_zero, smul_zero, add_zero, neg_zero]
  constructor <;> match_scalars <;> grind
end

theorem exists_rational_near {t : ℝ} {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 t, p x) : ∃ q : ℚ, (q : ℝ) ≠ t ∧ p q := by
  obtain ⟨a, b, ⟨c, d⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := exists_rat_btwn d
  exact ⟨q, q_bracket_bound.ne', e ⟨c.trans q_bracket_bound, pm_identity⟩⟩
theorem norm_bound_via_real_span {ι : Type} (T : Finset ι) (t κ : ι → ℝ) {t₀ infinite_place_coefficient_data : ℝ} (k : 0 < infinite_place_coefficient_data) : ∃ s q : ℚ, 1 < infinite_place_coefficient_data * (s / (t₀ - q)) ^ 2 ∧
    ∀ σ ∈ T, t σ ≠ t₀ → |κ σ * (s / (t σ - q)) ^ 2| < 1 := by
  obtain ⟨s, s0, hs⟩ := exists_rational_near (t := 0) (p := fun s => ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - t₀) ^ 2)
    ((eventually_all_finset T).2 fun σ _ => eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt (by fun_prop)
      continuousAt_const (by simpa using sq_pos_of_ne_zero (sub_ne_zero.2 d)))
  have a : ∀ᶠ q in 𝓝 t₀, (t₀ - q) ^ 2 < infinite_place_coefficient_data * s ^ 2 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    (by simpa using mul_pos k (sq_pos_of_ne_zero s0))
  have b : ∀ᶠ q in 𝓝 t₀, ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - q) ^ 2 := (eventually_all_finset T).2 fun σ m =>
    eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (hs σ m d)
  obtain ⟨q, q0, h1, h2⟩ := exists_rational_near (a.and b)
  refine ⟨s, q, ?_, fun σ m d => ?_⟩
  · rwa [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero (sub_ne_zero.2 q0.symm))]
  · rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) (h2 σ m d))).2 (h2 σ m d)

end almost_complex_lattice_automorphic.LT.A
