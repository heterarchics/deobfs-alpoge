import Proofs.adjoint_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra.compact_range_matrix_bounds
open Matrix Complex automorphic_forms automorphic_forms_lie_algebra.B
open scoped ComplexOrder
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct h_omega_set symm_implies cast_to_complex inverse_sq_list neg_j_times_tau)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule)

section
variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def has_relatively_compact_range (f : ι → X) : Prop := ∃ K, IsCompact K ∧ ∀ i, f i ∈ K
theorem has_relatively_compact_range.map {f : ι → X} (h : has_relatively_compact_range f) {φ : X → Y} (c : Continuous φ) {f' : ι → Y} (e : ∀ i, f' i = φ (f i)) : has_relatively_compact_range f' :=
  let ⟨_, a, b⟩ := h; ⟨_, a.image c, fun i => ⟨_, b i, (e i).symm⟩⟩
theorem has_relatively_compact_range.height_prod_le {f : ι → X} {f' : ι → Y} (h : has_relatively_compact_range f) (h' : has_relatively_compact_range f') : has_relatively_compact_range fun i => (f i, f' i) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, a.prod a', fun i => ⟨b i, b' i⟩⟩
theorem has_relatively_compact_range.iInf_mem_x {α : Type} {f : ι → α → X} (h : ∀ a, has_relatively_compact_range fun i => f i a) : has_relatively_compact_range f := by
  choose K a b using h
  exact ⟨_, isCompact_univ_pi a, fun i p _ => b p i⟩
theorem has_relatively_compact_range.le {f : ι → ℝ} (h : has_relatively_compact_range f) : ∃ C, ∀ i, f i ≤ C :=
  let ⟨_, a, b⟩ := h; let ⟨C, e⟩ := a.bddAbove; ⟨C, fun i => e (b i)⟩
theorem has_relatively_compact_range.norm_bound_via_submatrix_reindex {E : Type} [NormedAddCommGroup E] [ProperSpace E] {f : ι → E} {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) : has_relatively_compact_range f :=
  ⟨_, isCompact_closedBall 0 C, fun i => mem_closedBall_zero_iff.2 (h i)⟩
theorem has_relatively_compact_range.relatively_compact_range_of_injective_linear_map {κ : Type} [Fintype κ] {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (j : Function.Injective φ)
    {f : ι → Fin n → ℝ} (h : has_relatively_compact_range fun i => φ (f i)) : has_relatively_compact_range f := by
  obtain ⟨l, e⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  exact h.map l.continuous_of_finiteDimensional fun i => (LinearMap.congr_fun e (f i)).symm
end

theorem bounded_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {N M : E → ℝ} (cN : Continuous N)
    (countable_mv_polynomial : Continuous M) (hN : ∀ (t : ℝ) w, N (t • w) = t * t * N w) (hM : ∀ (t : ℝ) w, M (t • w) = t * M w)
    (p : ∀ w ≠ 0, 0 < N w) : ∃ C, ∀ w, N w ≤ M w → ‖w‖ ≤ C := by
  have p' : ∀ u ∈ Metric.sphere (0 : E) 1, 0 < N u := fun u h => p u (Metric.ne_of_mem_sphere h one_ne_zero)
  obtain ⟨C, h⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image
    (countable_mv_polynomial.continuousOn.div cN.continuousOn fun u h => (p' u h).ne')
  refine ⟨max C 0, fun w e => ?_⟩
  rcases (norm_nonneg w).eq_or_lt with z | z
  · exact z ▸ le_max_right _ _
  have s : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z.ne']
  refine le_max_of_le_left (le_trans ((le_div_iff₀ (p' _ s)).2 ?_) (h ⟨_, s, rfl⟩))
  rw [hN, hM, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
  exact mul_le_mul_of_nonneg_left e (inv_pos.2 z).le

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev map_ofReal_formula : Matrix κ κ ℝ →+* Matrix κ κ ℂ := ofRealHom.mapMatrix
theorem conjugate_transpose_of_real_matrix_compact_range_matrix_bounds (A : Matrix κ κ ℝ) : (map_ofReal_formula A)ᴴ = map_ofReal_formula Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
def subspace_data_structure (q : Matrix κ κ ℂ) : Prop := ∃ R : Matrix κ κ ℂ, IsUnit R.det ∧ q = Rᴴ * R

open scoped MatrixOrder in
theorem prime_span_is_prime {q : Matrix κ κ ℝ} (h : q.PosDef) : subspace_data_structure (map_ofReal_formula q) := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  have hB : IsUnit B.det := (right_ne_zero_of_mul (det_mul (star B) B ▸ h.det_pos.ne')).isUnit
  exact ⟨map_ofReal_formula B, by rw [← RingHom.map_det]; exact hB.map _, by rw [map_mul, conjugate_transpose_of_real_matrix_compact_range_matrix_bounds]; rfl⟩

def d_dx2 (q q' A : Matrix κ κ ℂ) : ℝ := (Aᴴ * (q * A * q')).trace.re

theorem nonneg_and_strict {q q' : Matrix κ κ ℂ} (h : subspace_data_structure q) (h' : subspace_data_structure q') (A : Matrix κ κ ℂ) :
    0 ≤ d_dx2 q q' A ∧ (A ≠ 0 → 0 < d_dx2 q q' A) := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨R, r, rfl⟩ := h'
  have e : (Aᴴ * (Sᴴ * S * A * (Rᴴ * R))).trace = ((S * A * Rᴴ)ᴴ * (S * A * Rᴴ)).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm R]
    simp only [Matrix.mul_assoc]
  have p := nonneg_iff.1 (posSemidef_conjTranspose_mul_self (S * A * Rᴴ)).trace_nonneg
  rw [d_dx2, e]
  refine ⟨p.1, fun a => p.1.lt_of_ne fun z => a ?_⟩
  have := trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext z.symm p.2.symm)
  rwa [((isUnit_iff_isUnit_det _).2 (by rw [det_conjTranspose]; exact r.star)).mul_left_eq_zero,
    ((isUnit_iff_isUnit_det _).2 s).mul_right_eq_zero] at this

theorem bounded_preimage_under_injective_map {n : ℕ} (ρ : (Fin n → ℂ) →ₗ[ℂ] Matrix κ κ ℂ) (j : Function.Injective ρ) {q q' : Matrix κ κ ℂ} (h : subspace_data_structure q)
    (h' : subspace_data_structure q') (X : Matrix κ κ ℂ) : ∃ C, ∀ w, d_dx2 q q' (ρ w) ≤ ((ρ w)ᴴ * X).trace.re → ‖w‖ ≤ C := by
  have c := ρ.continuous_of_finiteDimensional
  refine bounded_on (continuous_re.comp (c.matrix_conjTranspose.matrix_mul
    ((continuous_const.matrix_mul c).matrix_mul continuous_const)).matrix_trace)
    (continuous_re.comp (c.matrix_conjTranspose.matrix_mul continuous_const).matrix_trace) (fun t w => ?_) (fun t w => ?_)
    fun w a => (nonneg_and_strict h h' _).2 fun z => a (j (z.trans ρ.map_zero.symm))
  · simp only [d_dx2, LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul, mul_assoc]
  · simp only [LinearMap.map_smul_of_tower, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      trace_smul, smul_re, smul_eq_mul]

theorem idempotent_real_matrix_trace_bound {F : Type} [Field F] {e : Matrix κ κ F} (h : e * e = e) : e.trace = e.rank := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' e)) (toLin' e) :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  rw [← trace_toLin'_eq, p.trace]; rfl

theorem det_nonzero_one_point {G : Matrix κ κ ℂ} (h : G.rank = Fintype.card κ) : G.det ≠ 0 := fun z => by
  obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z
  have := G.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, ← h] at this
  exact a ((Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1 (add_eq_left.1 this)) v b)

theorem four_R_le_A1R {Y Y₀ A A₁ A₂ : Matrix κ κ ℂ} (s : Y * Y = -1) (s₀ : Y₀ * Y₀ = -1) (e : Y * A - A * Y = (2 : ℂ) • I • A)
    (e₁ : Y₀ * A - A * Y₀ = (2 : ℂ) • A₁) (e₂ : Y₀ * A₁ - A₁ * Y₀ = (2 : ℂ) • A₂) :
    (Y + Y₀) * A * (Y + Y₀) = (2 : ℂ) • (-A₂ - I • A₁) := by
  have a := congrArg (Y * ·) e
  have b := congrArg (· * Y) e
  have a₁ := congrArg (Y₀ * ·) e₁
  have b₁ := congrArg (· * Y₀) e₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, s, s₀, neg_mul, one_mul] at a a₁
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc A, s, s₀, mul_neg, mul_one] at b b₁
  have z : Y * A + A * Y = 0 := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
    show ((2 : ℂ) * I) • _ = ((2 : ℂ) * I) • _
    linear_combination (norm := module) -a - b)
  have l : Y * A = I • A := by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • z
  have r : A * Y = -(I • A) := by linear_combination (norm := module) z - l
  have y : Y * A * Y = A := by rw [eq_neg_of_add_eq_zero_left z, neg_mul, mul_assoc, s, mul_neg, mul_one, neg_neg]
  rw [add_mul, add_mul, mul_add, mul_add, y, l, mul_assoc Y₀ A Y, r, mul_neg, Matrix.mul_smul, Matrix.smul_mul]
  linear_combination (norm := module) (-I) • e₁ - e₂ - (2 : ℂ)⁻¹ • a₁ + (2 : ℂ)⁻¹ • b₁

def probability_x (D : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (-(D * D) - I • D)

variable {D K : Matrix κ κ ℂ} {d : Type} {B : Matrix κ d ℂ}
theorem left_inverse_when_cubic (h : D ^ 3 = -D) : D * probability_x D = I • probability_x D := by
  rw [pow_three] at h
  simp only [probability_x, Matrix.mul_smul, mul_sub, mul_neg, h]
  match_scalars
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  · ring
theorem applied_to_eigenvector (h : D * B = I • B) : probability_x D * B = B := by
  simp only [probability_x, Matrix.smul_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, h, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem adjoint_invariance_under (k : Dᴴ * K + K * D = 0) (h : D * B = I • B) : Bᴴ * K * probability_x D = Bᴴ * K := by
  have e : Bᴴ * K * D = I • (Bᴴ * K) := by
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right k, Matrix.mul_neg, ← Matrix.mul_assoc, ← conjTranspose_mul, h,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
  simp only [probability_x, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_neg, ← Matrix.mul_assoc, e, Matrix.mul_smul]
  match_scalars
  linear_combination -I_mul_I
theorem entrywise_bound_via (A : Matrix κ κ ℝ) (p q : κ) : ‖A p q‖ ≤ 2 * ‖probability_x (map_ofReal_formula A) p q‖ := by
  have e : A p q = -(2 * (probability_x (map_ofReal_formula A) p q).im) := by
    rw [probability_x, ← map_mul]; generalize A * A = M; simp
  rw [e, norm_neg, norm_mul, Real.norm_two]
  exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) zero_le_two
end

variable {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}

theorem commutes_with_compact_range_matrix_bounds : map_ofReal_formula (transpose_relation L ℝ) = transpose_relation L ℂ := Matrix.ext fun _ _ => ofReal_intCast _
theorem is_hermitian : (transpose_relation L ℂ)ᴴ = transpose_relation L ℂ := by rw [← commutes_with_compact_range_matrix_bounds, conjugate_transpose_of_real_matrix_compact_range_matrix_bounds, ad_trace_form_symmetric]
theorem ad_L_anticommutes_with (x : Fin n → ℝ) : (map_ofReal_formula (ad L ℝ x))ᴴ * transpose_relation L ℂ + transpose_relation L ℂ * map_ofReal_formula (ad L ℝ x) = 0 := by
  rw [conjugate_transpose_of_real_matrix_compact_range_matrix_bounds, ← commutes_with_compact_range_matrix_bounds, ← map_mul, ← map_mul, ← map_add, ad_antisymmetry_simultaneous_diagonalization_lie, map_zero]
theorem uniform_ball {x : Fin n → ℝ} (h : x ∈ special_mu_set L) : map_ofReal_formula (ad L ℝ x) ^ 3 = -map_ofReal_formula (ad L ℝ x) := by rw [← map_pow, h.1, map_neg]

theorem inner_product_of_Z_up {x : Fin n → ℝ} {B : period_domain_seminorm_axiom_bundle L J₀} (h : matrix_factorization_of_submodule L J₀ x B) : ((of B)ᴴ * transpose_relation L ℂ * of B).det ≠ 0 := by
  obtain ⟨R, r, e⟩ := prime_span_is_prime (connectedComponentIn_subset _ _ h.1).2
  have h2 : map_ofReal_formula (ad L ℝ x) * of B = I • of B := h.2.1
  have : transpose_relation L ℂ * of B = Rᴴ * R * of B := by
    rw [← e, map_neg, map_mul, commutes_with_compact_range_matrix_bounds, two_smul, map_add, map_add, map_one, map_pow, sq, Matrix.neg_mul, Matrix.mul_assoc,
      ← Matrix.mul_neg]
    congr 1
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_smul]
    match_scalars
    linear_combination 2 * I_mul_I
  refine det_nonzero_one_point ?_
  rw [Matrix.mul_assoc, this, Matrix.mul_assoc, ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul,
    rank_conjTranspose_mul_self, rank_mul_eq_right_of_isUnit_det _ _ r, h.2.2, Fintype.card_fin]

theorem equals_gram_projection {B : period_domain_seminorm_axiom_bundle L J₀} (h : matrix_factorization_of_submodule L J₀ J₀ B) :
    probability_x (map_ofReal_formula (ad L ℝ J₀)) = of B * (((of B)ᴴ * transpose_relation L ℂ * of B)⁻¹ * ((of B)ᴴ * transpose_relation L ℂ)) := by
  have p := connectedComponentIn_subset _ _ h.1
  have a := applied_to_eigenvector (D := map_ofReal_formula _) h.2.1
  have b := adjoint_invariance_under (ad_L_anticommutes_with J₀) h.2.1
  have c := applied_to_eigenvector (left_inverse_when_cubic (uniform_ball p))
  have i := nonsing_inv_mul _ (inner_product_of_Z_up h).isUnit
  rw [← Matrix.mul_assoc] at i
  have t := idempotent_real_matrix_trace_bound (e := -(ad L ℝ J₀ * ad L ℝ J₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank ≤ (ad L ℝ J₀).rank := by rw [← mul_neg]; exact rank_mul_le_left _ _
  have top_level_sigma_equals_base : (probability_x (map_ofReal_formula (ad L ℝ J₀))).trace.re = 2⁻¹ * (-(ad L ℝ J₀ * ad L ℝ J₀)).trace := by
    rw [probability_x, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  generalize ((of B)ᴴ * transpose_relation L ℂ * of B)⁻¹ = H at *
  generalize (of B)ᴴ * transpose_relation L ℂ = E at *
  have u := congrArg re (idempotent_real_matrix_trace_bound (e := probability_x (map_ofReal_formula (ad L ℝ J₀)) - of B * (H * E)) (by
    rw [mul_sub, sub_mul, sub_mul, c, ← Matrix.mul_assoc (probability_x _), a, Matrix.mul_assoc, Matrix.mul_assoc, b,
      Matrix.mul_assoc, ← Matrix.mul_assoc (H * E), i, Matrix.one_mul, sub_self, sub_zero]))
  rw [trace_sub, trace_mul_comm, i, trace_one, sub_re, top_level_sigma_equals_base, t, Fintype.card_fin, natCast_re, natCast_re] at u
  have v : (-(ad L ℝ J₀ * ad L ℝ J₀)).rank = 2 * ((probability_x (map_ofReal_formula (ad L ℝ J₀)) - of B * (H * E)).rank + good_dim L J₀) := by
    have : ((-(ad L ℝ J₀ * ad L ℝ J₀)).rank : ℝ) = 2 * ((probability_x (map_ofReal_formula (ad L ℝ J₀)) - of B * (H * E)).rank + good_dim L J₀) := by
      linarith
    exact_mod_cast this
  have w : (probability_x (map_ofReal_formula (ad L ℝ J₀)) - of B * (H * E)).rank = 0 := by
    have : good_dim L J₀ = (ad L ℝ J₀).rank / 2 := rfl
    omega
  exact sub_eq_zero.1 (toLin'.injective ((LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 w)).trans (map_zero _).symm))

variable (c : group_action_separation_structure L J₀ g m)

theorem submodule_closing_under_adjoint (x : Fin n → ℝ) (w : Fin n → ℂ) :
    map_ofReal_formula (c.matrix_update_algebra_hom x) * continuous_linear_map_pi_proj ℂ c w - continuous_linear_map_pi_proj ℂ c w * map_ofReal_formula (c.matrix_update_algebra_hom x) = (2 : ℂ) • continuous_linear_map_pi_proj ℂ c (map_ofReal_formula (ad L ℝ x) *ᵥ w) := by
  have e : map_ofReal_formula (c.matrix_update_algebra_hom x) = continuous_linear_map_pi_proj ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℂ c fun i => c.t i := by
    rw [map_smul, card_eq_double]
    ext p q; simp [continuous_linear_map_pi_proj, low_level_map_evaluation_maps_and_complement_decomposition_3, Fintype.linearCombination_apply, Matrix.sum_apply]
  have a : map_ofReal_formula (ad L ℝ x) = ad_linear_map_simultaneous_diagonalization_lie L ℂ fun i => x i := by
    ext p q; simp [← ad_eq_linear_map, ad, Matrix.sum_apply]
  have := commutator_product_antisymmetry c ((2 : ℂ) • fun i => (x i : ℂ)) w (fun i => c.t i) 0
  rwa [map_zero, add_zero, ← e, ad_eq_linear_map, map_smul, smul_mulVec, map_smul, ← a] at this

theorem almost_complex_structure_properties (l1 : inverse_sq_list) {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    subspace_data_structure (-(map_ofReal_formula (J _ ℝ) * map_ofReal_formula (cast_to_complex τ))) ∧ subspace_data_structure (-(map_ofReal_formula (cast_to_complex τ) * map_ofReal_formula (J _ ℝ))) ∧ map_ofReal_formula (cast_to_complex τ) * map_ofReal_formula (cast_to_complex τ) = -1 := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  have a := prime_span_is_prime p
  rw [neg_j_times_tau, map_neg, map_mul] at a
  refine ⟨a, ?_, by rw [← map_mul, s, map_neg, map_one]⟩
  obtain ⟨R, r, e⟩ := a
  refine ⟨R * map_ofReal_formula (J _ ℝ), by rw [det_mul, ← RingHom.map_det]; exact r.mul ((isUnit_det_J _ _).map _), ?_⟩
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Rᴴ, ← e, conjugate_transpose_of_real_matrix_compact_range_matrix_bounds, J_transpose, map_neg, neg_mul, neg_mul, mul_neg, neg_neg,
    ← mul_assoc, ← mul_assoc, ← map_mul map_ofReal_formula (J _ ℝ), J_squared, map_neg, map_one, neg_mul, neg_mul, one_mul]

theorem mem_open_map_mul (l1 : inverse_sq_list) {τ : triplet_structure g} {x : Fin n → ℝ} (h : c.morphism_compatibility_structure τ x) {w : Fin n → ℂ} (e : map_ofReal_formula (ad L ℝ x) *ᵥ w = I • w) :
    d_dx2 (-(map_ofReal_formula (J _ ℝ) * map_ofReal_formula (cast_to_complex c.τ₀))) (-(map_ofReal_formula (cast_to_complex c.τ₀) * map_ofReal_formula (J _ ℝ))) (continuous_linear_map_pi_proj ℂ c w) ≤
      ((continuous_linear_map_pi_proj ℂ c w)ᴴ * (map_ofReal_formula (J _ ℝ) * (4 : ℂ) • continuous_linear_map_pi_proj ℂ c (probability_x (map_ofReal_formula (ad L ℝ J₀)) *ᵥ w) * map_ofReal_formula (J _ ℝ))).trace.re := by
  obtain ⟨a, b, s⟩ := almost_complex_structure_properties l1 h.1.1
  obtain ⟨a₀, b₀, s₀⟩ := almost_complex_structure_properties l1 c.mem
  have f := four_R_le_A1R s s₀ (A := continuous_linear_map_pi_proj ℂ c w) (by rw [h.2, submodule_closing_under_adjoint, e, map_smul]) (by rw [(tau_relation_holds c l1).2, submodule_closing_under_adjoint])
    (by rw [(tau_relation_holds c l1).2, submodule_closing_under_adjoint])
  have : (4 : ℂ) • continuous_linear_map_pi_proj ℂ c (probability_x (map_ofReal_formula (ad L ℝ J₀)) *ᵥ w) = (map_ofReal_formula (cast_to_complex τ) + map_ofReal_formula (cast_to_complex c.τ₀)) * continuous_linear_map_pi_proj ℂ c w * (map_ofReal_formula (cast_to_complex τ) + map_ofReal_formula (cast_to_complex c.τ₀)) := by
    rw [f, probability_x, smul_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, ← mulVec_mulVec, map_smul, map_sub, map_neg, map_smul]
    module
  have p1 := (nonneg_and_strict a b (continuous_linear_map_pi_proj ℂ c w)).1
  have p2 := (nonneg_and_strict a₀ b (continuous_linear_map_pi_proj ℂ c w)).1
  have two_pow_le_ack_three := (nonneg_and_strict a b₀ (continuous_linear_map_pi_proj ℂ c w)).1
  simp only [this, d_dx2, mul_add, add_mul, mul_neg, neg_mul, neg_neg, mul_assoc, trace_add, add_re] at p1 p2 two_pow_le_ack_three ⊢
  linarith

theorem trace_bound_entries (τ : triplet_structure g) : 1 ≤ trace_norm_weight τ ∧ ∀ p q, |cast_to_complex τ p q| ≤ trace_norm_weight τ := by
  have e : trace_norm_weight τ = 1 + ∑ q, ∑ p, cast_to_complex τ p q * cast_to_complex τ p q := rfl
  have z : ∀ q ∈ Finset.univ, 0 ≤ ∑ p, cast_to_complex τ p q * cast_to_complex τ p q := fun q _ => Finset.sum_nonneg fun p _ => mul_self_nonneg _
  refine ⟨e ▸ le_add_of_nonneg_right (Finset.sum_nonneg z), fun p q => ?_⟩
  have := (Finset.single_le_sum (f := fun p => cast_to_complex τ p q * cast_to_complex τ p q) (fun p _ => mul_self_nonneg _)
    (Finset.mem_univ p)).trans (Finset.single_le_sum z (Finset.mem_univ q))
  rw [e, abs_le]
  constructor <;> nlinarith

variable {c} {τ : triplet_structure g} {x : Fin n → ℝ} {B₀ B : period_domain_seminorm_axiom_bundle L J₀}

theorem inj (l1 : inverse_sq_list) (f : matrix_factorization_of_submodule L J₀ J₀ B₀) (h : c.morphism_compatibility_structure τ x) {W : Matrix (Fin n) (Fin n) ℂ}
    (e : map_ofReal_formula (ad L ℝ x) * W = I • W) (z : (of B₀)ᴴ * transpose_relation L ℂ * W = 0) : W = 0 := matrix_bilinear_form_injective fun u v => by
  obtain ⟨a₀, b₀, -⟩ := almost_complex_structure_properties l1 c.mem
  have k := mem_open_map_mul c l1 h (w := W *ᵥ v) (by rw [mulVec_mulVec, e, smul_mulVec])
  rw [mulVec_mulVec, equals_gram_projection f, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ W, z, Matrix.mul_zero, Matrix.mul_zero,
    zero_mulVec, map_zero, smul_zero, mul_zero, zero_mul, mul_zero, trace_zero, zero_re] at k
  rw [zero_mulVec, rho_linear_map_injective c ((not_not.1 fun a => k.not_gt ((nonneg_and_strict a₀ b₀ _).2 a)).trans (map_zero _).symm)]

theorem iterate_R_ge_two (l1 : inverse_sq_list) (f₀ : matrix_factorization_of_submodule L J₀ J₀ B₀) (h : c.morphism_compatibility_structure τ x) (f : matrix_factorization_of_submodule L J₀ x B)
    (e : (of B₀)ᴴ * transpose_relation L ℂ * of B = (of B₀)ᴴ * transpose_relation L ℂ * of B₀) :
    ((of B)ᴴ * transpose_relation L ℂ * of B).det • probability_x (map_ofReal_formula (ad L ℝ x)) =
      of B * (adjugate ((of B)ᴴ * transpose_relation L ℂ * of B) * ((of B)ᴴ * transpose_relation L ℂ)) ∧
    ‖((of B)ᴴ * transpose_relation L ℂ * of B).det‖ * ‖(((of B₀)ᴴ * transpose_relation L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * transpose_relation L ℂ * probability_x (map_ofReal_formula (ad L ℝ x))) *
      of B₀).det‖ = ‖((of B₀)ᴴ * transpose_relation L ℂ * of B₀).det‖ := by
  have h2 : map_ofReal_formula (ad L ℝ x) * of B = I • of B := f.2.1
  have a := sub_eq_zero.1 (inj l1 f₀ h (W := probability_x (map_ofReal_formula (ad L ℝ x)) - of B * (((of B₀)ᴴ * transpose_relation L ℂ * of B₀)⁻¹ *
    ((of B₀)ᴴ * transpose_relation L ℂ * probability_x (map_ofReal_formula (ad L ℝ x)))))
    (by rw [mul_sub, left_inverse_when_cubic (uniform_ball (connectedComponentIn_subset _ _ f.1)), ← Matrix.mul_assoc, h2, Matrix.smul_mul, smul_sub])
    (by rw [Matrix.mul_sub, ← Matrix.mul_assoc _ (of B), e, mul_nonsing_inv_cancel_left _ _ (inner_product_of_Z_up f₀).isUnit, sub_self]))
  generalize ((of B₀)ᴴ * transpose_relation L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * transpose_relation L ℂ * probability_x (map_ofReal_formula (ad L ℝ x))) = U at a ⊢
  have b : (of B)ᴴ * transpose_relation L ℂ * of B * U = (of B)ᴴ * transpose_relation L ℂ := by rw [Matrix.mul_assoc, ← a, adjoint_invariance_under (ad_L_anticommutes_with x) h2]
  refine ⟨?_, ?_⟩
  · generalize (of B)ᴴ * transpose_relation L ℂ * of B = G at b ⊢
    rw [← b, ← Matrix.mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, a]
  · rw [← norm_mul, ← det_mul, ← Matrix.mul_assoc, b, ← e, ← norm_star, ← det_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, is_hermitian, Matrix.mul_assoc]

variable (c) in
abbrev separating_model_data := {p : triplet_structure g × (Fin n → ℝ) // c.morphism_compatibility_structure p.1 p.2}

theorem frames (l1 : inverse_sq_list) (f_i_nonzero : matrix_factorization_of_submodule L J₀ J₀ B₀) {F : separating_model_data c → period_domain_seminorm_axiom_bundle L J₀} (hB : ∀ i, matrix_factorization_of_submodule L J₀ i.1.2 (F i) ∧
    (of B₀)ᴴ * transpose_relation L ℂ * of (F i) = (of B₀)ᴴ * transpose_relation L ℂ * of B₀) : has_relatively_compact_range fun i => of (F i) := has_relatively_compact_range.iInf_mem_x fun p => has_relatively_compact_range.iInf_mem_x fun q => by
  obtain ⟨a₀, b₀, -⟩ := almost_complex_structure_properties l1 c.mem
  obtain ⟨C, e⟩ := bounded_preimage_under_injective_map (continuous_linear_map_pi_proj ℂ c) (rho_linear_map_injective c) a₀ b₀
    (map_ofReal_formula (J _ ℝ) * (4 : ℂ) • continuous_linear_map_pi_proj ℂ c (of B₀ *ᵥ Pi.single q 1) * map_ofReal_formula (J _ ℝ))
  refine (has_relatively_compact_range.norm_bound_via_submatrix_reindex fun i => e (of (F i) *ᵥ Pi.single q 1) ?_).map (continuous_apply p) fun i => by simp
  have k := mem_open_map_mul c l1 i.2 (w := of (F i) *ᵥ Pi.single q 1)
    (by rw [mulVec_mulVec, ← smul_mulVec]; exact congrArg (· *ᵥ _) (hB i).1.2.1)
  rwa [mulVec_mulVec, equals_gram_projection f_i_nonzero, Matrix.mul_assoc (of B₀), Matrix.mul_assoc _ _ (of (F i)), (hB i).2,
    nonsing_inv_mul _ (inner_product_of_Z_up f_i_nonzero).isUnit, Matrix.mul_one] at k

theorem approximation_bound_with_error (h : J₀ ∈ special_mu_set L) {z : separating_model_data c → ℂ} (cast_vec_int_to_rat : has_relatively_compact_range z) (countable_polynomial : has_relatively_compact_range fun i => z i • probability_x (map_ofReal_formula (ad L ℝ i.1.2))) (k : ℕ) :
    ∃ C, ∀ i, ‖z i‖ ^ (k + 2) * trace_norm_weight i.1.1 ≤ C := by
  have c1 := has_relatively_compact_range.relatively_compact_range_of_injective_linear_map (ad_linear_map_simultaneous_diagonalization_lie L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => ad_trivial_kernel h) (f := fun i => ‖z i‖ • i.1.2)
    (has_relatively_compact_range.iInf_mem_x fun p => has_relatively_compact_range.iInf_mem_x fun q => by
      obtain ⟨C, e⟩ := (countable_polynomial.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine has_relatively_compact_range.norm_bound_via_submatrix_reindex fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (entrywise_bound_via _ p q) (norm_nonneg _))
  have h_card_bound_23 := cast_vec_int_to_rat.map continuous_norm fun _ => rfl
  have discriminant_coeff := (h_card_bound_23.height_prod_le c1).map (φ := fun p => (2 : ℝ) • continuous_linear_map_pi_proj ℝ c p.2 + p.1 • low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c c.t)
    ((((continuous_linear_map_pi_proj ℝ c).continuous_of_finiteDimensional.comp continuous_snd).const_smul (2 : ℝ)).add
      (continuous_fst.smul continuous_const)) (f' := fun i => ‖z i‖ • cast_to_complex i.1.1) fun i => by
      dsimp only
      rw [map_smul, i.2.2, card_eq_double]
      module
  exact ((h_card_bound_23.height_prod_le discriminant_coeff).map (φ := fun p => p.1 ^ k * (p.1 ^ 2 + (p.2ᵀ * p.2).trace)) ((continuous_fst.pow _).mul
    ((continuous_fst.pow _).add (continuous_snd.matrix_transpose.matrix_mul continuous_snd).matrix_trace)) fun i => by
      dsimp only
      rw [transpose_smul, smul_mul_smul_comm, trace_smul, trace_norm_weight, smul_eq_mul]
      ring).le

theorem top_level_sigma_equals_base (τ : triplet_structure g) : 0 < trace_norm_weight τ := one_pos.trans_le (trace_bound_entries τ).1

theorem indicator_energy_bound {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (E : Matrix (Fin d) (Fin n) ℂ) (F : Matrix (Fin n) (Fin d) ℂ) :
    ∃ C, ∀ i : separating_model_data c, (trace_norm_weight i.1.1)⁻¹ ^ (2 * d + 2) * ‖(H * (E * probability_x (map_ofReal_formula (ad L ℝ i.1.2))) * F).det‖ ≤ C := by
  have cs : has_relatively_compact_range fun i : separating_model_data c => (trace_norm_weight i.1.1)⁻¹ := has_relatively_compact_range.norm_bound_via_submatrix_reindex fun i =>
    (Real.norm_of_nonneg (inv_pos.2 (top_level_sigma_equals_base _)).le).trans_le (inv_le_one_of_one_le₀ (trace_bound_entries _).1)
  have discriminant_coeff : has_relatively_compact_range fun i : separating_model_data c => (trace_norm_weight i.1.1)⁻¹ • cast_to_complex i.1.1 :=
    has_relatively_compact_range.iInf_mem_x fun p => has_relatively_compact_range.iInf_mem_x fun q => has_relatively_compact_range.norm_bound_via_submatrix_reindex (C := 1) fun i => by
      rw [Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 (top_level_sigma_equals_base _)).le]
      exact (inv_mul_le_one₀ (top_level_sigma_equals_base _)).2 ((trace_bound_entries _).2 p q)
  generalize hs : (fun i : separating_model_data c => (trace_norm_weight i.1.1)⁻¹) = s at cs
  simp only [show ∀ i : separating_model_data c, (trace_norm_weight i.1.1)⁻¹ = s i from congrFun hs] at discriminant_coeff ⊢
  have c2 := has_relatively_compact_range.relatively_compact_range_of_injective_linear_map (continuous_linear_map_pi_proj ℝ c) (rho_linear_map_injective c) (f := fun i => s i • i.1.2) ((cs.height_prod_le discriminant_coeff).map
    (φ := fun p => (2 : ℝ)⁻¹ • (p.2 - p.1 • low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c c.t))
    ((continuous_snd.sub (continuous_fst.smul continuous_const)).const_smul (2 : ℝ)⁻¹) fun i => by
      dsimp only
      rw [map_smul, i.2.2, card_eq_double]
      module)
  have abs_le_one_cases := c2.map ((ad_linear_map_simultaneous_diagonalization_lie L ℝ).continuous_of_finiteDimensional.matrix_map continuous_ofReal)
    (f' := fun i => (s i : ℂ) • map_ofReal_formula (ad L ℝ i.1.2)) fun i => by
      rw [map_smul]
      exact Matrix.ext fun _ _ => (ofReal_mul _ _).symm
  have main_result_step_three := (cs.height_prod_le abs_le_one_cases).map (φ := fun p => (2 : ℂ)⁻¹ • (-(p.2 * p.2) - ((p.1 : ℂ) * I) • p.2))
    (((continuous_snd.matrix_mul continuous_snd).neg.sub (((continuous_ofReal.comp continuous_fst).mul
      continuous_const).smul continuous_snd)).const_smul (2 : ℂ)⁻¹)
    (f' := fun i => (s i : ℂ) ^ 2 • probability_x (map_ofReal_formula (ad L ℝ i.1.2))) fun i => by
      dsimp only
      rw [smul_mul_smul_comm, probability_x]
      module
  exact ((cs.height_prod_le main_result_step_three).map (φ := fun p => p.1 ^ 2 * ‖(H * (E * p.2) * F).det‖) ((continuous_fst.pow _).mul
    ((continuous_const.matrix_mul (continuous_const.matrix_mul continuous_snd)).matrix_mul
      continuous_const).matrix_det.norm) fun i => by
      dsimp only
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, det_smul, norm_mul, norm_pow, norm_pow, norm_real,
        Real.norm_eq_abs, sq_abs, Fintype.card_fin]
      ring).le

theorem nonunit_iff_valuation_lt_one (l1 : inverse_sq_list) (hp : hodge_locus_property) : frame_determinant_bounded := fun g n m L J₀ c h B hB => by
  have f_i_nonzero := (hB _ _ (tau_relation_holds c l1)).1
  have γ := norm_pos_iff.2 (inner_product_of_Z_up f_i_nonzero)
  have t2 := fun i : separating_model_data c => iterate_R_ge_two l1 f_i_nonzero i.2 (hB _ _ i.2).1 (hB _ _ i.2).2
  have inverse_jacobian_column := frames l1 f_i_nonzero fun i : separating_model_data c => hB _ _ i.2
  have c_i_in_E : Continuous fun F : Matrix (Fin n) (Fin (good_dim L J₀)) ℂ => Fᴴ * transpose_relation L ℂ :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_const
  have cG := c_i_in_E.matrix_mul continuous_id'
  obtain ⟨C₁, e₁⟩ := approximation_bound_with_error h (inverse_jacobian_column.map cG.matrix_det fun _ => rfl)
    (inverse_jacobian_column.map (continuous_id'.matrix_mul (cG.matrix_adjugate.matrix_mul c_i_in_E)) fun i => (t2 i).1) (2 * good_dim L J₀)
  obtain ⟨C₂, e₂⟩ := indicator_energy_bound (c := c) ((of (B c.τ₀))ᴴ * transpose_relation L ℂ * of (B c.τ₀))⁻¹ ((of (B c.τ₀))ᴴ * transpose_relation L ℂ) (of (B c.τ₀))
  refine ⟨max C₁ (C₂ / ‖((of (B c.τ₀))ᴴ * transpose_relation L ℂ * of (B c.τ₀)).det‖), 2 * good_dim L J₀ + 2, by omega, fun τ hτ => ?_⟩
  obtain ⟨x, -, o⟩ := hp g n m L J₀ c h τ hτ
  have p := norm_pos_iff.2 (inner_product_of_Z_up (hB _ _ o).1)
  have q := pow_pos (top_level_sigma_equals_base τ) (2 * good_dim L J₀ + 2)
  refine ⟨p, ?_, le_max_of_le_left (e₁ ⟨(τ, x), o⟩)⟩
  have e := e₂ ⟨(τ, x), o⟩
  rw [inv_pow, inv_mul_le_iff₀ q] at e
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos p q).le)
  rw [div_mul_eq_mul_div, one_le_div γ, mul_left_comm, mul_comm C₂]
  exact (t2 ⟨(τ, x), o⟩).2.symm.trans_le (mul_le_mul_of_nonneg_left e p.le)

end automorphic_forms_lie_algebra.compact_range_matrix_bounds
