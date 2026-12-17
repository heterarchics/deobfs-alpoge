import Proofs.matrix_submodule_closure

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem zero_from_trace_condition {Q P x : Matrix ι ι ℝ} (hQ : Q.PosDef) (hP : P.PosDef) (hx : x ≠ 0) : 0 < (xᵀ * Q * x * P).trace := by
  have := (hP.transpose.kronecker hQ).dotProduct_mulVec_pos (x := x.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc] at this

omit [DecidableEq ι] in
theorem map_f_commutes_with_scalar_mult (f : ℝ →ₗ[ℚ] ℚ) (Y : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) :
    (Y * map_to_real_x x).map f = Y.map f * x ∧ (map_to_real_x x * Y).map f = x * Y.map f := by
  have : ∀ (q : ℚ) r, f (q * r) = q * f r := fun q r => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  constructor <;> ext i j <;> simp only [mul_apply, map_apply, map_to_real_x, map_sum, mul_comm (Y _ _), this, mul_comm (f _)]

theorem mem_closure_iff_map_f_in_submodule (U : Submodule ℚ (Matrix ι ι ℚ)) (Y : Matrix ι ι ℝ) :
    Y ∈ real_span_of_rat_set (U : Set (Matrix ι ι ℚ)) ↔ ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f ∈ U := by
  have e : ∀ (f : ℝ →ₗ[ℚ] ℚ) B, f (map_to_real_x B * Y).trace = (B * Y.map f).trace := fun f B => by
    rw [← (map_f_commutes_with_scalar_mult f Y B).2]
    simp [Matrix.trace]
  rw [real_matrix_orthogonality_char]
  exact ⟨fun h f => (closure_of_submodule_is_idempotent U).le fun B hB => by rw [trace_mul_comm, ← e, h B hB, map_zero],
    fun h B hB => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => (e f B).trans (hB _ (h f))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_map_f_eq {Y Z : Matrix ι ι ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f = Z.map f) : Y = Z :=
  Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f =>
    (map_sub f _ _).trans (sub_eq_zero.2 (congrFun (congrFun (h f) i) j)))

theorem closure_of_subalgebra_closed_under_mul (C : Subalgebra ℚ (Matrix ι ι ℚ)) {Y Z : Matrix ι ι ℝ} (hY : Y ∈ real_span_of_rat_set (C : Set (Matrix ι ι ℚ)))
    (one_point_weighted_sum_probabilistic_independence_bounds : Z ∈ real_span_of_rat_set (C : Set (Matrix ι ι ℚ))) : Y * Z ∈ real_span_of_rat_set (C : Set (Matrix ι ι ℚ)) := by
  have := Submodule.mul_mem_mul hY one_point_weighted_sum_probabilistic_independence_bounds
  rw [real_span_of_rat_set, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, C.mul_mem ha hb, rat_det_mul a b⟩

theorem hermitian_complex_structure.four_point_cayley_matrix {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : hermitian_complex_structure E J) :
    Jᵀ * map_to_real_x (map_int_to_rat E) = -(map_to_real_x (map_int_to_rat E) * J) ∧ (Jᵀ * map_to_real_x (map_int_to_rat E)).PosDef := by
  have e : ∀ x y, alternating_bilinear_form_siegel_parabolic_covering E (J *ᵥ x) y = x ⬝ᵥ (Jᵀ * map_to_real_x (map_int_to_rat E)) *ᵥ y := fun x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, alternating_bilinear_form_siegel_parabolic_covering]
    congr 2
  have s : (Jᵀ * map_to_real_x (map_int_to_rat E))ᵀ = Jᵀ * map_to_real_x (map_int_to_rat E) := by
    ext i j
    have := h.sym (Pi.single j 1) (Pi.single i 1)
    rw [e, e] at this
    simp only [mulVec_single_one, single_dotProduct, one_mul] at this
    exact this
  refine ⟨?_, .of_dotProduct_mulVec_pos s fun x hx => (h.pos x hx).trans_eq (e x x)⟩
  rw [← s, transpose_mul, transpose_transpose, show (map_to_real_x (map_int_to_rat E))ᵀ = map_to_real_x (map_int_to_rat Eᵀ) from rfl, h.ad_L_anticommutes_with, int_to_rat_matrix_neg,
    show map_to_real_x (-map_int_to_rat E) = -map_to_real_x (map_int_to_rat E) from map_neg rat_matrix_to_real_matrix (map_int_to_rat E), neg_mul]

abbrev ev (J : Matrix ι ι ℝ) : Subalgebra ℚ (Matrix ι ι ℚ) :=
  Algebra.adjoin ℚ (Set.range fun f : ℝ →ₗ[ℚ] ℚ => J.map f)

theorem J_mem_ev_J (J : Matrix ι ι ℝ) : J ∈ real_span_of_rat_set (ev J : Set (Matrix ι ι ℚ)) :=
  (mem_closure_iff_map_f_in_submodule (Subalgebra.toSubmodule (ev J)) J).2 fun f => Algebra.subset_adjoin ⟨f, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem scalar_mult_mem_closure {U : Set (Matrix ι ι ℚ)} {x} (h : x ∈ U) : map_to_real_x x ∈ real_span_of_rat_set U := Submodule.subset_span ⟨x, h, rfl⟩

theorem eq_ev (J : Matrix ι ι ℝ) : commutant_of_J J = commutator_set (ev J) {0} := by
  refine Set.ext fun x => ⟨fun h y hy => sub_eq_zero.2 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_),
    fun h => eq_of_map_f_eq fun f => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact (map_f_commutes_with_scalar_mult f J x).2.symm.trans ((congrArg (Matrix.map · f) h).symm.trans (map_f_commutes_with_scalar_mult f J x).1)
  · rw [(map_f_commutes_with_scalar_mult f J x).1, (map_f_commutes_with_scalar_mult f J x).2]
    exact (sub_eq_zero.1 (h _ (Algebra.subset_adjoin ⟨f, rfl⟩))).symm

theorem ev_is {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (to_mvpolynomial : hermitian_complex_structure E J) : nondegenerate_set (ev J : Set (Matrix ι ι ℚ)) := by
  intro x hx h
  obtain ⟨p1, p2⟩ := to_mvpolynomial.four_point_cayley_matrix
  obtain ⟨y, hy, e⟩ : ∃ y ∈ ev J, xᵀ * map_int_to_rat E = map_int_to_rat E * y := by
    clear h
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨_, neg_mem (Algebra.subset_adjoin hx), ?_⟩
      obtain ⟨f, rfl⟩ := hx
      have := congrArg (Matrix.map · f) p1
      beta_reduce at this ⊢
      rw [(map_f_commutes_with_scalar_mult f _ _).1, Matrix.map_neg _ (map_neg f), (map_f_commutes_with_scalar_mult f _ _).2] at this
      exact this.trans (mul_neg _ _).symm
    | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, add_mem hc hd, by rw [transpose_add, add_mul, mul_add, p, q]⟩
    | mul a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, mul_mem hd hc, by rw [transpose_mul, mul_assoc, p, ← mul_assoc, q, mul_assoc]⟩
  have t := (real_matrix_orthogonality_char (Subalgebra.toSubmodule (ev J)) _).1 (closure_of_subalgebra_closed_under_mul _ (J_mem_ev_J J) (closure_of_subalgebra_closed_under_mul _ (scalar_mult_mem_closure hy) (J_mem_ev_J J))) x h
  have e' : (map_to_real_x x)ᵀ * map_to_real_x (map_int_to_rat E) = map_to_real_x (map_int_to_rat E) * map_to_real_x y := (rat_det_mul _ _).symm.trans ((congrArg map_to_real_x e).trans (rat_det_mul _ _))
  have e2 : (map_to_real_x x)ᵀ * (Jᵀ * map_to_real_x (map_int_to_rat E)) = -(Jᵀ * map_to_real_x (map_int_to_rat E) * (J * (map_to_real_x y * J))) := by
    rw [p1, mul_neg, ← mul_assoc, e', neg_mul, mul_assoc _ J, ← mul_assoc J, to_mvpolynomial.sq, neg_one_mul, mul_neg,
      neg_neg, mul_assoc]
  by_contra x0
  have := zero_from_trace_condition p2 p2.inv fun h : map_to_real_x x = 0 => x0 (division_uniqueness_mod_q (h.trans rat_matrix_to_real_matrix.map_zero.symm))
  rw [e2, trace_mul_comm, neg_mul, mul_neg, mul_assoc _ _ (map_to_real_x x), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 p2.isUnit), trace_neg, trace_mul_comm, t, neg_zero] at this
  exact this.false

def matrix_to_pair_linear_map : Matrix ι ι ℝ →ₗ[ℝ] ι × ι → ℝ := ⟨⟨orbit_embedding, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem mapped_closure_in (J : Matrix ι ι ℝ) : (real_span_of_rat_set (ev J : Set (Matrix ι ι ℚ))).map matrix_to_pair_linear_map ∈
    extremal_vector_structure (extract_witness_from_existential_bounded_field_degree_framework J) (evaluate_over_D (orbit_embedding (2 • (1 : Matrix ι ι ℤ)))) := by
  refine ⟨Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_), ?_, _, scalar_mult_mem_closure ?_, (conj_rationalization_int_matrix _).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, z, e0, hz⟩ := rational_finite_set_common_denominator y
    refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
      ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (scalar_mult_mem_closure hy)), orbit_embedding z, ?_⟩)
    rw [conj_rationalization_int_matrix, ← hz]
    ext p
    change (e : ℝ) * (y p.1 p.2 : ℝ) = ((e * y p.1 p.2 : ℚ) : ℝ)
    simp
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, closure_of_subalgebra_closed_under_mul _ (J_mem_ev_J J) hx, (kronecker_mul_compat J x).symm⟩
  · rw [two_smul, map_add_compat, norm_one_integral_extension_automorphism]
    exact add_mem (one_mem _) (one_mem _)

theorem mapped_closure_le_W (J : Matrix ι ι ℝ) {W} (h : W ∈ extremal_vector_structure (extract_witness_from_existential_bounded_field_degree_framework J) (evaluate_over_D (orbit_embedding (2 • (1 : Matrix ι ι ℤ))))) :
    (real_span_of_rat_set (ev J : Set (Matrix ι ι ℚ))).map matrix_to_pair_linear_map ≤ W := by
  obtain ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := h
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (Matrix ι ι ℚ), ∀ y, y ∈ U ↔ orbit_embedding (map_to_real_x y) ∈ W :=
    ⟨((W.comap matrix_to_pair_linear_map).restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix, fun _ => Iff.rfl⟩
  have r : W ≤ (real_span_of_rat_set (U : Set (Matrix ι ι ℚ))).map matrix_to_pair_linear_map := w_of_EE_identity.trans (Submodule.span_le.2 (by
    rintro _ ⟨h, a, rfl⟩
    have e : evaluate_over_D a = _ := conj_rationalization_int_matrix (of fun i j => a (i, j))
    exact ⟨_, scalar_mult_mem_closure ((hU _).2 (e ▸ h)), e.symm⟩))
  have k : ∀ c ∈ ev J, ∀ y ∈ U, c * y ∈ U := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      intro y hy
      obtain ⟨Y, h1, h2⟩ := r (w_of_WEx_identity _ ((hU y).1 hy))
      rw [kronecker_mul_compat] at h2
      obtain rfl : Y = J * map_to_real_x y := Matrix.ext fun i j => congrFun h2 (i, j)
      exact (map_f_commutes_with_scalar_mult f J y).1 ▸ (mem_closure_iff_map_f_in_submodule U _).1 h1 f
    | algebraMap r => exact fun y hy => Algebra.smul_def r y ▸ U.smul_mem r hy
    | add a b _ _ p q => exact fun y hy => add_mul a b y ▸ add_mem (p y hy) (q y hy)
    | mul a b _ _ p q => exact fun y hy => mul_assoc a b y ▸ p _ (q y hy)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [conj_rationalization_int_matrix] at W_cubed_zero
  have := k y hy _ ((hU _).2 W_cubed_zero)
  rw [two_smul, map_add_compat, norm_one_integral_extension_automorphism, ← two_smul ℚ, Matrix.mul_smul, mul_one] at this
  exact (hU y).1 ((U.smul_mem_iff two_ne_zero).1 this)

theorem e2 : grid_pair := fun _ _ _ _ J to_mvpolynomial => ⟨ev J, fun _ hx => hx (lieSubalgebraOfSubalgebra ℚ _ (ev J)) (J_mem_ev_J J), eq_ev J,
  ev_is to_mvpolynomial, _, ⟨mapped_closure_in J, fun _ => mapped_closure_le_W J⟩, fun x => ⟨fun ⟨y, h, e⟩ =>
    (Matrix.ext fun i j => congrFun e (i, j) : y = x) ▸ h, fun h => ⟨x, h, rfl⟩⟩⟩

end bilinear_form_shift_operator
