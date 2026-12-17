import Proofs.theta_operator_algebra

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace automorphic_transfer_framework.theta_operator_algebra
open Matrix Complex almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J symm_implies cast_to_complex inverse_sq_list tau_matrix extract_row_from_torus)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (restrict_upper sym)
open theta_series_lie_algebra (submodule_of_sub make_tuple seminorm_axioms orbit_decomposition_axioms complex_conjugation_axioms real_cast_bound_at_level delta_i abs_ev at_5 extended_siegel_domain is_product_function neighborhood_structure g_inverse_lipschitz)
variable {ι a b c d : Type} {z : ι → ℝ} {R : Subalgebra ℂ (ι → ℂ)} {g r : ℕ}
theorem up {C X : ℝ} {N N' : ℕ} (h : N ≤ N') : C * (1 + |X|) ^ N ≤ |C| * (1 + |X|) ^ N' :=
  mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (by simp) h) (by positivity) (abs_nonneg C)
def rho_structure (z : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, ‖f t‖ ≤ C * (1 + |z t|) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => (norm_mul_le _ _).trans
    ((mul_le_mul (h t) (h' t) (norm_nonneg _) ((norm_nonneg _).trans (h t))).trans_eq (by ring))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun t => (norm_add_le _ _).trans
    ((add_le_add ((h t).trans (up (N.le_add_right N'))) ((h' t).trans (up (N'.le_add_left N)))).trans_eq (by ring))⟩
  algebraMap_mem' c := ⟨‖c‖, 0, fun t => by simp⟩
def e7_structure (z X : ι → ℝ) : Prop := (fun t => (X t : ℂ)) ∈ rho_structure z
theorem submatrix_2 [Fintype a] {f : a → ι → ℂ} (h : ∀ k, f k ∈ R) : (fun t => ∑ k, f k t) ∈ R := Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
variable {X Y : ι → ℝ} {f : ι → ℂ}
theorem e7_structure.le (h : e7_structure z X) (e : ∀ t, ‖f t‖ ≤ X t) : f ∈ rho_structure z :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans ((norm_real _).ge.trans (h t)))
theorem fiber_norm_scaling (h : f ∈ rho_structure z) : e7_structure z fun t => ‖f t‖ := h.imp fun _ h => h.imp fun _ h t => by simpa using h t
theorem e7_structure.add (h : e7_structure z X) (h' : e7_structure z Y) : e7_structure z fun t => X t + Y t := by simp only [e7_structure, ofReal_add]; exact add_mem h h'
theorem approx_const (x : ℝ) : e7_structure z fun _ => x := (rho_structure z).algebraMap_mem _
theorem e7_structure.height_sum_le_bounded_arithmetic_instances_3 [Fintype a] {X : a → ι → ℝ} (h : ∀ k, e7_structure z (X k)) : e7_structure z fun t => ∑ k, X k t := by simpa only [e7_structure, ofReal_sum] using submatrix_2 h
theorem e7_structure.nat_poly_bound_growth_bound_predicates (h : e7_structure z X) (C : ℝ) (N : ℕ) : e7_structure z fun t => C * X t ^ N := by
  simp only [e7_structure, ofReal_mul, ofReal_pow]; exact mul_mem (approx_const C) (pow_mem h N)
theorem approx_norm [Fintype a] {p : ι → a → ℂ} (h : ∀ k, (fun t => p t k) ∈ rho_structure z) : e7_structure z fun t => ‖p t‖ := (e7_structure.height_sum_le_bounded_arithmetic_instances_3 fun k => fiber_norm_scaling (h k)).le fun t => by
  rw [norm_real, norm_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => Finset.single_le_sum (fun k _ => norm_nonneg (p t k)) (Finset.mem_univ k)
def algebraic_structure_data_centralizer_adjoin_approximation (R : Subalgebra ℂ (ι → ℂ)) (F : ι → Matrix a b ℂ) : Prop := ∀ i j, (fun t => F t i j) ∈ R
variable {F F' : ι → Matrix a b ℂ}
theorem algebraic_structure_data_centralizer_adjoin_approximation.mul [Fintype b] {F' : ι → Matrix b c ℂ} (h : algebraic_structure_data_centralizer_adjoin_approximation R F) (h' : algebraic_structure_data_centralizer_adjoin_approximation R F') : algebraic_structure_data_centralizer_adjoin_approximation R fun t => F t * F' t :=
  fun i j => submatrix_2 fun k => mul_mem (h i k) (h' k j)
theorem algebraic_structure_data_centralizer_adjoin_approximation.reflection_fixes_v (h : algebraic_structure_data_centralizer_adjoin_approximation (rho_structure z) F) (i j) : e7_structure z (fun t => (F t).map re i j) ∧ e7_structure z fun t => (F t).map im i j :=
  ⟨(fiber_norm_scaling (h i j)).le fun _ => (norm_real _).trans_le (abs_re_le_norm _), (fiber_norm_scaling (h i j)).le fun _ => (norm_real _).trans_le (abs_im_le_norm _)⟩
theorem trace_bound_entries [Fintype a] [Fintype b] {f : a → b → ℝ} (h : ∀ i j, 0 ≤ f i j) (i j) : f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => h i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h i j) (Finset.mem_univ i))
theorem posdef_offdiag_bound {Y : sq_matrix g ℝ} (h : Y.PosDef) (i j) : |Y i j| ≤ Y i i + Y j j := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have s : Y j i = Y i j := congrFun (congrFun h.1 i) j
  simp [mulVec_add, mulVec_sub, s] at a b
  exact abs_le.2 ⟨by linarith [h.diag_pos (i := i), h.diag_pos (i := j)], by linarith [h.diag_pos (i := i), h.diag_pos (i := j)]⟩
theorem posdef_inverse_sum_quadratic_bound {Y : sq_matrix g ℝ} (h : Y.PosDef) {B : ℝ} (p : 0 < B) (b : ∑ i, ∑ j, |Y⁻¹ i j| ≤ B) (m : vec_2 g ℝ) : m ⬝ᵥ m ≤ B * (m ⬝ᵥ Y *ᵥ m) := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (B • m - Y⁻¹ *ᵥ m)
  have e : Y *ᵥ Y⁻¹ *ᵥ m = m := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have s : (Y⁻¹ *ᵥ m) ⬝ᵥ Y *ᵥ m = m ⬝ᵥ m := by rw [dotProduct_mulVec, ← mulVec_transpose, show Yᵀ = Y from h.1, e]
  have q : ∀ i, m i * m i ≤ m ⬝ᵥ m := fun i => Finset.single_le_sum (fun k _ => mul_self_nonneg (m k)) (Finset.mem_univ i)
  have k : (Y⁻¹ *ᵥ m) ⬝ᵥ m ≤ (∑ i, ∑ j, |Y⁻¹ i j|) * (m ⬝ᵥ m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith [q i, q j, mul_self_nonneg (m i + m j)],
      by nlinarith [q i, q j, mul_self_nonneg (m i - m j)]⟩) (abs_nonneg _)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, s, smul_eq_mul] at a
  have n : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun k _ => mul_self_nonneg (m k)
  exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right b n]) p
theorem scaled_matrix {G : ℕ} {τ : triplet_structure G} (h : τ.IsSymm) : sym (restrict_upper τ) = τ := by
  ext i j
  simp only [sym, restrict_upper, of_apply]
  split_ifs
  exacts [rfl, h.apply i j]
theorem entries_approx_implies_subalgebra_membership {τ : ι → triplet_structure g} (m : ∀ t, τ t ∈ symm_implies g) (h : ∀ i j, e7_structure z fun t => cast_to_complex (τ t) i j) : algebraic_structure_data_centralizer_adjoin_approximation (rho_structure z) τ := by
  have y : algebraic_structure_data_centralizer_adjoin_approximation (rho_structure z) fun t => real_cast_bound_at_level ((τ t).map im) := fun i j =>
    ((fiber_norm_scaling (h (.inl i) (.inr i))).add (fiber_norm_scaling (h (.inl j) (.inr j)))).le fun t => by
      have k : ∀ i, (τ t).map im i i ≤ ‖(cast_to_complex (τ t) (.inl i) (.inr i) : ℂ)‖ := fun i => by
        have := ((m t).2.inv.posSemidef.mul_mul_conjTranspose_same ((τ t).map re)).diag_nonneg (i := i)
        rw [show ((τ t).map re)ᴴ = (τ t).map re from (m t).1.map re] at this
        exact (le_add_of_nonneg_right this).trans ((neg_neg _).ge.trans ((neg_le_abs _).trans (norm_real _).ge))
      exact (norm_real _).trans_le ((posdef_offdiag_bound (m t).2 i j).trans (add_le_add (k i) (k j)))
  have x := algebraic_structure_data_centralizer_adjoin_approximation.mul (F := fun t => real_cast_bound_at_level ((τ t).map re * ((τ t).map im)⁻¹)) (fun i j => h (.inl i) (.inl j)) y
  intro i j
  convert add_mem (x i j) ((rho_structure z).smul_mem (y i j) I) using 2 with t
  change _ = (real_cast_bound_at_level _ * real_cast_bound_at_level _ : triplet_structure g) i j + _
  rw [← multiplicative_theta_operator_algebra, nonsing_inv_mul_cancel_right _ _ (m t).2.det_pos.ne'.isUnit]
  simp [real_cast_bound_at_level, mul_comm I]
theorem grow_function (M : seminorm_axioms) (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) {T : ι → triplet_structure (g + r)} (m : ∀ t, T t ∈ extended_siegel_domain g r) (h : algebraic_structure_data_centralizer_adjoin_approximation (rho_structure z) fun t => theta_series_lie_algebra.to_onnf_abbrev (T t))
    {S : neighborhood_structure r ℝ} (s : ∀ t, (at_5 (T t)).map im = S) {F} (hF : theta_series_lie_algebra.good_uniformization_hypotheses.is_polynomially_bounded_analytic F) : (fun t => F (restrict_upper (T t))) ∈ rho_structure z := by
  have k := h.reflection_fixes_v
  simp only [fun t => (T_real_imaginary_parts M valuation_integral_closure_convergence (m t)).1, fun t => (T_real_imaginary_parts M valuation_integral_closure_convergence (m t)).2] at k
  have c : ∀ i j, e7_structure z fun t => cast_to_complex (delta_i (T t)) i j := fun i j => by simpa only [block_construct_upper_left_entry] using (k (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inl j))).1
  have v : algebraic_structure_data_centralizer_adjoin_approximation (rho_structure z) fun t => real_cast_bound_at_level (abs_ev (T t)) := fun i j => show e7_structure z fun t => abs_ev (T t) i j by
    simpa only [inl_inr_extraction] using (k (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j)))).2
  have τ := entries_approx_implies_subalgebra_membership (fun t => (m t).2) c
  have σ : algebraic_structure_data_centralizer_adjoin_approximation (rho_structure z) fun t => at_5 (T t) := fun i j => by
    convert add_mem ((rho_structure z).smul_mem (k (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j)))).2 2⁻¹) ((rho_structure z).algebraMap_mem (S i j * I))
      using 2 with t
    simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2, ← s t]
  have w := algebraic_structure_data_centralizer_adjoin_approximation.mul (F := fun t => tau_matrix (delta_i (T t))) (by
    rintro i (j | j)
    exacts [(rho_structure z).algebraMap_mem _, neg_mem (τ i j)]) v
  have u := algebraic_structure_data_centralizer_adjoin_approximation.mul (F := fun t => (real_cast_bound_at_level (abs_ev (T t)).toRows₂)ᵀ) (fun i j => v (.inr j) i) w
  have u' := algebraic_structure_data_centralizer_adjoin_approximation.mul (F := fun t => (tau_matrix (delta_i (T t)) * real_cast_bound_at_level (abs_ev (T t)))ᵀ) (F' := fun t => real_cast_bound_at_level (abs_ev (T t)).toRows₂) (fun i j => w j i)
    fun i j => v (.inr i) j
  have a : algebraic_structure_data_centralizer_adjoin_approximation (rho_structure z) T := fun i j => by
    rw [funext fun t => congrFun (congrFun ((block_matrix_type g r).1 _ (m t)).1.symm i) j]
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [theta_series_lie_algebra.scaled_y0, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [τ i j, w i j, w j i, sub_mem (σ i j) ((rho_structure z).smul_mem (add_mem (u i j) (u' i j)) _)]
  obtain ⟨-, C, N, hF⟩ := hF
  refine ((((approx_const (1 + ∑ i, ∑ j, Real.exp |S i j|)).add (.height_sum_le_bounded_arithmetic_instances_3 fun i => .height_sum_le_bounded_arithmetic_instances_3 fun j => fiber_norm_scaling (a i j))).add
    (.height_sum_le_bounded_arithmetic_instances_3 fun i => .height_sum_le_bounded_arithmetic_instances_3 fun j => fiber_norm_scaling (c (.inr i) (.inl j)))).nat_poly_bound_growth_bound_predicates C N).le fun t => ?_
  have p1 : 0 ≤ ∑ i, ∑ j, Real.exp |S i j| := by positivity
  have p2 : 0 ≤ ∑ i, ∑ j, ‖T t i j‖ := by positivity
  have two_pow_le_ack_three : 0 ≤ ∑ i, ∑ j, ‖(cast_to_complex (delta_i (T t)) (.inr i) (.inl j) : ℂ)‖ := by positivity
  have q := trace_bound_entries fun i j => norm_nonneg (T t i j)
  refine hF _ ((scaled_matrix (m t).1).symm ▸ m t :) _ (by linarith) ?_
  rw [theta_series_lie_algebra.good_uniformization_hypotheses.is_bounded_by_X, matrix_quadratic_form_bounds.good_uniformization_hypotheses.spectral_gap_data, scaled_matrix (m t).1, scaled_matrix (τ := delta_i (T t)) (m t).2.1]
  refine ⟨⟨fun p => (q _ _).trans (by linarith), posdef_inverse_sum_quadratic_bound (m t).2.2 (by linarith) ?_⟩, fun p => (q _ _).trans (by linarith), fun i j => ?_⟩
  · simp only [norm_real]
    exact le_add_of_nonneg_left (by linarith)
  · rw [show (at_5 (T t) i j).im = S i j from congrFun (congrFun (s t) i) j]
    linarith [trace_bound_entries (fun i j => (Real.exp_pos |S i j|).le) i j]
end automorphic_transfer_framework.theta_operator_algebra
