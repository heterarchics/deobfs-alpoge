import Proofs.analytic_chart_polynomial_data
import Proofs.linear_map_frechet_deriv

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses Kronecker
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (analytic_comp_linear_map_analytic_matrix_operations fderiv_linear_map_composition submodule_membership_via_dual matrix_chain_rule fderiv_congr_eventuallyEq)

namespace units_subgroup
theorem norm_lower_bound_kronecker_det_analytic {u : ℂ} (h : u ∈ bounded_coefficient_condition_bounded_growth_radical) : 1 ≤ entropy_bound_function u := by
  have h0 : 0 < u.im := h
  rw [entropy_bound_function, le_div_iff₀ h0, Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, I_re, I_im]
  nlinarith [mul_self_nonneg (u.re + 0), mul_self_nonneg u.im]

theorem log_growth_bound_kronecker_det_analytic {F : ℂ → ℝ} {C : ℝ} {c : ℕ} (h : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, 0 < F u ∧ F u ≤ C * entropy_bound_function u ^ c) :
    is_negligible fun u => Real.log (F u) := fun ε hε => by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((((Asymptotics.isLittleO_const_id_atTop (Real.log (C * 5 ^ c))).add
    (Real.isLittleO_log_id_atTop.const_mul_left c)).bound hε).and (eventually_ge_atTop 1))
  refine ⟨Y, fun u h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := hY _ h2
  have h0 : 0 < u.im := zero_lt_one.trans_le h4
  obtain ⟨h5, reduction_coordinate_height_dichotomy⟩ := h u h0
  have kappa_injective := zero_lt_one.trans_le (norm_lower_bound_kronecker_det_analytic (u := u) h0)
  have h7 : 0 < C := (mul_pos_iff_of_pos_right (pow_pos kappa_injective c)).1 (h5.trans_le reduction_coordinate_height_dichotomy)
  have z_sub_x_ne_zero : entropy_bound_function u ≤ 5 * u.im := by
    rw [entropy_bound_function, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im, add_zero]
    nlinarith [abs_le.1 h1, mul_self_nonneg (u.im - 1)]
  refine (Real.log_le_log h5 (reduction_coordinate_height_dichotomy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kappa_injective.le z_sub_x_ne_zero c) h7.le))).trans ?_
  rw [mul_pow, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact (le_abs_self _).trans (h3.trans_eq (by rw [id, Real.norm_of_nonneg h0.le]))

variable {g : main_structure_unitary_approximation_setup} {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

theorem perturbed_matrix (R : represented_structure g p) {β : ℂ → upper_triangle_function g} {u : ℂ} (h : AnalyticAt ℂ β u) (h' : ∀ᶠ t in 𝓝 u, β t ∈ g.X) :
    matrix_analytic_on ℝ (fun t => R.H (β t)) {u} ∧ matrix_analytic_on ℝ (fun t => R.K (β t)) {u} ∧ ∀ᶠ t in 𝓝 u, (R.H (β t)).PosDef ∧
      ∀ w : ℂ, matrix_fderiv ℝ (fun t => R.H (β t)) t w = R.H (β t) * matrix_fderiv ℝ (fun t => R.K (β t)) t (I * w) := by
  refine ⟨fun i j t ht => ?_, fun i j t ht => ?_, (h'.and h.eventually_analyticAt).mono fun t ⟨h1, h2⟩ =>
    ⟨(R.pos _ h1).1, fun w => ?_⟩⟩
  · rw [ht]; exact (R.analytic.2 i j _ h'.self_of_nhds).comp h.restrictScalars
  · rw [ht]; exact (R.analytic.1 i j _ h'.self_of_nhds).comp h.restrictScalars
  · have h3 := h2.differentiableAt
    rw [matrix_chain_rule (fun i j => (R.analytic.2 i j _ h1).differentiableAt) (h3.restrictScalars ℝ),
      matrix_chain_rule (fun i j => (R.analytic.1 i j _ h1).differentiableAt) (h3.restrictScalars ℝ), (R.pos _ h1).2,
      h3.fderiv_restrictScalars ℝ]
    exact congrArg (fun z => _ * matrix_fderiv ℝ R.K _ z) ((fderiv ℂ β t).map_smul I w).symm

theorem matrix_mul_cast_commutes (A B : Matrix p p ℤ) : int_to_real_matrix_map (A * B) = int_to_real_matrix_map A * int_to_real_matrix_map B := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem det_one_eq_one : int_to_real_matrix_map (1 : Matrix p p ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] in
theorem det_kronecker_product (A : Matrix p p ℤ) (B : Matrix q q ℤ) : int_to_real_matrix_map (A ⊗ₖ B) = int_to_real_matrix_map A ⊗ₖ int_to_real_matrix_map B :=
  Matrix.ext fun _ _ => Int.cast_mul _ _

section
omit [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f f' : E → Matrix p p ℝ} {k : E → Matrix q q ℝ}
theorem constant_matrix_measurable_kronecker_det_analytic (A : Matrix p p ℝ) : matrix_analytic_on ℝ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem fderiv_const_x (A : Matrix p p ℝ) (x w : E) : matrix_fderiv ℝ (fun _ : E => A) x w = 0 := Matrix.ext fun i j => by simp [matrix_fderiv]
theorem differentiable_kronecker_product (h : matrix_analytic_on ℝ f s) (h' : matrix_analytic_on ℝ k s) : matrix_analytic_on ℝ (fun x => f x ⊗ₖ k x) s := fun i j => (h i.1 j.1).mul (h' i.2 j.2)
theorem frechet_deriv_kronecker_product_kronecker_det_analytic (h : matrix_analytic_on ℝ f s) (h' : matrix_analytic_on ℝ k s) {x : E} (hx : x ∈ s) (w : E) :
    matrix_fderiv ℝ (fun x => f x ⊗ₖ k x) x w = matrix_fderiv ℝ f x w ⊗ₖ k x + f x ⊗ₖ matrix_fderiv ℝ k x w := Matrix.ext fun i j => by
  show fderiv ℝ (fun y => f y i.1 j.1 * k y i.2 j.2) x w = _ * _ + _ * _
  rw [fderiv_fun_mul (h _ _ x hx).differentiableAt (h' _ _ x hx).differentiableAt, add_comm, mul_comm]
  rfl
theorem frechet_deriv_sum (h : matrix_analytic_on ℝ f s) (h' : matrix_analytic_on ℝ f' s) {x : E} (hx : x ∈ s) (w : E) :
    matrix_fderiv ℝ (fun x => f x + f' x) x w = matrix_fderiv ℝ f x w + matrix_fderiv ℝ f' x w := Matrix.ext fun i j => by
  show fderiv ℝ (fun y => f y i j + f' y i j) x w = _
  rw [fderiv_fun_add (h _ _ x hx).differentiableAt (h' _ _ x hx).differentiableAt]
  rfl
end

def kron_id (R : represented_structure g p) (R' : represented_structure g q) : represented_structure g (p × q) where
  ρ := ⟨⟨fun γ => R.ρ γ ⊗ₖ R'.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩
  K v := R.K v ⊗ₖ (1 : Matrix q q ℝ) + (1 : Matrix p p ℝ) ⊗ₖ R'.K v
  H v := R.H v ⊗ₖ R'.H v
  analytic := ⟨fun i j => (differentiable_kronecker_product R.analytic.1 (constant_matrix_measurable_kronecker_det_analytic 1) i j).add (differentiable_kronecker_product (constant_matrix_measurable_kronecker_det_analytic 1) R'.analytic.1 i j), differentiable_kronecker_product R.analytic.2 R'.analytic.2⟩
  pos v boolean_component_weight := ⟨(R.pos v boolean_component_weight).1.kronecker (R'.pos v boolean_component_weight).1, fun w => by
    rw [frechet_deriv_kronecker_product_kronecker_det_analytic R.analytic.2 R'.analytic.2 boolean_component_weight, frechet_deriv_sum (differentiable_kronecker_product R.analytic.1 (constant_matrix_measurable_kronecker_det_analytic 1)) (differentiable_kronecker_product (constant_matrix_measurable_kronecker_det_analytic 1) R'.analytic.1) boolean_component_weight,
      frechet_deriv_kronecker_product_kronecker_det_analytic R.analytic.1 (constant_matrix_measurable_kronecker_det_analytic 1) boolean_component_weight, frechet_deriv_kronecker_product_kronecker_det_analytic (constant_matrix_measurable_kronecker_det_analytic 1) R'.analytic.1 boolean_component_weight, fderiv_const_x, fderiv_const_x, kronecker_zero,
      zero_kronecker, add_zero, zero_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one,
      (R.pos v boolean_component_weight).2, (R'.pos v boolean_component_weight).2]⟩
  inv γ v boolean_component_weight := by
    show (int_to_real_matrix_map (R.ρ γ ⊗ₖ R'.ρ γ))ᵀ * _ * int_to_real_matrix_map (R.ρ γ ⊗ₖ R'.ρ γ) = _
    rw [det_kronecker_product, ← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, R.inv γ v boolean_component_weight, R'.inv γ v boolean_component_weight]
  grow_function β h h' := by
    obtain ⟨C, c, h1⟩ := R.grow_function β h h'
    obtain ⟨C', c', h2⟩ := R'.grow_function β h h'
    refine ⟨C * C', c + c', fun u hu i j => ?_⟩
    rw [inv_kronecker, pow_add, mul_mul_mul_comm]
    have h0 := (abs_nonneg _).trans (h1 u hu i.1 j.1).1
    exact ⟨(abs_mul _ _).trans_le (mul_le_mul (h1 u hu _ _).1 (h2 u hu _ _).1 (abs_nonneg _) h0),
      (abs_mul _ _).trans_le (mul_le_mul (h1 u hu _ _).2 (h2 u hu _ _).2 (abs_nonneg _) h0)⟩

def triv (g : main_structure_unitary_approximation_setup) (q : Type) [Fintype q] [DecidableEq q] : represented_structure g q where
  ρ := 1
  K _ := 0
  H _ := 1
  analytic := ⟨constant_matrix_measurable_kronecker_det_analytic 0, constant_matrix_measurable_kronecker_det_analytic 1⟩
  pos v _ := ⟨PosDef.one, fun w => by rw [fderiv_const_x, fderiv_const_x, mul_zero]⟩
  inv γ v _ := by rw [MonoidHom.one_apply, det_one_eq_one, transpose_one, mul_one, mul_one]
  grow_function β _ _ := ⟨1, 0, fun u _ i j => by
    rw [inv_one, and_self_iff, one_apply]
    split_ifs <;> simp⟩

def dual_rep (u1 : beta_representation_prop) (double_submodule_via_product : derivation_integrality) (R : represented_structure g p) : represented_structure g p where
  ρ := ⟨⟨fun γ => (R.ρ γ⁻¹)ᵀ, by simp⟩, fun γ δ => by simp only [_root_.mul_inv_rev, map_mul, transpose_mul]⟩
  K v := -(R.K v)ᵀ
  H v := (R.H v)⁻¹
  analytic := ⟨fun i j => (R.analytic.1 j i).neg, ((u1 ℝ _ g.X).2.2 p R.H R.analytic.2).2.2 fun v boolean_component_weight => (R.pos v boolean_component_weight).1.det_pos.ne'⟩
  pos v boolean_component_weight := ⟨(R.pos v boolean_component_weight).1.inv, fun w => by
    have h0 := (R.pos v boolean_component_weight).1.det_pos.ne'
    have h1 : ∀ v ∈ g.X, (R.H v)ᵀ = R.H v := fun v boolean_component_weight => (R.pos v boolean_component_weight).1.1
    have h2 : matrix_fderiv ℝ R.H v w = (matrix_fderiv ℝ R.H v w)ᵀ :=
      (fderiv_congr_eventuallyEq (f := fun v => (R.H v)ᵀ) (Eventually.mono (g.op.mem_nhds boolean_component_weight) h1) w).symm
    have h3 : matrix_fderiv ℝ (fun v => -(R.K v)ᵀ) v (I • w) = -(matrix_fderiv ℝ R.K v (I • w))ᵀ := Matrix.ext fun i j => by
      show fderiv ℝ (fun y => -R.K y j i) v _ = _
      rw [fderiv_fun_neg]
      rfl
    rw [(double_submodule_via_product ℝ _ p R.H v w (fun i j t ht => ht ▸ R.analytic.2 i j v boolean_component_weight) h0).1, h2, (R.pos v boolean_component_weight).2, transpose_mul, h1 v boolean_component_weight, h3,
      mul_assoc, mul_nonsing_inv_cancel_right _ _ h0.isUnit, mul_neg]⟩
  inv γ v boolean_component_weight := by
    have h1 : int_to_real_matrix_map (R.ρ γ) * int_to_real_matrix_map (R.ρ γ⁻¹) = 1 := by rw [← matrix_mul_cast_commutes, ← map_mul, mul_inv_cancel, map_one, det_one_eq_one]
    show int_to_real_matrix_map (R.ρ γ⁻¹) * _ * (int_to_real_matrix_map (R.ρ γ⁻¹))ᵀ = _
    rw [← R.inv γ v boolean_component_weight, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, inv_eq_right_inv h1, mul_assoc]
  grow_function β h h' := by
    obtain ⟨C, c, h1⟩ := R.grow_function β h h'
    refine ⟨C, c, fun u hu i j => ?_⟩
    rw [nonsing_inv_nonsing_inv _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit]
    exact (h1 u hu i j).symm

theorem kronecker_matvec_identity {R : Type} [CommRing R] (A B M : Matrix p p R) (x : p × p) :
    ((A ⊗ₖ Bᵀ) *ᵥ fun y : p × p => M y.1 y.2) x = (A * M * B) x.1 x.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul,
    transpose_apply, mul_right_comm]
end units_subgroup

open units_subgroup in
theorem mem_open_map_mul : implication_to_submodule_condition := by
  intro u1 matrix_right_inverse local_diffeo_consequences hypotheses_for_constancy_holds mk_derivative_from_leibniz g d e _ _ h S Γ hcov hconn p _ _ R Λ hΛ q hq q' hq' b hb
  obtain ⟨r, B, hB, hinj, hC⟩ := local_diffeo_consequences p Λ
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  have pr : ∀ {f : upper_triangle_function g → ℝ} (x : full_point g d e), AnalyticAt ℝ f x.2.1 → AnalyticAt ℝ (fun x : full_point g d e => f x.2.1) x :=
    fun x h => h.comp (f := fun x : full_point g d e => x.2.1) (analyticAt_fst.comp analyticAt_snd)
  have pc : ∀ {β : ℂ → full_point g d e} {u}, AnalyticAt ℂ β u → AnalyticAt ℂ (fun t => (β t).2.1) u := fun h =>
    analyticAt_fst.comp (analyticAt_snd.comp h)
  have main_result_diagonalization_polynomial_relations : ∀ c : Fin r → ℝ, B.map (Int.cast : ℤ → ℝ) *ᵥ c ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ))) := fun c => by
    rw [pi_eq_sum_univ' c, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hB _).2 ⟨Pi.single k 1, rfl⟩, funext fun i => by simp⟩)
  have inv : ∀ γ ∈ Γ, ∀ v ∈ g.X, log_det_of_gram_matrix (R.H (extend_action γ v)) (B.map (Int.cast : ℤ → ℝ)) =
      log_det_of_gram_matrix (R.H v) (B.map (Int.cast : ℤ → ℝ)) := fun γ hγ v boolean_component_weight => by
    obtain ⟨C, h1, h2⟩ := hC (R.ρ γ) (R.ρ γ⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
      fun b hb => ⟨hΛ γ hγ b hb, hΛ _ (inv_mem hγ) b hb⟩
    have h3 : int_to_real_matrix_map (R.ρ γ) * B.map (Int.cast : ℤ → ℝ) = B.map (Int.cast : ℤ → ℝ) * int_to_real_matrix_map C :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (h1 ▸ Matrix.map_mul (f := Int.castRingHom ℝ))
    have h4 : (int_to_real_matrix_map C).det * (int_to_real_matrix_map C).det = 1 := by
      rw [int_to_real_matrix_map, ← Int.cast_det, ← sq]; exact_mod_cast h2
    rw [log_det_of_gram_matrix, log_det_of_gram_matrix, ← R.inv γ v boolean_component_weight, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
      Matrix.mul_assoc _ (int_to_real_matrix_map (R.ρ γ)), h3, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (int_to_real_matrix_map C)ᵀ,
      Matrix.mul_assoc (int_to_real_matrix_map C)ᵀ, det_mul, det_mul, det_transpose, mul_right_comm, h4, one_mul]
  obtain ⟨c, rfl⟩ := (hB b).1 hb
  rw [show (fun i => ((B *ᵥ c) i : ℝ)) = B.map (Int.cast : ℤ → ℝ) *ᵥ fun k => (c k : ℝ) from
    funext fun i => RingHom.map_mulVec (Int.castRingHom ℝ) B c i]
  clear hB hC hb hΛ
  generalize B.map (Int.cast : ℤ → ℝ) = A at *
  have pos : ∀ v ∈ g.X, 0 < (Aᵀ * R.H v * A).det := fun v boolean_component_weight =>
    ((R.pos v boolean_component_weight).1.conjTranspose_mul_mul_same hinj).det_pos
  have analytic := ((u1 ℝ _ g.X).2.2 _ _ ((u1 ℝ _ g.X).1 _ _ _ _ (fun _ => A) ((u1 ℝ _ g.X).1 _ _ _ (fun _ => Aᵀ) _
    (fun _ _ => analyticOnNhd_const) R.analytic.2).1 fun _ _ => analyticOnNhd_const).1).1
  have ring_hom_agreement_on_vanishing_elements := hypotheses_for_constancy_holds g d e h S Γ hcov hconn.2 (fun x => log_det_of_gram_matrix (R.H x.2.1) A) (fun x hx =>
    pr (f := fun v => log_det_of_gram_matrix (R.H v) A) x ((analyticAt_log (pos _ (hX x hx))).comp
      (f := fun v => (Aᵀ * R.H v * A).det) (analytic _ (hX x hx)))) (fun γ hγ x hx => inv γ hγ _ (hX x hx)) (fun β u h1 h2 => by
      obtain ⟨a1, a2, a3⟩ := perturbed_matrix R (pc h1) (h2.mono fun t => hX _)
      exact (matrix_right_inverse p _ _ _ A u a1 a2 a3 hinj).1) fun β hβ => by
    obtain ⟨C, n, h1⟩ := R.grow_function (fun u => (β u).2.1) (fun u hu => pc (hβ.analytic u hu)) fun u hu => hX _ (hβ.mem u hu)
    obtain ⟨a, ha⟩ := Finite.exists_le fun x : Fin r × Fin r => ∑ l, ∑ k, |A k x.1| * |A l x.2|
    refine log_growth_bound_kronecker_det_analytic (C := (Fintype.card (Fin r)).factorial * (a * |C|) ^ Fintype.card (Fin r))
      (c := n * Fintype.card (Fin r)) fun u hu => ⟨pos _ (hX _ (hβ.mem u hu)), (le_abs_self _).trans
        ((det_le (abv := AbsoluteValue.abs) (x := a * (|C| * entropy_bound_function u ^ n)) fun i j => ?_).trans_eq (by
          rw [nsmul_eq_mul, pow_mul, mul_assoc _ (_ ^ _), ← mul_pow, mul_assoc a]))⟩
    have kappa_injective := pow_nonneg (zero_le_one.trans (norm_lower_bound_kronecker_det_analytic hu)) n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha (i, j)) (mul_nonneg (abs_nonneg C) kappa_injective))
    simp only [AbsoluteValue.abs_apply, Matrix.mul_apply, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_left ((h1 u hu k l).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) kappa_injective))
      (by positivity)
  refine submodule_membership_via_dual _ _ fun l hl => ?_
  rw [sub_mulVec, map_sub, sub_eq_zero]
  obtain ⟨l', hl'⟩ : ∃ l' : Matrix p p ℝ →ₗ[ℝ] ℝ, ∀ M, l' M = l (M *ᵥ A *ᵥ fun k => (c k : ℝ)) :=
    ⟨⟨⟨fun M => l (M *ᵥ A *ᵥ fun k => (c k : ℝ)), fun M N => by rw [add_mulVec, map_add]⟩,
      fun t M => (congrArg l (smul_mulVec ..)).trans (map_smul l _ _)⟩, fun _ => rfl⟩
  rw [← hl', ← hl']
  refine mk_derivative_from_leibniz g d e h S Γ hcov hconn.2 (fun x => l' (R.K x.2.1)) (fun x hx =>
    pr (f := fun v => l' (R.K v)) x (analytic_comp_linear_map_analytic_matrix_operations l' fun i j => R.analytic.1 i j _ (hX x hx))) (fun β h1 h2 => ?_) q hq q' hq'
  obtain ⟨a1, a2, a3⟩ := perturbed_matrix R (pc h1) (h2.mono fun t => hX _)
  obtain ⟨C, hC⟩ := (matrix_right_inverse p _ _ _ A 0 a1 a2 a3 hinj).2 (by
    have a_le_t_minus_invR_times_J_with_Q : (fun t => log_det_of_gram_matrix (R.H (β t).2.1) A) =ᶠ[𝓝 0] fun _ => log_det_of_gram_matrix (R.H q.2.1) A := h2.mono fun t ht => ring_hom_agreement_on_vanishing_elements _ ht q hq
    have ackermann_bound_by_A : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun t => log_det_of_gram_matrix (R.H (β t).2.1) A) z w) 0 w = 0 := fun w => by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) ((a_le_t_minus_invR_times_J_with_Q.fderiv (𝕜 := ℝ)).mono fun t ht => by simp [ht])]
      simp
    rw [real_laplacian_complex, ackermann_bound_by_A, ackermann_bound_by_A, add_zero])
  rw [fderiv_linear_map_composition l' fun i j => (a2 i j 0 rfl).differentiableAt, hl', mulVec_mulVec, hC, ← mulVec_mulVec]
  exact hl _ (main_result_diagonalization_polynomial_relations _)

namespace units_subgroup
variable {p : Type} [Fintype p] [DecidableEq p]
theorem span_lift_to_representations {Γ : Type} (s : Set Γ) (ρ : Γ → Matrix p p ℤ) {M : Matrix p p ℝ} (h : (fun y : p × p => M y.1 y.2) ∈
    Submodule.span ℝ ((fun (b : p × p → ℤ) i => (b i : ℝ)) ''
      (Submodule.span ℤ ((fun γ (y : p × p) => ρ γ y.1 y.2) '' s) : Set (p × p → ℤ)))) :
    M ∈ Submodule.span ℝ ((fun γ => int_to_real_matrix_map (ρ γ)) '' s) := by
  let φ : (p × p → ℝ) →ₗ[ℝ] Matrix p p ℝ := ⟨⟨fun x => of fun i j => x (i, j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (Submodule.span_le (p := (Submodule.span ℝ ((fun γ => int_to_real_matrix_map (ρ γ)) '' s)).comap φ)).2 ?_ h
  rintro _ ⟨b, hb, rfl⟩
  show (fun i => (b i : ℝ)) ∈ (Submodule.span ℝ ((fun γ => int_to_real_matrix_map (ρ γ)) '' s)).comap φ
  induction hb using Submodule.span_induction with
  | mem b hb => obtain ⟨γ, hγ, rfl⟩ := hb; exact Submodule.subset_span ⟨γ, hγ, rfl⟩
  | zero => rw [show (fun i => ((0 : p × p → ℤ) i : ℝ)) = 0 from funext fun _ => Int.cast_zero]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show (fun i => ((a + b) i : ℝ)) = (fun i => (a i : ℝ)) + fun i => (b i : ℝ) from funext fun i => Int.cast_add _ _]
    exact add_mem ha hb
  | smul t a _ ha =>
    rw [show (fun i => ((t • a) i : ℝ)) = (t : ℝ) • fun i => (a i : ℝ) from funext fun i => Int.cast_mul _ _]
    exact Submodule.smul_mem _ _ ha

theorem K_difference_in_span (key : degree_growth_transfer) {g : main_structure_unitary_approximation_setup} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point g d e)}
    {Γ : Subgroup (multiplicative_submultiplicative g)} (hcov : good_set_conditions h S Γ) (hconn : IsConnected S) (R : represented_structure g p) {q q' : full_point g d e} (hq : q ∈ S)
    (hq' : q' ∈ S) : R.K q.2.1 - R.K q'.2.1 ∈ Submodule.span ℝ ((fun γ => int_to_real_matrix_map (R.ρ γ)) '' Γ) := by
  have e1 : ∀ {T : Type} [CommRing T] (A M : Matrix p p T), (A ⊗ₖ (1 : Matrix p p T)) *ᵥ (fun y => M y.1 y.2) =
      fun y => (A * M) y.1 y.2 := fun A M => funext fun y => by rw [← transpose_one, kronecker_matvec_identity, mul_one]
  obtain ⟨R', r1, r2⟩ : ∃ R' : represented_structure g (p × p), (∀ γ, R'.ρ γ = R.ρ γ ⊗ₖ (1 : Matrix p p ℤ)) ∧
      ∀ v, R'.K v = R.K v ⊗ₖ (1 : Matrix p p ℝ) := ⟨kron_id R (triv g p), fun _ => rfl, fun v =>
    (congrArg (_ + ·) (kronecker_zero (1 : Matrix p p ℝ))).trans (add_zero _)⟩
  have := key g d e h S Γ hcov hconn _ R' (Submodule.span ℤ ((fun γ (y : p × p) => R.ρ γ y.1 y.2) '' Γ))
    (fun γ hγ b hb => (Submodule.span_le (p := (Submodule.span ℤ ((fun γ (y : p × p) => R.ρ γ y.1 y.2) '' Γ)).comap
      (R'.ρ γ).mulVecLin)).2 (by
        rintro _ ⟨δ, hδ, rfl⟩
        refine Submodule.subset_span ⟨γ * δ, mul_mem hγ hδ, ?_⟩
        rw [mulVecLin_apply, r1, e1, ← map_mul]) hb) q hq q' hq' _ (Submodule.subset_span ⟨1, one_mem Γ, rfl⟩)
  have e2 : ∀ A : Matrix p p ℝ, (A ⊗ₖ (1 : Matrix p p ℝ)) *ᵥ (fun y => (R.ρ 1 y.1 y.2 : ℝ)) = fun y => A y.1 y.2 :=
    fun A => (e1 A (int_to_real_matrix_map (R.ρ 1))).trans (by rw [map_one, det_one_eq_one, mul_one])
  rw [sub_mulVec, r2, r2, e2, e2] at this
  exact span_lift_to_representations _ _ this
end units_subgroup

open units_subgroup in
theorem kappa_additive : implication_to_commutator_decomposition := by
  intro u1 double_submodule_via_product key g d e _ _ h S Γ hcov hconn p _ _ R q hq q' hq'
  obtain ⟨R', r1, r2⟩ : ∃ R' : represented_structure g (p × p), (∀ γ, int_to_real_matrix_map (R'.ρ γ) = int_to_real_matrix_map (R.ρ γ) ⊗ₖ (int_to_real_matrix_map (R.ρ γ⁻¹))ᵀ) ∧
      ∀ v, R'.K v = R.K v ⊗ₖ (1 : Matrix p p ℝ)ᵀ + (1 : Matrix p p ℝ) ⊗ₖ (-R.K v)ᵀ :=
    ⟨kron_id R (dual_rep u1 double_submodule_via_product R), fun γ => det_kronecker_product (R.ρ γ) (R.ρ γ⁻¹)ᵀ, fun v => by rw [transpose_one]; rfl⟩
  obtain ⟨l, hl, h1⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 (K_difference_in_span key hcov hconn R' hq hq')
  have h2 : ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ l.support, l γ • (int_to_real_matrix_map (R.ρ γ) * b * int_to_real_matrix_map (R.ρ γ⁻¹)) := fun b => Matrix.ext fun i j => by
    have e2 := congrArg (fun M => (M *ᵥ fun y : p × p => b y.1 y.2) (i, j)) h1
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_mulVec, smul_mulVec, sub_mulVec, add_mulVec,
      Pi.sub_apply, Pi.add_apply, r1, r2, kronecker_matvec_identity, Finset.sum_apply, Pi.smul_apply, mul_one, one_mul, mul_neg,
      Matrix.neg_apply] at e2
    simp only [sub_mul, mul_sub, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, e2]
    ring
  refine ⟨l.support, l, fun γ hγ => hl hγ, fun b => ?_⟩
  have h3 := congrArg (· * b) (h2 1)
  simp only [mul_one, one_mul, sub_self, zero_mul, ← matrix_mul_cast_commutes, ← map_mul, mul_inv_cancel, map_one, det_one_eq_one,
    Finset.sum_mul, smul_mul_assoc] at h3
  simp only [h2, smul_sub, Finset.sum_sub_distrib, ← h3, sub_zero]

end almost_complex_lattice_automorphic.group_action_analytic_solution
