import Proofs.analytic_diophantine_approx
import Proofs.growth_bound_lattice_tools

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus
open MvPolynomial Complex Matrix
open scoped Real
variable {a m m' n q R R' : ℕ} {S : Set (V a)}

section
variable {f : V a → V m} {g g' : V a → ℂ}
theorem relation_lift_along_embedding {F : V a → V m'} (ρ : Fin m → Fin m') (e : ∀ x i, F x (ρ i) = f x i) (hR : R ≤ R') (h : transcendental_witness R S f g) : transcendental_witness R' S F g := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨rename ρ P, ((totalDegree_rename_le ρ P).trans h1).trans hR, fun x hx => by
    rw [h2 x hx, eval_rename, show F x ∘ ρ = f x from funext (e x)]⟩
theorem relation_substitution (h : transcendental_witness R S f g) (e : ∀ x ∈ S, g' x = g x) : transcendental_witness R S f g' :=
  h.imp fun _ h => ⟨h.1, fun x hx => (e x hx).trans (h.2 x hx)⟩
theorem constant_function_satisfies_relation (c : ℂ) : transcendental_witness R S f fun _ => c := ⟨C c, by simp, fun _ _ => (eval_C c).symm⟩
theorem scalar_multiple_preserves_relation (i : Fin m) (c : ℂ) (h : transcendental_witness R S f g) : transcendental_witness (R + 1) S f fun x => c * f x i * g x := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨C c * X i * P, (totalDegree_mul _ _).trans ?_, fun x hx => by simp [h2 x hx]⟩
  have := totalDegree_mul (C c : MvPolynomial (Fin m) ℂ) (X i)
  rw [totalDegree_C, totalDegree_X] at this
  omega

theorem analytic_derivatives_imply_relation (h : ∀ i, AnalyticOnNhd ℂ (f · i) S ∧ ∀ j, transcendental_witness R S f fun x => fderiv ℂ (f · i) x (Pi.single j 1)) : analytic_with_poly_derivatives R S f := by
  have analytic : AnalyticOnNhd ℂ f S := fun x hx => AnalyticAt.pi fun i => (h i).1 x hx
  exact ⟨analytic, fun i j => relation_substitution ((h i).2 j) fun x hx => by rw [fderiv_apply (analytic x hx).differentiableAt]; rfl⟩
end

theorem coefficient_analytic (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => z i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt z
theorem exp_scaled_coordinate_analytic (c : ℂ) (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => exp (c * z i)) z :=
  (analyticAt_const.mul (coefficient_analytic i z)).cexp'
theorem fderiv_exp_scaled_coordinate (c : ℂ) (i : Fin a) (z v : V a) : fderiv ℂ (fun z : V a => exp (c * z i)) z v = c * v i * exp (c * z i) * 1 := by
  rw [((hasFDerivAt_apply i z).const_mul c).cexp.fderiv]
  simp [mul_comm]
theorem torus_param_analytic (z : V a) : AnalyticAt ℂ exp_decay_factor z := AnalyticAt.pi fun i => exp_scaled_coordinate_analytic _ i z
theorem fderiv_torus_param_partial (z : V a) (j : Fin a) : fderiv ℂ exp_decay_factor z (Pi.single j 1) = (2 * π * I * exp_decay_factor z j) • Pi.single j 1 := funext fun i => by
  refine (DFunLike.congr_fun (fderiv_apply (torus_param_analytic z).differentiableAt i) _).symm.trans ((fderiv_exp_scaled_coordinate _ i z _).trans ?_)
  rcases eq_or_ne i j with rfl | h
  · simp [exp_decay_factor]
  · simp [h]
theorem inverse_torus_coord_is_neg_exp (z : V a) (j : Fin a) : (exp_decay_factor z j)⁻¹ = exp (-(2 * π * I) * z j) := by rw [neg_mul, exp_neg, exp_decay_factor]
theorem norm_exp_2pi_i_w (w : ℂ) : ‖exp (2 * π * I * w)‖ = Real.exp (-(2 * π) * w.im) := by rw [norm_exp]; simp
theorem rational_in_intermediate_field {z : V a} (h : z ∈ full_partition_conditions (3 / 4) a) : exp_decay_factor z ∈ subspace_data_structure 1000 a := fun j => ⟨exp_ne_zero _, by
  rw [exp_decay_factor, norm_exp_2pi_i_w]
  have reduction_coordinate_height_dichotomy : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem subset_thickened {z : V a} (h : z ∈ bounded_strip_region a) : z ∈ full_partition_conditions (3 / 4) a := fun j => by linarith [(h j).2]

def combined_map_def (f : V a → V m) (z : V a) : V (m + a + (a + a)) :=
  Fin.append (Fin.append (f (exp_decay_factor z)) (exp_decay_factor z)) (Fin.append (fun j => (exp_decay_factor z j)⁻¹) z)

section
variable {f : V a → V m}
theorem property_holds_for_combined_components {P : (V a → ℂ) → Prop} (h1 : ∀ i, P fun z => f (exp_decay_factor z) i) (h2 : ∀ j, P (exp_decay_factor · j)) (h3 : ∀ j, P fun z => (exp_decay_factor z j)⁻¹)
    (h4 : ∀ j, P (· j)) (i : Fin (m + a + (a + a))) : P (combined_map_def f · i) := by
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
    simp only [combined_map_def, Fin.append_left, Fin.append_right]
  exacts [h1 i, h2 i, h3 i, h4 i]
theorem combined_map_f_component (z : V a) (i : Fin m) : combined_map_def f z ((i.castAdd a).castAdd _) = f (exp_decay_factor z) i := by simp only [combined_map_def, Fin.append_left]
theorem combined_map_torus_component (z : V a) (j : Fin a) : combined_map_def f z ((j.natAdd m).castAdd _) = exp_decay_factor z j := by simp only [combined_map_def, Fin.append_left, Fin.append_right]
theorem reindex_castAdd_natAdd_eq_inv (z : V a) (j : Fin a) : combined_map_def f z ((j.castAdd a).natAdd _) = (exp_decay_factor z j)⁻¹ := by simp only [combined_map_def, Fin.append_left, Fin.append_right]
theorem reindex_natAdd_natAdd_eq_eval (z : V a) (j : Fin a) : combined_map_def f z ((j.natAdd a).natAdd _) = z j := by simp only [combined_map_def, Fin.append_right]

theorem analytic_and_bounded_derivative_of_reindexed_f (h : analytic_with_poly_derivatives R (subspace_data_structure 1000 a) f) : ∀ i, AnalyticOnNhd ℂ (combined_map_def f · i) (full_partition_conditions (3 / 4) a) ∧
    ∀ j, transcendental_witness (R + 1) (full_partition_conditions (3 / 4) a) (combined_map_def f) fun x => fderiv ℂ (combined_map_def f · i) x (Pi.single j 1) := by
  refine (property_holds_for_combined_components (P := fun g => AnalyticOnNhd ℂ g (full_partition_conditions (3 / 4) a) ∧
    ∀ j, transcendental_witness (R + 1) (full_partition_conditions (3 / 4) a) (combined_map_def f) fun x => fderiv ℂ g x (Pi.single j 1)) (fun i => ⟨fun z hz => ?_, fun j => ?_⟩)
      (fun i => ⟨fun z _ => exp_scaled_coordinate_analytic _ i z, fun j => ?_⟩) (fun i => ?_) fun i => ⟨fun z _ => coefficient_analytic i z, fun j => ?_⟩)
  · exact (coefficient_analytic i _).comp ((h.1 _ (rational_in_intermediate_field hz)).comp (torus_param_analytic z))
  · obtain ⟨P, h1, h2⟩ := h.2 i j
    refine relation_substitution (scalar_multiple_preserves_relation ((j.natAdd m).castAdd _) (2 * π * I) (relation_lift_along_embedding (f := fun z => f (exp_decay_factor z)) _ combined_map_f_component le_rfl
      ⟨P, h1, fun z hz => h2 _ (rational_in_intermediate_field hz)⟩)) fun z hz => ?_
    have d := (h.1 _ (rational_in_intermediate_field hz)).differentiableAt
    have e := (torus_param_analytic z).differentiableAt
    rw [fderiv_apply (d.fun_comp' z e), fderiv_fun_comp z d e, combined_map_torus_component]
    simp [fderiv_torus_param_partial]
  · exact relation_substitution (scalar_multiple_preserves_relation ((i.natAdd m).castAdd _) _ (constant_function_satisfies_relation 1)) fun z _ => by rw [combined_map_torus_component]; exact fderiv_exp_scaled_coordinate _ i z _
  · simp only [inverse_torus_coord_is_neg_exp]
    exact ⟨fun z _ => exp_scaled_coordinate_analytic _ i z, fun j => relation_substitution (scalar_multiple_preserves_relation ((i.castAdd a).natAdd _) _ (constant_function_satisfies_relation 1)) fun z _ => by
      rw [reindex_castAdd_natAdd_eq_inv, inverse_torus_coord_is_neg_exp]; exact fderiv_exp_scaled_coordinate _ i z _⟩
  · exact relation_substitution (constant_function_satisfies_relation ((Pi.single j 1 : V a) i)) fun z _ => by rw [(hasFDerivAt_apply i z).fderiv]; rfl

theorem analytic_and_bounded_derivative_of_composed_f (h : analytic_with_poly_derivatives R (subspace_data_structure 1000 a) f) (i : Fin m) : AnalyticOnNhd ℂ (fun z => f (exp_decay_factor z) i) (full_partition_conditions (3 / 4) a) ∧
    ∀ j, transcendental_witness (R + 1) (full_partition_conditions (3 / 4) a) (combined_map_def f) fun x => fderiv ℂ (fun z => f (exp_decay_factor z) i) x (Pi.single j 1) := by
  simpa only [combined_map_f_component] using analytic_and_bounded_derivative_of_reindexed_f h ((i.castAdd a).castAdd _)

theorem bounded_on_S_coordinate_inverse_and_composition (j : Fin a) : transcendental_witness (R + 1) S (combined_map_def f) (· j) ∧ transcendental_witness (R + 1) S (combined_map_def f) (exp_decay_factor · j) ∧ transcendental_witness (R + 1) S (combined_map_def f) fun z => (exp_decay_factor z j)⁻¹ :=
  ⟨relation_substitution (scalar_multiple_preserves_relation ((j.natAdd a).natAdd _) 1 (constant_function_satisfies_relation 1)) fun z _ => by rw [reindex_natAdd_natAdd_eq_eval, one_mul, mul_one],
    relation_substitution (scalar_multiple_preserves_relation ((j.natAdd m).castAdd _) 1 (constant_function_satisfies_relation 1)) fun z _ => by rw [combined_map_torus_component, one_mul, mul_one],
    relation_substitution (scalar_multiple_preserves_relation ((j.castAdd a).natAdd _) 1 (constant_function_satisfies_relation 1)) fun z _ => by rw [reindex_castAdd_natAdd_eq_inv, one_mul, mul_one]⟩

theorem bounded_transfer_via_append {G : V a → complex_matrix_analytic_diophantine_approximation n q} (h : zeta_measure_structure R (fun z => Fin.append (f (exp_decay_factor z)) (exp_decay_factor z)) G) : zeta_measure_structure (R + 1) (combined_map_def f) G := fun j =>
  (h j).imp fun _ h => ⟨fun i k => relation_lift_along_embedding (Fin.castAdd _) (fun z i => by simp only [combined_map_def, Fin.append_left]) R.le_succ (h.1 i k), h.2⟩

theorem analytic_on_open_set_of_bounded {g : V a → ℂ} (hS : IsOpen S) (hf : AnalyticOnNhd ℂ f S) (h : transcendental_witness R S f g) : AnalyticOnNhd ℂ g S := by
  obtain ⟨P, -, h2⟩ := h
  exact (AnalyticOnNhd.aeval_mvPolynomial (f := f) (fun i z hz => (coefficient_analytic i _).comp (hf z hz)) P).congr hS fun z hz => (h2 z hz).symm
end

theorem set_is_open_analytic_quotient_lift (η : ℝ) : IsOpen (full_partition_conditions η a) := by
  rw [full_partition_conditions, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_im.comp (continuous_apply j))

theorem bounded_monotone_in_radius {G : V a → complex_matrix_analytic_diophantine_approximation n q} {G' : V a → complex_matrix_analytic_diophantine_approximation q n} {T : Fin a → algebraic_structure_data_centralizer_adjoin_approximation n} (h : cell_lifting_data R G G' T) (hR : R ≤ R') : cell_lifting_data R' G G' T := by
  have r : (R : ℝ) ≤ R' := Nat.cast_le.2 hR
  refine ⟨⟨h.dim.1.trans hR, h.dim.2.1.trans hR, h.dim.2.2.trans hR⟩, h.analytic,
    fun j => ⟨(h.teichm_ller_lift j).1, (h.teichm_ller_lift j).2.1, fun i k => ((h.teichm_ller_lift j).2.2 i k).trans r⟩, h.affine_transform, fun z hz hr i k => ?_⟩
  have s : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => by linarith [hz j]
  have : R * Real.exp (R * ∑ j, ((z j).im + 1)) ≤ R' * Real.exp (R' * ∑ j, ((z j).im + 1)) := by gcongr
  exact ⟨(h.to_onnf_abbrev z hz hr i k).1.trans this, (h.to_onnf_abbrev z hz hr i k).2.trans this⟩

theorem mvpoly_vanishes_on_torus {P : MvPolynomial (Fin a) ℂ} (h : ∀ z ∈ bounded_strip_region a, eval (exp_decay_factor z) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ => (fun y : ℝ => exp (2 * π * I * (y * I))) '' Set.Ioi 0) (fun p => ?_) fun x hx => ?_
  · refine (Set.Ioi_infinite 0).image fun u _ v _ huv => ?_
    have := congrArg norm huv
    simp only [norm_exp_2pi_i_w, Real.exp_eq_exp] at this
    simpa using this
  · choose u hu hu' using fun p => hx p (Set.mem_univ p)
    rw [map_zero, ← h (fun j => u j * I) fun j => ⟨by simp, by simpa using lt_trans (by norm_num) (hu j)⟩]
    congr 2
    exact funext fun p => (hu' p).symm

theorem total_degree_bound_from_boundedness {s : ℕ} {ζ : V s} {κ : Type} {Q : MvPolynomial κ ℂ} (h : is_algebraic_relation ζ R Q) : Q.totalDegree ≤ R := by
  obtain ⟨P, h, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [show algebraMap ℤ (MvPolynomial κ ℂ) (P.coeff d) = C (P.coeff d : ℂ) by simp, totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
    ((le_totalDegree hd).trans h.1))
  rcases i with i | i <;> simp

theorem near_identity_matrix_det_and_inverse_bound {c : algebraic_structure_data_centralizer_adjoin_approximation n} (h : ∀ i k, ‖(c - 1 : algebraic_structure_data_centralizer_adjoin_approximation n) i k‖ ≤ 1 / (2 * n)) :
    c.det ≠ 0 ∧ ∀ i k, ‖c i k‖ ≤ 2 ∧ ‖c⁻¹ i k‖ ≤ 2 := by
  have k : ∀ v, ‖v‖ ≤ 2 * ‖c *ᵥ v‖ := fun v => by
    have : ‖(c - 1) *ᵥ v‖ ≤ ‖v‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        norm_mul_le_of_le (h i k) (norm_le_pi_norm v k)).trans_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [sub_mulVec, one_mulVec] at this
    linarith [norm_sub_norm_le v (c *ᵥ v), norm_sub_rev v (c *ᵥ v)]
  have d : c.det ≠ 0 := fun d => by
    obtain ⟨v, v0, boolean_component_weight⟩ := exists_mulVec_eq_zero_iff.2 d
    exact v0 (norm_le_zero_iff.1 (by simpa [boolean_component_weight] using k v))
  refine ⟨d, fun i l => ⟨?_, ?_⟩⟩
  · have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 i.pos
    have : ‖(1 : algebraic_structure_data_centralizer_adjoin_approximation n) i l‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    have e : (1 : ℝ) / (2 * n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith [h i l, norm_sub_norm_le (c i l) ((1 : algebraic_structure_data_centralizer_adjoin_approximation n) i l), show ‖(c - 1 : algebraic_structure_data_centralizer_adjoin_approximation n) i l‖ = ‖c i l - (1 : algebraic_structure_data_centralizer_adjoin_approximation n) i l‖ from rfl]
  · have := k (c⁻¹ *ᵥ Pi.single l 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, Pi.norm_single, norm_one, mul_one, mulVec_single_one] at this
    exact (norm_le_pi_norm (c⁻¹.col l) i).trans this

theorem conjugate_sandwich_eq_id {G : complex_matrix_analytic_diophantine_approximation n q} {B : complex_matrix_analytic_diophantine_approximation q n} {κ : algebraic_structure_data_centralizer_adjoin_approximation n} (hκ : κ.det ≠ 0) (h : (G * B).det ≠ 0) : (Bᵀ * (Gᵀ * κ * G) * B).det ≠ 0 ∧
    G * B * ((Bᵀ * (Gᵀ * κ * G) * B).det⁻¹ • (Bᵀ * (Gᵀ * κ * G) * B).adjugate * (Bᵀ * (Gᵀ * κ * G))) = G := by
  have e : Bᵀ * (Gᵀ * κ * G) = (G * B)ᵀ * κ * G := by simp only [transpose_mul, Matrix.mul_assoc]
  have d : ((G * B)ᵀ * κ).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero h hκ
  rw [e, Matrix.mul_assoc _ G B]
  generalize G * B = c at *
  generalize cᵀ * κ = u at *
  refine ⟨det_mul u c ▸ mul_ne_zero d h, ?_⟩
  rw [← Ring.inverse_eq_inv', ← Matrix.inv_def, Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h.isUnit,
    nonsing_inv_mul_cancel_left _ _ d.isUnit]

theorem a_le_t_minus_invR_times_J_with_Q {x : ℕ} (h : x ^ 4 ≤ 2 ^ x) : x ^ 4 ≤ A 1 x := by
  have := ack_mono_left x (show 3 ≤ 6 by norm_num)
  simp only [ack_three, pow_add] at this
  have p := Nat.two_pow_pos x
  exact h.trans (le_trans (by omega) this)

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus

namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus
open Complex Matrix Finset
open approximation_growth_bounds (re_im_in_power_of_W bounded_degree_property_approximation_growth_bounds smooth_complex_function partial_derivative_complex complex_valued_function)
open approximation_growth_bounds.analysis_matrix_tools hiding exp_decay_factor mvpoly_vanishes_on_torus
open zero_count_main (bracket_structure W list_is_alpha_good chain_of_boxes)
open scoped Real ContDiff
variable {J : Type} [Fintype J] [DecidableEq J] {a m n q b B c : ℕ} {L : List (bracket_structure J)} {z : (J → ℝ) → V a}

structure cartan_matrix_condition (L : List (bracket_structure J)) (z : (J → ℝ) → V a) (d : ℕ) : Prop where
  partial_in_weierstrass : list_is_alpha_good d L
  analytic : ContDiff ℝ ω z
  t_is_divisible_by_p : Set.range z = bounded_strip_region a
  w : ∀ j, re_im_in_power_of_W L d (z · j) ∧ (re_im_in_power_of_W L d fun t => exp_decay_factor (z t) j) ∧ (re_im_in_power_of_W L d fun t => (exp_decay_factor (z t) j)⁻¹) ∧
    (fun t => Real.exp (-π * (z t j).im)) ∈ W L ^ d

theorem cartan_matrix_condition.pair_set_bounded_dependence_structure (h : cartan_matrix_condition L z b) (t : J → ℝ) : z t ∈ bounded_strip_region a := h.t_is_divisible_by_p ▸ Set.mem_range_self t
theorem cartan_matrix_condition.up (h : cartan_matrix_condition L z b) {L' : List (bracket_structure J)} {d : ℕ} (hL : ∀ u ∈ L, u ∈ L') (hd : b ≤ d) (hn : list_is_alpha_good d L') : cartan_matrix_condition L' z d :=
  ⟨hn, h.analytic, h.t_is_divisible_by_p, fun j => ⟨degree_monotonicity_analysis_matrix_tools (lattice_extension hL (h.w j).1) hd, degree_monotonicity_analysis_matrix_tools (lattice_extension hL (h.w j).2.1) hd, degree_monotonicity_analysis_matrix_tools (lattice_extension hL (h.w j).2.2.1) hd,
    zero_count_main.A.up hd (zero_count_main.A.sub_2 hL (h.w j).2.2.2)⟩⟩

omit [DecidableEq J] in
theorem chain_rule_cont_diff (h : ContDiff ℝ ω z) {g : V a → ℂ} {t : J → ℝ} (hg : DifferentiableAt ℂ g (z t)) (ξ : J → ℝ) :
    fderiv ℝ (fun t => g (z t)) t ξ = ∑ k, fderiv ℝ (z · k) t ξ * fderiv ℂ g (z t) (Pi.single k 1) := by
  have d := h.differentiable (by simp) t
  rw [(chain_rule_complex_real hg d ξ).2, pi_eq_sum_univ' (fderiv ℝ z t ξ), map_sum]
  simp only [map_smul, smul_eq_mul, fderiv_apply d]
  rfl

theorem g_inverse_lipschitz {w : V a} (h : w ∈ bounded_strip_region a) (k : Fin a) : Real.exp (-π * (w k).im) ≤ 3 :=
  (Real.exp_le_exp.2 (show _ ≤ (1 : ℝ) by nlinarith [(h k).2, Real.pi_le_four, Real.pi_pos])).trans (by linarith [Real.exp_one_lt_d9])

omit [DecidableEq J] in
theorem fderiv_exp_im_bound (h : ContDiff ℝ ω z) {t : J → ℝ} (hz : z t ∈ bounded_strip_region a) (k : Fin a) (ξ : J → ℝ) :
    ‖fderiv ℝ (z · k) t ξ‖ * Real.exp (-π * (z t k).im) ≤
      3 * (|fderiv ℝ (fun t => (z t k).re) t ξ| + |fderiv ℝ (fun t => Real.exp (-π * (z t k).im)) t ξ|) := by
  have d : DifferentiableAt ℝ (z · k) t := differentiableAt_pi.1 (h.differentiable (by simp) t) k
  have d1 : DifferentiableAt ℝ (fun t => (z t k).re) t := reCLM.differentiableAt.comp t d
  have d2 : DifferentiableAt ℝ (fun t => (z t k).im) t := imCLM.differentiableAt.comp t d
  have e1 := fderiv_complex_sum_triangle (ξ := ξ) d1 d2
  simp only [re_add_im] at e1
  have E := g_inverse_lipschitz hz k
  have mu_prime_at_base := Real.exp_pos (-π * (z t k).im)
  rw [chain_rule_fderiv d2 (h := fun s => Real.exp (-π * s)) ((hasDerivAt_id' _).const_mul (-π)).exp ξ, abs_mul, abs_mul, abs_of_pos mu_prime_at_base,
    mul_one, abs_neg, abs_of_pos Real.pi_pos]
  have height_zero_real := mul_nonneg mu_prime_at_base.le (abs_nonneg (fderiv ℝ (fun t => (z t k).im) t ξ))
  nlinarith [mul_le_mul_of_nonneg_right e1 mu_prime_at_base.le, mul_nonneg (abs_nonneg (fderiv ℝ (fun t => (z t k).re) t ξ)) (sub_nonneg.2 E),
    mul_nonneg height_zero_real (sub_nonneg.2 Real.two_le_pi)]

theorem smoothness_transfer_under_map (h_degree_bound_3 : approximation_growth_bounds.degree_bound_closure_properties_approximation_growth_bounds) {S : Set (V a)} {F : V a → V m} {g : V a → ℂ} {R : ℕ} (h : ∀ t, z t ∈ S) (hR : R ≤ b)
    (hF : ∀ i, re_im_in_power_of_W L b fun t => F (z t) i) (hg : transcendental_witness R S F g) : re_im_in_power_of_W L (b * b) fun t => g (z t) := by
  obtain ⟨P, h1, h2⟩ := hg
  simp only [h2 _ (h _)]
  exact (h_degree_bound_3 _ L b b 0 0).2.2.2.1 _ _ P hF (h1.trans hR)

theorem mixed_sub (adj : approximation_growth_bounds.list_extension_degree_bound) (h_degree_bound_3 : approximation_growth_bounds.degree_bound_closure_properties_approximation_growth_bounds) (h : cartan_matrix_condition L z b) (hK : bounded_degree_property_approximation_growth_bounds L c B) (hb : 16 ≤ b) (hB : b * b ≤ B) {R s : ℕ} {ζ : V s}
    {f : V a → V m} (hR : R + 1 ≤ b) (hm : m ≤ R) (hN : analytic_with_poly_derivatives R (subspace_data_structure 1000 a) f) (hA : ∀ i, is_vanishing_on_set ζ R (subspace_data_structure 1000 a) (f · i)) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i, re_im_in_power_of_W L' b fun t => combined_map_def f (z t) i) ∧ list_is_alpha_good (3 * (b * b)) L' ∧ bounded_degree_property_approximation_growth_bounds L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (h_degree_bound_3 _ L (3 * (b * b)) 0 0 0).2.2.2.2 (Fin m) fun i t => f (exp_decay_factor (z t)) i
  have tb := fun t => subset_thickened (h.pair_set_bounded_dependence_structure t)
  have analytic : ∀ i, ContDiff ℝ ω fun t => f (exp_decay_factor (z t)) i := fun i => contDiff_composition_analytic (fun t => (analytic_and_bounded_derivative_of_composed_f hN i).1 _ (tb t)) h.analytic
  have bound_iterated : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have Q := fun i => show ∃ Q : ℕ → complex_valued_function J, (∀ k, re_im_in_power_of_W L B (Q k) ∧ ContDiff ℝ ω (Q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), Q k t * f (exp_decay_factor (z t)) i ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * Q (k + 1) t * f (exp_decay_factor (z t)) i ^ k ≠ 0 by
    obtain ⟨P, p1, p0, p2⟩ := hA i
    obtain ⟨r, r1, r2, ⟨k, minimum_exponential_sum_implies_zero_derivative⟩, fin24_to_fin4_integer_table⟩ := coeff_existence_over_K p0 ((total_degree_bound_from_boundedness p1).trans (show R ≤ b by omega)) (show b ≤ B by omega)
    refine inst_mem_setOf (P := fun g => re_im_in_power_of_W L B g ∧ ContDiff ℝ ω g) (fun c _ h => ⟨scalar_mult_of_bounded_function c h.1, contDiff_const.mul h.2⟩) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (exp_decay_factor (z t)) (r k))
      (fun k => ⟨degree_monotonicity_analysis_matrix_tools ((h_degree_bound_3 _ L b b 0 0).2.2.2.1 _ _ (r k) (fun j => (h.w j).2.1) (r1 k)) hB,
        contDiff_composition_analytic (f := fun w => MvPolynomial.eval (exp_decay_factor w) (r k)) (fun t => analytic_on_open_set_of_bounded isOpen_univ (fun w _ => torus_param_analytic w) ⟨r k, r1 k, fun _ _ => rfl⟩ _ trivial) h.analytic⟩)
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => minimum_exponential_sum_implies_zero_derivative (mvpoly_vanishes_on_torus ?_)⟩
    · rw [fin24_to_fin4_integer_table]
      exact p2 _ (rational_in_intermediate_field (tb t))
    · rw [← h.t_is_divisible_by_p]
      rintro _ ⟨t, rfl⟩
      exact e t
  choose Q q_bracket_bound pm_identity ev_negation_identity using Q
  have frobenius_good_structure : ∀ i, re_im_in_power_of_W L' b fun t => combined_map_def f (z t) i := property_holds_for_combined_components (P := fun g => re_im_in_power_of_W L' b fun t => g (z t)) (fun i => degree_monotonicity_analysis_matrix_tools (a3 i) (by omega))
    (fun j => lattice_extension a2 (h.w j).2.1) (fun j => lattice_extension a2 (h.w j).2.2.1) fun j => lattice_extension a2 (h.w j).1
  refine ⟨L', a2, frobenius_good_structure, a_le_t_minus_invR_times_J_with_Q (monotonicity_of_relation_in_D h.partial_in_weierstrass (by omega)) fun i => ⟨fun _ => (analytic i).of_le le_top, fun j => ?_⟩,
    adj _ L L' c B _ _ Q (by omega) hK (fun u hu => (h.partial_in_weierstrass u hu).1) (by rw [Fintype.card_fin]; omega)
      (fun i _ => (analytic i).of_le le_top) (fun i k => (q_bracket_bound i k).1) pm_identity (fun i => nonzero_eval_dense (ContDiff.sum fun k _ =>
        (contDiff_const.mul (q_bracket_bound i _).2).mul ((analytic i).pow k)) (ev_negation_identity i)) a1⟩
  rw [show partial_derivative_complex j (fun t => f (exp_decay_factor (z t)) i) = _ from funext fun t => chain_rule_cont_diff h.analytic ((analytic_and_bounded_derivative_of_composed_f hN i).1 _ (tb t)).differentiableAt _]
  exact finite_sum_of_bounded_functions _ fun k => degree_monotonicity_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools (lattice_extension a2 ((relation_decomposition_with_shift h_degree_bound_3 (h.w k).1 h.partial_in_weierstrass).2 j))
    (smoothness_transfer_under_map h_degree_bound_3 tb hR frobenius_good_structure ((analytic_and_bounded_derivative_of_composed_f hN i).2 k))) (by omega)

theorem matrix_inverse_approximation (adj : approximation_growth_bounds.list_extension_degree_bound) (lin : approximation_growth_bounds.bounded_coefficient_growth) (h_degree_bound_3 : approximation_growth_bounds.degree_bound_closure_properties_approximation_growth_bounds) {L₀ : List (bracket_structure J)} (h : cartan_matrix_condition L₀ z b) (hb : 16 ≤ b)
    (hB : 16 * (b * (b * b)) ≤ B) (ha : a ≤ b) (hn : n ≤ b) {F : V a → V m} {G : V a → complex_matrix_analytic_diophantine_approximation n q} {β : V a → complex_matrix_analytic_diophantine_approximation q n} {κ : algebraic_structure_data_centralizer_adjoin_approximation n} {R : ℕ}
    (hR : R ≤ b) (pair_nb_condition : AnalyticOnNhd ℂ F (full_partition_conditions (3 / 4) a)) (apply_martingale_transform : ∀ i k, AnalyticOnNhd ℂ (G · i k) (full_partition_conditions (3 / 4) a)) (hS : zeta_measure_structure R F G)
    (hκ : κ.det ≠ 0) (hΓ : ∀ i k, transcendental_witness R (full_partition_conditions (3 / 4) a) F fun z => ((G z)ᵀ * κ * G z : algebraic_structure_data_centralizer_adjoin_approximation q) i k)
    (hβ : ∀ i k, transcendental_witness b (full_partition_conditions (3 / 4) a) F (β · i k)) (extract_witness_from_existential_bounded_field_degree_framework : ∀ z ∈ bounded_strip_region a, ∀ i k, ‖(G z * β z - 1 : algebraic_structure_data_centralizer_adjoin_approximation n) i k‖ ≤ 1 / (2 * n) ∧
      ∀ j, ‖fderiv ℂ (fun w => (G w * β w : algebraic_structure_data_centralizer_adjoin_approximation n) i k) z (Pi.single j 1)‖ ≤ b * Real.exp (-π * (z j).im))
    (l1 : ∀ u ∈ L₀, u ∈ L) (choice_q_H_pi_bound : ∀ i, re_im_in_power_of_W L b fun t => F (z t) i) (m_divisible_by_three : list_is_alpha_good (3 * (b * b)) L) (choice_cp_log_q_bound : bounded_degree_property_approximation_growth_bounds L (c + 1) B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i k, re_im_in_power_of_W L' B fun t => G (z t) i k) ∧ list_is_alpha_good B L' ∧ bounded_degree_property_approximation_growth_bounds L' (c + 6) B := by
  have tb := fun t => subset_thickened (h.pair_set_bounded_dependence_structure t)
  have bound_iterated : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have k_leq_R_bound : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have card_le_two_pow_T : Fintype.card (Fin n) * (b * b + b * b + b * b) ≤ 3 * (b * (b * b)) := by
    rw [Fintype.card_fin]; exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  have n1 := fun t => near_identity_matrix_det_and_inverse_bound fun i k => (extract_witness_from_existential_bounded_field_degree_framework _ (h.pair_set_bounded_dependence_structure t) i k).1
  have make_tuple := fun t => conjugate_sandwich_eq_id hκ (n1 t).1
  have h_lex_value : ∀ i k, re_im_in_power_of_W L (b * b) fun t => β (z t) i k := fun i k => smoothness_transfer_under_map h_degree_bound_3 tb le_rfl choice_q_H_pi_bound (hβ i k)
  have w_of_EE_identity := matrix_product_entry_bounded (P := fun t => (β (z t))ᵀ) (fun i k => h_lex_value k i) fun i k => smoothness_transfer_under_map h_degree_bound_3 tb hR choice_q_H_pi_bound (hΓ i k)
  have w_of_WEx_identity := matrix_product_entry_bounded w_of_EE_identity h_lex_value
  obtain ⟨L₂, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := extend_set_with_inverse_relation adj h_degree_bound_3 (by omega) (by omega) (degree_monotonicity_analysis_matrix_tools (determinant_bounded w_of_WEx_identity) card_le_two_pow_T) (fun t => (make_tuple t).1)
    (monotonicity_of_relation_in_D m_divisible_by_three (by omega)) choice_cp_log_q_bound
  obtain ⟨X, total_bound_3, matrix_rank_factorization⟩ : ∃ X : (J → ℝ) → complex_matrix_analytic_diophantine_approximation n q, (∀ i k, re_im_in_power_of_W L₂ (5 * (b * (b * b))) fun t => X t i k) ∧
      ∀ t, G (z t) * β (z t) * X t = G (z t) :=
    ⟨_, fun i k => degree_monotonicity_analysis_matrix_tools (matrix_product_entry_bounded (fun i k => product_of_bounded_functions_analysis_matrix_tools s2 (lattice_extension s1 (degree_monotonicity_analysis_matrix_tools (adjugate_entry_bounded w_of_WEx_identity i k) card_le_two_pow_T))) (fun i k => lattice_extension s1 (w_of_EE_identity i k)) i k)
      (by omega), fun t => (make_tuple t).2⟩
  have action_preserves_C : ∀ t i k, AnalyticAt ℂ (fun w => (G w * β w : algebraic_structure_data_centralizer_adjoin_approximation n) i k) (z t) := fun t i k => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (apply_martingale_transform i l _ (tb t)).mul (analytic_on_open_set_of_bounded (set_is_open_analytic_quotient_lift _) pair_nb_condition (hβ l k) _ (tb t))
  have analytic : ∀ i k, smooth_complex_function fun t => (G (z t) * β (z t) : algebraic_structure_data_centralizer_adjoin_approximation n) i k := fun i k _ => (contDiff_composition_analytic (fun t => action_preserves_C t i k) h.analytic).of_le le_top
  choose Ω one_le_I_one one_le_two_pow_nat using hS
  obtain ⟨O, hO⟩ : ∃ O : J → (J → ℝ) → algebraic_structure_data_centralizer_adjoin_approximation n, O = fun j t => X t *
    ((∑ k, partial_derivative_complex j (z · k) t • Ω k (z t)) * β (z t) + of fun i k => partial_derivative_complex j (fun t => β (z t) i k) t) := ⟨_, rfl⟩
  have valuation_subring_def_valuation_subring_approximation_5 : ∀ j i k, re_im_in_power_of_W L₂ (6 * (b * (b * b))) fun t => O j t i k := fun j i k => by
    rw [hO]
    refine degree_monotonicity_analysis_matrix_tools (matrix_product_entry_bounded total_bound_3 (D' := b * b + 3 * (b * b)) (fun i k => lattice_extension s1 ?_) i k) (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine sum_of_bounded_functions (degree_monotonicity_analysis_matrix_tools (matrix_product_entry_bounded (D := b + b + b * b) (fun i k => ?_) h_lex_value i k) (by omega)) ((relation_decomposition_with_shift h_degree_bound_3 (h_lex_value i k) m_divisible_by_three).2 j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact finite_sum_of_bounded_functions _ fun l => product_of_bounded_functions_analysis_matrix_tools (lattice_extension l1 ((relation_decomposition_with_shift h_degree_bound_3 (h.w l).1 h.partial_in_weierstrass).2 j)) (smoothness_transfer_under_map h_degree_bound_3 tb hR choice_q_H_pi_bound (one_le_I_one l i k))
  have subring_def : ∀ j t i k, partial_derivative_complex j (fun t => (G (z t) * β (z t) : algebraic_structure_data_centralizer_adjoin_approximation n) i k) t = (G (z t) * β (z t) * O j t : algebraic_structure_data_centralizer_adjoin_approximation n) i k := fun j t i k => by
    have e : (of fun i k => fderiv ℝ (fun t => G (z t) i k) t (Pi.single j 1)) =
        G (z t) * ∑ k, partial_derivative_complex j (z · k) t • Ω k (z t) := Matrix.ext fun i k => by
      refine (chain_rule_cont_diff h.analytic (apply_martingale_transform i k _ (tb t)).differentiableAt _).trans ?_
      simp only [one_le_two_pow_nat _ _ (tb t), Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, partial_derivative_complex]
    rw [hO, ← Matrix.mul_assoc, matrix_rank_factorization, Matrix.mul_add, ← Matrix.mul_assoc, ← e]
    exact fderiv_matrix_product (fun i k => (chain_rule_complex_real (apply_martingale_transform i k _ (tb t)).differentiableAt (h.analytic.differentiable (by simp) t) 0).1)
      (fun i k => ((relation_decomposition_with_shift h_degree_bound_3 (h_lex_value i k) m_divisible_by_three).1 1).differentiable one_ne_zero t) i k
  obtain ⟨L', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (h_degree_bound_3 _ L₂ B 0 0 0).2.2.2.2 _ fun (p : Fin n × Fin n) t => (G (z t) * β (z t) : algebraic_structure_data_centralizer_adjoin_approximation n) p.1 p.2
  have shift_two : list_is_alpha_good B L₂ := monotonicity_of_relation_in_D cancellation_mod_three (by omega)
  have general_block_matrix : 3 * (b : ℝ) ≤ B := by exact_mod_cast (show 3 * b ≤ B by omega)
  have index_three : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h2 := h.up (fun u hu => s1 u (l1 u hu)) (show b ≤ B by omega) shift_two
  refine ⟨L', fun u hu => a2 u (s1 u hu), fun i k => ?_, a_le_t_minus_invR_times_J_with_Q shift_two fun p => ⟨analytic _ _, fun j => ?_⟩,
    lin _ L₂ L' _ B (Fin n) (Fin a ⊕ Fin a) (fun t => G (z t) * β (z t)) (fun t => (G (z t) * β (z t))⁻¹) O
      (Sum.elim (fun j t => (z t j).re) fun j t => Real.exp (-π * (z t j).im)) (by omega) (by omega) existence_bound_nat_param shift_two
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_sum, Fintype.card_fin]; omega) analytic (fun j i k => degree_monotonicity_analysis_matrix_tools (valuation_subring_def_valuation_subring_approximation_5 j i k) (by omega)) subring_def
      (fun t => ⟨mul_nonsing_inv _ (n1 t).1.isUnit, fun i k => ⟨by linarith [((n1 t).2 i k).1], by linarith [((n1 t).2 i k).2]⟩⟩)
      (fun l => ?_) (fun t ξ i k => ?_) a1⟩
  · rw [show (fun t => G (z t) i k) = _ from funext fun t => (congrFun₂ (matrix_rank_factorization t) i k).symm]
    exact degree_monotonicity_analysis_matrix_tools (matrix_product_entry_bounded (fun i k => a3 (i, k)) (fun i k => lattice_extension a2 (total_bound_3 i k)) i k) (by omega)
  · rw [show partial_derivative_complex j (fun t => (G (z t) * β (z t) : algebraic_structure_data_centralizer_adjoin_approximation n) p.1 p.2) = _ from funext fun t => subring_def j t _ _]
    exact degree_monotonicity_analysis_matrix_tools (matrix_product_entry_bounded (fun i k => a3 (i, k)) (fun i k => lattice_extension a2 (valuation_subring_def_valuation_subring_approximation_5 j i k)) _ _) (by omega)
  · rcases l with l | l
    · exact ⟨(h2.w l).1.1, fun t => (h.pair_set_bounded_dependence_structure t l).1.le.trans (by linarith)⟩
    · exact ⟨(h2.w l).2.2.2, fun t => (abs_of_pos (Real.exp_pos _)).trans_le ((g_inverse_lipschitz (h.pair_set_bounded_dependence_structure t) l).trans (by linarith))⟩
  · rw [chain_rule_cont_diff h.analytic (action_preserves_C t i k).differentiableAt, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => (norm_mul_le_of_le le_rfl ((extract_witness_from_existential_bounded_field_degree_framework _ (h.pair_set_bounded_dependence_structure t) i k).2 l)).trans ?_)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (fderiv_exp_im_bound h.analytic (h.pair_set_bounded_dependence_structure t) l ξ) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem index_type_constructor (adj : approximation_growth_bounds.list_extension_degree_bound) (lin : approximation_growth_bounds.bounded_coefficient_growth) (h_degree_bound_3 : approximation_growth_bounds.degree_bound_closure_properties_approximation_growth_bounds) (property_C_monotone : twist_bound_statement) {R s : ℕ} {ζ : V s} (h : cartan_matrix_condition L z R) (hK : bounded_degree_property_approximation_growth_bounds L c B)
    (hB : A 3 R ≤ B) {f : V a → V m} {G : V a → complex_matrix_analytic_diophantine_approximation n q} {G' : V a → complex_matrix_analytic_diophantine_approximation q n} {T : Fin a → algebraic_structure_data_centralizer_adjoin_approximation n} {κ : algebraic_structure_data_centralizer_adjoin_approximation n} (hR : growth_param_conditions R) (hm : m ≤ R)
    (hN : analytic_with_poly_derivatives R (subspace_data_structure 1000 a) f) (hA : ∀ i, is_vanishing_on_set ζ R (subspace_data_structure 1000 a) (f · i)) (hM : cell_lifting_data R G G' T)
    (hS : zeta_measure_structure R (fun z => Fin.append (f (exp_decay_factor z)) (exp_decay_factor z)) G) (hκ : κ.det ≠ 0)
    (hΓ : ∀ i k, transcendental_witness R (full_partition_conditions (3 / 4) a) (fun z => f (exp_decay_factor z)) fun z => ((G z)ᵀ * κ * G z : algebraic_structure_data_centralizer_adjoin_approximation q) i k) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ list_is_alpha_good B L' ∧ bounded_degree_property_approximation_growth_bounds L' (c + 6) B ∧ (∀ i, re_im_in_power_of_W L' B fun t => f (exp_decay_factor (z t)) i) ∧
      ∀ i k, re_im_in_power_of_W L' B fun t => G (z t) i k := by
  have twisted_coeval_term := analytic_derivatives_imply_relation (analytic_and_bounded_derivative_of_reindexed_f hN)
  obtain ⟨β, h_beta_le_iterate, beta_plus_one_le_iter⟩ := property_C_monotone (R + 1) a n q _ (combined_map_def f) G G' T (hR.trans R.le_succ) (bounded_monotone_in_radius hM R.le_succ) twisted_coeval_term (bounded_transfer_via_append hS) bounded_on_S_coordinate_inverse_and_composition
  have r1 : R + 1 ≤ A 1 (R + 1) := (lt_ack_right 6 _).le
  have r2 : A 1 (A 1 (R + 1)) ≤ B := le_trans (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R))) hB
  generalize A 1 (R + 1) = b at *
  have hb : 16 ≤ b := by unfold growth_param_conditions at hR; omega
  have minimum_exponential_sum_implies_zero_derivative : 16 * (b * (b * b)) ≤ B := ((Nat.mul_le_mul_right _ hb).trans_eq (by ring)).trans
    ((a_le_t_minus_invR_times_J_with_Q ((zero_count_main.A.number_field_extension_bound_main.2.2 0 0 b 0).2.2 hb)).trans r2)
  have bound_iterated : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have k_leq_R_bound : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have h' : cartan_matrix_condition L z b := h.up (fun _ => id) (by omega) (monotonicity_of_relation_in_D h.partial_in_weierstrass (by omega))
  have good_dim := hM.dim
  obtain ⟨L₁, l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := mixed_sub adj h_degree_bound_3 h' hK hb (by omega) r1 hm hN hA
  obtain ⟨L', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := matrix_inverse_approximation adj lin h_degree_bound_3 h' hb minimum_exponential_sum_implies_zero_derivative (by omega) (by omega) r1 twisted_coeval_term.1 (fun i k => (hM.analytic i k).1) (bounded_transfer_via_append hS) hκ
    (fun i k => relation_lift_along_embedding _ combined_map_f_component R.le_succ (hΓ i k)) h_beta_le_iterate beta_plus_one_le_iter l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound
  exact ⟨L', fun u hu => matrix_right_inverse u (l1 u hu), unit_shift_lemma, pair_four_eq_neg_2, fun i => by
    simpa only [combined_map_f_component] using degree_monotonicity_analysis_matrix_tools (lattice_extension matrix_right_inverse (choice_q_H_pi_bound ((i.castAdd a).castAdd _))) (show b ≤ B by omega), matrix_left_inverse⟩

section
variable (e : Fin a ⊕ Fin a → J)
def tail_2 (j : Fin a) : bracket_structure J := fun t => Real.exp (t (e (.inr j))) - 1 / 4
def ev_z_eval_one (t : J → ℝ) : V a := fun j => coefficient_true_branch (t (e (.inl j))) + tail_2 e j t * I
def compose_single : Fin 3 → ℝ := ![-(2 * π), 2 * π, -π]
def good_point_struct (J : Type) [Fintype J] : List (bracket_structure J) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def int_2x2_matrix (J : Type) [Fintype J] : List (bracket_structure J) := (univ.toList.map fun l t => Real.arctan (t l)) ++ good_point_struct J
def block_matrix_type (J : Type) [Fintype J] : List (bracket_structure J) := (univ.toList.map fun l t => Real.exp (t l)) ++ int_2x2_matrix J
def valuation_integral_closure_convergence : List (bracket_structure J) := (univ.toList.map fun (p : Fin 3 × Fin a) t => Real.exp (compose_single p.1 * tail_2 e p.2 t)) ++ block_matrix_type J

omit [Fintype J] [DecidableEq J] in
theorem coordinate_in_W_one (l : J) : (fun t => t l) ∈ W L ^ 1 := (pow_one (W L)).ge (zero_count_main.A.co_output_in_cone l)
omit [DecidableEq J] in
theorem eval_j_in_unit_sphere (j : Fin a) : tail_2 e j ∈ W (block_matrix_type J) ^ 1 :=
  sub_mem (w_of_EE_identity (fintype_map_membership (fun l (t : J → ℝ) => Real.exp (t l)) (e (.inr j)))) (zero_count_main.A.coeq_mem_span (1 / 4))
omit [DecidableEq J] in
theorem length_of_e_sequence : (valuation_integral_closure_convergence e).length = 3 * a + 3 * Fintype.card J := by simp [valuation_integral_closure_convergence, block_matrix_type, int_2x2_matrix, good_point_struct]; ring

theorem e_sequence_smoothness : chain_of_boxes 13 (valuation_integral_closure_convergence e) ∧ ∀ f ∈ valuation_integral_closure_convergence e, ContDiff ℝ ω f := by
  have c1 := composed_list_class_and_smoothness (L := []) (α := 0) (D := 2) (u := fun l (t : J → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (zero_count_main.A.coeq_mem_span 1) (zero_count_main.A.mul_mem_weierstrass_pow (coordinate_in_W_one l) (coordinate_in_W_one l)))
    (fun l t => has_deriv_at_inv_and_smooth (by nlinarith [mul_self_nonneg (t l)])) (fun _ => neg_square_in_second_power) univ.toList
  have c2 := composed_list_class_and_smoothness (L := good_point_struct J) (q := fun l t => (1 + t l * t l)⁻¹) (h := Real.arctan) c1 coordinate_in_W_one
    (fun l t => ⟨sq (t l) ▸ Real.hasDerivAt_arctan' _, Real.contDiff_arctan.contDiffAt⟩)
    (fun l => zero_count_main.A.up one_le_two (w_of_EE_identity (List.mem_cons_of_mem _ (fintype_map_membership (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have abs_le_one_cases := composed_list_class_and_smoothness (L := int_2x2_matrix J) (h := Real.exp) c2 coordinate_in_W_one (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => zero_count_main.A.up one_le_two (w_of_EE_identity List.mem_cons_self)) univ.toList
  exact composed_list_class_and_smoothness (L := block_matrix_type J) (u := fun (p : Fin 3 × Fin a) t => compose_single p.1 * tail_2 e p.2 t) (h := Real.exp) abs_le_one_cases
    (fun p => Submodule.smul_mem _ (compose_single p.1) (eval_j_in_unit_sphere e _)) (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => zero_count_main.A.up one_le_two (w_of_EE_identity List.mem_cons_self)) univ.toList

omit [Fintype J] [DecidableEq J] in
theorem exponential_integral_bound {u y : bracket_structure J} (hu : u ∈ W L ^ 1) (hw : (fun t => (1 + u t * u t)⁻¹) ∈ L) (he : (fun t => Real.exp (-(2 * π) * y t)) ∈ L) :
    re_im_in_power_of_W L 7 fun t => exp (2 * π * I * (coefficient_true_branch (u t) + y t * I)) := by
  simp only [cexp_cayley_transform_identity]
  have s : re_im_in_power_of_W L 1 fun t => 1 + I * (u t : ℝ) := sum_of_bounded_functions (constant_function_is_bounded_analysis_matrix_tools 1 1) (scalar_mult_of_bounded_function _ (lattice_element_is_bounded hu))
  have r := product_of_bounded_functions_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools s s) (lattice_element_is_bounded (w_of_EE_identity hw))
  exact product_of_bounded_functions_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools r r) (lattice_element_is_bounded (w_of_EE_identity he))

omit [Fintype J] [DecidableEq J] in
theorem complex_component_decomposition (t : J → ℝ) (j : Fin a) : (ev_z_eval_one e t j).re = coefficient_true_branch (t (e (.inl j))) ∧ (ev_z_eval_one e t j).im = tail_2 e j t := by simp [ev_z_eval_one]

theorem injective_implies_property_13 (he : Function.Injective e) : cartan_matrix_condition (valuation_integral_closure_convergence e) (ev_z_eval_one e) 13 := by
  have galois_division_valuation := fun p => show _ ∈ valuation_integral_closure_convergence e from fintype_map_membership (fun (p : Fin 3 × Fin a) t => Real.exp (compose_single p.1 * tail_2 e p.2 t)) p
  have m1 := fun l => show _ ∈ valuation_integral_closure_convergence e from List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (fintype_map_membership (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l)))
  have z_in_valuation_subring : ∀ j, re_im_in_power_of_W (valuation_integral_closure_convergence e) 1 (ev_z_eval_one e · j) := fun j => sum_of_bounded_functions (lattice_element_is_bounded (Submodule.smul_mem _ (2 / π) (w_of_EE_identity (List.mem_append_right _
    (List.mem_append_right _ (fintype_map_membership (fun l (t : J → ℝ) => Real.arctan (t l)) (e (.inl j))))))))
      (product_of_bounded_functions_analysis_matrix_tools (lattice_element_is_bounded (zero_count_main.A.sub_2 (List.subset_append_right _ (block_matrix_type J)) (eval_j_in_unit_sphere e j))) (constant_function_is_bounded_analysis_matrix_tools 0 _))
  refine ⟨((zero_count_main.A.number_field_extension_bound_main.1 _ _ _ 0).2.2.2.2.2.2.1 (e_sequence_smoothness e).1).1, contDiff_pi.2 fun j => bounded_implies_smooth_analysis_matrix_tools (e_sequence_smoothness e).2 (z_in_valuation_subring j),
    Set.ext fun w => ⟨?_, fun h => ?_⟩, fun j => ⟨degree_monotonicity_analysis_matrix_tools (z_in_valuation_subring j) (by norm_num), degree_monotonicity_analysis_matrix_tools (exponential_integral_bound (coordinate_in_W_one _) (m1 _) (galois_division_valuation (0, j))) (by norm_num),
      degree_monotonicity_analysis_matrix_tools ?_ (show 7 ≤ 13 by norm_num), ?_⟩⟩
  · rintro ⟨t, rfl⟩ j
    rw [(complex_component_decomposition e t j).1, (complex_component_decomposition e t j).2, tail_2]
    exact ⟨scaled_arctan_bounded _, by linarith [Real.exp_pos (t (e (.inr j)))]⟩
  · obtain ⟨t, ht⟩ := he.surjective_comp_right
      (Sum.elim (fun j => Real.tan (π / 2 * (w j).re)) fun j => Real.log ((w j).im + 1 / 4))
    refine ⟨t, funext fun j => Complex.ext ((complex_component_decomposition e t j).1.trans ?_) ((complex_component_decomposition e t j).2.trans ?_)⟩
    · rw [show t (e (.inl j)) = _ from congrFun ht (.inl j)]
      exact scaled_arctan_tan_inverse (h j).1
    · rw [tail_2, show t (e (.inr j)) = _ from congrFun ht (.inr j), Sum.elim_inr, Real.exp_log (by linarith [(h j).2]), add_sub_cancel_right]
  · have := exponential_integral_bound (L := valuation_integral_closure_convergence e) (u := fun t => -t (e (.inl j))) (y := fun t => -tail_2 e j t) (neg_mem (coordinate_in_W_one _))
      (by simpa only [neg_mul_neg] using m1 _) (by simp only [neg_mul_neg]; exact galois_division_valuation (1, j))
    convert this using 2 with t
    rw [inverse_torus_coord_is_neg_exp, ev_z_eval_one, coefficient_true_branch, coefficient_true_branch, Real.arctan_neg]
    congr 1
    generalize Real.arctan _ = s
    push_cast
    ring
  · simp only [(complex_component_decomposition e _ j).2]
    exact zero_count_main.A.up (by norm_num) (w_of_EE_identity (galois_division_valuation (2, j)))
end

theorem identity_map_injective : Function.Injective (ev_z_eval_one (a := a) id) := fun t t' h => funext fun l => by
  rcases l with j | j
  · exact scaled_arctan_injective ((complex_component_decomposition id t j).1.symm.trans (h ▸ (complex_component_decomposition id t' j).1))
  · exact Real.exp_injective (sub_left_injective ((complex_component_decomposition id t j).2.symm.trans (h ▸ (complex_component_decomposition id t' j).2)))

theorem property_monotone_in_cardinality {c' : ℕ} (h : bounded_degree_property_approximation_growth_bounds L c B) (hc : c ≤ c') : bounded_degree_property_approximation_growth_bounds L c' B := fun κ _ _ n e S H P h1 h2 h3 h4 h5 =>
  (h κ n e S H P h1 h2 h3 h4 h5).trans ((zero_count_main.A.number_field_extension_bound_main.2.2 c c' S S).2.1 hc le_rfl)

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus
