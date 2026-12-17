import Proofs.diophantine_approximation_3
import Proofs.polynomial_matrix_determinant
import Proofs.galois_analytic_approximation
import Proofs.entrywise_matrix_regularity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.W (prime_span_is_prime derivation_as_end Int)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (analytic_at_subalgebra_matrix_regularity_and_sqrt)
open MvPolynomial (eval aeval)

section
variable {X : Type} {ν : X → ℝ} {a b n : ℕ} {φ ψ : X → ℂ} {A B : X → sq_matrix n ℂ}
def polynomial_growth_bound_bounded_type_annihilators_2 (ν : X → ℝ) (a : ℕ) (φ : X → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * (1 + |ν x|) ^ a
theorem polynomial_growth_bound_bounded_type_annihilators_2.const (z : ℂ) : polynomial_growth_bound_bounded_type_annihilators_2 ν a fun _ => z :=
  ⟨‖z‖, norm_nonneg z, fun _ => le_mul_of_one_le_right (norm_nonneg z) (one_le_pow₀ (by simp))⟩
theorem polynomial_growth_bound_bounded_type_annihilators_2.add : polynomial_growth_bound_bounded_type_annihilators_2 ν a φ → polynomial_growth_bound_bounded_type_annihilators_2 ν a ψ → polynomial_growth_bound_bounded_type_annihilators_2 ν a fun x => φ x + ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C + C', add_nonneg p p', fun x => (norm_add_le_of_le (h x) (h' x)).trans_eq (add_mul _ _ _).symm⟩
theorem polynomial_growth_bound_bounded_type_annihilators_2.mul : polynomial_growth_bound_bounded_type_annihilators_2 ν a φ → polynomial_growth_bound_bounded_type_annihilators_2 ν b ψ → polynomial_growth_bound_bounded_type_annihilators_2 ν (a + b) fun x => φ x * ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C * C', mul_nonneg p p', fun x => (norm_mul_le_of_le (h x) (h' x)).trans_eq (by ring)⟩
theorem polynomial_growth_bound_bounded_type_annihilators_2.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {f : ι → X → ℂ} (h : ∀ i, polynomial_growth_bound_bounded_type_annihilators_2 ν a (f i)) (s : Finset ι) : polynomial_growth_bound_bounded_type_annihilators_2 ν a fun x => ∑ i ∈ s, f i x :=
  Finset.sum_fn s f ▸ Finset.sum_induction f _ (fun _ _ => polynomial_growth_bound_bounded_type_annihilators_2.add) (polynomial_growth_bound_bounded_type_annihilators_2.const 0) fun i _ => h i
theorem polynomial_growth_bound_bounded_type_annihilators_2.height_prod_le {ι : Type} {f : ι → X → ℂ} (h : ∀ i, polynomial_growth_bound_bounded_type_annihilators_2 ν a (f i)) (s : Finset ι) : polynomial_growth_bound_bounded_type_annihilators_2 ν (s.card * a) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact polynomial_growth_bound_bounded_type_annihilators_2.const 1
  | insert i s hi ih => simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, mul_comm (f i _)]
                        exact ih.mul (h i)
def matrix_polynomial_growth_bounded_type_annihilators (ν : X → ℝ) (a : ℕ) (A : X → sq_matrix n ℂ) : Prop := ∀ i j, polynomial_growth_bound_bounded_type_annihilators_2 ν a fun x => A x i j
theorem matrix_polynomial_growth_bounded_type_annihilators.const (M : sq_matrix n ℂ) : matrix_polynomial_growth_bounded_type_annihilators ν a fun _ => M := fun _ _ => polynomial_growth_bound_bounded_type_annihilators_2.const _
theorem matrix_polynomial_growth_bounded_type_annihilators.add (h : matrix_polynomial_growth_bounded_type_annihilators ν a A) (k : matrix_polynomial_growth_bounded_type_annihilators ν a B) : matrix_polynomial_growth_bounded_type_annihilators ν a fun x => A x + B x := fun i j => (h i j).add (k i j)
theorem matrix_polynomial_growth_bounded_type_annihilators.mul (h : matrix_polynomial_growth_bounded_type_annihilators ν a A) (k : matrix_polynomial_growth_bounded_type_annihilators ν b B) : matrix_polynomial_growth_bounded_type_annihilators ν (a + b) fun x => A x * B x :=
  fun i j => polynomial_growth_bound_bounded_type_annihilators_2.height_sum_le_bounded_arithmetic_instances_3 (fun l => (h i l).mul (k l j)) _
theorem matrix_polynomial_growth_bounded_type_annihilators.smul (h : matrix_polynomial_growth_bounded_type_annihilators ν a A) (b : ℕ) (z : ℂ) : matrix_polynomial_growth_bounded_type_annihilators ν (b + a) fun x => z • A x := fun i j => (polynomial_growth_bound_bounded_type_annihilators_2.const z).mul (h i j)
theorem matrix_polynomial_growth_bounded_type_annihilators.det (h : matrix_polynomial_growth_bounded_type_annihilators ν a A) : polynomial_growth_bound_bounded_type_annihilators_2 ν (0 + n * a) fun x => (A x).det := by
  simp only [det_apply']
  exact polynomial_growth_bound_bounded_type_annihilators_2.height_sum_le_bounded_arithmetic_instances_3 (fun σ => (polynomial_growth_bound_bounded_type_annihilators_2.const _).mul (by simpa using polynomial_growth_bound_bounded_type_annihilators_2.height_prod_le (fun i => h (σ i) i) Finset.univ)) _
variable {D : data_bundle_almost_complex_lattice_automorphic} {v : X → vec_2 D.n ℂ} (h : ∀ i, polynomial_growth_bound_bounded_type_annihilators_2 ν a fun x => v x i)
include h
theorem matrix_polynomial_growth_bounded_type_annihilators.ad : matrix_polynomial_growth_bounded_type_annihilators ν a fun x => ad D.L ℂ (v x) := fun p q => by
  simp only [almost_complex_lattice_automorphic.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact polynomial_growth_bound_bounded_type_annihilators_2.height_sum_le_bounded_arithmetic_instances_3 (fun i => (h i).mul (polynomial_growth_bound_bounded_type_annihilators_2.const (a := 0) _)) _
theorem matrix_polynomial_growth_bounded_type_annihilators.e2 : matrix_polynomial_growth_bounded_type_annihilators ν (a + a) fun x => D.e2 (v x) := by
  have := ((matrix_polynomial_growth_bounded_type_annihilators.const 1).add ((matrix_polynomial_growth_bounded_type_annihilators.ad h).smul a 1)).add (zero_add (a + a) ▸ ((matrix_polynomial_growth_bounded_type_annihilators.ad h).mul (matrix_polynomial_growth_bounded_type_annihilators.ad h)).smul 0 2⁻¹)
  simp only [one_smul, ← sq] at this
  exact this
end

def uniform_growth_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (a : D.cone_data_approximation_admissibility), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, preserves_structure D.L D.y₀ γ → multiplicative_action_instance γ y ∈ a.set →
  ‖multiplicative_action_instance γ y‖ ≤ C * (1 + ‖y‖)
theorem sq_le_pow_three {g g' : ℝ} {j : ℂ} (a : 0 < g) (b : g ≤ 1) (c : g' ≤ 1) (e : g' * ‖j‖ ^ 2 = g) : g ≤ ‖j‖ :=
  abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖j‖]) (norm_nonneg j) |>.2
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k : ℕ} {f : vec_2 D.n ℝ → ℂ} {y : vec_2 D.n ℝ}
theorem polynomial_growth_bound_bounded_type_annihilators_3 (ch : N.arc_relation_property) (property_N : N.structural_axioms) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, 1 ≤ inner_product_of_Z_up D y * (C * (1 + ‖y‖) ^ (D.n * 2)) := by
  have o : matrix_polynomial_growth_bounded_type_annihilators (fun y : vec_2 D.n ℝ => ‖y‖) 1 D.embed_right_real := matrix_polynomial_growth_bounded_type_annihilators.ad fun i => ⟨1, zero_le_one, fun y => by
    simpa [unit_conjugate] using (norm_le_pi_norm y i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have a : matrix_polynomial_growth_bounded_type_annihilators (fun y : vec_2 D.n ℝ => ‖y‖) 2 D.filter_add_step := by
    have := (((o.smul 1 I).add (o.mul o)).smul 0 2⁻¹).smul 0 (-1)
    simp only [neg_smul, one_smul, ← sq] at this
    exact this
  obtain ⟨C, p, h⟩ := ((((matrix_polynomial_growth_bounded_type_annihilators.const (a := 0) (D.filter_add_step D.y₀)).mul a).mul (matrix_polynomial_growth_bounded_type_annihilators.const (a := 0) (D.filter_add_step D.y₀))).add
    (matrix_polynomial_growth_bounded_type_annihilators.const (1 - D.filter_add_step D.y₀))).det
  simp only [abs_norm, zero_add, add_zero] at h
  exact ⟨C, p, fun y m => (jacobian_determinant_norm_one ch property_N m).ge.trans (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))⟩
theorem bounded_on_domain (cn : image_density_property) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z, ∀ x ∈ D.X, ‖D.twisted_determinant (D.e2 Z) x‖ ≤ C * (1 + ‖Z‖) ^ (D.n * 2) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  have a : matrix_polynomial_growth_bounded_type_annihilators (fun q : vec_2 D.n ℂ × D.X => ‖q.1‖) (1 + 1) fun q => D.e2 q.1 := matrix_polynomial_growth_bounded_type_annihilators.e2 fun i => ⟨1, zero_le_one, fun q => by
    simpa using (norm_le_pi_norm q.1 i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have b : matrix_polynomial_growth_bounded_type_annihilators (fun q : vec_2 D.n ℂ × D.X => ‖q.1‖) (0 + 0) fun q => D.e2 (D.co D.y₀ q.2) := matrix_polynomial_growth_bounded_type_annihilators.e2 fun i => ⟨|C₀|, abs_nonneg _,
    fun q => (norm_le_pi_norm _ i).trans ((c0 _ q.2.2).2.2.2.2.trans (by simpa using le_abs_self C₀))⟩
  obtain ⟨C, p, h⟩ := (((((matrix_polynomial_growth_bounded_type_annihilators.const (a := 0) (D.filter_add_step D.y₀)).mul a).mul b).mul (matrix_polynomial_growth_bounded_type_annihilators.const (a := 0) (D.filter_add_step D.y₀))).add
    (matrix_polynomial_growth_bounded_type_annihilators.const (1 - D.filter_add_step D.y₀))).det
  simp only [abs_norm, zero_add, add_zero, Nat.reduceAdd] at h
  exact ⟨C, p, fun Z x m => h (Z, ⟨x, m⟩)⟩
theorem function_growth_bound (ch : N.arc_relation_property) (cn : image_density_property) (block_embed : assignment_family) (p : 0 < M) (h : D.symplectic_change_of_basis M k f) (a : D.cone_data_approximation_admissibility) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ a.set, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (D.n * 2 * k) := by
  obtain ⟨η, eta_pos, O, -, o', -, H⟩ := block_embed D M a a.K p a.annihilator_is_zero.1 a.annihilator_is_zero.2
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.annihilator_is_zero.1.image_of_continuousOn (((ch D).1 _ zero_mem_V).1.mono a.annihilator_is_zero.2))
    ).exists_bound_of_continuousOn (a1.continuousOn.mono (Set.prod_mono (graded_finite_generation.sub_2 p eta_pos) o'))
  obtain ⟨B, hB⟩ := a.extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨C₂, p₂, g2⟩ := bounded_on_domain (D := D) cn
  refine ⟨|C| * (C₂ * (2 * |B| + 2) ^ (D.n * 2)) ^ k, by positivity, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.cone_vector fun j => I * t j‖ ≤ 2 * (|B| + ‖y‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
    have bound_iterated := (norm_le_pi_norm _ l).trans ((congrArg norm (add_sub_cancel_left y _).symm).trans_le
      (norm_sub_le_of_le (hB t t0 x hx _ tr) le_rfl))
    rw [show (a.cone_vector fun j => I * t j) l = 2 * I * ((∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) l : ℝ) by
      simp only [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring, norm_mul, norm_mul, norm_I, norm_real, Complex.norm_two]
    linarith [le_abs_self B]
  have n1 := (hC (_, D.co D.y₀ x) ⟨graded_finite_generation.set_Q_membership p z, x, hx, rfl⟩).trans (le_abs_self C)
  have shift_two := (g2 _ x (a.annihilator_is_zero.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.cone_vector fun j => I * t j‖ ≤ (2 * |B| + 2) * (1 + ‖y‖) by nlinarith [abs_nonneg B, norm_nonneg y]) _) p₂)
  rw [← a2 x (a.annihilator_is_zero.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 eta_pos).trans_le (z j)) tr, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) shift_two k) (by positivity) (abs_nonneg C)).trans_eq ?_
  generalize 2 * |B| + 2 = u, 1 + ‖y‖ = v
  ring
theorem grow_function (ch : N.arc_relation_property) (property_N : N.structural_axioms) (cn : image_density_property) (block_embed : assignment_family) (matrix_map_subtype : graded_finite_generation.covering_condition_graded_module_integrality) (witt_trunc_lift : uniform_growth_bound) (p : 0 < M) (d : 3 ∣ M) (h : D.symplectic_change_of_basis M k f) :
    ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (4 * D.n * k) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₁, p₁, g1⟩ := polynomial_growth_bound_bounded_type_annihilators_3 (D := D) ch property_N
  obtain ⟨𝒞, f1, f2, -⟩ := matrix_map_subtype D M p d
  choose C C0 hC using function_growth_bound ch cn block_embed p h
  choose S hS using witt_trunc_lift D
  obtain ⟨C', hC'⟩ := (f1.image fun a => C a * (1 + S a) ^ (D.n * 2 * k)).bddAbove
  refine ⟨C' * C₁ ^ k, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  have g := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i
  have b : ‖f (multiplicative_action_instance γ y)‖ ≤ C' * (1 + ‖y‖) ^ (D.n * 2 * k) := (hC a _ q).trans (le_trans (by
    beta_reduce
    rw [mul_assoc (C a), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hS a y m γ g q, lam_ge_1 y]) _) (C0 a))
      (mul_le_mul_of_nonneg_right (hC' ⟨a, ha, rfl⟩) (by positivity)))
  have integer_null_vector_existence_result := (g1 y m).trans (mul_le_mul_of_nonneg_right (sq_le_pow_three (c0 y m).1 (c0 y m).2.1 (c0 _ (group_action_preserves_subset g m)).2.1 (vector_x cn g m).2.2)
    (by positivity))
  rw [h.2 γ i y m, norm_mul, norm_pow, ← integer_cast_bound_at_level] at b
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ integer_null_vector_existence_result (n := k))).trans ?_
  rw [mul_pow, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

variable (c : chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula)
theorem pderiv_equals (h : D.smooth_decay_condition f) (hy : y ∈ D.X) (w : Fin c.N → ℂ) : prime_span_is_prime D (c.B *ᵥ w) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) w := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (((analytic_on_chart_iff c).1 h).differentiableAt (c.op.1.mem_nhds m)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • w) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
variable (y) in
def alternating_bilinear_form_siegel_parabolic_covering : Set (Fin c.N → ℂ) := (c.cd y + ·) ⁻¹' c.Ω
variable (y) in
def p_lifts_to_ring (f : vec_2 D.n ℝ → ℂ) (z : Fin c.N → ℂ) : ℂ := f (c.pt (c.cd y + z))
variable (y) in
def shifted_finsupp_construction (G : (Fin c.N → ℂ) → ℂ) (x : vec_2 D.n ℝ) : ℂ := G (c.cd x - c.cd y)
theorem translated_domain_properties (hy : y ∈ D.X) : IsOpen (alternating_bilinear_form_siegel_parabolic_covering y c) ∧ Convex ℝ (alternating_bilinear_form_siegel_parabolic_covering y c) ∧ Bornology.IsBounded (alternating_bilinear_form_siegel_parabolic_covering y c) ∧ 0 ∈ alternating_bilinear_form_siegel_parabolic_covering y c :=
  ⟨c.op.1.preimage (by fun_prop), c.op.2.1.translate_preimage_right _,
    (isometry_add_left _).antilipschitz.isBounded_preimage c.op.2.2.1, show c.cd y + 0 ∈ c.Ω by rw [add_zero]; exact (c.bij.2 y hy).1⟩
theorem translated_domain_membership_and_identity {x : vec_2 D.n ℝ} (hx : x ∈ D.X) : c.cd x - c.cd y ∈ alternating_bilinear_form_siegel_parabolic_covering y c ∧ p_lifts_to_ring y c f (c.cd x - c.cd y) = f x := by
  rw [alternating_bilinear_form_siegel_parabolic_covering, p_lifts_to_ring, Set.mem_preimage, add_sub_cancel, (c.bij.2 x hx).2.1]; exact ⟨(c.bij.2 x hx).1, rfl⟩
theorem chart_pullback_eval {G : (Fin c.N → ℂ) → ℂ} {z} (h : z ∈ alternating_bilinear_form_siegel_parabolic_covering y c) : p_lifts_to_ring y c (shifted_finsupp_construction y c G) z = G z := by
  rw [p_lifts_to_ring, shifted_finsupp_construction, (c.bij.1 _ h).2, add_sub_cancel_left]
theorem fderiv_chart_pullback (f : vec_2 D.n ℝ → ℂ) : fderiv ℂ (p_lifts_to_ring y c f) 0 = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) :=
  (fderiv_comp_add_left (f := fun v => f (c.pt v)) (c.cd y)).trans (by rw [add_zero])
theorem pullback_differentiable_on (h : D.smooth_decay_condition f) : DifferentiableOn ℂ (p_lifts_to_ring y c f) (alternating_bilinear_form_siegel_parabolic_covering y c) := ((analytic_on_chart_iff c).1 h).comp (by fun_prop) fun _ h => h
theorem pushforward_satisfies_condition {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (alternating_bilinear_form_siegel_parabolic_covering y c)) : D.smooth_decay_condition (shifted_finsupp_construction y c G) := (analytic_on_chart_iff c).2
  ((h.comp (f := (· - c.cd y)) (by fun_prop) fun v m => show c.cd y + (v - c.cd y) ∈ c.Ω by rwa [add_sub_cancel]).congr
    fun v m => by rw [shifted_finsupp_construction, (c.bij.1 v m).2]; rfl)
theorem pushforward_analytic_at_zero (monomial_to_poly : group_action_analytic_solution.m_property) (hy : y ∈ D.X) {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (alternating_bilinear_form_siegel_parabolic_covering y c)) : AnalyticAt ℂ G 0 := by
  obtain ⟨-, -, -, -, m⟩ := monomial_to_poly D c
  exact (((m _).1 (pushforward_satisfies_condition c h) _ (translated_domain_properties c hy).2.2.2).comp (f := (c.cd y + ·)) (analyticAt_const.add analyticAt_id)).congr
    (((translated_domain_properties c hy).1.eventually_mem (translated_domain_properties c hy).2.2.2).mono fun _ => chart_pullback_eval c)
include hc ce
theorem pullback_polynomial_growth_bound (hy : y ∈ D.X) (h : D.smooth_decay_condition f) {C : ℝ} {a : ℕ} (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖x‖) ^ a) : fast_growing_structure (alternating_bilinear_form_siegel_parabolic_covering y c) a (p_lifts_to_ring y c f) := by
  obtain ⟨C₁, C0, h1⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, pair_relation_def, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  obtain ⟨S, hS⟩ := (translated_domain_properties c hy).2.2.1.isCompact_closure.exists_bound_of_continuousOn (continuous_infDist_pt (alternating_bilinear_form_siegel_parabolic_covering y c)ᶜ).continuousOn
  refine ⟨pullback_differentiable_on c h, |C| * (S + C₁ * (R + S)) ^ a, fun z m => ?_⟩
  have s1 := (le_abs_self _).trans (hS z (subset_closure m))
  have s0 : 0 ≤ infDist z (alternating_bilinear_form_siegel_parabolic_covering y c)ᶜ := infDist_nonneg
  have s2 := ball_infDist_subset_compl (x := z) (s := (alternating_bilinear_form_siegel_parabolic_covering y c)ᶜ)
  generalize infDist z (alternating_bilinear_form_siegel_parabolic_covering y c)ᶜ = r at *
  refine (mul_le_mul_of_nonneg_right ((b _ (c.bij.1 _ m).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add s1 ?_) a) (abs_nonneg C)
  rcases s0.eq_or_lt with rfl | p
  · rw [mul_zero]; positivity
  have q : 0 < R + S := by linarith
  have := h1 _ (group_action_analytic_solution.bilinear_symplectic_bounds.alternating_bilinear_form_siegel_parabolic_covering c hc ce m).1 (r / (R + S)) (by positivity) ((div_le_one q).2 (by linarith)) (by
    rw [← map_smul, ← mulVec_smul, add_smul, one_smul, add_assoc]
    refine (group_action_analytic_solution.bilinear_symplectic_bounds.alternating_bilinear_form_siegel_parabolic_covering c hc ce (not_not.1 (s2 ?_))).1
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ q]
    exact mul_lt_mul_of_pos_left ((hR _ m).trans_lt (by linarith)) p)
  rwa [(group_action_analytic_solution.bilinear_symplectic_bounds.alternating_bilinear_form_siegel_parabolic_covering c hc ce m).2, ← div_le_iff₀ q, mul_comm, ← div_mul_eq_mul_div]
omit hc ce in
theorem block_diag_surjective_onto_scaled (hy : y ∈ D.X) (gamma_existence_2 : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω) {G} {a : ℕ}
    (h : fast_growing_structure (alternating_bilinear_form_siegel_parabolic_covering y c) a G) : ∃ C : ℝ, ∀ x ∈ D.X, ‖shifted_finsupp_construction y c G x‖ ≤ C * (1 + ‖x‖) ^ a := by
  obtain ⟨g, C, hC⟩ := h
  rcases (alternating_bilinear_form_siegel_parabolic_covering y c)ᶜ.eq_empty_or_nonempty with e | e
  · obtain ⟨S, hS⟩ := (isCompact_of_isClosed_isBounded (isOpen_compl_iff.1 (e ▸ isOpen_empty))
      (translated_domain_properties c hy).2.2.1).exists_bound_of_continuousOn g.continuousOn
    exact ⟨|S|, fun x m => ((hS _ (translated_domain_membership_and_identity c (f := 0) m).1).trans (le_abs_self S)).trans
      (le_mul_of_one_le_right (abs_nonneg S) (one_le_pow₀ (lam_ge_1 x)))⟩
  obtain ⟨δ, δ0, -, hδ⟩ := gamma_existence_2
  refine ⟨C / δ ^ a, fun x m => ?_⟩
  have := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((le_infDist e (r := δ / (1 + ‖x‖))).2 fun u q => not_lt.1
    fun l => q (hδ _ (c.bij.2 x m).1 (by
      rwa [(c.bij.2 x m).2.1, mem_ball', dist_eq_norm, ← sub_sub, ← dist_eq_norm]))) a) (norm_nonneg _)).trans
        (hC _ (translated_domain_membership_and_identity c (f := 0) m).1)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← le_div_iff₀ (by positivity)] at this
  exact this.trans_eq (by ring)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
