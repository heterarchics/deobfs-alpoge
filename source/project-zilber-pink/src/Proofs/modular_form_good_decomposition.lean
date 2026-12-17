import Proofs.graded_eigenspace_norm
import Proofs.rational_span_characterization
import Proofs.posdef_matrix_determinant_bounds
import Proofs.analytic_separate_diff
import Proofs.int_rat_matrix_embedding_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.analytic_path_structure
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S Set Filter Topology
open theta_series_lie_algebra (exp_decay_factor real_cast_bound_at_level)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ} {a b : sq_matrix n ℝ} {s : vec_2 n ℂ} {B B' B₀ : period_domain_seminorm_axiom_bundle D μ₀} {g : sq_matrix (good_dim D μ₀) ℂ}
  {k k' k₀ : ℕ} {χ χ' χ₀ : vec_2 n ℚ} {f f' E : period_domain_seminorm_axiom_bundle D μ₀ → ℂ} {Γ : Subgroup (gl_int n)} {p p' : ℤ}

theorem has_sum_cross_product_nonzero {ι : Type} {x x' z z' : ι → ℂ} {X X' Z Z' : ℕ → ℂ} (hx : ∀ j, HasSum (fun i => x i ^ (j + 1)) (X j))
    (hx' : ∀ j, HasSum (fun i => x' i ^ (j + 1)) (X' j)) (hz : ∀ j, HasSum (fun i => z i ^ (j + 1)) (Z j))
    (hz' : ∀ j, HasSum (fun i => z' i ^ (j + 1)) (Z' j)) {i i' : ι} (h : ∀ t t', ‖z' t' * x t‖ < ‖x' i' * z i‖) :
    ∃ j, X' j * Z j - Z' j * X j ≠ 0 := by_contra fun c => by
  refine norm_pos_iff.1 ((norm_nonneg _).trans_lt (h i i')) (dominant_term_zero (z := fun t : ι × ι => x' t.1 * z t.2) (z' := fun t : ι × ι => z' t.1 * x t.2)
    (by simpa only [zero_add, pow_one] using (hx' 0).summable.norm.mul_norm (hz 0).summable.norm)
    (by simpa only [zero_add, pow_one] using (hz' 0).summable.norm.mul_norm (hx 0).summable.norm) (fun j => ?_) (i', i) fun t => h _ _)
  simp only [mul_pow]
  rw [← tsum_mul_tsum_of_summable_norm (hx' j).summable.norm (hz j).summable.norm, ← tsum_mul_tsum_of_summable_norm
    (hz' j).summable.norm (hx j).summable.norm, (hx j).tsum_eq, (hx' j).tsum_eq, (hz j).tsum_eq, (hz' j).tsum_eq]
  exact sub_eq_zero.1 (not_not.1 fun w => c ⟨j, w⟩)
theorem norm_power_decay_bound {x e : ℂ} {C t : ℝ} {P r : ℕ} (C0 : 0 ≤ C) (e0 : e ≠ 0) (u : ‖x‖ ≤ C * ‖e‖ ^ (-P : ℤ)) (v : ‖e‖ ≤ t) :
    ‖x * e ^ (P + r)‖ ≤ C * t ^ r := by
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at u
  rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
  gcongr
theorem real_exponent_bound_triple {ι : Type} {e e' x z' : ι → ℂ} {x' z : ℂ} {i i' : ι} {C C' : ℝ} {P : ℕ} (c : 0 ≤ C) (c' : 0 ≤ C') (n : ∀ t, e t ≠ 0)
    (n' : ∀ t, e' t ≠ 0) (m : ∀ t, ‖e t‖ ≤ ‖e i‖) (b : ∀ t, ‖x t‖ ≤ C * ‖e t‖ ^ (-P : ℤ)) (b' : ∀ t, ‖z' t‖ ≤ C' * ‖e' t‖ ^ (-P : ℤ))
    (h : ∀ t, ‖e' i'‖ / 2 ≤ ‖e' t‖ → z' t = 0) (x0 : x' ≠ 0) (z0 : z ≠ 0) : ∀ᶠ r in atTop, ∀ t t',
      ‖z' t' * e' t' ^ (P + r) * (x t * e t ^ (P + r))‖ < ‖x' * e' i' ^ (P + r) * (z * e i ^ (P + r))‖ := by
  have e₁ := n i
  have e₂ := n' i'
  refine (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul (C' * C)).eventually_lt_const
    ((mul_zero _).trans_lt (show 0 < ‖x'‖ * ‖z‖ * (‖e' i'‖ * ‖e i‖) ^ P by positivity))).mono fun r u t t' => lt_of_le_of_lt
      (b := C' * (‖e' i'‖ / 2) ^ r * (C * ‖e i‖ ^ r)) ?_ ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ (norm_power_decay_bound c (n t) (b t) (m t)) (norm_nonneg _) (by positivity)
    rcases le_total (‖e' i'‖ / 2) ‖e' t'‖ with w | w
    · rw [h _ w, zero_mul, norm_zero]; positivity
    · exact norm_power_decay_bound c' (n' t') (b' t') w
  · simp only [norm_mul, norm_pow]
    exact (le_of_eq (by ring)).trans_lt ((mul_lt_mul_of_pos_right u (show 0 < (‖e' i'‖ * ‖e i‖) ^ r by positivity)).trans_eq (by ring))
def transcendence_setup_transcendence_approximation_main (B₀ B : period_domain_seminorm_axiom_bundle D μ₀) (a : sq_matrix n ℝ) (s : vec_2 n ℂ) (g : sq_matrix (good_dim D μ₀) ℂ) : Prop :=
  preserves_structure D μ₀ a ∧ s ∈ G D ℂ 2 ∧ g.det ≠ 0 ∧ B = entropy_bound_m (map_submodule_by_linear (nonunit_iff_valuation_lt_one D s) (map_submodule_by_linear (real_cast_bound_at_level a) B₀)) g
def main_structure_graded_algebra_evaluation_complex (B₀ : period_domain_seminorm_axiom_bundle D μ₀) (k : ℕ) (χ : vec_2 n ℚ) (f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) : Prop :=
  poly_degree_bound_structure D μ₀ k χ f ∧ ∃ (C : ℝ) (N : ℕ), ∀ a, preserves_structure D μ₀ a → ‖f (map_submodule_by_linear (real_cast_bound_at_level a) B₀)‖ ≤ C * weight_function_sieve_bilinear_intersection_axioms a ^ N
def nondegenerate_shift (f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) : Prop := ∀ B ∈ eigenframe_def D μ₀, f B ≠ 0
structure good_data_structure_graded_complex_eigenspace (B₀ : period_domain_seminorm_axiom_bundle D μ₀) (k₀ : ℕ) (χ₀ : vec_2 n ℚ) (E : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) : Prop extends bound_predicate D μ₀ where
  fr : B₀ ∈ eigenframe_def D μ₀
  loc : ∃ (Ω : Set (vec_2 (good_dim D μ₀) ℂ)) (fb : _ → period_domain_seminorm_axiom_bundle D μ₀) (w : period_domain_seminorm_axiom_bundle D μ₀ → _) (d : period_domain_seminorm_axiom_bundle D μ₀ → sq_matrix _ ℂ), IsOpen Ω ∧ (∀ x, AnalyticAt ℂ fb x) ∧
    MapsTo fb Ω (eigenframe_def D μ₀) ∧ (∀ B ∈ eigenframe_def D μ₀, AnalyticAt ℂ w B ∧ AnalyticAt ℂ (fun B => (d B).det) B ∧ w B ∈ Ω ∧ (d B).det ≠ 0 ∧
      B = entropy_bound_m (fb (w B)) (d B)) ∧ ∀ x ∈ Ω, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∃ a s g, transcendence_setup_transcendence_approximation_main B₀ (fb y) a s g ∧ ‖s‖ ≤ R ∧ ‖g.det⁻¹‖ ≤ R
  sec : poly_degree_bound_structure D μ₀ k₀ χ₀ E
  ne : nondegenerate_shift E
  dec : ∃ (C : ℝ) (N : ℕ), ∀ a, preserves_structure D μ₀ a → ∃ s ∈ G D ℝ 2, weight_function_sieve_bilinear_intersection_axioms (a * nonunit_iff_valuation_lt_one D s) * ‖E (map_submodule_by_linear (real_cast_bound_at_level a) B₀)‖ ^ (N + 1) ≤ C ∧
    weight_function_sieve_bilinear_intersection_axioms (a * nonunit_iff_valuation_lt_one D s)⁻¹ * ‖E (map_submodule_by_linear (real_cast_bound_at_level a) B₀)‖ ^ (N + 1) ≤ C
  sep : ∀ μ μ' B B', matrix_factorization_of_submodule D μ₀ μ B → matrix_factorization_of_submodule D μ₀ μ' B' → (∀ s ∈ G D ℂ 2, μ ≠ nonunit_iff_valuation_lt_one D s *ᵥ μ') → ∃ f, main_structure_graded_algebra_evaluation_complex B₀ 0 0 f ∧ f B ≠ f B'
  ind : ∀ χ, ∃ (m : ℕ) (f f' : _), main_structure_graded_algebra_evaluation_complex B₀ 0 (χ + m • χ₀) f ∧ main_structure_graded_algebra_evaluation_complex B₀ 0 (m • χ₀) f' ∧ nondegenerate_shift f ∧ nondegenerate_shift f'
def transfer_structure_linear_algebra_transfer (D : theta_structure_torus_fourier_theta_series n) (Γ : Subgroup (gl_int n)) (𝒳 : Set (vec_2 n ℚ)) : Subgroup Γ where
  carrier := {γ | ∃ s ∈ G D ℝ 2, gl_int_to_matrix_R ℝ γ.1 = nonunit_iff_valuation_lt_one D s ∧ ∀ χ ∈ 𝒳, exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ unit_conjugate s) = 1}
  one_mem' := ⟨0, zero_mem _, gl_int_to_matrix_R_one.trans cayley_transform_zero.symm, fun _ _ => by simp [exp_decay_factor, unit_conjugate, dotProduct]⟩
  mul_mem' := fun ⟨s, u, e, v⟩ ⟨s', u', e', v'⟩ => ⟨s + s', add_mem u u', (gl_int_to_matrix_R_mul _ _).trans (by rw [e, e', cayley_transform_additive u u']), fun χ w => by
    rw [show unit_conjugate (s + s') = unit_conjugate s + unit_conjugate s' from funext fun _ => ofReal_add _ _, dotProduct_add, add_mul_single_index_vector_analyticity, v χ w, v' χ w, one_mul]⟩
  inv_mem' := fun {γ} ⟨s, u, e, v⟩ => ⟨-s, neg_mem u, left_inv_eq_right_inv (gl_int_to_matrix_R_inv γ.1).2 (by rw [e, cayley_transform_neg_mul u]), fun χ w => by
    rw [show unit_conjugate (-s) = -unit_conjugate s from funext fun _ => ofReal_neg _, dotProduct_neg, exp_decay_factor, mul_neg, exp_neg, ← exp_decay_factor, v χ w, inv_one]⟩
theorem theta_integer_eq_one (m : ℤ) : exp_decay_factor m = 1 := by rw [exp_decay_factor, mul_comm, exp_int_mul_two_pi_mul_I]
theorem norm_function_continuous_graded_complex_eigenspace : Continuous (weight_function_sieve_bilinear_intersection_axioms : sq_matrix n ℝ → ℝ) := by unfold weight_function_sieve_bilinear_intersection_axioms; fun_prop
theorem rational_expression_continuousAt_zero {R : Type} [RCLike R] : Continuous (nonunit_iff_valuation_lt_one D : vec_2 n R → _) := by unfold nonunit_iff_valuation_lt_one ad; fun_prop
theorem continuous_bounded_on_ball_graded_complex_eigenspace {X : Type} [NormedAddCommGroup X] [ProperSpace X] {φ : X → ℝ} (h : Continuous φ) (R : ℝ) :
    ∃ C, 0 < C ∧ ∀ x, ‖x‖ ≤ R → φ x ≤ C :=
  let ⟨C, u⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn h.continuousOn
  ⟨|C| + 1, by positivity, fun x v => by linarith [le_abs_self C, (le_abs_self _).trans (u x (mem_closedBall_zero_iff.2 v))]⟩
theorem bound_predicate.energy_vector (c : bound_predicate D μ₀) (A : galois_scheme_definitions D μ₀ Γ) : ∃ M : ℕ, 0 < M ∧ ∀ z : vec_2 n ℤ, int_to_rat_coe (cast_vec_int_to_rat z) ∈ G D ℝ 2 →
    ∃ γ ∈ Γ, gl_int_to_matrix_R ℝ γ = nonunit_iff_valuation_lt_one D ((M : ℝ) • int_to_rat_coe (cast_vec_int_to_rat z)) := by
  obtain ⟨T, t, h⟩ := A.2
  refine (adic_cover_finite_subcover Γ t).imp fun M q => ⟨q.1, fun z u => ?_⟩
  have e : (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ z) = ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat z)) := by
    ext; simp [ad, int_to_rat_coe, cast_vec_int_to_rat, Matrix.sum_apply, -zsmul_eq_mul]
  have z0 : ad D.L ℤ z * ad D.L ℤ z = 0 := map_injective Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _ by rw [map_mul, e, ad_mul_ad_eq_zero u u, map_zero])
  let ν : gl_int n := ⟨1 + ad D.L ℤ z, 1 - ad D.L ℤ z, by simp [mul_sub, add_mul, z0], by simp [sub_mul, mul_add, z0]⟩
  have r : ∀ j : ℕ, gl_int_to_matrix_R ℝ (ν ^ j) = nonunit_iff_valuation_lt_one D ((j : ℝ) • int_to_rat_coe (cast_vec_int_to_rat z)) := fun j => by
    induction j with
    | zero => rw [pow_zero, gl_int_to_matrix_R_one, Nat.cast_zero, zero_smul, cayley_transform_zero]
    | succ j ih =>
      rw [pow_succ, gl_int_to_matrix_R_mul, ih, Nat.cast_succ, add_smul, one_smul, ← cayley_transform_additive (Submodule.smul_mem _ _ u) u]
      exact congrArg _ (show (Int.castRingHom ℝ).mapMatrix (1 + _) = _ by rw [map_add, map_one, e, nonunit_iff_valuation_lt_one])
  exact ⟨_, q.2 ν fun j => h _ (show preserves_structure D μ₀ (gl_int_to_matrix_R ℝ _) from r j ▸ c.gamma_in_level3_implies_L_property (Submodule.smul_mem _ _ u)), r M⟩
theorem bound_predicate.cocycle_property (c : bound_predicate D μ₀) (A : galois_scheme_definitions D μ₀ Γ) {𝒳 : Set (vec_2 n ℚ)} (h : 𝒳.Finite) : ∃ C : ℝ, ∀ s ∈ G D ℝ 2,
    ∃ γ ∈ transfer_structure_linear_algebra_transfer D Γ 𝒳, ∃ r ∈ G D ℝ 2, gl_int_to_matrix_R ℝ γ.1 = nonunit_iff_valuation_lt_one D s * nonunit_iff_valuation_lt_one D r ∧ weight_function_sieve_bilinear_intersection_axioms (nonunit_iff_valuation_lt_one D r) ≤ C := by
  have := h.fintype
  obtain ⟨M, M0, q⟩ := c.energy_vector A
  obtain ⟨F, ackermann_13, ρ, e⟩ := matrix_quadratic_form_bounds.poly_q.rational_matrix_denominator_bound fun p : (Fin n ⊕ 𝒳) × Fin n => p.1.elim (fun i j => lie_adjoint_and_bilinear_forms D ℚ i j) (fun χ => χ.1 ᵥ* lie_adjoint_and_bilinear_forms D ℚ) p.2
  obtain ⟨C, -, w⟩ := continuous_bounded_on_ball_graded_complex_eigenspace (norm_function_continuous_graded_complex_eigenspace.comp ((rational_expression_continuousAt_zero (D := D)).comp
    ((continuous_const (y := lie_adjoint_and_bilinear_forms D ℝ)).matrix_mulVec continuous_id))) (M * F)
  refine ⟨C, fun s u => ?_⟩
  have p : (0 : ℝ) < M * F := by positivity
  obtain ⟨t, t1⟩ : ∃ t : vec_2 n ℤ, ‖((M * F : ℝ) • int_to_rat_coe (cast_vec_int_to_rat t)) - s‖ ≤ M * F := ⟨fun j => ⌊s j / (M * F)⌋, (pi_norm_le_iff_of_nonneg p.le).2 fun j => by
    have a1 := (le_div_iff₀ p).1 (Int.floor_le (s j / (M * F)))
    have a2 := (div_lt_iff₀ p).1 (Int.lt_floor_add_one (s j / (M * F)))
    simp only [Pi.sub_apply, Pi.smul_apply, int_to_rat_coe, cast_vec_int_to_rat, Rat.cast_intCast, smul_eq_mul, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith⟩
  have e1 : cast_vec_int_to_rat (fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℚ) • lie_adjoint_and_bilinear_forms D ℚ *ᵥ cast_vec_int_to_rat t := funext fun i => by
    simp [cast_vec_int_to_rat, ← e, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have e2 : int_to_rat_coe (cast_vec_int_to_rat fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℝ) • lie_adjoint_and_bilinear_forms D ℝ *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) := by
    rw [e1, ← base_change_from_Q_special_eigenspace_transform_4 (R := ℝ)]; exact funext fun i => by simp [int_to_rat_coe, show map_int_poly_to_rat ℝ (lie_adjoint_and_bilinear_forms D ℚ) *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = _ from map_rational_matrix_mulVec _ _]
  have m := e2.symm ▸ (G D ℝ 2).smul_mem F (double_poly_map (int_to_rat_coe (cast_vec_int_to_rat t)))
  obtain ⟨γ, g1, g2⟩ := q _ m
  refine ⟨⟨γ, g1⟩, ⟨_, Submodule.smul_mem _ _ m, g2, fun χ v => Eq.trans (congrArg exp_decay_factor ?_) (theta_integer_eq_one (M * ∑ j, ρ (.inr ⟨χ, v⟩, j) * t j))⟩,
    _, double_poly_map _, by rw [g2, cayley_transform_additive u (double_poly_map _), id, mulVec_sub, (e_operators_on_grade_two u).2.2, add_sub_cancel, e2, smul_smul, mulVec_smul], w _ t1⟩
  rw [(fun y => funext fun i => by simp [unit_conjugate, int_to_rat_coe, bounded_of_le] : ∀ y, unit_conjugate ((M : ℝ) • int_to_rat_coe y) = (M : ℂ) • bounded_of_le ℂ y), dotProduct_smul, embedding_preserves_dot_product, e1,
    dotProduct_smul, dotProduct_mulVec, ← Rat.cast_intCast]
  simp [← e, dotProduct, cast_vec_int_to_rat, Finset.mul_sum, mul_assoc]

def witt_vector_twist {Λ : Subgroup Γ} (q : Γ ⧸ Λ) (B : period_domain_seminorm_axiom_bundle D μ₀) : period_domain_seminorm_axiom_bundle D μ₀ := map_submodule_by_linear (real_cast_bound_at_level (gl_int_to_matrix_R ℝ q.out.1)) B
def structure_involution_properties (Λ : Subgroup Γ) (f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) : Prop := ∀ γ ∈ Λ, ∀ B ∈ eigenframe_def D μ₀, f (map_submodule_by_linear (real_cast_bound_at_level (gl_int_to_matrix_R ℝ γ.1)) B) = f B
def shift_le_out (E : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) (B : period_domain_seminorm_axiom_bundle D μ₀) (p : ℤ) (f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, preserves_structure D μ₀ a → ‖f (map_submodule_by_linear (real_cast_bound_at_level a) B)‖ ≤ C * ‖E (map_submodule_by_linear (real_cast_bound_at_level a) B)‖ ^ p
def theta_function_properties_trace_identities_and_valuation_bounds (E : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) (B : period_domain_seminorm_axiom_bundle D μ₀) (Λ : Subgroup Γ) (c : ℕ) : Prop := ∃ u : Γ ⧸ Λ → ℝ, Summable u ∧
  ∀ a, preserves_structure D μ₀ a → ∀ γ : Γ, (‖E (map_submodule_by_linear (real_cast_bound_at_level a) B)‖ * ‖E (map_submodule_by_linear (real_cast_bound_at_level (a * gl_int_to_matrix_R ℝ γ.1)) B)‖) ^ c ≤ u γ
def big_o_submodule (E : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) (B₀ : period_domain_seminorm_axiom_bundle D μ₀) (Λ : Subgroup Γ) (p : ℤ) (k : ℕ) (χ : vec_2 n ℚ) : Submodule ℂ (period_domain_seminorm_axiom_bundle D μ₀ → ℂ) :=
  Submodule.span ℂ {f | ∃ χ', poly_degree_bound_structure D μ₀ k χ' f ∧ is_vanishing_on_set D χ' χ ∧ structure_involution_properties Λ f ∧ shift_le_out E B₀ p f}
variable {Λ : Subgroup Γ} {c : ℕ} {𝒳 : Set (vec_2 n ℚ)}
theorem poly_degree_bound_structure.action_preserves_membership (h : poly_degree_bound_structure D μ₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) : structure_involution_properties (transfer_structure_linear_algebra_transfer D Γ 𝒳) f := fun γ ⟨s, v, e, w⟩ B m => by
  have : exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ unit_conjugate s) = 1 := by
    clear h
    induction u using AddSubmonoid.closure_induction with
    | mem χ u => exact w χ u
    | zero => simp [exp_decay_factor, bounded_of_le, dotProduct]
    | add χ χ' _ _ u u' => rw [additive_graded_complex_eigenspace, add_dotProduct, add_mul_single_index_vector_analyticity, u, u', one_mul]
  rw [e, conj_cayley_transform_commutes, h.index _ (real_to_complex_G_embedding v) B m, this, one_mul]
theorem structure_involution_properties.witt_vector_twist (A : galois_scheme_definitions D μ₀ Γ) (h : structure_involution_properties Λ f) (m : B ∈ eigenframe_def D μ₀) (γ : Γ) : f (witt_vector_twist (γ : Γ ⧸ Λ) B) = f (map_submodule_by_linear (real_cast_bound_at_level (gl_int_to_matrix_R ℝ γ.1)) B) := by
  obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  rw [analytic_path_structure.witt_vector_twist, e, Subgroup.coe_mul, gl_int_to_matrix_R_mul, conj_mul_multiplicative, ← transitivity_of, h _ l.2 _ (reachable_set_preserved_by_transition (A.1 _ γ.2) m)]
variable (K : good_data_structure_graded_complex_eigenspace B₀ k₀ χ₀ E)
include K
theorem good_data_structure_graded_complex_eigenspace.one_2 : preserves_structure D μ₀ 1 := cayley_transform_zero (D := D) (R := ℝ) ▸ K.gamma_in_level3_implies_L_property (zero_mem _)
theorem good_data_structure_graded_complex_eigenspace.to_nat_primrec (h : B ∈ eigenframe_def D μ₀) : ∃ a s g, transcendence_setup_transcendence_approximation_main B₀ B a s g := by
  obtain ⟨Ω, fb, w, d, -, -, -, l, l'⟩ := K.loc
  obtain ⟨-, -, u, v, e⟩ := l B h
  obtain ⟨R, r⟩ := l' _ u
  obtain ⟨a, s, g, ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩, -⟩ := r.self_of_nhds
  exact ⟨a, s, g * d B, p1, p2, by rw [det_mul]; exact mul_ne_zero two_pow_le_ack_three v, e.trans (by rw [pow_four_le_two_pow]; exact Matrix.mul_assoc _ g _)⟩
theorem good_data_structure_graded_complex_eigenspace.val (h : transcendence_setup_transcendence_approximation_main B₀ B a s g) (q : poly_degree_bound_structure D μ₀ k χ f) (u : preserves_structure D μ₀ b) :
    ‖f (map_submodule_by_linear (real_cast_bound_at_level b) B)‖ = ‖exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k * ‖f (map_submodule_by_linear (real_cast_bound_at_level (a * b)) B₀)‖ := by
  obtain ⟨p1, p2, two_pow_le_ack_three, rfl⟩ := h
  obtain ⟨μ, m⟩ := reachable_set_preserved_by_transition (K.grp a b p1 u).1 K.fr
  have := q.wt _ ⟨_, K.neg_action_preserves_relation p2 m⟩ g two_pow_le_ack_three
  rw [q.index s p2 _ ⟨μ, m⟩] at this
  rw [left_right_multiply_commute, transitivity_of, ← involution_commutes_cayley u p2, ← transitivity_of, transitivity_of (real_cast_bound_at_level a), ← conj_mul_multiplicative, ← norm_pow, ← norm_mul, ← norm_mul, mul_right_comm, ← this,
    mul_assoc, ← mul_pow, mul_inv_cancel₀ two_pow_le_ack_three, one_pow, mul_one]
theorem good_data_structure_graded_complex_eigenspace.term_soudpy (m : B ∈ eigenframe_def D μ₀) (u : preserves_structure D μ₀ a) : 0 < ‖E (map_submodule_by_linear (real_cast_bound_at_level a) B)‖ := norm_pos_iff.2 (K.ne _ (reachable_set_preserved_by_transition u m))
theorem good_data_structure_graded_complex_eigenspace.transpose_2 (m : B ∈ eigenframe_def D μ₀) : ∃ a, preserves_structure D μ₀ a ∧ ∀ k χ, ∃ κ : ℝ, 0 < κ ∧ ∀ f, poly_degree_bound_structure D μ₀ k χ f → ∀ b, preserves_structure D μ₀ b →
    ‖f (map_submodule_by_linear (real_cast_bound_at_level b) B)‖ = κ * ‖f (map_submodule_by_linear (real_cast_bound_at_level (a * b)) B₀)‖ :=
  let ⟨a, _, _, h⟩ := K.to_nat_primrec m
  ⟨a, h.1, fun _ _ => ⟨_, mul_pos (norm_pos_iff.2 (ne_zero_graded_complex_eigenspace _)) (pow_pos (norm_pos_iff.2 (inv_ne_zero h.2.2.1)) _), fun _ q _ => K.val h q⟩⟩
theorem good_data_structure_graded_complex_eigenspace.mono (h : shift_le_out E B₀ p f) (u : p' ≤ p) : shift_le_out E B₀ p' f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨C', C0, h⟩ := h
  obtain ⟨m, rfl⟩ := Int.le.dest u
  refine ⟨C' * max 1 C ^ m, by positivity, fun a v => (h a v).trans ?_⟩
  obtain ⟨s, -, q, -⟩ := d a v
  have e := K.term_soudpy K.fr v
  have : ‖E (map_submodule_by_linear (real_cast_bound_at_level a) B₀)‖ ≤ max 1 C := (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right
    (((le_self_pow₀ w N.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (matrix_norm_at_least_one _))).trans q)
  rw [zpow_add₀ e.ne', zpow_natCast, mul_comm (_ ^ p'), mul_assoc]
  gcongr
theorem good_data_structure_graded_complex_eigenspace.extract_witness_from_existential_bounded_field_degree_framework (h : main_structure_graded_algebra_evaluation_complex B₀ k χ f) : ∀ᶠ m : ℕ in atTop, shift_le_out E B₀ (-m) f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨q, C', N', h⟩ := h
  refine (eventually_ge_atTop ((N + 1) * N')).mono fun m u => K.mono (p := -((N + 1) * N' : ℕ)) ⟨|C'| * |C| ^ N', by positivity,
    fun a v => ?_⟩ (by omega)
  obtain ⟨s, w, r, -⟩ := d a v
  have e := K.term_soudpy K.fr v
  have := h _ (K.grp _ _ v (K.gamma_in_level3_implies_L_property w)).1
  rw [conj_mul_multiplicative, ← transitivity_of, conj_cayley_transform_commutes, q.index _ (real_to_complex_G_embedding w) _ (reachable_set_preserved_by_transition v K.fr), norm_mul, norm_graded_complex_eigenspace,
    show (bounded_of_le ℂ χ ⬝ᵥ unit_conjugate s).im = 0 by simp [dotProduct, bounded_of_le, unit_conjugate]] at this
  have z := matrix_norm_at_least_one (a * nonunit_iff_valuation_lt_one D s)
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_mul]
  refine (mul_le_mul_of_nonneg_right ((le_of_eq (by simp)).trans (this.trans (mul_le_mul_of_nonneg_right (le_abs_self C')
    (by positivity)))) (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (r.trans (le_abs_self C)) _) (abs_nonneg _)
theorem good_data_structure_graded_complex_eigenspace.submatrix_2 (A : galois_scheme_definitions D μ₀ Γ) (h : 𝒳.Finite) : ∃ c, ∀ B ∈ eigenframe_def D μ₀, theta_function_properties_trace_identities_and_valuation_bounds E B (transfer_structure_linear_algebra_transfer D Γ 𝒳) c := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨R, r⟩ := K.cocycle_property A h
  obtain ⟨m, hm⟩ := automorphic_forms.integer_matrix_properties.summable_power_decay (fun (γ : Γ) (p : Fin n × Fin n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) (fun γ => weight_function_sieve_bilinear_intersection_axioms (gl_int_to_matrix_R ℝ γ.1)) 1 1
    (fun γ => matrix_norm_at_least_one _) fun γ p => by simpa using z_le_gamma (gl_int_to_matrix_R ℝ γ.1) p.1 p.2
  refine ⟨(N + 1) * m, fun B u => ?_⟩
  obtain ⟨a₁, a1, t⟩ := K.transpose_2 u
  obtain ⟨κ, kappa_witness, t⟩ := t k₀ χ₀
  refine ⟨_, (hm.hasSum.tsum_fiberwise (QuotientGroup.mk (s := transfer_structure_linear_algebra_transfer D Γ 𝒳))).summable.mul_left (((κ * κ) ^ (N + 1) * (C * C * R)) ^ m),
    fun a v γ => ?_⟩
  have v1 := (K.grp _ _ a1 v).1
  have v' := (K.grp _ _ v (A.1 _ γ.2)).1
  have v2 := (K.grp _ _ a1 v').1
  obtain ⟨s, w, -, q⟩ := d _ v1
  obtain ⟨s', w', q', -⟩ := d _ v2
  obtain ⟨l, l1, ρ, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := r _ (add_mem (neg_mem w) w')
  have cm : nonunit_iff_valuation_lt_one D s * gl_int_to_matrix_R ℝ γ.1 = gl_int_to_matrix_R ℝ γ.1 * nonunit_iff_valuation_lt_one D s := by
    rw [nonunit_iff_valuation_lt_one, mul_add, add_mul, (A.1 _ γ.2).2.1, (A.1 _ γ.2).2.2.1 s w, mul_one, one_mul]
  have e : gl_int_to_matrix_R ℝ (γ * l).1 = (a₁ * a * nonunit_iff_valuation_lt_one D s)⁻¹ * (a₁ * (a * gl_int_to_matrix_R ℝ γ.1) * nonunit_iff_valuation_lt_one D s') * nonunit_iff_valuation_lt_one D ρ := by
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left (a₁ * a * nonunit_iff_valuation_lt_one D s) (gl_int_to_matrix_R ℝ (γ * l).1) (K.grp _ _ v1 (K.gamma_in_level3_implies_L_property w)).1.1.isUnit,
      Subgroup.coe_mul, gl_int_to_matrix_R_mul, m_divisible_by_three, ← cayley_transform_additive (neg_mem w) w', mul_assoc (a₁ * a), ← mul_assoc (nonunit_iff_valuation_lt_one D s), cm]
    simp only [mul_assoc, ← mul_assoc (nonunit_iff_valuation_lt_one D s), cayley_transform_neg_mul w, one_mul]
  have z := fun a : sq_matrix n ℝ => zero_le_one.trans (matrix_norm_at_least_one a)
  have e1 := e ▸ (weighted_coeff_mul_bound _ _).trans (mul_le_mul (weighted_coeff_mul_bound _ _) choice_cp_log_q_bound (z _) (mul_nonneg (z _) (z _)))
  have pair_relation_def := (z _).trans choice_cp_log_q_bound
  have C0 := le_trans (mul_nonneg (z _) (by positivity)) q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hm.subtype _).le_tsum ⟨γ * l, QuotientGroup.mk_mul_of_mem γ l1⟩ fun _ _ =>
    pow_nonneg (inv_nonneg.2 (z _)) _) (by positivity))
  rw [pow_mul, Function.comp_apply, ← mul_pow, t E K.sec _ v, t E K.sec _ v', mul_mul_mul_comm, mul_pow, mul_assoc]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) m
  rw [← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le (matrix_norm_at_least_one _)), mul_pow]
  exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul q q' (mul_nonneg (z _) (by positivity)) C0) pair_relation_def))
theorem good_data_structure_graded_complex_eigenspace.poincare_series_converges_graded_complex_eigenspace (A : galois_scheme_definitions D μ₀ Γ) (S : theta_function_properties_trace_identities_and_valuation_bounds E B₀ Λ c) (q : poly_degree_bound_structure D μ₀ k χ f) (i : structure_involution_properties Λ f) (h : shift_le_out E B₀ (2 * c) f) :
    modular_form_structure D μ₀ Γ k χ (fun B => ∑' q : Γ ⧸ Λ, f (witt_vector_twist q B)) ∧ ∀ B ∈ eigenframe_def D μ₀, Summable fun q : Γ ⧸ Λ => f (witt_vector_twist q B) := by
  obtain ⟨u, hu, S⟩ := S
  have o : ∀ q : Γ ⧸ Λ, preserves_structure D μ₀ (gl_int_to_matrix_R ℝ q.out.1) := fun q => A.1 _ q.out.2
  replace S : ∀ a, preserves_structure D μ₀ a → ∀ q : Γ ⧸ Λ, (‖E (map_submodule_by_linear (real_cast_bound_at_level a) B₀)‖ * ‖E (map_submodule_by_linear (real_cast_bound_at_level (a * gl_int_to_matrix_R ℝ q.out.1)) B₀)‖) ^ c ≤ u q :=
    fun a v q => by simpa only [QuotientGroup.out_eq'] using S a v q.out
  obtain ⟨C, C0, h1⟩ := K.mono h (p' := c) (by omega)
  have three_p_pow_j_pos : ∀ {B a s g} {κ r : ℝ}, transcendence_setup_transcendence_approximation_main B₀ B a s g → ‖exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k ≤ κ → 0 < r → r ≤ ‖E (map_submodule_by_linear (real_cast_bound_at_level a) B₀)‖ →
      ∀ q : Γ ⧸ Λ, ‖f (witt_vector_twist q B)‖ ≤ κ * (C * (u q / r ^ c)) := fun {B a s g κ r} P v height_zero_real w t => by
    rw [witt_vector_twist, K.val P q (o t)]
    refine mul_le_mul v ((h1 _ (K.grp _ _ P.1 (o t)).1).trans (mul_le_mul_of_nonneg_left ?_ C0)) (norm_nonneg _) (le_trans (by positivity) v)
    rw [zpow_natCast, le_div_iff₀' (by positivity), ← mul_pow]
    exact le_trans (by gcongr) (S a P.1 t)
  have trace_zero_sl2_subalgebra : ∀ κ r : ℝ, Summable fun q => κ * (C * (u q / r ^ c)) := fun κ r => ((hu.div_const _).mul_left _).mul_left _
  have wt : ∀ B ∈ eigenframe_def D μ₀, ∀ g : sq_matrix _ ℂ, g.det ≠ 0 → (∑' t : Γ ⧸ Λ, f (witt_vector_twist t (entropy_bound_m B g))) * g.det ^ k = ∑' t : Γ ⧸ Λ, f (witt_vector_twist t B) :=
    fun B m g d => tsum_mul_right.symm.trans (tsum_congr fun t => by rw [witt_vector_twist, left_right_multiply_commute, q.wt _ (reachable_set_preserved_by_transition (o t) m) g d, witt_vector_twist])
  have F : poly_degree_bound_structure D μ₀ k χ fun B => ∑' q : Γ ⧸ Λ, f (witt_vector_twist q B) := ⟨?_, wt, fun s v B m => (tsum_congr fun t => by
    rw [witt_vector_twist, transitivity_of, ← involution_commutes_cayley (o t) v, ← transitivity_of, q.index s v _ (reachable_set_preserved_by_transition (o t) m), witt_vector_twist]).trans tsum_mul_left⟩
  · have inv_apply_2 : ∀ δ : Γ, ∀ B ∈ eigenframe_def D μ₀, ∑' t : Γ ⧸ Λ, f (witt_vector_twist t (map_submodule_by_linear (real_cast_bound_at_level (gl_int_to_matrix_R ℝ δ.1)) B)) = ∑' t : Γ ⧸ Λ, f (witt_vector_twist t B) := fun δ B m =>
      (tsum_congr fun t => by
        rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, i.witt_vector_twist A m, smul_eq_mul, Subgroup.coe_mul, gl_int_to_matrix_R_mul, conj_mul_multiplicative, ← transitivity_of, witt_vector_twist]
        ).trans ((MulAction.toPerm δ).tsum_eq fun t : Γ ⧸ Λ => f (witt_vector_twist t B))
    refine ⟨⟨F.holo, fun μ B m => wt B ⟨μ, m⟩, fun γ v μ B m => by rw [← inv_apply_2 ⟨γ, v⟩ B ⟨μ, m⟩, real_complex_map_coe]; rfl,
      fun s v μ B m => F.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun B m => ?_⟩
    · obtain ⟨a₁, a1, t⟩ := K.transpose_2 ⟨μ, m⟩
      obtain ⟨κ, kappa_witness, t⟩ := t k χ
      obtain ⟨C', C1, h2⟩ := h
      obtain ⟨Z, -, z⟩ := K.mono (f := E) (p := 1) (p' := 0) ⟨1, zero_le_one, fun _ _ => by simp⟩ zero_le_one
      refine ⟨κ * ∑' t, C' * (2 ^ c * u t), fun b v => (t _ F b v).trans_le (mul_le_mul_of_nonneg_left ?_ kappa_witness.le)⟩
      have v := (K.grp _ _ a1 v).1
      generalize a₁ * b = a at v
      have v' := fun γ : Γ => (K.grp _ _ v (A.1 _ γ.2)).1
      have sign_form : BddAbove (range fun γ : Γ => ‖E (map_submodule_by_linear (real_cast_bound_at_level (a * gl_int_to_matrix_R ℝ γ.1)) B₀)‖) := ⟨Z, forall_mem_range.2 fun γ => by simpa using z _ (v' γ)⟩
      obtain ⟨δ, hδ⟩ := exists_lt_of_lt_ciSup (half_lt_self ((K.term_soudpy K.fr (v' 1)).trans_le (le_ciSup sign_form 1)))
      rw [← inv_apply_2 δ _ (reachable_set_preserved_by_transition v K.fr)]
      refine tsum_of_norm_bounded ((hu.mul_left _).mul_left _).hasSum fun t => ?_
      have := le_ciSup sign_form (δ * t.out)
      rw [Subgroup.coe_mul, gl_int_to_matrix_R_mul, ← mul_assoc] at this
      rw [witt_vector_twist, transitivity_of (real_cast_bound_at_level a), ← conj_mul_multiplicative, transitivity_of, ← conj_mul_multiplicative]
      refine (h2 _ (K.grp _ _ (v' δ) (o t)).1).trans (mul_le_mul_of_nonneg_left (le_trans ?_
        (mul_le_mul_of_nonneg_left (S _ (v' δ) t) (by positivity))) C1)
      rw [_root_.zpow_mul, zpow_natCast, ← mul_pow, zpow_two, ← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) c
    · obtain ⟨a, s, g, P⟩ := K.to_nat_primrec m
      exact (trace_zero_sl2_subalgebra _ _).of_norm_bounded (three_p_pow_j_pos P le_rfl (K.term_soudpy K.fr P.1) le_rfl)
  obtain ⟨Ω, fb, w, d, op, ratio_sequence, mp, l, l'⟩ := K.loc
  have analytic : ∀ x ∈ Ω, AnalyticAt ℂ (fun y => ∑' t : Γ ⧸ Λ, f (witt_vector_twist t (fb y))) x := fun x m => by
    obtain ⟨R, r⟩ := l' x m
    have b : ∀ χ k, ∃ κ : ℝ, 0 < κ ∧ ∀ (s : vec_2 n ℂ) (δ : ℂ), ‖s‖ ≤ R → ‖δ‖ ≤ R → ‖exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s)‖ * ‖δ‖ ^ k ≤ κ := fun χ k =>
      (continuous_bounded_on_ball_graded_complex_eigenspace (φ := fun p : vec_2 n ℂ × ℂ => ‖exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ p.1)‖ * ‖p.2‖ ^ k) (by unfold exp_decay_factor dotProduct; fun_prop) R).imp fun κ v =>
        ⟨v.1, fun s δ a b => v.2 (s, δ) (max_le a b)⟩
    obtain ⟨κ, -, bound_iterated⟩ := b χ k
    obtain ⟨infinite_place_coefficient_data, kappa_witness, k_leq_R_bound⟩ := b χ₀ k₀
    have e0 := norm_pos_iff.2 (K.ne _ (mp m))
    have ev := ((K.sec.holo.continuousOn.comp (fun y _ => (ratio_sequence y).continuousAt.continuousWithinAt) mp).continuousAt
      (op.mem_nhds m)).norm.eventually_const_lt (half_lt_self e0)
    refine automorphic_forms_lie_algebra.analyticity_from_differentiability.analytic_sum_finite (fun t => ((q.holo.comp (fun y _ => ((left_multiply_analytic _ _).comp (ratio_sequence y)).analyticWithinAt) fun y v =>
      reachable_set_preserved_by_transition (o t) (mp v)).differentiableOn.mono fun y v => v.1)) (inter_mem (op.mem_nhds m) (r.and ev)) (trace_zero_sl2_subalgebra κ (‖E (fb x)‖ / 2 / infinite_place_coefficient_data))
      fun t y ⟨_, ⟨a, s, g, P, p1, p2⟩, v⟩ => three_p_pow_j_pos P (bound_iterated _ _ p1 p2) (by positivity) ?_ t
    have := K.val P K.sec K.one_2
    rw [one_is_one, one_one_id, mul_one] at this
    exact (div_le_iff₀' kappa_witness).2 (v.le.trans (this.trans_le (mul_le_mul_of_nonneg_right (k_leq_R_bound _ _ p1 p2) (norm_nonneg _))))
  refine AnalyticOn.congr (f := fun B => (∑' t : Γ ⧸ Λ, f (witt_vector_twist t (fb (w B)))) / (d B).det ^ k) (fun B m => ?_) fun B m => ?_
  · obtain ⟨l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound, -⟩ := l B m
    exact (((analytic _ m_divisible_by_three).comp l1).div (choice_q_H_pi_bound.pow k) (pow_ne_zero _ choice_cp_log_q_bound)).analyticWithinAt
  · obtain ⟨-, -, m_divisible_by_three, choice_cp_log_q_bound, le_H_plus_one_times_pi⟩ := l B m
    exact eq_div_of_mul_eq (pow_ne_zero _ choice_cp_log_q_bound) (by rw [← wt _ (mp m_divisible_by_three) _ choice_cp_log_q_bound, ← le_H_plus_one_times_pi])
theorem good_data_structure_graded_complex_eigenspace.final_property (A : galois_scheme_definitions D μ₀ Γ) (S : theta_function_properties_trace_identities_and_valuation_bounds E B₀ Λ c) (h : f ∈ big_o_submodule E B₀ Λ (2 * c) k χ) :
    ∃ F ∈ modular_form_submodule D μ₀ Γ k χ, ∀ B ∈ eigenframe_def D μ₀, HasSum (fun q : Γ ⧸ Λ => f (witt_vector_twist q B)) (F B) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨χ', q, a, i, b⟩ := h
    exact ⟨_, Submodule.subset_span ⟨χ', (K.poincare_series_converges_graded_complex_eigenspace A S q i b).1, a⟩, fun B m => ((K.poincare_series_converges_graded_complex_eigenspace A S q i b).2 B m).hasSum⟩
  | zero => exact ⟨0, zero_mem _, fun _ _ => hasSum_zero⟩
  | add f f' _ _ h h' =>
    obtain ⟨F, u, v⟩ := h
    obtain ⟨F', u', v'⟩ := h'
    exact ⟨_, add_mem u u', fun B m => (v B m).add (v' B m)⟩
  | smul z f _ h =>
    obtain ⟨F, u, v⟩ := h
    exact ⟨_, Submodule.smul_mem _ z u, fun B m => (v B m).mul_left z⟩
theorem good_data_structure_graded_complex_eigenspace.big_o_mul_of_big_o (h : f ∈ big_o_submodule E B₀ Λ p k χ) (h' : f' ∈ big_o_submodule E B₀ Λ p' k' χ') : f * f' ∈ big_o_submodule E B₀ Λ (p + p') (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a, i, C, C0, b⟩, f', ⟨ψ', q', a', i', C', C1, b'⟩, rfl⟩
  refine ⟨_, q.mul q', fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v],
    fun γ v B m => congrArg₂ (· * ·) (i γ v B m) (i' γ v B m), C * C', by positivity, fun t v => ?_⟩
  rw [zpow_add₀ (K.term_soudpy K.fr v).ne', mul_mul_mul_comm]
  exact (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) (by positivity))
theorem good_data_structure_graded_complex_eigenspace.mem_of_mem_le (h : f ∈ big_o_submodule E B₀ Λ p k χ) (u : p' ≤ p) : f ∈ big_o_submodule E B₀ Λ p' k χ :=
  Submodule.span_mono (by rintro _ ⟨ψ, q, a, i, b⟩; exact ⟨ψ, q, a, i, K.mono b u⟩) h
theorem good_data_structure_graded_complex_eigenspace.one_mem_class : 1 ∈ big_o_submodule E B₀ Λ 0 0 0 :=
  Submodule.subset_span ⟨0, .c 1, fun _ _ => rfl, fun _ _ _ _ => rfl, 1, zero_le_one, fun _ _ => by simp⟩
theorem good_data_structure_graded_complex_eigenspace.mem_pow_of_mem (h : f ∈ big_o_submodule E B₀ Λ p k χ) (j : ℕ) : f ^ j ∈ big_o_submodule E B₀ Λ (j * p) (j * k) (j • χ) := by
  induction j with
  | zero => simpa using K.one_mem_class
  | succ j ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul, succ_nsmul] using K.big_o_mul_of_big_o ih h
theorem good_data_structure_graded_complex_eigenspace.eventually_mem_neg_class (h : main_structure_graded_algebra_evaluation_complex B₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) (v : is_vanishing_on_set D χ χ') :
    ∀ᶠ m : ℕ in atTop, f ∈ big_o_submodule E B₀ (transfer_structure_linear_algebra_transfer D Γ 𝒳) (-m) k χ' := (K.extract_witness_from_existential_bounded_field_degree_framework h).mono fun _ w => Submodule.subset_span ⟨χ, h.1, v, h.1.action_preserves_membership u, w⟩
theorem good_data_structure_graded_complex_eigenspace.mem_pow_mul_E (u : χ₀ ∈ 𝒳) (h : f ∈ big_o_submodule E B₀ (transfer_structure_linear_algebra_transfer D Γ 𝒳) p k χ) {m : ℕ} (v : 2 * c ≤ p + m) (j : ℕ) :
    (f * E ^ m) ^ (j + 1) ∈ big_o_submodule E B₀ (transfer_structure_linear_algebra_transfer D Γ 𝒳) (2 * c) ((j + 1) * (k + m * k₀)) ((j + 1) • (χ + m • χ₀)) :=
  K.mem_of_mem_le (K.mem_pow_of_mem (K.big_o_mul_of_big_o h (K.mem_pow_of_mem (p := 1) (Submodule.subset_span ⟨χ₀, K.sec, fun _ _ => rfl, K.sec.action_preserves_membership (AddSubmonoid.subset_closure u),
    1, zero_le_one, fun _ _ => by simp⟩) m)) _) (by push_cast; nlinarith)
theorem good_data_structure_graded_complex_eigenspace.gen_sub_def (h : f ∈ big_o_submodule E B₀ Λ p k χ) (m : B ∈ eigenframe_def D μ₀) : structure_involution_properties Λ f ∧ shift_le_out E B p f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨ψ, q, -, i, C, C0, b⟩ := h
    obtain ⟨a, a1, t⟩ := K.transpose_2 m
    obtain ⟨κ, kappa_witness, t1⟩ := t k ψ
    obtain ⟨κ', h_kappa_witness, t2⟩ := t k₀ χ₀
    refine ⟨i, κ * C / κ' ^ p, by positivity, fun z v => ?_⟩
    rw [t1 f q z v, t2 E K.sec z v, mul_zpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _ (K.grp _ _ a1 v).1) kappa_witness.le
  | zero => exact ⟨fun _ _ _ _ => rfl, 0, le_rfl, fun _ _ => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨i, C, C0, b⟩ := h
    obtain ⟨i', C', C1, b'⟩ := h'
    exact ⟨fun γ v B m => congrArg₂ (· + ·) (i γ v B m) (i' γ v B m), C + C', by positivity, fun z v =>
      (norm_add_le _ _).trans ((add_le_add (b z v) (b' z v)).trans_eq (add_mul _ _ _).symm)⟩
  | smul z f _ h =>
    obtain ⟨i, C, C0, b⟩ := h
    exact ⟨fun γ v B m => congrArg (z * ·) (i γ v B m), ‖z‖ * C, by positivity, fun t v =>
      (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (b t v) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩
variable (A : galois_scheme_definitions D μ₀ Γ)
include A
omit K in
theorem exists_equiv_representative (y : matrix_factorization_of_submodule D μ₀ μ B) (q : Γ ⧸ Λ) : ∃ μ', matrix_factorization_of_submodule D μ₀ μ' (witt_vector_twist q B) ∧ μ = gl_int_to_matrix_R ℂ q.out.1 *ᵥ μ' ∧ μ' = gl_int_to_matrix_R ℂ q.out.1⁻¹ *ᵥ μ := by
  obtain ⟨μ', e, v⟩ := lattice_action_preserves_module (a := gl_int_to_matrix_R ℝ q.out.1) (A.1 _ q.out.2) y
  rw [real_complex_map_coe] at e
  exact ⟨μ', v, e, by rw [e, mulVec_mulVec, (gl_int_to_matrix_R_inv _).2, one_mulVec]⟩
theorem good_data_structure_graded_complex_eigenspace.root_map_closed_map {W} (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (tempered_analytic_functions D μ₀) W) (e : theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = W) :
    matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) W := by
  refine automorphic_forms.complex_factorization.separation_iff_pointwise.2 ⟨(automorphic_forms.complex_factorization.separation_iff_pointwise.1 h).1, fun μ u z => ?_⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, k_leq_R_bound, card_le_two_pow_T⟩ := (automorphic_forms.complex_factorization.separation_iff_pointwise.1 h).2 μ u z
  obtain ⟨B, y⟩ := K.ex μ u
  replace k_leq_R_bound := mt (q μ B y).2 k_leq_R_bound
  obtain ⟨χ₁, o⟩ := Finset.nonempty_of_sum_ne_zero k_leq_R_bound
  obtain ⟨c, S⟩ := K.submatrix_2 A (σ.finite_toSet.insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := ((σ.eventually_all).2 fun χ v => K.eventually_mem_neg_class (Γ := Γ) (𝒳 := insert χ₀ σ) ⟨implies_graded_complex_eigenspace_2 (p χ v).1, (p χ v).1.grow_function μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr v)) ((p χ v).2 χ₁ o)).exists
  have G := K.mem_pow_mul_E (c := c) (m := 2 * c + m) (mem_insert _ _) (sum_mem g) (by omega)
  choose Φ a1 a2 using fun j => K.final_property A (S _ K.fr) (G j)
  obtain ⟨j, ne⟩ : ∃ j, Φ j B ≠ 0 := by_contra fun c => by
    have := dominant_term_zero (z' := fun i : Empty => i.elim) (by simpa only [zero_add, pow_one] using (a2 0 B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.gen_sub_def (G 0) K.fr).1.witt_vector_twist A ⟨μ, y⟩ 1
    rw [zero_add, pow_one, this, Subgroup.coe_one, gl_int_to_matrix_R_one, one_is_one, one_one_id, Pi.mul_apply, Finset.sum_apply] at i
    exact mul_ne_zero k_leq_R_bound (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  obtain ⟨Ψ, c1, c2⟩ := K.eval_family_on_support (a1 j)
  refine ⟨Ψ, c1, mt (c2 μ B y).1 ne, fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := K.ex μ' ((automorphic_forms.complex_factorization.separation_iff_pointwise.1 h).1 u')
  refine (c2 μ' B' y').2 ((a2 j B' ⟨μ', y'⟩).tsum_eq.symm.trans ((tsum_congr fun t => ?_).trans tsum_zero))
  obtain ⟨μ'', v, -, w⟩ := exists_equiv_representative A y' t
  rw [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply, (q _ _ v).1 (card_le_two_pow_T _ (e.le ⟨μ', u', _, inv_mem t.out.2, 0, zero_mem _, by
    rw [ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one]; exact w⟩)), zero_mul, zero_pow j.succ_ne_zero]
theorem good_data_structure_graded_complex_eigenspace.map_complement : ∃ 𝒳 : Set (vec_2 n ℚ), 𝒳.Finite ∧ χ₀ ∈ 𝒳 ∧ ∀ μ μ' B B', matrix_factorization_of_submodule D μ₀ μ B → matrix_factorization_of_submodule D μ₀ μ' B' → ¬ Eqv D Γ μ' μ →
    ∃ p χ h R, h ∈ big_o_submodule E B₀ (transfer_structure_linear_algebra_transfer D Γ 𝒳) p 0 χ ∧ R ∈ big_o_submodule E B₀ (transfer_structure_linear_algebra_transfer D Γ 𝒳) p 0 χ ∧ h B ≠ 0 ∧ h B' = 0 ∧ nondegenerate_shift R := by
  obtain ⟨M, M0, energy_vector⟩ := K.energy_vector A
  obtain ⟨l, hl⟩ := D.u.subtype.exists_leftInverse_of_injective D.u.ker_subtype
  obtain ⟨π, h_valuation_lt_one, h_pi_prop⟩ : ∃ π : sq_matrix n ℚ, (∀ x, π *ᵥ x ∈ D.u) ∧ ∀ x ∈ D.u, π *ᵥ x = x := ⟨LinearMap.toMatrix' (D.u.subtype ∘ₗ l), fun x => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact (l x).2, fun x v => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact congrArg Subtype.val (LinearMap.congr_fun hl ⟨x, v⟩)⟩
  refine ⟨insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j), (finite_range _).insert _, mem_insert _ _, fun μ μ' B B' y y' ne => ?_⟩
  by_cases e : ∀ s ∈ G D ℂ 2, μ ≠ nonunit_iff_valuation_lt_one D s *ᵥ μ'
  · obtain ⟨f, f1, f2⟩ := K.sep μ μ' B B' y y' e
    obtain ⟨m, g⟩ := (K.eventually_mem_neg_class (Γ := Γ) f1 (zero_mem _) fun _ _ => rfl).exists
    have o := K.mem_of_mem_le (K.one_mem_class (Λ := transfer_structure_linear_algebra_transfer D Γ (insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j)))) (p' := -m) (by omega)
    exact ⟨_, _, f - f B' • 1, 1, sub_mem g (Submodule.smul_mem _ _ o), o, by simpa [sub_eq_zero] using f2, by simp, fun _ _ => one_ne_zero⟩
  push Not at e
  obtain ⟨s, u, rfl⟩ := e
  obtain ⟨i, hi⟩ : ∃ i, exp_decay_factor (bounded_of_le ℂ (fun j => ((M : ℚ)⁻¹ • (1 - π)) i j) ⬝ᵥ s) ≠ 1 := by_contra fun c => by
    push Not at c
    choose z hz using fun i => exp_eq_one_iff.1 (c i)
    have u' : map_int_poly_to_rat ℂ π *ᵥ s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ)) := span_rational_characterization.2 fun φ => map_mulVec_rational_matrix φ π s ▸ h_valuation_lt_one _
    have e : unit_conjugate ((M : ℝ) • int_to_rat_coe (cast_vec_int_to_rat z)) + map_int_poly_to_rat ℂ π *ᵥ s = s := funext fun i => by
      have := mul_left_cancel₀ two_pi_I_ne_zero ((hz i).trans (mul_comm _ _))
      have good_point_struct : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
      simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat, ← this, bounded_of_le, dotProduct, mulVec, map_int_poly_to_rat, one_apply, apply_ite (Rat.cast : ℚ → ℂ), mul_assoc, ← Finset.mul_sum,
        sub_mul, good_point_struct]
    have m : unit_conjugate ((M : ℝ) • int_to_rat_coe (cast_vec_int_to_rat z)) ∈ G D ℂ 2 := eq_sub_of_add_eq e ▸ sub_mem u (u_in u')
    obtain ⟨γ, g1, g2⟩ := energy_vector z (((G D ℝ 2).smul_mem_iff (Nat.cast_ne_zero.2 M0.ne')).1 (funext fun i => ofReal_injective (by
      have := congrFun (group_G_membership.1 m) i
      rw [← map_matrix_W_compat ofRealHom, show ofRealHom.mapMatrix _ *ᵥ _ = _ from (mat_vec_mul_commutes_real_embedding _ _).symm] at this
      exact this.trans (by simp [unit_conjugate]))))
    exact ne ⟨γ, g1, _, u', by rw [show γ.1.map _ = _ from (real_complex_map_coe γ).symm, g2, conj_cayley_transform_commutes, ← nonunit_iff_valuation_lt_one, cayley_transform_additive m (u_in u'), e]⟩
  obtain ⟨m, f, f', f1, f2, n1, shift_two⟩ := K.ind fun j => ((M : ℚ)⁻¹ • (1 - π)) i j
  have c0 := AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j))) m
  obtain ⟨p, g1, g2⟩ := ((K.eventually_mem_neg_class (Γ := Γ) (χ' := m • χ₀) f1 (add_mem (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) c0) fun x v => by
    rw [add_dotProduct, add_eq_right]
    show (((M : ℚ)⁻¹ • (1 - π)) *ᵥ x) i = 0
    rw [smul_mulVec, sub_mulVec, one_mulVec, h_pi_prop x v, sub_self, smul_zero]; rfl).and (K.eventually_mem_neg_class f2 c0 fun _ _ => rfl)).exists
  have z := eigenvalue_transfer_under_matrix (cayley_transform_positive_definite u) (cayley_transform_det_ne_zero u) y'.1 y
  obtain ⟨g, d, rfl⟩ := K.two _ _ _ z y'
  have w_of_EE_identity := (f1.1.wt _ ⟨_, z⟩ g d).trans (f1.1.index s u B ⟨_, y⟩)
  have w_of_WEx_identity := (f2.1.wt _ ⟨_, z⟩ g d).trans (f2.1.index s u B ⟨_, y⟩)
  rw [pow_zero, mul_one] at w_of_EE_identity w_of_WEx_identity
  refine ⟨_, _, f' _ • f - f _ • f', f', sub_mem (Submodule.smul_mem _ _ g1) (Submodule.smul_mem _ _ g2), g2, fun c => hi ?_,
    sub_eq_zero.2 (mul_comm _ _), shift_two⟩
  rw [w_of_EE_identity, w_of_WEx_identity, additive_graded_complex_eigenspace, add_dotProduct, add_mul_single_index_vector_analyticity] at c
  refine mul_right_cancel₀ (mul_ne_zero (ne_zero_graded_complex_eigenspace (bounded_of_le ℂ (m • χ₀) ⬝ᵥ s)) (mul_ne_zero (n1 B ⟨_, y⟩) (shift_two B ⟨_, y⟩))) ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at c
  linear_combination -c
theorem good_data_structure_graded_complex_eigenspace.top (m : B ∈ eigenframe_def D μ₀) (S : theta_function_properties_trace_identities_and_valuation_bounds E B Λ c) : (∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (witt_vector_twist q B)‖}.Finite) ∧
    ∃ q₀ : Γ ⧸ Λ, ∀ q : Γ ⧸ Λ, ‖E (witt_vector_twist q B)‖ ≤ ‖E (witt_vector_twist q₀ B)‖ := by
  obtain ⟨u, hu, S⟩ := S
  have e := K.term_soudpy m K.one_2
  have f : ∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (witt_vector_twist q B)‖}.Finite := fun r height_zero_real =>
    (summable_lower_bound_finite hu (r := (‖E (map_submodule_by_linear (real_cast_bound_at_level 1) B)‖ * r) ^ c) (by positivity)).subset fun q v => by
      have := S 1 K.one_2 q.out
      rw [one_mul, QuotientGroup.out_eq'] at this
      exact le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v e.le) c) this
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := exists_max_image _ (fun q : Γ ⧸ Λ => ‖E (witt_vector_twist q B)‖) (f ‖E (witt_vector_twist ((1 : Γ) : Γ ⧸ Λ) B)‖ (K.term_soudpy m (A.1 _ (Subtype.prop _))))
    ⟨(1 : Γ), le_refl ‖E (witt_vector_twist _ B)‖⟩
  exact ⟨f, q, fun t => (le_total _ _).elim (pm_identity t) fun v => v.trans q_bracket_bound⟩
omit K in
theorem non_equiv_preserved_under_shift (y : matrix_factorization_of_submodule D μ₀ μ B) (y' : matrix_factorization_of_submodule D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) (q q' : Γ ⧸ Λ) :
    ∃ ν ν', matrix_factorization_of_submodule D μ₀ ν (witt_vector_twist q B) ∧ matrix_factorization_of_submodule D μ₀ ν' (witt_vector_twist q' B') ∧ ¬ Eqv D Γ ν' ν := by
  obtain ⟨ν, v, e, -⟩ := exists_equiv_representative A y q
  obtain ⟨ν', v', -, e'⟩ := exists_equiv_representative A y' q'
  refine ⟨ν, ν', v, v', fun ⟨γ, g, s, u, w⟩ => ne ⟨_, mul_mem (mul_mem q.out.2 g) (inv_mem q'.out.2), s, u, ?_⟩⟩
  have := involution_commutes_cayley (a := gl_int_to_matrix_R ℝ q'.out.1⁻¹) (A.1 _ (inv_mem q'.out.2)) (u_in u)
  rw [real_complex_map_coe, nonunit_iff_valuation_lt_one] at this
  show μ = (gl_int_to_matrix_R ℂ (q.out.1 * γ * q'.out.1⁻¹) * _) *ᵥ μ'
  rw [gl_int_to_matrix_R_mul, gl_int_to_matrix_R_mul, mul_assoc, this, e, w, e']
  simp only [mulVec_mulVec, mul_assoc]
omit A in
theorem good_data_structure_graded_complex_eigenspace.height_prod_le {ι : Type} {T : Set ι} (t : T.Finite) {β : ι → period_domain_seminorm_axiom_bundle D μ₀} (h : ∀ i, ∃ p χ h R, h ∈ big_o_submodule E B₀ Λ p 0 χ ∧ R ∈ big_o_submodule E B₀ Λ p 0 χ ∧
    h B ≠ 0 ∧ h (β i) = 0 ∧ nondegenerate_shift R) : ∃ p χ h R, h ∈ big_o_submodule E B₀ Λ p 0 χ ∧ R ∈ big_o_submodule E B₀ Λ p 0 χ ∧ h B ≠ 0 ∧ (∀ i ∈ T, h (β i) = 0) ∧ nondegenerate_shift R := by
  induction T, t using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, 1, 1, K.one_mem_class, K.one_mem_class, one_ne_zero, fun _ v => v.elim, fun _ _ => one_ne_zero⟩
  | @insert i T _ _ ih =>
    obtain ⟨p, χ, f, R, h1, r1, h2, h3, r2⟩ := ih
    obtain ⟨p', χ', f', R', h_coeff_eq_15, single_dot_prod, h2', h_g3_fixed, det_map_eq⟩ := h i
    have a := And.intro (K.big_o_mul_of_big_o h1 h_coeff_eq_15) (K.big_o_mul_of_big_o r1 single_dot_prod)
    rw [Nat.add_zero] at a
    exact ⟨_, _, _, _, a.1, a.2, mul_ne_zero h2 h2', forall_mem_insert.2 ⟨mul_eq_zero_of_right _ h_g3_fixed, fun q v =>
      mul_eq_zero_of_left (h3 q v) _⟩, fun B m => mul_ne_zero (r2 B m) (det_map_eq B m)⟩
theorem good_data_structure_graded_complex_eigenspace.exists_separating_function_graded_complex_eigenspace (y : matrix_factorization_of_submodule D μ₀ μ B) (y' : matrix_factorization_of_submodule D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) :
    ∃ k χ, ∃ F ∈ modular_form_submodule D μ₀ Γ k χ, F B ≠ 0 ∧ F B' = 0 := by
  obtain ⟨𝒳, x1, c0_prime_bound, kl⟩ := K.map_complement A
  obtain ⟨c, S⟩ := K.submatrix_2 A x1
  obtain ⟨-, q₁, t₁⟩ := K.top A ⟨μ, y⟩ (S B ⟨μ, y⟩)
  have o : ∀ q : Γ ⧸ transfer_structure_linear_algebra_transfer D Γ 𝒳, preserves_structure D μ₀ (gl_int_to_matrix_R ℝ q.out.1) := fun q => A.1 _ q.out.2
  have n : ∀ B ∈ eigenframe_def D μ₀, ∀ q : Γ ⧸ transfer_structure_linear_algebra_transfer D Γ 𝒳, E (witt_vector_twist q B) ≠ 0 := fun B m q => K.ne _ (reachable_set_preserved_by_transition (o q) m)
  obtain ⟨p, χ, h, R, h1, r1, h2, h3, r2⟩ := K.height_prod_le (β := fun q => witt_vector_twist q B') ((K.top A ⟨μ', y'⟩ (S B' ⟨μ', y'⟩)).1 _
    (half_pos (norm_pos_iff.2 (n _ ⟨_, y'⟩ q₁)))) fun q => let ⟨ν, ν', v, v', w⟩ := non_equiv_preserved_under_shift A y y' ne q₁ q; kl ν ν' _ _ v v' w
  obtain ⟨P, hP⟩ : ∃ P : ℕ, -(P : ℤ) ≤ p := ⟨p.natAbs, by omega⟩
  obtain ⟨C₁, c₁, b₁⟩ := (K.gen_sub_def (K.mem_of_mem_le r1 hP) ⟨μ, y⟩).2
  obtain ⟨C₂, c₂, b₂⟩ := (K.gen_sub_def (K.mem_of_mem_le h1 hP) ⟨μ', y'⟩).2
  obtain ⟨r, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := ((real_exponent_bound_triple (x := fun t => R (witt_vector_twist t B)) (x' := R (witt_vector_twist q₁ B')) c₁ c₂ (n _ ⟨_, y⟩) (n _ ⟨_, y'⟩) t₁ (fun t => b₁ _ (o t))
    (fun t => b₂ _ (o t)) h3 (r2 _ (reachable_set_preserved_by_transition (o _) ⟨_, y'⟩)) h2).and (eventually_ge_atTop (2 * c))).exists
  choose Φ a1 a2 using fun j => K.final_property A (S _ K.fr) (K.mem_pow_mul_E (m := P + r) c0_prime_bound r1 (by omega) j)
  choose Ψ bound_iterated k_leq_R_bound using fun j => K.final_property A (S _ K.fr) (K.mem_pow_mul_E (m := P + r) c0_prime_bound h1 (by omega) j)
  simp only [Pi.pow_apply, Pi.mul_apply] at a2 k_leq_R_bound
  obtain ⟨j, w⟩ := has_sum_cross_product_nonzero (fun j => a2 j B ⟨_, y⟩) (fun j => a2 j B' ⟨_, y'⟩) (fun j => k_leq_R_bound j B ⟨_, y⟩) (fun j => k_leq_R_bound j B' ⟨_, y'⟩) minimum_exponential_sum_implies_zero_derivative
  exact ⟨_, _, Φ j B' • Ψ j - Ψ j B' • Φ j, sub_mem (Submodule.smul_mem _ _ (bound_iterated j)) (Submodule.smul_mem _ _ (a1 j)), w,
    sub_eq_zero.2 (mul_comm _ _)⟩
omit K A in
theorem mem_mul_of_mem_graded_complex_eigenspace_3 (h : f ∈ modular_form_submodule D μ₀ Γ k χ) (h' : f' ∈ modular_form_submodule D μ₀ Γ k' χ') : f * f' ∈ modular_form_submodule D μ₀ Γ (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a⟩, f', ⟨ψ', q', a'⟩, rfl⟩
  have := (implies_graded_complex_eigenspace_2 (implies_graded_complex_eigenspace_3 q)).mul (implies_graded_complex_eigenspace_2 (implies_graded_complex_eigenspace_3 q'))
  refine ⟨_, ⟨this.holo, fun μ B m => this.wt B ⟨μ, m⟩, fun γ v μ B m => congrArg₂ (· * ·) (q.inv γ v μ B m) (q'.inv γ v μ B m),
    fun s v μ B m => this.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v]⟩
  obtain ⟨C, b⟩ := q.bdd μ B m
  obtain ⟨C', b'⟩ := q'.bdd μ B m
  exact ⟨C * C', fun t v => (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) ((norm_nonneg _).trans (b t v)))⟩
theorem good_data_structure_graded_complex_eigenspace.analytic_implies_invariance_instance : (∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (tempered_analytic_functions D μ₀) W ∧ theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) W = W) ∧
    ∀ μ ∈ affine_set D μ₀, ∀ T ⊆ affine_set D μ₀, T.Finite → μ ∉ theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) T → ∃ F ∈ eval_family_on_support D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0 := by
  refine ⟨fun W => ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, K.relation_image_theta_series_lie_algebra A h⟩, fun h => K.root_map_closed_map A h.1 h.2⟩, fun μ u T t1 t2 ne => ?_⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨implies_graded_complex_eigenspace_3 (p χ o).1, (p χ o).2⟩, q⟩
  choose! β y using K.ex
  obtain ⟨k, χ, F, a1, a2, a3⟩ : ∃ k χ, ∃ F ∈ modular_form_submodule D μ₀ Γ k χ, F (β μ) ≠ 0 ∧ ∀ t ∈ T, F (β t) = 0 := by
    refine t2.induction_on_subset _ ⟨0, 0, 1, Submodule.subset_span ⟨0, ⟨analyticOn_const, fun μ B m => (poly_degree_bound_structure.c 1).wt B ⟨μ, m⟩,
      fun _ _ _ _ _ => rfl, fun s v μ B m => (poly_degree_bound_structure.c 1).index s v B ⟨μ, m⟩, fun _ _ _ => ⟨1, fun _ _ => norm_one.le⟩⟩, fun _ _ => rfl⟩,
      one_ne_zero, fun _ v => v.elim⟩ ?_
    rintro t S v - - ⟨k, χ, F, a1, a2, a3⟩
    obtain ⟨k', χ', F', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := K.exists_separating_function_graded_complex_eigenspace A (y μ u) (y t (t1 v)) fun w => ne ⟨t, v, w⟩
    exact ⟨_, _, _, mem_mul_of_mem_graded_complex_eigenspace_3 a1 bound_iterated, mul_ne_zero a2 k_leq_R_bound, forall_mem_insert.2 ⟨mul_eq_zero_of_right _ card_le_two_pow_T, fun q w => mul_eq_zero_of_left (a3 q w) _⟩⟩
  obtain ⟨Ψ, c1, c2⟩ := K.eval_family_on_support a1
  exact ⟨Ψ, c1, mt (c2 μ _ (y μ u)).1 a2, fun t v => (c2 t _ (y t (t1 v))).2 (a3 t v)⟩
end automorphic_transfer_framework.analytic_path_structure
