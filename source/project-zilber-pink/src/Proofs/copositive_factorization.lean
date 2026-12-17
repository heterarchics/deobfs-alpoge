import Proofs.bounded_geometry_decomposition
import Proofs.ominimal_definability
import Proofs.ackermann_valuation_transfer
import Proofs.unitary_bilinear_form
import Proofs.matrix_rat_cast_properties

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.growth_bounds_and_global_properties.automorphic_torus_weight
open almost_complex_lattice_automorphic Matrix NormedSpace Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.descent_approximation_framework almost_complex_lattice_automorphic.descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A fast_growing_bounds_algebraic.K
open W (over_morphism_component_properties height_growth_structure)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound quaternion_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {m n : ℕ} {Q g g' u : sq_matrix D.n ℝ} {y : vec_2 D.n ℝ}

def seminorm_structure (Q g g' : sq_matrix n ℝ) : Prop := ∀ (μ : ℝ) (w : vec_2 n ℝ), gᵀ * Q = Q * g' ∧ g * g' = g' * g ∧ ((g + g') *ᵥ w = μ • w → ¬ w = 0 → 0 < μ)
theorem fiber_norm_scaling (h : y ∈ D.X) (a : N.is_good_transform D g) (k : seminorm_structure (D.real_quadratic_operator y) g g') : g ∈ height_growth_structure D := by
  obtain ⟨n1, d⟩ := problem_valid.normal_form_exists (problem_valid.good_pair_c_positive (X_mem_domain_of_L h)) (c := problem_valid.cast_to_complex g) (c' := problem_valid.cast_to_complex g') (by
    rw [problem_valid.conjugate_transpose_of_real_matrix_matrix_spectrum_and_exponential_map, ← map_mul, ← map_mul]; exact congrArg _ (k 0 0).1) (by rw [← map_mul, (k 0 0).2.1, map_mul])
  have re : ∀ a ∈ problem_valid.set_indicator_representation (problem_valid.cast_to_complex g), 0 < a.re := fun a ⟨v, v0, e⟩ => by
    have e' : problem_valid.cast_to_complex (g + g') *ᵥ v = ((2 * a.re : ℝ) : ℂ) • v := by rw [map_add, add_mulVec, e, n1 a v e, ← add_smul, ← Complex.add_conj]; rfl
    refine pos_of_mul_pos_right (a := 2) (by_contra fun c => v0 (funext fun i => Complex.ext
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).re).2.2 (funext fun j => ?_)) c)) i)
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).im).2.2 (funext fun j => ?_)) c)) i))) zero_le_two
    · simpa [mulVec, dotProduct] using congrArg Complex.re (congrFun e' j)
    · simpa [mulVec, dotProduct] using congrArg Complex.im (congrFun e' j)
  have z : ∀ a ∈ problem_valid.set_indicator_representation (problem_valid.cast_to_complex g), a ≠ 0 := fun a h e => (re a h).ne' (congrArg _ e)
  have ar := fun a h => abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (re a h)))
  obtain ⟨Z, a1, a2⟩ := problem_valid.shift_deriv (X_mem_domain_of_L h) (problem_valid.of_real_implies_complex a.2) d (ψ := Complex.log) (fun a ha b hb => (Complex.log_mul_eq_add_log_iff (z a ha) (z b hb)).2
    ⟨by linarith [(ar a ha).1, (ar b hb).1], by linarith [(ar a ha).2, (ar b hb).2]⟩) (g := 1) (fun x => by simp) (mul_one _) fun a h =>
    ⟨star a, Complex.log_conj a (by linarith [(ar a h).2, Real.pi_pos]), fun v e => by
      rw [map_one, one_mulVec, ← star_smul, ← e, problem_valid.star_mul_vec_commute, problem_valid.star_of_real_matrix_is_self]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨Z, rfl⟩ := problem_valid.exp_action_on_X a1
  exact problem_valid.complex_lift_injective (d.ext fun a ha v e => by rw [problem_valid.exp_ad_commutes_with_embedding, a2 a v e, Complex.exp_log (z a ha), e] : problem_valid.cast_to_complex g = problem_valid.cast_to_complex (exp (ad D.L ℝ Z))) ▸ exp_ad_mem Z
theorem span_covers_top {S g g' : sq_matrix n ℝ} (p : S.PosDef) {μ : ℝ} {w} (a : ¬ w = 0 → 0 < w ⬝ᵥ S *ᵥ g *ᵥ w ∧ 0 < w ⬝ᵥ S *ᵥ g' *ᵥ w) (e : (g + g') *ᵥ w = μ • w)
    (z : ¬ w = 0) : 0 < μ := by
  have := add_pos (a z).1 (a z).2
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact pos_of_mul_pos_left this (p.dotProduct_mulVec_pos z).le
theorem swap_flag {S : sq_matrix n ℝ} (p : S.PosDef) (v w : vec_2 n ℝ) : v ⬝ᵥ S *ᵥ w = w ⬝ᵥ S *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, show Sᵀ = S from p.1]
theorem main_assembly_step : positive_definite_implies_membership := fun D y g g' h a b c k => fiber_norm_scaling h a fun _ w => ⟨b, c, span_covers_top (bounded_lattice_approximation.posDef_bounded_lattice_approximation h) fun z => ⟨k w z, by
  rw [mulVec_mulVec, ← b, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, swap_flag (bounded_lattice_approximation.posDef_bounded_lattice_approximation h)]; exact k w z⟩⟩
variable (D Q u) in
def exists_factorization_with_quadratic_form : Prop := ∃ a b b' : sq_matrix D.n ℝ, N.is_good_transform D a ∧ N.is_good_transform D b ∧ seminorm_structure Q a a ∧ seminorm_structure Q b b' ∧ u = a * b
theorem prime_divisibility_matrix (h : y ∈ D.X) (m : u ∈ height_growth_structure D) (k : (D.real_quadratic_operator y * u + (D.real_quadratic_operator y * u)ᵀ).PosDef) : exists_factorization_with_quadratic_form D (D.real_quadratic_operator y) u := by
  have p := bounded_lattice_approximation.posDef_bounded_lattice_approximation h
  have k' : ∀ w, ¬ w = 0 → 0 < w ⬝ᵥ D.real_quadratic_operator y *ᵥ u *ᵥ w := fun w z => by
    have := k.dotProduct_mulVec_pos z
    rw [star_trivial, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm w (_ ᵥ* _), ← dotProduct_mulVec, ← mulVec_mulVec] at this
    linarith
  obtain ⟨v, predicate_from_base_condition, e, -⟩ := exists_g_properties h ((implies_central_idempotent_decomposition m).2 y h)
  have q : (D.real_quadratic_operator y * exp (ad D.L ℝ v)).PosDef := by
    have := (eigenvector_equation.ex (X_mem_domain_of_L h) (Y := -v) ((mulVec_neg _ _).trans (congrArg _ predicate_from_base_condition))).2.2.1
    rwa [ad_negation_simultaneous_diagonalization_lie, neg_neg] at this
  have admissible_from_relation := exp_ad_mem (D := D) v
  generalize exp (ad D.L ℝ v) = a at e q admissible_from_relation
  obtain ⟨b, graded_alg_hom_iterated, rfl⟩ : ∃ b ∈ height_growth_structure D, u = a * b := ⟨_, subgroup_closed_under_mul (subgroup_closed_under_inv admissible_from_relation) m, by rw [← mul_assoc, (rapid_growth_sequence admissible_from_relation).1, one_mul]⟩
  have f := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_transform_action (implies_central_idempotent_decomposition graded_alg_hom_iterated).1 y
  rw [mulVec_injective_of_isUnit (.of_mul_eq_one _ (rapid_growth_sequence admissible_from_relation).1) ((mulVec_mulVec y a b).trans e)] at f
  refine ⟨a, b, b⁻¹, (implies_central_idempotent_decomposition admissible_from_relation).1, (implies_central_idempotent_decomposition graded_alg_hom_iterated).1, fun _ w => ⟨(congrArg (aᵀ * ·) p.1.symm).trans ((transpose_mul _ a).symm.trans q.1), rfl,
    span_covers_top p fun z => and_self_iff.2 (mulVec_mulVec w _ a ▸ q.dotProduct_mulVec_pos z)⟩, fun _ w => ⟨(congrArg (bᵀ * ·) f).trans (by
      rw [← mul_assoc, ← transpose_mul, (rapid_growth_sequence graded_alg_hom_iterated).2, transpose_one, one_mul]), (rapid_growth_sequence graded_alg_hom_iterated).1.trans (rapid_growth_sequence graded_alg_hom_iterated).2.symm, span_covers_top q fun z => ⟨?_, ?_⟩⟩, rfl⟩
  · simpa only [← mulVec_mulVec] using k' w z
  have := k' (b⁻¹ *ᵥ w) fun c => z (by rw [← one_mulVec w, ← (rapid_growth_sequence graded_alg_hom_iterated).1, ← mulVec_mulVec, c, mulVec_zero])
  rwa [mulVec_mulVec w, mul_assoc, (rapid_growth_sequence graded_alg_hom_iterated).1, mul_one, mulVec_mulVec, swap_flag q] at this
theorem eventually_factorizable_as_product (A : sq_matrix m ℝ) : ∀ᶠ B in 𝓝 A, ∃ P Q, A = P * B * Q := by
  obtain ⟨r, e⟩ := (toLin' A).rangeRestrict.exists_rightInverse_of_surjective (toLin' A).range_rangeRestrict
  obtain ⟨b, rfl⟩ := r.exists_extend
  obtain ⟨b, rfl⟩ := toLin'.surjective b
  have i : A * (b * A) = A := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨_, v, rfl⟩)
  refine (((show Continuous fun B : sq_matrix m ℝ => 1 + b * (B - A) by fun_prop).matrix_det.tendsto' A 1 (by simp)).eventually_ne one_ne_zero).mono
    fun B h => ⟨A * (1 + b * (B - A))⁻¹ * b, b * A, ?_⟩
  rw [mul_assoc, mul_assoc, show b * (B * (b * A)) = (1 + b * (B - A)) * (b * A) by
    rw [add_mul, one_mul, mul_assoc, sub_mul, i, mul_sub, add_sub_cancel], mul_assoc, nonsing_inv_mul_cancel_left _ _ h.isUnit, i]
section
variable (r : Fin n → sq_matrix m ℝ) (ψ a : sq_matrix m ℝ) (t : sq_matrix n ℝ)
def bounded_representation_data (Y : sq_matrix m ℝ) : Prop := ∀ x : vec_2 n ℝ, Y * a = a * Y ∧ (t *ᵥ x = x → Y * ∑ k, x k • r k = (∑ k, x k • r k) * Y)
def coeffs_in_valuation_ring (E : sq_matrix m ℝ) : Prop := ∀ Y : sq_matrix m ℝ, E * E = E ∧ bounded_representation_data r a t E ∧ (bounded_representation_data r a t Y → E * Y = Y * E)
def morphism_data_spectral_diophantine_framework (h : sq_matrix n ℝ) (A : sq_matrix m ℝ) : Prop := ∀ x : vec_2 n ℝ, Aᵀ * ψ * A = ψ ∧ A * a = a * A ∧ A * ∑ k, x k • r k = (∑ k, (h *ᵥ x) k • r k) * A
end
variable (D Q) in
def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (r : Fin D.n → sq_matrix m ℝ) (ψ a : sq_matrix m ℝ) (t : Fin 2 → sq_matrix D.n ℝ) (c : ℝ) : Prop := ∀ l : Fin 2 → sq_matrix D.n ℝ,
  (∀ i, N.is_good_transform D (l i) ∧ l i * l i = 1 ∧ ∀ w : vec_2 D.n ℝ, c * ((l i - t i) *ᵥ w) ⬝ᵥ Q *ᵥ (l i - t i) *ᵥ w ≤ w ⬝ᵥ Q *ᵥ w) →
    ∃ (u : Fin 2 → sq_matrix D.n ℝ) (U : Fin 2 → sq_matrix m ℝ) (V : sq_matrix m ℝ), (∀ i, exists_factorization_with_quadratic_form D Q (u i) ∧ morphism_data_spectral_diophantine_framework r ψ a (u i) (U i) ∧ l i * u i = u i * t i) ∧
      V * U 1 = 1 ∧ ∀ N E : sq_matrix m ℝ, coeffs_in_valuation_ring r a (t 0) N → coeffs_in_valuation_ring r a (t 1) E → ∃ P P' : sq_matrix m ℝ, E * N = P * (E * V * U 0 * N) * P'
section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : K.Sc) [class_preserves_equivalence theta_series_sum_theta_series_lie_algebra s] [K.bounded_by_s_class s D.L 0] [sc_reaches_class s m 0] (Q) (r : Fin D.n → sq_matrix m ℝ) (ψ a : sq_matrix m ℝ) [algebraic_element ℝ s Q 20] [algebraic_element ℝ s r 0] [algebraic_element ℝ s ψ 0] [algebraic_element ℝ s a 0]
theorem entrywise_differentiability_quadratic_form_factorization : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ u => exists_factorization_with_quadratic_form D Q u) 90 := by
  have : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : sq_matrix D.n ℝ × sq_matrix D.n ℝ) => seminorm_structure Q p.1 p.2) 40 := by unfold seminorm_structure; exact class_bounded_equivalence.up inferInstance (by decide)
  have := this.comp₂
  unfold exists_factorization_with_quadratic_form; exact class_bounded_equivalence.up inferInstance (by decide)
theorem discriminant_of_z (t : sq_matrix D.n ℝ) [algebraic_element ℝ s t 0] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ E => coeffs_in_valuation_ring r a t E) 90 := by
  have : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ Y => bounded_representation_data r a t Y) 40 := by unfold bounded_representation_data; exact class_bounded_equivalence.up inferInstance (by decide)
  have := this.comp
  unfold coeffs_in_valuation_ring; exact class_bounded_equivalence.up inferInstance (by decide)
theorem weight_condition_commute_frobenius (t : Fin 2 → sq_matrix D.n ℝ) [algebraic_element ℝ s t 0] : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ c => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D Q r ψ a t c) 200 := by
  have : class_bounded_equivalence theta_series_sum_theta_series_lie_algebra s (fun _ (p : sq_matrix D.n ℝ × sq_matrix m ℝ) => morphism_data_spectral_diophantine_framework r ψ a p.1 p.2) 40 := by unfold morphism_data_spectral_diophantine_framework; exact class_bounded_equivalence.up inferInstance (by decide)
  have := this.comp₂
  have := (entrywise_differentiability_quadratic_form_factorization Q s).comp
  have := fun i => (discriminant_of_z s r a (t i)).comp
  unfold approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition; exact class_bounded_equivalence.up inferInstance (by decide)
end
variable {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z A : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ} (d : quaternion_structure ρ ψ a y z t e)
theorem level_c_preservation {t Y} : bounded_representation_data (fun i => over_morphism_component_properties (ρ i)) (over_morphism_component_properties a) (over_morphism_component_properties t) Y ↔ polynomial_closure ρ a Y t := ⟨fun h => ⟨(h 0).1, fun x => (h x).2⟩, fun h x => ⟨h.1, h.2 x⟩⟩
include d
theorem submonoid_element_is_nonsingular (i) : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (over_morphism_component_properties (t i)) :=
  ⟨⟨isUnit_det_of_right_inverse (trace_norm_weight d.pair.1 i), hom_equivariance_of_ad (d.pair.1.inv i).1.2.2⟩, (d.pair.1.inv i).1.2.2.2⟩
theorem int_to_complex_vec {i} (h : g ∈ height_growth_structure D) (k : g * over_morphism_component_properties (t i) = over_morphism_component_properties (t i) * g) (u : Lift ρ ψ a g A) :
    coeffs_in_valuation_ring (fun i => over_morphism_component_properties (ρ i)) (over_morphism_component_properties a) (over_morphism_component_properties (t i)) (A * over_morphism_component_properties (e i) * A⁻¹) := fun Y => by
  have q := d.pair.1
  refine ⟨conjugated_idempotent_idempotent q u i, level_c_preservation.2 ((show polynomial_closure ρ a (over_morphism_component_properties (e i)) (t i) from ⟨idempotent_commutes_with_a q i, fun x f => ((affine_map_intertwining.matrix_mul_vec_eq_iff_commute (R := ℝ) q i x).1 f).symm⟩).matrix_conjugate u (height_inv_inv_le q h u)
    (rapid_growth_sequence h).1 (phi_galois_inverse (rapid_growth_sequence h).2 k)), fun z => ?_⟩
  replace z := (level_c_preservation.1 z).matrix_conjugate (height_inv_inv_le q h u) u (rapid_growth_sequence h).2 k
  have : over_morphism_component_properties (e i) * _ = _ * over_morphism_component_properties (e i) := centralizing_element_in_submodule (W := (Subalgebra.centralizer ℝ {over_morphism_component_properties (e i)}).toSubmodule)
    (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
      rintro _ rfl
      exact Commute.map (d.exists_commute i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm rat_matrix_to_real_matrix) (x := A⁻¹ * Y * A) (by
      rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
      exacts [z.1, show _ * over_morphism_component_properties _ = over_morphism_component_properties _ * _ from representation_map_on_linear_combination (ρ := ρ) x ▸ z.2 _ ((coe_matrix_vecMul_commute _ x).trans (congrArg int_to_rat_coe f))]) _ rfl
  simpa only [mul_assoc, (lift_inv_x q u).2.1, mul_one, ← mul_assoc A A⁻¹, one_mul] using congrArg (A * · * A⁻¹) this
theorem tail_span : ∀ᶠ c in atTop, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D (D.real_quadratic_operator y) (fun i => over_morphism_component_properties (ρ i)) (over_morphism_component_properties ψ) (over_morphism_component_properties a) (fun i => over_morphism_component_properties (t i)) c := by
  have q := d.pair.1
  have hy := d.cut.exists_decomposition.2.2.2
  have p := bounded_lattice_approximation.posDef_bounded_lattice_approximation hy
  have proper_subgroup_existence := fun i => commuting_idempotent_set_is_finite (S := {E | coeffs_in_valuation_ring (fun i => over_morphism_component_properties (ρ i)) (over_morphism_component_properties a) (over_morphism_component_properties (t i)) E}) (fun _ h => (h 0).1) fun _ h y k => (h y).2.2 (k 0).2.1
  have c := (continuous_linear_map_pi_proj ρ).continuous_of_finiteDimensional
  obtain ⟨h_valuation_subring_4, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (proper_subgroup_existence 0)).2 fun N _ => (eventually_all_finite (proper_subgroup_existence 1)).2 fun E _ =>
    ((show Continuous fun x : vec_2 D.n ℝ × vec_2 D.n ℝ => E * exp (-continuous_linear_map_pi_proj ρ x.2) * exp (continuous_linear_map_pi_proj ρ x.1) * N from ((continuous_const.mul
      (continuous_matrix_exponential.comp (c.comp continuous_snd).neg)).mul (continuous_matrix_exponential.comp (c.comp continuous_fst))).mul continuous_const).tendsto'
        (0, 0) (E * N) (by simp)).eventually (eventually_factorizable_as_product _))
  choose η eta_pos hη using fun i => lifting_with_nonvanishing p (involution_conjugation_near_identity (submonoid_element_is_nonsingular d i) (trace_norm_weight q i) ((Z_satisfies_relation (inter_mem h₀ h₁)).and
    (((show Continuous fun u : sq_matrix D.n ℝ => D.real_quadratic_operator y * u + (D.real_quadratic_operator y * u)ᵀ by fun_prop).tendsto' 1 _ (by
      rw [mul_one, show (D.real_quadratic_operator y)ᵀ = _ from p.1])).eventually (integer_matrix_properties.positive_definite_is_open (p.add p)))))
  refine (eventually_all.2 fun i => eventually_ge_atTop (η i)⁻¹).mono fun c k l h => ?_
  choose u o e using fun i => hη i _ (fun w => (inv_mul_le_iff₀ (eta_pos i)).1 ((mul_le_mul_of_nonneg_right (k i) (transfer_data_structure_weight_decomposition_proximity.nonneg_centralizer_extension hy _)).trans
    ((h i).2.2 w))) (h i).1 (h i).2.1
  choose x o' e' using fun i => (o i).2.1 (implies_central_idempotent_decomposition (o i).1).1
  exact ⟨u, fun i => exp (linear_map_from_basis ρ (x i)), exp (-linear_map_from_basis ρ (x 1)), fun i => ⟨prime_divisibility_matrix hy (o i).1 ((o i).2.2 (by
    rw [transpose_add, transpose_transpose, add_comm])), fun w => have := e' i ▸ lift_of_exponential q (x i); ⟨this.1, this.2.1, this.2.2 w⟩, e i⟩,
    mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta _), fun N E a b => hO (Set.mk_mem_prod (o' 0).1 (o' 1).2) N a E b⟩

omit d in
theorem inv_sq {F : ℕ → ℕ} (to_onnf_abbrev : fast_growing_structure F) : rank_bound_property F := fun D m ρ ψ a y z t e R b sl right_mul_end ay al d => by
  have : K.bounded_by_s_class (iterated_ack_right_bound b) D.L 0 := ⟨⟨sl.1, fun i j k => show _ ≤ (R : ℤ) by simpa [ad, Pi.single_apply] using sl.2 i j k⟩⟩
  have : sc_reaches_class (iterated_ack_right_bound b) m 0 := ⟨right_mul_end⟩
  have : algebraic_element ℝ (iterated_ack_right_bound b) y 0 := ⟨ay⟩
  have : algebraic_element ℝ (iterated_ack_right_bound b) (D.real_quadratic_operator y) 20 := ⟨cons_bit (iterated_ack_right_bound b) 20⟩
  have : algebraic_element ℝ (iterated_ack_right_bound b) (fun i => over_morphism_component_properties (ρ i)) 0 := ⟨fun j => al (.inl j)⟩
  have : algebraic_element ℝ (iterated_ack_right_bound b) (over_morphism_component_properties ψ) 0 := ⟨fun j => al (.inr (.inl j))⟩
  have : algebraic_element ℝ (iterated_ack_right_bound b) (over_morphism_component_properties a) 0 := ⟨fun j => al (.inr (.inr (.inl j)))⟩
  have : algebraic_element ℝ (iterated_ack_right_bound b) (fun i => over_morphism_component_properties (t i)) 0 := ⟨fun j => al (.inr (.inr (.inr (.inl j))))⟩
  have real_to_complex := (holds_free_lattice_evaluation.zero_t (fast_growing_bounds_algebraic.A 1 R) (b.trans (lt_ack_right 6 R).le)).1 _ (valuation_bound_implies_coverage b (h := weight_condition_commute_frobenius _ (iterated_ack_right_bound b) _ _ _ _)) (tail_span d).frequently (F R) (Nat.cast_le.2
    ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) (by omega : 2 ≤ 9) R).trans (to_onnf_abbrev.le R)))
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  refine ⟨p, mp, p0, pp, fun g A h => ?_⟩
  obtain ⟨u, U, V, k, inv_apply_2, r₄⟩ := real_to_complex (fun i => g i * over_morphism_component_properties (t i) * (g i)⁻¹) fun i => by
    have m := (h i).1
    have s : g i * over_morphism_component_properties (t i) * (g i)⁻¹ * (g i * over_morphism_component_properties (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (rapid_growth_sequence m).2, one_mul, mul_assoc, ← mul_assoc (over_morphism_component_properties _), trace_norm_weight q, one_mul, (rapid_growth_sequence m).1]
    exact ⟨⟨isUnit_det_of_right_inverse s, parabolic_automorphism_structure.mul (parabolic_automorphism_structure.mul (implies_central_idempotent_decomposition m).1.2 (submonoid_element_is_nonsingular d i).1.2) (implies_central_idempotent_decomposition (subgroup_closed_under_inv m)).1.2⟩, s, (h i).2.2⟩
  have mu : ∀ i, u i ∈ height_growth_structure D := fun i => let ⟨_, _, _, a, b, c, f, e⟩ := (k i).1
    e ▸ subgroup_closed_under_mul (fiber_norm_scaling d.cut.exists_decomposition.2.2.2 a c) (fiber_norm_scaling d.cut.exists_decomposition.2.2.2 b f)
  have lie_subalgebra_from_embedding : ∀ i, Lift ρ ψ a (u i) (U i) := fun i => ⟨((k i).2.1 0).1, ((k i).2.1 0).2.1, fun x => ((k i).2.1 x).2.2⟩
  obtain ⟨c, C, w⟩ : ∃ (c : Fin 2 → _) (C : Fin 2 → _), ∀ i, c i ∈ height_growth_structure D ∧ c i * over_morphism_component_properties (t i) = over_morphism_component_properties (t i) * c i ∧ Lift ρ ψ a (c i) (C i) ∧ A i = U i * C i :=
    ⟨_, _, fun i => ⟨subgroup_closed_under_mul (subgroup_closed_under_inv (mu i)) (h i).1, by
      rw [← mul_assoc, ← phi_galois_inverse (rapid_growth_sequence (mu i)).2 (k i).2.2.symm, mul_assoc, mul_assoc, mul_assoc, (rapid_growth_sequence (h i).1).2, mul_one],
      lift_mul_reflection_lift_homomorphism (height_inv_inv_le q (mu i) (lie_subalgebra_from_embedding i)) (h i).2.1, by rw [← mul_assoc, (lift_inv_x q (lie_subalgebra_from_embedding i)).2.1, one_mul]⟩⟩
  choose map_ofReal_formula k v e₁ using w
  have r₁ := rank_bound_via_two_maps (E := fun i => over_morphism_component_properties (e i)) (fun i => (lift_inv_x q (v i)).1) (commute_with_adjoin_element (v 0).2.1 mp)
  have r₂ := rank_bound_via_two_maps (E := fun i => C i * over_morphism_component_properties (e i) * (C i)⁻¹) (fun i => (lift_inv_x q (lie_subalgebra_from_embedding i)).1) (commute_with_adjoin_element (lie_subalgebra_from_embedding 0).2.1 mp)
  have r₃ := gen c C fun i => ⟨map_ofReal_formula i, k i, .of_mul_eq_one _ (lift_inv_x q (v i)).2.1, (v i).2.1, fun j => by
    rw [← representation_map_on_basis_vector, (v i).2.2, mulVec_single_one]; rfl⟩
  have c₀ := int_to_complex_vec d (map_ofReal_formula 0) (k 0) (v 0)
  obtain ⟨P, P', r₅⟩ := r₄ (C 0 * over_morphism_component_properties (e 0) * (C 0)⁻¹ * p) _ (fun Y => by
    generalize C 0 * over_morphism_component_properties (e 0) * (C 0)⁻¹ = E at c₀
    have z := level_c_preservation.1 (c₀ 0).2.1
    exact ⟨by rw [mul_assoc, ← mul_assoc p, ← commute_with_adjoin_element z.1 mp, mul_assoc _ p, pp, ← mul_assoc, (c₀ 0).1], level_c_preservation.2 ⟨z.1.mul_left (commute_with_adjoin_element rfl mp).symm,
      fun x f => (z.2 x f).mul_left (commute_with_adjoin_element (commute_representation_with_a q x) mp).symm⟩, fun k => Commute.mul_left ((c₀ Y).2.2 k) (commute_with_adjoin_element (k 0).1 mp).symm⟩)
    (int_to_complex_vec d (map_ofReal_formula 1) (k 1) (v 1))
  have r₆ := (congrArg rank r₅).trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  simp only [e₁, Matrix.mul_inv_rev, ← inv_eq_left_inv inv_apply_2, mul_assoc] at r₁ r₂ r₃ r₆ ⊢
  omega

end fast_growing_bounds_algebraic.growth_bounds_and_global_properties.automorphic_torus_weight
