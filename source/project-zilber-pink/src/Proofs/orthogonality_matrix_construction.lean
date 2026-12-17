import Proofs.lie_algebra_closure_action
import Proofs.adjugate_matrix_idempotent

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Module
open Complex Filter Topology
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {x y b : vec_2 D.n ℝ}

theorem orthogonal_complement_projection {n : ℕ} {L : structure_alt_jac n} {R : Type} [Field R] (V : Submodule R (vec_2 n R))
    (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ transpose_relation L R *ᵥ x = 0) → w = 0) (z : vec_2 n R) :
    ∃ b ∈ V, ∀ x ∈ V, (z - b) ⬝ᵥ transpose_relation L R *ᵥ x = 0 := by
  obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm
    (f := (toBilin' (transpose_relation L R)).restrict V)).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (h w w.2 fun x a =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨x, a⟩))) (toBilin' (transpose_relation L R) z ∘ₗ V.subtype)
  refine ⟨b, b.2, fun x a => ?_⟩
  rw [sub_dotProduct, sub_eq_zero, ← toBilin'_apply', ← toBilin'_apply']
  exact (LinearMap.congr_fun e ⟨x, a⟩).symm
theorem nondegenerate_on_span (h : D.compatible_tau_lie U y) : ∀ w ∈ real_span_lie U, (∀ x ∈ real_span_lie U, w ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0) → w = 0 :=
  fun w a k => by_contra fun w_is_grade_zero => (quadratic_form_negativity h.1 w_is_grade_zero).ne
    (k _ (add_mem a ((real_span_lie U).smul_mem _ (ad_real_span_closure h.2.2 _ (ad_real_span_closure h.2.2 w a)))))
theorem rational_orthogonality_lifts_to_real {w : vec_2 D.n ℚ} (h : ∀ x ∈ U, w ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) : ∀ x ∈ real_span_lie U, int_to_rat_coe w ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 :=
  fun x a => (toBilin'_apply' _ _ _).symm.trans ((real_span_le_iff (W := LinearMap.ker (toBilin' (transpose_relation D.L ℝ) (int_to_rat_coe w)))).2 (fun z c =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [int_to_rat_coe, transpose_relation, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (h z c))) a)
theorem integer_vector_orthogonality_condition {n : ℕ} {K : Type} [Field K] (ι : ℤ →+* K) (v : sq_matrix n ℤ) (N : K) (V : Submodule K (vec_2 n K))
    (κ : sq_matrix n K) (h : ∀ i, (fun j => ι (v j i)) ∈ V ∧ ∀ x ∈ V, (N • Pi.single i (1 : K) - fun j => ι (v j i)) ⬝ᵥ κ *ᵥ x = 0)
    (z : vec_2 n K) : v.map ι *ᵥ z ∈ V ∧ ∀ x ∈ V, (N • z - v.map ι *ᵥ z) ⬝ᵥ κ *ᵥ x = 0 := by
  have e : v.map ι *ᵥ z = ∑ i, z i • fun j => ι (v j i) := funext fun j => by simp [mulVec, dotProduct, mul_comm]
  refine ⟨e ▸ sum_mem fun i _ => V.smul_mem _ (h i).1, fun x a => ?_⟩
  rw [e, congrArg (N • ·) (pi_eq_sum_univ' z), Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, (h i).2 x a, smul_zero]
theorem single_map_id {n : ℕ} (i : Fin n) : cast_vec_int_to_rat (Pi.single i 1) = Pi.single i 1 :=
  funext fun j => by simp [cast_vec_int_to_rat, Pi.single_apply]
theorem matrix_construction_from_orthogonality {N : ℕ} (triangular_action_conditions : 0 < N) (v : Fin D.n → vec_2 D.n ℤ)
    (h : ∀ i, cast_vec_int_to_rat (v i) ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • Pi.single i (1 : ℚ) - cast_vec_int_to_rat (v i)) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) :
    D.projection_structure_step_filtration_projection U N (of v)ᵀ :=
  ⟨triangular_action_conditions, fun a => (congrArg (fun b => b ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • cast_vec_int_to_rat a - b) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) (funext fun i =>
    (Int.castRingHom ℚ).map_mulVec _ a i)).mpr (integer_vector_orthogonality_condition (Int.castRingHom ℚ) (of v)ᵀ N U _ h (cast_vec_int_to_rat a))⟩
theorem existence_of_nonsingular_matrix (h : D.compatible_tau_lie U y) : ∃ N v, D.projection_structure_step_filtration_projection U N v := by
  choose b bound_iterated k_leq_R_bound using fun i => orthogonal_complement_projection U (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (nondegenerate_on_span h _ (coe_mem_real_span a) (rational_orthogonality_lifts_to_real k)) j)) (Pi.single i 1)
  obtain ⟨N, triangular_action_conditions, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j, (b i j).den ∣ N := ⟨∏ p : Fin D.n × Fin D.n, (b p.1 p.2).den,
    Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))⟩
  choose c hc using hN
  refine ⟨N, _, matrix_construction_from_orthogonality triangular_action_conditions (fun i j => c i j * (b i j).num) fun i => ?_⟩
  rw [show (cast_vec_int_to_rat fun j => c i j * (b i j).num) = (N : ℚ) • b i from funext fun j => by
    rw [hc i j]; simp [cast_vec_int_to_rat, mul_comm, ← mul_assoc], ← smul_sub]
  exact ⟨U.smul_mem _ (bound_iterated i), fun x a => by rw [smul_dotProduct, k_leq_R_bound i x a, smul_zero]⟩
theorem idempotent_elements (h : y ∈ D.X) : D.pm y * D.pm y = D.pm y ∧ D.filter_add_step y * D.filter_add_step y = D.filter_add_step y := by
  rw [pm_via_exponential, via_exponential]
  exact to_module_map (real_vector_in_range (connectedComponentIn_subset _ _ h)) (by rw [sub_self, sub_self])
theorem membership_equivalence_via_matrix (property_N : N.structural_axioms) (h : D.compatible_tau_lie U y) {N v} (p : D.projection_structure_step_filtration_projection U N v) (a : x ∈ D.X) :
    D.good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) x ↔ D.compatible_tau_lie U x := by
  have k := integer_vector_orthogonality_condition (Int.castRingHom ℝ) v N (real_span_lie U) (transpose_relation D.L ℝ) fun i => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single i 1)
    exact ⟨(congrArg (· ∈ real_span_lie U) (funext fun j => by simp [int_to_rat_coe, cast_vec_int_to_rat])).mp (coe_mem_real_span p1), fun z c => (congrArg (· ⬝ᵥ _)
      (funext fun j => by simp [int_to_rat_coe, cast_vec_int_to_rat, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])).trans (rational_orthogonality_lifts_to_real p2 z c)⟩
  rw [show v.map (Int.cast : ℤ → ℂ) = (v.map (Int.castRingHom ℝ)).map ofReal from
    Matrix.ext fun i j => (ofReal_intCast _).symm]
  generalize v.map (Int.castRingHom ℝ) = w at k
  refine ⟨fun c => ⟨a, h.2.1, fun z m => ?_⟩, fun c => ?_⟩
  · rw [← (real_span_lie U).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0), ← mulVec_smul, sub_eq_zero.1 (nondegenerate_on_span h _
      (sub_mem ((real_span_lie U).smul_mem _ (coe_mem_real_span m)) (k _).1) (k _).2), mulVec_mulVec, ← ((property_N D).2.2 x a).2.2.1 w c,
      ← mulVec_mulVec]
    exact (k _).1
  have e : w * ad D.L ℝ x = ad D.L ℝ x * w := ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (nondegenerate_on_span h _ (sub_mem (k _).1 (ad_real_span_closure c.2.2 _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ ((N : ℝ) • ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_smul,
      ← mulVec_sub, ad_skew_orthogonality, (k z).2 _ (ad_real_span_closure c.2.2 u m), neg_zero, sub_zero]
  have e1 : Commute (w.map ofReal) (D.embed_right_real x) := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real]
    exact Commute.map e ofRealHom.mapMatrix
  have c1 : Commute _ (D.pm x) := ((e1.smul_right I).sub_right (e1.pow_right 2)).smul_right _
  have c2 : Commute _ (D.filter_add_step x) := (((e1.smul_right I).add_right (e1.pow_right 2)).smul_right _).neg_right
  exact ⟨by rw [← c1.eq, mul_assoc, mul_sub, mul_one, (idempotent_elements a).1, sub_self, mul_zero], by
    rw [mul_assoc, c2.eq, ← mul_assoc, sub_mul, one_mul, (idempotent_elements a).2, sub_self, zero_mul]⟩
theorem lie_algebra_membership_equivalence (h : D.compatible_tau_lie U y) : Lie.evaluated_family_in_kernel D.L y b ∈ cons_bit U ↔ b ∈ real_span_lie U := by
  have c : ∀ z ∈ real_span_lie U, unit_conjugate z ∈ cons_bit U := fun z a => lie_algebra_galois_descent.2 fun φ =>
    toR_mem_span_toR.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)
  exact ⟨fun a => toR_mem_span_toR.2 fun φ => (congrArg (· ∈ U) (funext fun i => congrArg φ (real_part_recovers_original b i))).mp
    (lie_algebra_galois_descent.1 a (φ ∘ₗ reLm.restrictScalars ℚ)), fun a => add_mem (c b a) ((cons_bit U).smul_mem I (c _ (ad_real_span_closure h.2.2 b a)))⟩
theorem slice_finrank_eq_dim (h : D.compatible_tau_lie U y) : finrank ℂ (D.slice U y) = D.product_height U y := by
  have e : (real_span_lie U ⊓ D.pp y).map (real_to_complex_lie_embedding D y) = (D.slice U y).restrictScalars ℝ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b a => ⟨(lie_algebra_membership_equivalence h).2 a.1, _, projection_fixes_embedding h.1 a.2⟩) ?_
    rintro ξ ⟨a, η, c⟩
    have k : D.embed_right_real y *ᵥ ξ = -I • ξ := by
      rw [← c, mulVecLin_apply, mulVec_mulVec, ← smul_mulVec, data_bundle_almost_complex_lattice_automorphic.pm, mul_smul_comm, mul_sub, ← pow_succ', data_bundle_almost_complex_lattice_automorphic.embed_right_real,
        ad_left_cubed_is_neg_self (connectedComponentIn_subset _ _ h.1), mul_smul_comm, ← pow_two]
      congr 1
      match_scalars <;> ring_nf
      simp
      norm_num
    obtain ⟨u, v, rfl⟩ : ∃ u v, ξ = unit_conjugate u + I • unit_conjugate v :=
      ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => Complex.ext (by simp [unit_conjugate]) (by simp [unit_conjugate])⟩
    rw [matrix_decomposition_complex] at k
    obtain rfl : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [unit_conjugate] using congrArg re (congrFun k i)
    exact ⟨u, ⟨(lie_algebra_membership_equivalence h).1 a, -(ad D.L ℝ y *ᵥ u), funext fun i => by
      simpa [unit_conjugate, mulVec_neg, neg_eq_iff_eq_neg, -mulVec_mulVec] using congrArg im (congrFun k i)⟩, rfl⟩
  have := (Submodule.equivMapOfInjective (real_to_complex_lie_embedding D y) lie_embedding_injective (real_span_lie U ⊓ D.pp y)).finrank_eq
  rw [e, finrank_meet_eq_double_dim h] at this
  exact (Nat.eq_of_mul_eq_mul_left two_pos (this.trans (finrank_real_of_complex (D.slice U y)))).symm

section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {L : structure_alt_jac n} {t : ℂ}
theorem analyticAt_inv_mul_smul {A B : ℂ → sq_matrix n ℂ} (a : AnalyticAt ℂ A t) (b : AnalyticAt ℂ B t) (h : (A t).det ≠ 0) (v : vec_2 n ℂ) :
    AnalyticAt ℂ (fun s => ((A s)⁻¹ * B s) *ᵥ v) t := by
  obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det _).2 h.isUnit
  simp only [nonsing_inv_eq_ringInverse]
  exact ((LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap).toContinuousLinearMap.analyticAt _).comp
    (((analyticAt_inverse u).comp_of_eq a e.symm).mul b)
theorem analyticAt_cayley_transform (P : sq_matrix n ℂ) (y₀ y b₀ b₁ : vec_2 n ℂ) {c : ℂ → vec_2 n ℂ} {p : ℂ → sq_matrix n ℂ}
    (hc : c = fun s => ((1 - ad L ℂ (b₀ + s • b₁))⁻¹ * (1 + ad L ℂ (b₀ + s • b₁))) *ᵥ y)
    (hp : p = fun s => (2 : ℂ)⁻¹ • (I • ad L ℂ (c s) - ad L ℂ (c s) ^ 2)) (h : (1 - ad L ℂ (b₀ + t • b₁)).det ≠ 0)
    (h' : (p t * P + (1 - p t) * (1 - P)).det ≠ 0) :
    AnalyticAt ℂ (fun s => I • ((p s * P + (1 - p s) * (1 - P))⁻¹ *ᵥ p s *ᵥ y₀)) t := by
  have a : ∀ {c : ℂ → vec_2 n ℂ}, AnalyticAt ℂ c t → AnalyticAt ℂ (fun s => ad L ℂ (c s)) t := fun h =>
    ((ad_linear_map_simultaneous_diagonalization_lie L ℂ).toContinuousLinearMap.analyticAt _).comp h
  have a1 := a (c := fun s => b₀ + s • b₁) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have a2 := a (c := c) (hc ▸ analyticAt_inv_mul_smul (analyticAt_const.sub a1) (analyticAt_const.add a1) h y)
  have a3 : AnalyticAt ℂ p t := hp ▸ ((a2.const_smul (c := I)).sub (a2.pow 2)).const_smul (c := (2 : ℂ)⁻¹)
  simp only [mulVec_mulVec]
  exact (analyticAt_inv_mul_smul ((a3.mul analyticAt_const).add ((analyticAt_const.sub a3).mul analyticAt_const)) a3 h'
    y₀).const_smul (c := I)
end

theorem cayley_exp_commutes (m : b ∈ Lie.ramsey_countable_set_all D.L y) : (1 - ad D.L ℂ (unit_conjugate b)).det ≠ 0 ∧
    ((1 - ad D.L ℂ (unit_conjugate b))⁻¹ * (1 + ad D.L ℂ (unit_conjugate b))) *ᵥ unit_conjugate y = unit_conjugate (Lie.epsilon_lift D.L y b) := by
  have u := m.2.det_pos.ne'
  rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, det_mul, det_mul] at u
  have e0 : ad D.L ℂ (unit_conjugate b) = ofRealHom.mapMatrix (ad D.L ℝ b) := ad_complex_lifts_real b
  have e1 := congrArg ofRealHom.mapMatrix (mul_nonsing_inv _ (right_ne_zero_of_mul (right_ne_zero_of_mul u)).isUnit)
  rw [map_mul, map_sub, map_one, ← e0] at e1
  refine ⟨det_ne_zero_of_right_inverse e1, ?_⟩
  rw [inv_eq_right_inv e1, e0, ← map_one ofRealHom.mapMatrix, ← map_add, ← map_mul]
  exact (mat_vec_mul_commutes_real_embedding _ _).symm
theorem analyticAt_comp_real {n : ℕ} {φ : vec_2 n ℂ → ℂ} {S} {r : ℂ → vec_2 n ℂ} {t : ℝ} (f : DifferentiableOn ℂ φ S) (a : AnalyticAt ℂ r t)
    (v : ∀ᶠ s in 𝓝 (t : ℂ), r s ∈ S) : AnalyticAt ℝ (fun t : ℝ => φ (r t)) t :=
  (((f.comp (s := {s | r s ∈ S ∧ AnalyticAt ℂ r s}) (fun _ h => h.2.differentiableAt.differentiableWithinAt)
    fun _ h => h.1).analyticAt (v.and a.eventually_analyticAt)).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt t)
theorem analyticAt_exponential_chart (ch : N.arc_relation_property) {f} (hf : D.smooth_decay_condition f) {b₀ b₁ : vec_2 D.n ℝ} : ∃ g : ℝ → ℂ, ∀ t, b₀ + t • b₁ ∈ Lie.ramsey_countable_set_all D.L y →
    Lie.epsilon_lift D.L y (b₀ + t • b₁) ∈ D.X → AnalyticAt ℝ g t ∧ g t = f (Lie.epsilon_lift D.L y (b₀ + t • b₁)) := by
  obtain ⟨φ, f1, f2⟩ := hf
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨c, hc⟩ : ∃ c : ℂ → vec_2 D.n ℂ, c = fun s =>
    ((1 - ad D.L ℂ (unit_conjugate b₀ + s • unit_conjugate b₁))⁻¹ * (1 + ad D.L ℂ (unit_conjugate b₀ + s • unit_conjugate b₁))) *ᵥ unit_conjugate y := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ → sq_matrix D.n ℂ, p = fun s => (2 : ℂ)⁻¹ • (I • ad D.L ℂ (c s) - ad D.L ℂ (c s) ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → vec_2 D.n ℂ, r = fun s =>
    I • ((p s * D.pm D.y₀ + (1 - p s) * (1 - D.pm D.y₀))⁻¹ *ᵥ p s *ᵥ unit_conjugate D.y₀) := ⟨_, rfl⟩
  refine ⟨fun t => φ (D.pm D.y₀ *ᵥ r t), fun t m x => ?_⟩
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse, unit_shift_lemma⟩ := ((ch D).1 _ y0_in_domain_X).2 _ x
  obtain ⟨e0, e1⟩ := cayley_exp_commutes m
  rw [show unit_conjugate (b₀ + t • b₁) = unit_conjugate b₀ + (t : ℂ) • unit_conjugate b₁ from funext fun i => by simp [unit_conjugate]] at e0 e1
  generalize Lie.epsilon_lift D.L y (b₀ + t • b₁) = z at *
  have e2 : p t = D.pm z := by simp only [hp, hc, e1, data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real]
  have g_inverse_lipschitz : D.pm D.y₀ *ᵥ r t = D.co D.y₀ z := by rw [← matrix_right_inverse, hr, data_bundle_almost_complex_lattice_automorphic.co, ← e2]
  have a := analyticAt_cayley_transform _ (unit_conjugate D.y₀) _ _ _ hc hp e0 (by rwa [e2])
  rw [← hr] at a
  replace a : AnalyticAt ℂ (fun s => D.pm D.y₀ *ᵥ r s) t :=
    ((D.pm D.y₀).mulVecLin.toContinuousLinearMap.analyticAt _).comp a
  rw [← g_inverse_lipschitz] at unit_shift_lemma
  exact ⟨analyticAt_comp_real f1 a ((tendsto_nhdsWithin_iff.2 ⟨a.continuousAt.tendsto, .of_forall fun s => by
    rw [Set.mem_setOf, mulVec_mulVec, (idempotent_elements y0_in_domain_X).1]⟩).eventually_mem (unit_shift_lemma _ self_mem_nhdsWithin)), by rw [f2 _ x, ← g_inverse_lipschitz]⟩

theorem main_result_assembly_simultaneous_diagonalization_lie (hc : Lie.main_structural_properties) (co : Lie.coefficient_integral_formula) (ch : N.arc_relation_property) (property_N : N.structural_axioms) : F.gram_matrix_determinant := by
  intro D U y h
  obtain ⟨matrix_right_inverse, unit_shift_lemma, -, -, -, -, matrix_left_inverse⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h.1)
  obtain ⟨c1, c2, abs_le_one_cases⟩ := co D y h.1
  replace matrix_left_inverse := fun b a => (matrix_left_inverse b a).2.2 _ (sub_implies_lie_sub h.2.1) (ad_real_span_closure h.2.2)
  have d : ∀ N v, D.projection_structure_step_filtration_projection U N v → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N := fun N v p => ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  refine ⟨(existence_of_nonsingular_matrix h).imp fun N p => p.elim (d N), fun N => ⟨fun p => ?_, fun p => p.elim (d N)⟩,
    (orthogonal_complement_projection _ (nondegenerate_on_span h) y).imp fun a p => ⟨p.1, mem_span_iff_ad_zero.2 fun x m => nondegenerate_on_span h _ ?_ fun z c => ?_⟩, closure_preserves_membership h, projection_satisfies_relation h.1,
    fun x a => ?_, slice_finrank_eq_dim h, fun f f' a a' e => by_contra fun k => ?_, fun N v p x => membership_equivalence_via_matrix property_N h p⟩
  · choose v boolean_component_weight using fun i => p.2 (Pi.single i 1)
    exact ⟨_, matrix_construction_from_orthogonality p.1 v (by simpa only [single_map_id] using boolean_component_weight)⟩
  · rw [mulVec_sub, ad_antisymmetric_simultaneous_diagonalization_lie]
    exact sub_mem (neg_mem (ad_real_span_closure h.2.2 x m)) (sub_implies_lie_sub h.2.1 x m a p.1)
  · exact (ad_skew_orthogonality _ _ _).trans (neg_eq_zero.2 (p.2 _ (sub_implies_lie_sub h.2.1 x m z c)))
  · obtain ⟨b, bound_iterated, rfl⟩ := matrix_right_inverse.surjOn (c1.ge a)
    rw [(abs_le_one_cases b bound_iterated).1]
    exact ⟨fun m => ⟨(lie_algebra_membership_equivalence h).2 ((matrix_left_inverse b bound_iterated).1 m.2), _, projection_fixes_embedding h.1 (c2.le bound_iterated.1)⟩, fun m => ⟨a, (matrix_left_inverse b bound_iterated).2 ((lie_algebra_membership_equivalence h).1 m.1)⟩⟩
  push Not at k
  obtain ⟨⟨x, x1, c0_prime_bound⟩, z, integer_matrix_one, total_scale⟩ := k
  obtain ⟨u, u1, rfl⟩ := matrix_right_inverse.surjOn (c1.ge x1.1)
  obtain ⟨v, v1, rfl⟩ := matrix_right_inverse.surjOn (c1.ge integer_matrix_one.1)
  obtain ⟨g, g1⟩ := analyticAt_exponential_chart (y := y) (b₀ := u) (b₁ := v - u) ch a
  obtain ⟨g', g2⟩ := analyticAt_exponential_chart (y := y) (b₀ := u) (b₁ := v - u) ch a'
  have m := fun t (i : t ∈ Set.Icc (0 : ℝ) 1) => unit_shift_lemma.add_smul_sub_mem u1 v1 i
  replace g1 := fun t i => g1 t (m t i) (c1.le (matrix_right_inverse.mapsTo (m t i)))
  replace g2 := fun t i => g2 t (m t i) (c1.le (matrix_right_inverse.mapsTo (m t i)))
  refine (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun t i => (g1 t i).1) (fun t i => (g2 t i).1) (fun t i => ?_)
    isPreconnected_Icc).elim (fun k => c0_prime_bound ?_) fun k => total_scale ?_
  · rw [(g1 t i).2, (g2 t i).2]
    exact e _ ⟨c1.le (matrix_right_inverse.mapsTo (m t i)), (matrix_left_inverse _ (m t i)).2 (add_mem ((matrix_left_inverse u u1).1 x1.2)
      ((real_span_lie U).smul_mem t (sub_mem ((matrix_left_inverse v v1).1 integer_matrix_one.2) ((matrix_left_inverse u u1).1 x1.2))))⟩
  · simpa using (g1 0 (by simp)).2.symm.trans (k 0 (by simp))
  · simpa using (g2 1 (by simp)).2.symm.trans (k 1 (by simp))

end almost_complex_lattice_automorphic.L
