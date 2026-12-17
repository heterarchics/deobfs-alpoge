import Proofs.graded_ring_approx
import Proofs.homogeneous_vanishing_lattice
import Proofs.poly_eval_dense_integrality
import Proofs.iterated_derivative_taylor
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure derivation_as_end Int is_good_basis nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (small_nats_distinct_mod_p_private symmetric_matrix_def hensel_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type}

theorem co (z : κ → ℂ) (P : MvPolynomial κ ℂ) (d : ℕ) :
    (aeval (fun i => Polynomial.C (z i) * Polynomial.X) P).coeff d = eval z (homogeneousComponent d P) := by
  have e : ∀ P, aeval (fun i => Polynomial.C (z i)) P = Polynomial.C (eval z P) := fun P =>
    (comp_aeval_apply z (Polynomial.CAlgHom (R := ℂ)) P).symm
  conv_lhs => rw [← P.sum_homogeneousComponent]
  simp only [map_sum, matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.aeval_scaled_homogeneous_graded_module_integrality _ _ (homogeneousComponent_isHomogeneous _ P), e, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
theorem mv_polynomial_eval (z : κ → ℂ) (l : ℂ) : (Polynomial.evalRingHom l).comp (aeval fun i => Polynomial.C (z i) * Polynomial.X).toRingHom =
    eval (l • z) := ringHom_ext (fun c => by simp) fun i => by simpa using mul_comm _ _
theorem smul_zero_is_zero {p : Polynomial ℂ} (h : ∀ l ≠ 0, p.eval l = 0) : p = 0 :=
  p.eq_zero_of_infinite_isRoot ((Set.finite_singleton 0).infinite_compl.mono h)
theorem mv_polynomial_vanishes_on_scaled_set_is_zero {A : Type} {Y : Set A} {z : A → κ → ℂ} (i : is_good_basis Y z) {P : MvPolynomial κ ℂ}
    (h : ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 → eval (l • z y) P = 0) : P = 0 := by
  rw [← P.sum_homogeneousComponent]
  exact Finset.sum_eq_zero fun d _ => i d _ (homogeneousComponent_isHomogeneous d P) fun y m => by
    rw [← co, smul_zero_is_zero (p := aeval (fun i => Polynomial.C (z y i) * Polynomial.X) P) fun l n =>
      (RingHom.congr_fun (mv_polynomial_eval _ l) P).trans (h y m l n), Polynomial.coeff_zero]
theorem hint {A : Type} {Y : Set A} {z : A → κ → ℂ} {f : A → ℂ} {k : ℕ} {Q : Polynomial (MvPolynomial κ ℂ)} (m : Q.Monic)
    (h : ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 → Q.eval₂ (eval (l • z y)) (l ^ k * f y) = 0) : Int Y Set.univ k f z := by
  let c := fun i => homogeneousComponent ((Q.natDegree - i) * k) (Q.coeff i)
  have e : ∀ i, (∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (c i)).coeff i = c i := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with l
    · rfl
    · simp only [c, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega), map_zero]
  have e1 := (e Q.natDegree).trans (show _ = 1 by simp [c, m.coeff_natDegree])
  have l := Polynomial.natDegree_sum_le_of_forall_le (n := Q.natDegree) (Finset.range (Q.natDegree + 1))
    (fun i => Polynomial.monomial i (c i)) fun i a => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 a))
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ l e1, fun i => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [e, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero l (e1.trans_ne one_ne_zero)]
    exact homogeneousComponent_isHomogeneous _ _
  have := congrArg (·.coeff (Q.natDegree * k)) (smul_zero_is_zero (p := Q.eval₂ (aeval fun i => Polynomial.C (z y i) * Polynomial.X).toRingHom
    (Polynomial.monomial k (f y))) fun l n => (Polynomial.hom_eval₂ Q _ (Polynomial.evalRingHom l) _).trans (by
      rw [mv_polynomial_eval, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm, h y a l n]))
  simp only [Polynomial.eval₂_eq_sum_range, Polynomial.finset_sum_coeff, Polynomial.monomial_pow, Polynomial.coeff_zero] at this
  rw [Polynomial.eval₂_finset_sum, ← this]
  refine Finset.sum_congr rfl fun i t => ?_
  rw [Polynomial.eval₂_monomial, ← co, ← Polynomial.coeff_mul_monomial _ (k * i), mul_comm k, ← add_mul,
    Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 t))]
  rfl
theorem block_to_move_alt [Fintype κ] {ι : Type} [Countable ι] (v : ι → κ → ℂ) (h : ∀ β, ∃ i, v i ⬝ᵥ β = 0) : ∃ i, v i = 0 :=
  (nonempty_interior_of_iUnion_of_closed (fun i => (LinearMap.ker (dotProductBilin ℂ ℂ (v i))).closed_of_finiteDimensional)
    (Set.eq_univ_of_forall fun β => Set.mem_iUnion.2 (h β))).imp fun i n => dotProduct_eq_zero _ fun β =>
      (Submodule.eq_top_of_nonempty_interior' _ n).ge (Submodule.mem_top (x := β))
theorem bounded_zero_locus_implies_integral_dependence (H : Z.integral_dependence_bounded_ratio) {σ : Type} [Fintype σ] {P : Ideal (MvPolynomial σ ℂ)} (pr : P.IsPrime) {h} (hn : h ∉ P) (i : κ → σ) (j : σ)
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → (∀ a, ‖y (i a)‖ ≤ B) → ‖y j‖ ≤ C) :
    ∃ Q : Polynomial (MvPolynomial κ ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P := by
  obtain ⟨Q, monomial_to_poly, ev⟩ := H σ P (X j * h) h (Set.range i) pr hn fun B => (extract_witness_from_existential_bounded_field_degree_framework B).imp fun C c y hy ne b => by
    rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X]
    exact c y hy ne fun a => b _ ⟨a, rfl⟩
  let g : Set.range i → κ := fun r => r.2.choose
  have hg : ∀ r, i (g r) = r := fun r => r.2.choose_spec
  refine ⟨Q.map (rename g).toRingHom, monomial_to_poly.map _, (pr.mem_or_mem (x := h) ?_).resolve_left hn⟩
  rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro y hy
  show eval y _ = 0
  rw [map_mul]
  rcases eq_or_ne (eval y h) 0 with z | ne
  · rw [z, zero_mul]
  have := ev y hy ne
  rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X] at this
  have q : (eval y).comp ((rename i : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom.comp (rename g).toRingHom) =
      eval fun r : Set.range i => y r := ringHom_ext (fun _ => by simp) fun r => by simp [hg]
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, eval_X, q, this, mul_zero]
theorem eval_rename_inr {σ : Type} (i : κ → σ) (x : σ → ℂ) (Q : Polynomial (MvPolynomial κ ℂ)) (g : MvPolynomial σ ℂ) :
    eval x (Q.eval₂ (rename i).toRingHom g) = Q.eval₂ (eval (x ∘ i)) (eval x g) := by
  rw [Polynomial.hom_eval₂]; congr 1; exact ringHom_ext (fun _ => by simp) fun r => by simp
theorem derivative_injectivity {e r : ℕ} {F : (Fin e → ℂ) → Fin r → ℂ} {ρ : ℝ} (product_triple_homomorphism : 0 < ρ) (h : ∀ j, DifferentiableOn ℂ (F · j) (Metric.ball 0 ρ))
    (i : Function.Injective (fderiv ℂ (fun v : Fin (e + 1) → ℂ => (1 + v 0) • F (Fin.tail v)) 0)) :
    ∃ L : Matrix (Fin (e + 1)) (Fin r) ℂ, ∀ P : MvPolynomial _ ℂ, (∀ s : ℂ, s ≠ 0 → ∀ v ∈ Metric.ball 0 ρ,
      eval (L *ᵥ (s • F v)) P = 0) → P = 0 := by
  obtain ⟨L, hL⟩ := (fderiv ℂ _ 0).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  refine ⟨LinearMap.toMatrix' L, fun P poly_q => by_contra fun P0 => ?_⟩
  have drop_prefix_x : Differentiable ℂ fun v : Fin (e + 1) → ℂ => (Fin.tail v : Fin e → ℂ) := differentiable_pi.2 fun i => differentiable_apply _
  have U : {v : Fin (e + 1) → ℂ | Fin.tail v ∈ Metric.ball 0 ρ} ∈ nhds 0 :=
    drop_prefix_x.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ product_triple_homomorphism)
  have analytic : AnalyticAt ℂ (fun v : Fin (e + 1) → ℂ => (1 + v 0) • F (Fin.tail v)) 0 := analyticAt_pi_iff.2 fun j =>
    automorphic_forms_lie_algebra.analyticity_from_differentiability.analytic (((differentiable_apply 0).const_add 1).differentiableOn.mul ((h j).comp drop_prefix_x.differentiableOn fun _ => id)) U
  have mp := ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp 0 analytic.hasStrictFDerivAt).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 fun v => ⟨v, LinearMap.congr_fun hL v⟩)
  refine mem_closure_iff_frequently.1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.nonzero_eval_dense P0 _) (mp ▸ Filter.eventually_map.2 ?_)
  filter_upwards [U, ContinuousAt.eventually_ne (g := fun v : Fin (e + 1) → ℂ => 1 + v 0) (y := 0)
    (continuous_const.add (continuous_apply 0)).continuousAt (by simp)] with v v1 v2
  exact not_not.2 ((congrArg (eval · P) (LinearMap.toMatrix'_mulVec L _).symm).trans (poly_q _ v2 _ v1))
theorem top_degree_y0_identity : D.product_height ⊤ D.y₀ = derivation_as_end D := by rw [data_bundle_almost_complex_lattice_automorphic.product_height, (eq_top_iff.2 fun _ _ => mem_real_span_top : real_span_lie ⊤ = ⊤), top_inf_eq]; rfl

theorem valuation_implies (mul_e2_eq_self : divisibility_base_property) (con : good_tuple_structure_polynomial_representation_and_determinant_solvers.stability_implies_membership) (it : good_tuple_structure_polynomial_representation_and_determinant_solvers.zilber_pink_proof) (lie_hypotheses_imply_charts_automorphic_forms_approximation_3 : good_tuple_structure_polynomial_representation_and_determinant_solvers.holomorphic_chart_existence) (ib : Z.integral_dependence_bounded_ratio) (le_H_plus_one_times_pi : F.gram_matrix_determinant) {M w k : ℕ} (m0 : 0 < M) (ad_J_is_idempotent_cubed : 3 ∣ M)
    {Λ : Subgroup (gl_int D.n)} (proper_subgroup_existence : symmetric_matrix_def D M Λ) (w_is_grade_zero : 0 < w) [Fintype κ] {z : vec_2 D.n ℝ → κ → ℂ} (hz : ∀ i, poly_degree_bound_structure D Λ 1 w (z · i))
    (extract_witness_from_existential_bounded_field_degree_framework : ∀ k f, D.symplectic_change_of_basis M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) {f : vec_2 D.n ℝ → ℂ} (hf : poly_degree_bound_structure D Λ 1 (w * k) f) :
    (∃ I : Fin (derivation_as_end D + 1) → κ, is_good_basis D.X fun y => z y ∘ I) ∧ Int D.X Set.univ k f z := by
  simp only [equivariant_function_characterization_filtered_ring_approximation] at hz hf
  obtain ⟨r, θ, 𝒯, B⟩ := mul_e2_eq_self D M m0 ad_J_is_idempotent_cubed
  obtain ⟨a, a0, triple_y_one_one_y_inv⟩ := B.full
  obtain ⟨T, t1, t2⟩ := B.model.Z_F_family _ zero_mem_V
  obtain ⟨j₀, sum_bounded_by_next_growth⟩ := Function.ne_iff.1 (B.model.ne _ zero_mem_V)
  have N : D.compatible_tau_lie ⊤ D.y₀ := ⟨zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
  let S := small_nats_distinct_mod_p_private (Sum.elim (Sum.elim (fun _ => a) fun _ : Unit => w * k) fun _ => w)
    (fun y => Sum.elim (Sum.elim (θ y) fun _ => f y) (z y)) D.X
  let ι : Fin r → (Fin r ⊕ Unit) ⊕ κ := fun j => .inl (.inl j)
  have p : (vanishingIdeal ℂ S).IsPrime := good_tuple_structure_polynomial_representation_and_determinant_solvers.ker_2 _ (by
    rintro ((i | i) | i); exacts [(B.jet_implies i).1, hf.1.1, (hz i).1.1]) (divisor_x_is_variable le_H_plus_one_times_pi D) ⟨_, zero_mem_V⟩
  choose C hC using fun j => extract_witness_from_existential_bounded_field_degree_framework a _ (mul_comm a w ▸ (triple_y_one_one_y_inv w fun y => θ y j ^ w).2 ⟨X j ^ w, by
    simpa using (isHomogeneous_X ℂ j).pow w, fun _ _ => by simp⟩)
  have matrix_right_inverse : ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S), eval x (X (ι j₀) * ∏ i ∈ T, X (ι i)) ≠ 0 → ∃ (s : ℂ), ∃ y ∈ D.X,
      x ∘ ι = s • θ y ∧ ∀ i, x (.inr i) ^ a = s ^ w * z y i ^ a := fun x x1 c0_prime_bound => by
    simp only [map_mul, map_prod, eval_X] at c0_prime_bound
    choose s s0 y one_le_y_x y2 using fun β : κ → ℂ => con D M _ θ 𝒯 m0 ad_J_is_idempotent_cubed B a w Λ ⊤ D.y₀ (fun y => ∑ i, z y i ^ a * β i)
      (sum_preserves_S _ fun i => (symplectic_family_condition D).mul_mem ((symplectic_family_condition D).pow_mem (hz i).1 a) ((symplectic_family_condition D).algebraMap_mem _)) ⟨a0, triple_y_one_one_y_inv⟩ proper_subgroup_existence (fun γ g y m => by
        simp only [(hz _).2 γ g y m, Finset.mul_sum, mul_pow, ← pow_mul, mul_assoc, mul_comm a w]) N
      (fun o => eval x (Sum.elim (fun j => X (ι j)) (fun _ => ∑ i, X (.inr i) ^ a * MvPolynomial.C (β i)) o)) (fun F q =>
        (comp_aeval_apply _ (aeval x) F).symm.trans (x1 _ fun x' ⟨s, s0, y, m, e⟩ => (comp_aeval_apply _ (aeval x') F).trans
          (q _ ⟨s ^ a, pow_ne_zero _ s0, y, ⟨m, mem_real_span_top⟩, by
            rintro (j | j) <;> simp [e, ι, Finset.mul_sum, mul_pow, ← pow_mul, mul_assoc, mul_comm a w]⟩)))
      (fun z => left_ne_zero_of_mul c0_prime_bound (by simpa using congrFun z j₀)) ⟨T, t1, by simpa using right_ne_zero_of_mul c0_prime_bound⟩
    have e : ∀ β, x ∘ ι = s β • θ (y β) := fun β => funext fun j => by simpa using y2 β (.inl j)
    haveI : Countable (gl_int D.n) := Function.Injective.countable (β := Fin D.n → Fin D.n → ℤ) (Units.val_injective (α := sq_matrix D.n ℤ))
    obtain ⟨⟨γ, β⟩, q⟩ := block_to_move_alt (ι := {γ : gl_int D.n // ∃ β, y β = multiplicative_action_instance γ (y 0)}) (fun γ i => x (.inr i) ^ a -
        s γ.2.choose ^ w * z (y γ.2.choose) i ^ a) fun β => by
      obtain ⟨γ, -, g⟩ := (B.sep _ (one_le_y_x 0).1 _ (one_le_y_x β).1).1 ⟨(s β)⁻¹ * s 0, mul_ne_zero (inv_ne_zero (s0 β)) (s0 0), by
        rw [mul_smul, ← e, e β, inv_smul_smul₀ (s0 β)]⟩
      refine ⟨⟨γ, β, g⟩, ?_⟩
      have u := (Exists.choose_spec (⟨β, g⟩ : ∃ β, y β = multiplicative_action_instance γ (y 0))).trans g.symm
      generalize Exists.choose _ = β' at u ⊢
      have v := y2 β (.inr ())
      rw [u, smul_left_injective ℂ (B.model.ne _ (one_le_y_x β).1) (show s β' • θ (y β) = s β • θ (y β) by rw [← e, ← u, ← e])]
      simpa [dotProduct, sub_mul, Finset.mul_sum, mul_assoc, sub_eq_zero] using v
    exact ⟨_, _, (one_le_y_x _).1, e _, fun i => sub_eq_zero.1 (congrFun q i)⟩
  have matrix_left_inverse : ∀ B : ℝ, ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S), eval x (X (ι j₀) * ∏ i ∈ T, X (ι i)) ≠ 0 → (∀ i, ‖x (.inr i)‖ ≤ B) →
      ‖x ∘ ι‖ ≤ 1 + ‖C‖ * |B| ^ a := fun B x x1 c0_prime_bound n0_times_c0_cubed_bound => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    obtain ⟨s, y, m, e, e'⟩ := matrix_right_inverse x x1 c0_prime_bound
    obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) a0
    have u : ‖ρ • z y‖ ≤ |B| := (pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i => le_trans (le_of_pow_le_pow_left₀ a0.ne'
      (norm_nonneg _) (by rw [← norm_pow, ← norm_pow, e', ← q, ← mul_pow]; rfl)) ((n0_times_c0_cubed_bound i).trans (le_abs_self B))
    have v : ‖(x ∘ ι) j‖ ^ w ≤ ‖C‖ * |B| ^ a := by
      rw [e, Pi.smul_apply, ← norm_pow, smul_eq_mul, mul_pow, ← q, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left (hC j y m) (by positivity)).trans ?_
      rw [mul_left_comm, ← mul_pow, ← norm_smul]
      exact mul_le_mul ((le_abs_self _).trans (norm_le_pi_norm C j)) (pow_le_pow_left₀ (norm_nonneg _) u a) (by positivity) (norm_nonneg _)
    exact (le_total _ 1).elim (fun l => l.trans (le_add_of_nonneg_right (by positivity)))
      fun l => ((le_self_pow₀ l w_is_grade_zero.ne').trans v).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨R, r1, r2⟩ := it D M _ θ 𝒯 m0 ad_J_is_idempotent_cubed B a (w * k) Λ _ ((symplectic_family_condition D).pow_mem hf.1 a) ⟨a0, triple_y_one_one_y_inv⟩ proper_subgroup_existence fun γ g y m => by
    rw [Pi.pow_apply, hf.2 γ g y m, mul_pow, ← pow_mul, mul_comm a]; rfl
  choose Q q_bracket_bound pm_identity using fun o => bounded_zero_locus_implies_integral_dependence ib p (h := X (ι j₀) * ∏ i ∈ T, X (ι i)) (fun z => mul_ne_zero sum_bounded_by_next_growth t2 (by
      simpa [ι] using z _ ⟨1, one_ne_zero, _, zero_mem_V, fun _ => rfl⟩)) Sum.inr o fun B => by
    rcases o with (j | j) | j
    · exact ⟨_, fun x x1 c0_prime_bound n0_times_c0_cubed_bound => (norm_le_pi_norm (x ∘ ι) j).trans (matrix_left_inverse B x x1 c0_prime_bound n0_times_c0_cubed_bound)⟩
    · obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin r → ℂ) (1 + ‖C‖ * |B| ^ a)).bddAbove_image (f := fun v =>
        (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval v (R.coeff i)‖) * ‖eval v 1‖) (Continuous.continuousOn
          ((continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun i _ => (continuous_eval _).norm))).mul
            (continuous_eval _).norm))
      refine ⟨K, fun x x1 c0_prime_bound n0_times_c0_cubed_bound => (scaling_factor_existence r1 a0 ?_).trans (hK ⟨_, mem_closedBall_zero_iff.2 (matrix_left_inverse B x x1 c0_prime_bound n0_times_c0_cubed_bound), rfl⟩)⟩
      rw [one_pow, Polynomial.scaleRoots_one, ← eval_X (f := x) (.inl (.inr j)), ← map_pow, ← eval_rename_inr]
      refine x1 _ fun x' ⟨s, _, y, m, e⟩ => (eval_rename_inr ι x' R _).trans ?_
      rw [← r2 (s ^ a) y m, Polynomial.eval_map, show x' ∘ ι = s ^ a • θ y from funext fun j => e _, map_pow, eval_X, e, mul_pow,
        pow_right_comm]
      rfl
    · exact ⟨B, fun _ _ _ x => x j⟩
  refine ⟨by_contra fun n => ?_, hint (q_bracket_bound (.inl (.inr ()))) fun y m l p_adic_prime_nonzero => ?_⟩
  swap
  · obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l w_is_grade_zero
    have := (eval_rename_inr _ _ _ _).symm.trans (pm_identity (.inl (.inr ())) _ ⟨s, fun z => p_adic_prime_nonzero (by rw [z, zero_pow w_is_grade_zero.ne']), y, m, fun _ => rfl⟩)
    rw [eval_X] at this
    rw [← pow_mul]
    exact this
  have rk : good_tuple_structure_polynomial_representation_and_determinant_solvers.finite_generation_bound S (derivation_as_end D) := good_tuple_structure_polynomial_representation_and_determinant_solvers.adjoin_single_is_finite_dimensional p Sum.inr (fun o => good_tuple_structure_polynomial_representation_and_determinant_solvers.cauchy_seq_rat_is_int _ _ (Q o) (q_bracket_bound o) (by
      have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inr i))).toRingHom =
          (Ideal.Quotient.mk _).comp (rename Sum.inr).toRingHom := ringHom_ext
        (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
        fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
      rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact pm_identity o)) fun I => by_contra fun c => n ⟨I, fun j P g v => by_contra fun o => c ⟨P, o, fun x ⟨s, _, y, m, e⟩ => by
        rw [show (fun i => x (.inr (I i))) = s ^ w • z y ∘ I from funext fun i => e _, good_tuple_structure_polynomial_representation_and_determinant_solvers.homogeneous_eval_scalar_mul g, v y m, mul_zero]⟩⟩
  obtain ⟨ρ, Φ, product_triple_homomorphism, -, c1, c2, abs_le_one_cases⟩ := lie_hypotheses_imply_charts_automorphic_forms_approximation_3 D M _ θ 𝒯 m0 ad_J_is_idempotent_cubed B ⊤ _ N
  obtain ⟨L, hL⟩ := derivative_injectivity (F := fun v => θ (Φ v)) product_triple_homomorphism (fun j => c2 _ (B.jet_implies j).1) (abs_le_one_cases 1 one_ne_zero)
  obtain ⟨P, P0, poly_q⟩ := (top_degree_y0_identity.symm ▸ rk : good_tuple_structure_polynomial_representation_and_determinant_solvers.finite_generation_bound S (D.product_height ⊤ D.y₀)) fun i => ∑ j, MvPolynomial.C (L i j) * X (ι j)
  refine P0 (hL P fun l p_adic_prime_nonzero v v1 => ?_)
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l a0
  refine Eq.trans ?_ ((comp_aeval_apply _ (aeval _) P).symm.trans (poly_q _ ⟨s, fun z => p_adic_prime_nonzero (by
    rw [z, zero_pow a0.ne']), _, (c1 _ v1).1, fun _ => rfl⟩))
  refine congrArg (eval · P) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_C, aeval_X, ι, Sum.elim_inl]
  rfl
theorem finite_index_from_separating_map {Γ : Subgroup (gl_int D.n)} {Y M : ℕ} (L : filtration_pair D Γ Y) (m : 3 ∣ M) : symmetric_matrix_def D M (Γ ⊓ D.tag_of M) := ⟨inf_le_right, ⟨by
  change Subgroup.relIndex _ _ ≠ 0
  rw [Subgroup.inf_relIndex_right]
  exact fun z => L.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.closure_mono fun _ h =>
    ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 m).trans (h.2 i j)⟩) z)⟩⟩
theorem meet_of_two_structured_subgroups {Γ Γ' : Subgroup (gl_int D.n)} {Y Y' : ℕ} (L : filtration_pair D Γ Y) (L' : filtration_pair D Γ' Y') : filtration_pair D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem subgroup_monotonicity_of_property {Γ Γ' : Subgroup (gl_int D.n)} {l k f} (h : poly_degree_bound_structure D Γ l k f) (m : Γ' ≤ Γ) : poly_degree_bound_structure D Γ' l k f := ⟨h.1, fun γ g => h.2 γ (m g)⟩
variable (mul_e2_eq_self : divisibility_base_property) (con : good_tuple_structure_polynomial_representation_and_determinant_solvers.stability_implies_membership) (it : good_tuple_structure_polynomial_representation_and_determinant_solvers.zilber_pink_proof) (lie_hypotheses_imply_charts_automorphic_forms_approximation_3 : good_tuple_structure_polynomial_representation_and_determinant_solvers.holomorphic_chart_existence) (ib : Z.integral_dependence_bounded_ratio) (le_H_plus_one_times_pi : F.gram_matrix_determinant)
include mul_e2_eq_self con it lie_hypotheses_imply_charts_automorphic_forms_approximation_3 ib le_H_plus_one_times_pi
theorem interpolation_with_finite_index_main : commuting_set_cardinality_bound := fun D Γ Y w κ _ z _ L w_is_grade_zero hz extract_witness_from_existential_bounded_field_degree_framework =>
  have k := fun Γ' Y' k f (L' : filtration_pair D Γ' Y') (h : poly_degree_bound_structure D Γ' 1 (w * k) f) => valuation_implies mul_e2_eq_self con it lie_hypotheses_imply_charts_automorphic_forms_approximation_3 ib le_H_plus_one_times_pi three_pos dvd_rfl
    (finite_index_from_separating_map (meet_of_two_structured_subgroups L L') dvd_rfl) w_is_grade_zero (fun i => subgroup_monotonicity_of_property (hz i) (inf_le_left.trans inf_le_left)) extract_witness_from_existential_bounded_field_degree_framework
      (subgroup_monotonicity_of_property h (inf_le_left.trans inf_le_right))
  ⟨(k Γ Y 0 0 L zero_automorphic).1, fun Γ' Y' j f L' h => (k Γ' Y' j f L' h).2⟩
theorem product_bound_by_exponential_application (height_zero_real : good_tuple_structure_polynomial_representation_and_determinant_solvers.neighborhood_growth_bound) : matrix_interpolation_property_descent_approximation_framework := fun D M w r z m0 ad_J_is_idempotent_cubed w_is_grade_zero hz extract_witness_from_existential_bounded_field_degree_framework => by
  haveI : Nonempty D.X := ⟨⟨_, zero_mem_V⟩⟩
  obtain ⟨m, η, C, C0, h1, h2, h3⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.existence_spanning_independent_system r fun i (y : D.X) => z y i
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h1 i)
  have e : ∀ y : D.X, (fun i => η i y) = of A *ᵥ z y := fun y => funext fun i => by rw [← hA, Finset.sum_apply]; rfl
  have s : ∀ i, poly_degree_bound_structure D (D.tag_of M) 1 w fun y => (of A *ᵥ z y) i := fun i => equivariant_function_characterization_filtered_ring_approximation.2 ⟨sum_preserves_S Finset.univ fun j =>
    (symplectic_family_condition D).smul_mem (hz j).1 (A i j), fun γ q y m => by
      beta_reduce
      rw [show z (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w • z y from funext fun j => (hz j).2 γ q y m, mulVec_smul]; rfl⟩
  have i : is_good_basis D.X fun y => of A *ᵥ z y := fun j P p v => h3 j P p (funext fun y => by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.aeval_eval_pointwise, e, v y y.2]; rfl)
  have k := fun Γ Y k f (L : filtration_pair D Γ Y) (h : poly_degree_bound_structure D Γ 1 (w * k) f) => valuation_implies mul_e2_eq_self con it lie_hypotheses_imply_charts_automorphic_forms_approximation_3 ib le_H_plus_one_times_pi m0 ad_J_is_idempotent_cubed (finite_index_from_separating_map L ad_J_is_idempotent_cubed) w_is_grade_zero
    (fun i => subgroup_monotonicity_of_property (s i) inf_le_right) (fun k f h => (extract_witness_from_existential_bounded_field_degree_framework k f h).elim fun K q => ⟨|K| * C ^ k, fun y a => (q y a).trans (by
      rw [mul_assoc, ← mul_pow, ← e ⟨y, a⟩]
      exact mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (norm_nonneg _) (h2 ⟨y, a⟩) k) (by positivity) (abs_nonneg K))⟩)
    (subgroup_monotonicity_of_property h inf_le_left)
  have L : filtration_pair D (D.tag_of 3) 1 := ⟨le_rfl, by simp⟩
  obtain ⟨⟨I, hI⟩, -⟩ := k _ _ 0 0 L zero_automorphic
  obtain rfl : m = derivation_as_end D + 1 := le_antisymm (le_of_not_gt fun l => by
    obtain ⟨R, pair_relation_def, bad_reduction_condition⟩ := (top_degree_y0_identity ▸ transfer_structure_congruence.homogeneous_polynomial_vanishing_and_lattice_decomposition.main_construction_satisfies_rank_det_property mul_e2_eq_self height_zero_real it (divisor_x_is_variable le_H_plus_one_times_pi D) m0 ad_J_is_idempotent_cubed (finite_index_from_separating_map L ad_J_is_idempotent_cubed) w_is_grade_zero (b := fun _ => 1) fun i =>
      equivariant_function_characterization_filtered_ring_approximation.1 (subgroup_monotonicity_of_property ((mul_one w).symm ▸ s i) inf_le_right)) fun j => X (Fin.castLE l j)
    exact pair_relation_def (rename_injective _ (Fin.castLE_injective l) ((mv_polynomial_vanishes_on_scaled_set_is_zero i fun y a t t0 => (eval_rename _ _ _).trans (Eq.trans
      (congrArg (eval · R) (funext fun j => by simp)) ((comp_aeval_apply _ (aeval _) R).symm.trans (bad_reduction_condition _ ⟨t, t0, y, a, fun j => rfl⟩)))).trans
      (map_zero _).symm))) (by
    simpa using Fintype.card_le_of_injective I fun a b q => X_injective (sub_eq_zero.1 (hI 1 _ ((isHomogeneous_X ℂ a).sub
      (isHomogeneous_X ℂ b)) fun y _ => by simp [q])))
  exact ⟨of A, i, fun Γ Y j f L h => (k Γ Y j f L h).2⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation
