import Proofs.quotient_subalgebra_analytic
import Proofs.graded_eigenspace_norm
import Proofs.adjoint_weight_decomp

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.Sc
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S automorphic_transfer_framework.analytic_path_structure Set Filter Topology
open theta_series_lie_algebra (exp_decay_factor real_cast_bound_at_level)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ : vec_2 n ℂ} {k k' : ℕ} {χ χ' : vec_2 n ℚ} {f f' : period_domain_seminorm_axiom_bundle D μ₀ → ℂ} {F : vec_2 n ℂ → ℂ} {b : sq_matrix n ℝ}
variable (D μ₀) in
def eqv_scaling : Subalgebra ℂ (sq_matrix n ℝ → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (N : ℕ), ∀ a, preserves_structure D μ₀ a → ‖φ a‖ ≤ C * weight_function_sieve_bilinear_intersection_axioms a ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun a u => ((norm_mul_le _ _).trans
    (mul_le_mul (h a u) (h' a u) (norm_nonneg _) ((norm_nonneg _).trans (h a u)))).trans_eq (by ring)⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun a u => by
    have k : ∀ (C : ℝ) (j : ℕ), j ≤ N + N' → C * weight_function_sieve_bilinear_intersection_axioms a ^ j ≤ |C| * weight_function_sieve_bilinear_intersection_axioms a ^ (N + N') := fun C j l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (matrix_norm_at_least_one a) l) (pow_nonneg (zero_le_one.trans (matrix_norm_at_least_one a)) _) (abs_nonneg C)
    exact (norm_add_le _ _).trans ((add_le_add ((h a u).trans (k C N (by omega))) ((h' a u).trans (k C' N' (by omega)))).trans_eq
      (add_mul _ _ _).symm)⟩
  algebraMap_mem' := fun c => ⟨‖c‖, 0, fun _ _ => by simp⟩
theorem mk (h : poly_degree_bound_structure D μ₀ k χ f) (g : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → (fun a => f (analytic_path_structure.map_submodule_by_linear (real_cast_bound_at_level a) B)) ∈ eqv_scaling D μ₀) : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f :=
  ⟨h.holo, fun μ B u => h.wt B ⟨μ, u⟩, fun s v μ B u => h.index s v B ⟨μ, u⟩, g⟩
theorem sc_mul (h : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f) (h' : automorphic_form_data_automorphic_transfer_framework D μ₀ k' χ' f') : automorphic_form_data_automorphic_transfer_framework D μ₀ (k + k') (χ + χ') (f * f') :=
  mk ((implies_graded_complex_eigenspace_2 h).mul (implies_graded_complex_eigenspace_2 h')) fun μ B u => (eqv_scaling D μ₀).mul_mem (h.grow_function μ B u) (h'.grow_function μ B u)
theorem sc_const (z : ℂ) : automorphic_form_data_automorphic_transfer_framework D μ₀ 0 0 fun _ => z := mk (poly_degree_bound_structure.c z) fun _ _ _ => (eqv_scaling D μ₀).algebraMap_mem z
theorem sc_add (h : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f) (h' : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f') : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ (f + f') :=
  ⟨h.holo.add h'.holo, fun μ B u g v => (add_mul _ _ _).trans (congrArg₂ (· + ·) (h.wt μ B u g v) (h'.wt μ B u g v)),
    fun s v μ B u => (congrArg₂ (· + ·) (h.index s v μ B u) (h'.index s v μ B u)).trans (mul_add _ _ _).symm,
    fun μ B u => (eqv_scaling D μ₀).add_mem (h.grow_function μ B u) (h'.grow_function μ B u)⟩
variable (D μ₀) in
def special_set_def (k : ℕ) : Submodule ℂ (period_domain_seminorm_axiom_bundle D μ₀ → ℂ) := Submodule.span ℂ {f | ∃ χ, automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f}
theorem graded_component_mem (h : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f) : f ∈ special_set_def D μ₀ k := Submodule.subset_span ⟨χ, h⟩
theorem graded_pair_map (T : (period_domain_seminorm_axiom_bundle D μ₀ → ℂ) →ₗ[ℂ] period_domain_seminorm_axiom_bundle D μ₀ → ℂ) (t : ∀ χ f, automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f → T f ∈ special_set_def D μ₀ k') (h : f ∈ special_set_def D μ₀ k) :
    T f ∈ special_set_def D μ₀ k' := (Submodule.span_le (p := (special_set_def D μ₀ k').comap T)).2 (fun f u => u.elim fun χ => t χ f) h
theorem graded_mul (h : f ∈ special_set_def D μ₀ k) (h' : f' ∈ special_set_def D μ₀ k') : f * f' ∈ special_set_def D μ₀ (k + k') :=
  graded_pair_map (LinearMap.mulRight ℂ f') (fun _ f u => graded_pair_map (LinearMap.mulLeft ℂ f) (fun _ _ v => graded_component_mem (sc_mul u v)) h') h
theorem graded_pow (h : f ∈ special_set_def D μ₀ k) (q : ℕ) : f ^ q ∈ special_set_def D μ₀ (k * q) := by
  induction q with
  | zero => exact graded_component_mem (sc_const 1)
  | succ q ih => rw [pow_succ]; exact graded_mul ih h
theorem graded_finite_decomposition (h : f ∈ special_set_def D μ₀ k) : ∃ (s : Finset (vec_2 n ℚ)) (g : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ),
    (∀ χ ∈ s, automorphic_form_data_automorphic_transfer_framework D μ₀ k χ (g χ)) ∧ f = ∑ χ ∈ s, g χ := by
  classical
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | smul z F _ h =>
    obtain ⟨s, f, p, rfl⟩ := h
    exact ⟨s, fun χ => z • f χ, fun χ u => by
      have := sc_mul (sc_const z) (p χ u)
      rw [zero_add, zero_add] at this
      exact this, Finset.smul_sum⟩
  | add F F' _ _ h h' =>
    obtain ⟨s, f, p, rfl⟩ := h
    obtain ⟨s', f', p', rfl⟩ := h'
    refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
      simp [Finset.sum_add_distrib]⟩
    by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
    exacts [sc_add (p χ v) (p' χ v'), p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
variable (D μ₀) in
def is_real_vector : Subalgebra ℂ (vec_2 n ℂ → ℂ) where
  carrier := {F | ∃ f ∈ special_set_def D μ₀ 0, ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → f B = F μ}
  mul_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, (graded_mul a a' :), fun μ B u => congrArg₂ (· * ·) (h μ B u) (h' μ B u)⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, add_mem a a', fun μ B u => congrArg₂ (· + ·) (h μ B u) (h' μ B u)⟩
  algebraMap_mem' := fun c => ⟨_, graded_component_mem (sc_const c), fun _ _ _ => rfl⟩
theorem sc_variant_transfer (h : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f) : automorphic_form_data_automorphic_transfer_framework D.bot_2 μ₀ k χ f := ⟨h.1, h.2, h.3, h.4⟩
theorem level_zero_variant_membership (h : F ∈ is_real_vector D μ₀) : F ∈ tempered_analytic_functions D.bot_2 μ₀ := by
  obtain ⟨f, a, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := graded_finite_decomposition a
  exact ⟨0, s, g, fun χ o => ⟨sc_variant_transfer (p χ o), fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, fun μ B u => Eq.congr_left ((h μ B u).symm.trans (Finset.sum_apply _ _ _))⟩
theorem analytic_composition {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : E → vec_2 n ℂ} {L : E → period_domain_seminorm_axiom_bundle D μ₀} {v : E} (h : F ∈ is_real_vector D μ₀)
    (a : AnalyticAt ℂ L v) (e : ∀ᶠ w in 𝓝 v, matrix_factorization_of_submodule D μ₀ (ν w) (L w)) : AnalyticAt ℂ (fun w => F (ν w)) v := by
  obtain ⟨f, m, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := graded_finite_decomposition m
  refine AnalyticAt.congr (f := fun w => ∑ χ ∈ s, g χ (L w)) (Finset.analyticAt_fun_sum s fun χ t => analyticWithinAt_univ.1 ?_)
    (e.mono fun w t => (Finset.sum_apply _ _ _).symm.trans (h _ _ t))
  exact (((p χ t).holo _ ⟨_, e.self_of_nhds⟩).comp (s := {w | matrix_factorization_of_submodule D μ₀ (ν w) (L w)}) a.analyticWithinAt
    fun w t => ⟨_, t⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds e)
variable (c : bound_predicate D μ₀)
include c
theorem level_zero_represented (h : f ∈ special_set_def D μ₀ 0) : ∃ F ∈ is_real_vector D μ₀, ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → f B = F μ := by
  choose! B₁ h₁ using c.ex
  have k : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → f B = f (B₁ μ) := fun μ B u => by
    obtain ⟨s, g, p, rfl⟩ := graded_finite_decomposition h
    obtain ⟨t, d, rfl⟩ := c.two μ _ _ (h₁ μ u.1) u
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun χ v => (mul_one _).symm.trans ((p χ v).wt μ _ (h₁ μ u.1) t d)
  exact ⟨_, ⟨f, h, k⟩, k⟩
theorem sc_composition_change (u : preserves_structure D μ₀ b) (h : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ f) : automorphic_form_data_automorphic_transfer_framework D μ₀ k χ (f ∘ analytic_path_structure.map_submodule_by_linear (real_cast_bound_at_level b)) :=
  mk ⟨(implies_graded_complex_eigenspace_2 h).holo.comp (fun B _ => (left_multiply_analytic _ B).analyticWithinAt) fun _ => reachable_set_preserved_by_transition u,
    fun B m g d => (congrArg (f · * _) (left_right_multiply_commute _)).trans ((implies_graded_complex_eigenspace_2 h).wt _ (reachable_set_preserved_by_transition u m) g d), fun s v B m =>
      (congrArg f (by rw [analytic_path_structure.transitivity_of, analytic_path_structure.transitivity_of, involution_commutes_cayley u v])).trans ((implies_graded_complex_eigenspace_2 h).index s v _ (reachable_set_preserved_by_transition u m))⟩ fun μ B m => by
    obtain ⟨C, N, g⟩ := h.grow_function μ B m
    refine ⟨|C| * weight_function_sieve_bilinear_intersection_axioms b ^ N, N, fun a w => ?_⟩
    show ‖f (analytic_path_structure.map_submodule_by_linear (real_cast_bound_at_level b) (analytic_path_structure.map_submodule_by_linear (real_cast_bound_at_level a) B))‖ ≤ _
    rw [analytic_path_structure.transitivity_of, ← conj_mul_multiplicative, mul_assoc, ← mul_pow, mul_comm (weight_function_sieve_bilinear_intersection_axioms b)]
    have p := zero_le_one.trans (matrix_norm_at_least_one (a * b))
    exact (g _ (c.grp a b w u).1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ p (weighted_coeff_mul_bound a b) N) (pow_nonneg p N) (abs_nonneg C))
theorem group_action_preserves_admissible_set {Γ : Subgroup (gl_int n)} (A : galois_scheme_definitions D μ₀ Γ) {γ} (u : γ ∈ Γ) (h : F ∈ is_real_vector D μ₀) :
    (fun μ => F (gl_int_to_matrix_R ℂ γ *ᵥ μ)) ∈ is_real_vector D μ₀ := by
  obtain ⟨f, m, h⟩ := h
  have a : preserves_structure D μ₀ (gl_int_to_matrix_R ℝ γ⁻¹) := A.1 _ (inv_mem u)
  refine ⟨_, graded_pair_map (LinearMap.funLeft ℂ ℂ (analytic_path_structure.map_submodule_by_linear (real_cast_bound_at_level (gl_int_to_matrix_R ℝ γ⁻¹)))) (fun _ _ v => graded_component_mem (sc_composition_change c a v)) m, fun μ B v => h (gl_int_to_matrix_R ℂ γ *ᵥ μ)
    (analytic_path_structure.map_submodule_by_linear (real_cast_bound_at_level (gl_int_to_matrix_R ℝ γ⁻¹)) B) (eigenvalue_transfer_under_matrix (of_real_implies_complex a.2.1) (det_of_transition_matrix_nonzero a) (real_complex_map_coe γ ▸ transition_matrix_preserves_eigenspace (A.1 γ u) v.1) ?_)⟩
  rwa [real_complex_map_coe, mulVec_mulVec, (gl_int_to_matrix_R_inv (R := ℂ) γ).2, one_mulVec]
variable {σ : MvPolynomial (Fin n × Fin (good_dim D μ₀)) ℂ} {q : ℕ}
omit c in
def predicate_from_base_condition (σ : MvPolynomial (Fin n × Fin (good_dim D μ₀)) ℂ) (B : period_domain_seminorm_axiom_bundle D μ₀) : ℂ := MvPolynomial.eval (fun p => B p.1 p.2) σ
theorem eval_invariant_under_group_action (d : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → predicate_from_base_condition σ B ≠ 0) {s} (u : s ∈ G D ℂ 2) {B} (m : matrix_factorization_of_submodule D μ₀ μ B) :
    predicate_from_base_condition σ (analytic_path_structure.map_submodule_by_linear (nonunit_iff_valuation_lt_one D s) B) = predicate_from_base_condition σ B := by
  obtain ⟨p, e⟩ : ∃ p : Polynomial ℂ, ∀ t, p.eval t = predicate_from_base_condition σ (analytic_path_structure.map_submodule_by_linear (nonunit_iff_valuation_lt_one D (t • s)) B) :=
    ⟨σ.eval₂ Polynomial.C fun i => .C (B i.1 i.2) + .X * .C (analytic_path_structure.map_submodule_by_linear (ad D.L ℂ s) B i.1 i.2), fun t => by
      rw [MvPolynomial.polynomial_eval_eval₂, show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext fun _ => Polynomial.eval_C]
      refine congrArg (fun x => MvPolynomial.eval x σ) (funext fun i => ?_)
      simp [analytic_path_structure.map_submodule_by_linear, nonunit_iff_valuation_lt_one, ad_smul_linear_bilinear_symplectic_bounds, transpose_add, Matrix.add_mul, mul_comm t]⟩
  have := Polynomial.eq_C_of_degree_le_zero (p := p) (not_lt.1 fun l => (exists_root l).elim fun t r =>
    d _ _ (c.neg_action_preserves_relation ((G D ℂ 2).smul_mem t u) m) ((e t).symm.trans r))
  have e1 := e 1
  have e0 := e 0
  rw [this, Polynomial.eval_C] at e1 e0
  rw [one_smul] at e1
  rw [← e1, e0, zero_smul, cayley_transform_zero, analytic_path_structure.one_one_id]
theorem power_of_function_in_graded_ideal (d1 : ∀ B g, predicate_from_base_condition σ (entropy_bound_m B g) = g.det ^ q * predicate_from_base_condition σ B) (d : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → predicate_from_base_condition σ B ≠ 0) (h : f ∈ special_set_def D μ₀ k) :
    f ^ q * predicate_from_base_condition σ ^ k ∈ special_set_def D μ₀ 0 := by
  refine graded_pair_map (LinearMap.mulRight ℂ (predicate_from_base_condition σ ^ k)) (fun χ f h => graded_component_mem (χ := χ) (mk ⟨h.holo.mul fun B _ => (AnalyticAt.pow ?_ k).analyticWithinAt,
    fun B m g z => ?_, fun s v B ⟨μ, m⟩ => ?_⟩ fun μ B m => (eqv_scaling D μ₀).mul_mem (h.grow_function μ B m) (pow_mem (eval_pair_in (R := eqv_scaling D μ₀)
      (a := fun a (p : Fin n × Fin (good_dim D μ₀)) => analytic_path_structure.map_submodule_by_linear (real_cast_bound_at_level a) B p.1 p.2) (fun i => ?_) σ) k))) (graded_pow h q)
  · exact AnalyticAt.comp (g := fun x => MvPolynomial.eval x σ) (f := fun (B : period_domain_seminorm_axiom_bundle D μ₀) p => B p.1 p.2)
      (AnalyticOnNhd.eval_mvPolynomial σ _ (mem_univ _)) (AnalyticAt.pi fun i => coefficient_analytic B i.1 i.2)
  · show f _ * predicate_from_base_condition σ _ ^ k * _ = f B * predicate_from_base_condition σ B ^ k
    rw [d1, ← (implies_graded_complex_eigenspace_2 h).wt B m g z]; ring
  · show f _ * predicate_from_base_condition σ _ ^ k = _ * (f B * predicate_from_base_condition σ B ^ k)
    rw [eval_invariant_under_group_action c d v m, (implies_graded_complex_eigenspace_2 h).index s v B ⟨μ, m⟩, mul_assoc]
  · have : (fun a : sq_matrix n ℝ => analytic_path_structure.map_submodule_by_linear (real_cast_bound_at_level a) B i.1 i.2) = ∑ j, fun a : sq_matrix n ℝ => (a j i.1 : ℂ) * B j i.2 := funext fun a => by
      rw [Finset.sum_apply]; rfl
    refine this ▸ sum_mem fun j _ => (eqv_scaling D μ₀).mul_mem (x := fun a => (a j i.1 : ℂ)) (y := algebraMap ℂ _ (B j i.2))
      ⟨1, 1, fun a _ => ?_⟩ ((eqv_scaling D μ₀).algebraMap_mem _)
    simpa using z_le_gamma a j i.1
open automorphic_forms.complex_factorization (separation_iff_pointwise)
variable {Γ Λ : Subgroup (gl_int n)} {A W : Set (vec_2 n ℂ)}
omit c in
theorem stability_under_group_translation (a : galois_scheme_definitions D μ₀ Γ) (h : ad_invariant_set D W) : ad_invariant_set D (galois_span Γ W) := fun s u _ ⟨γ, v, p, w, e⟩ => ⟨γ, v, _, h s u p w, by
  rw [e, mulVec_mulVec, mulVec_mulVec, ← real_complex_map_coe]
  exact congrArg (· *ᵥ p) (involution_commutes_cayley (a.1 γ v) (u_in u)).symm⟩
omit c in
theorem adjoint_action_adds_element (m : μ ∈ affine_set D μ₀) {s} (u : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  obtain ⟨J, v, t, a, b, c, (rfl : μ = iterated_twist D J v t)⟩ := connectedComponentIn_subset _ _ m
  rw [adds_grade_two c u, expansion_special_eigenspace_transform a b c, expansion_special_eigenspace_transform a b (add_mem u c)]
  abel
theorem min_gap_nnreal (d1 : ∀ B g, predicate_from_base_condition σ (entropy_bound_m B g) = g.det ^ q * predicate_from_base_condition σ B)
    (d : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → predicate_from_base_condition σ B ≠ 0) {s : Finset (vec_2 n ℚ)} {f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ} (h : ∀ χ ∈ s, modular_form_structure D μ₀ Γ k χ (f χ)) :
    ∃ ψ ∈ is_real_vector D μ₀, ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → ψ μ = (∑ χ ∈ s, f χ B) ^ q * predicate_from_base_condition σ B ^ k :=
  (level_zero_represented c (power_of_function_in_graded_ideal c d1 d (sum_mem fun χ u => graded_component_mem (implies_graded_complex_eigenspace_3 (h χ u))))).imp fun _ u =>
    ⟨u.1, fun μ B v => by rw [← u.2 μ B v, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]⟩
theorem gen (product_at_index_definition : evaluation_range_property) (embed_to_r_vector : separation_and_eigenvalue_conditions) (h₀ : μ₀ ∈ special_mu_set D) {G : group_action_analytic_solution.main_structure_unitary_approximation_setup} {ν : group_action_analytic_solution.upper_triangle_function G → vec_2 n ℂ} (k : good_data D μ₀ Γ A (is_real_vector D μ₀) ν) (property_N : structural_axioms)
    (q0 : 0 < q) (d1 : ∀ B g, predicate_from_base_condition σ (entropy_bound_m B g) = g.det ^ q * predicate_from_base_condition σ B)
    (d : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → predicate_from_base_condition σ B ≠ 0) (ne : A.Nonempty) (us : ad_invariant_set D A) (a : galois_scheme_definitions D μ₀ Λ) :
    matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (affine_set D μ₀) (eval_family_on_support D μ₀ Λ) (theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Λ) A) := by
  obtain ⟨Λ', le, a', -⟩ := (property_N n D μ₀ h₀).2.2 Λ Γ a k.ar
  have matrix_entry_bound_conjTranspose := up (fun _ u _ => group_action_preserves_admissible_set c a u) a a' (le.trans inf_le_left) 
    (teichmuller_downward (fun _ u _ => group_action_preserves_admissible_set c k.ar u) product_at_index_definition embed_to_r_vector h₀ k a' (le.trans inf_le_right))
  have z : ∀ Y, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Λ) Y → ¬ theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Λ) A ⊆ Y →
      ∃ ψ ∈ is_real_vector D μ₀, (∃ v ∈ G.X, ψ (ν v) ≠ 0) ∧ ∀ p ∈ Y, ψ p = 0 := fun Y y u => by
    obtain ⟨_, ⟨p, w, r⟩, u⟩ := not_subset.1 u
    obtain ⟨F, ⟨j, s, f, f1, f_i_nonzero⟩, f2, l_fixes_vector_c⟩ := (separation_iff_pointwise.1 y).2 p (k.im.2.2 w) fun i => u ((c.relation_image_theta_series_lie_algebra a y).le ⟨p, i, r⟩)
    obtain ⟨ψ, p1, p2⟩ := min_gap_nnreal c d1 d fun χ i => (f1 χ i).1
    replace p2 : ∀ μ ∈ affine_set D μ₀, ψ μ = 0 ↔ F μ = 0 := fun μ m => by
      obtain ⟨B, b⟩ := c.ex μ m
      simp [p2 μ B b, f_i_nonzero μ B b, d μ B b, q0.ne']
    obtain ⟨v, i, rfl⟩ := k.im.2.1.ge w
    exact ⟨ψ, p1, ⟨v, i, mt (p2 _ (k.im.2.2 w)).1 f2⟩, fun p i => (p2 p ((separation_iff_pointwise.1 y).1 i)).2 (l_fixes_vector_c p i)⟩
  rw [equiv_eq_group_action_span us] at z ⊢
  refine ⟨(c.vanishing_set_iff_equiv_invariant a _).2 ⟨((embed_to_r_vector n D.bot_2 μ₀ h₀ Λ a).1 _).2 ⟨separation_iff_pointwise.2 ⟨fun _ ⟨γ, u, p, w, e⟩ => e ▸ scalar_mul_preserves_module_quotient_subalgebra_separation a u (k.im.2.2 w), fun q m y =>
    (matrix_entry_bound_conjTranspose q m y).imp fun F u => ⟨level_zero_variant_membership u.1, u.2⟩⟩, (equiv_eq_group_action_span ad_invariant_of).trans group_action_span_idempotent⟩, (equiv_eq_group_action_span (stability_under_group_translation a us)).trans group_action_span_idempotent⟩, ne.mono subset_group_action_span,
      fun Y Z y y' u => by_contra fun t => ?_⟩
  obtain ⟨ψ, p1, p2, two_pow_le_ack_three⟩ := z Y y fun i => t (.inl i)
  obtain ⟨ψ', p1', p2', weakly_constructible_eta⟩ := z Z y' fun i => t (.inr i)
  obtain ⟨v, i, j⟩ := iterate_R_ge_two G.op k.im.1.isPreconnected (k.analytic ψ p1) (k.analytic ψ' p1') p2 p2'
  exact j (mul_eq_zero.2 ((u (subset_group_action_span (k.im.2.1.le ⟨v, i, rfl⟩))).imp (two_pow_le_ack_three _) (weakly_constructible_eta _)))
end automorphic_transfer_framework.Sc
