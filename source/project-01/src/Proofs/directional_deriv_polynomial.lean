import Proofs.fisher_metric_correction

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open Matrix hiding vec
open scoped ContDiff
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace directional_deriv_poly_homogeneous
variable {n N k d : ℕ} {J : Type}
theorem computable_snd_snd_triple {γ : ℂ → E N} {γ' : E N} (h : HasDerivAt γ γ' 0) (P : hermitian_complex_structure N) : HasDerivAt (fun τ => eval (γ τ) P) (∑ i, eval (γ 0) (pderiv i P) * γ' i) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, eval_X]
    refine (a.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul, pderiv_X, Pi.single_apply, apply_ite (eval (γ 0)), map_zero, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)
theorem sum_is_type_fn {P : hermitian_complex_structure N} (h : P.IsHomogeneous d) : P = ∑ α ∈ bounded_multi_indices N d, C (P.coeff α) * monomial α 1 := by
  simp only [C_mul_monomial, mul_one]
  refine P.as_sum.trans (Finset.sum_subset (fun α m => ?_) fun α _ m => by rw [notMem_support_iff.1 m, map_zero])
  have : Finsupp.weight (fun _ => 1) α = d := h (mem_support_iff.1 m)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at this
  simpa [bounded_multi_indices] using this
theorem span_single (t v : E k) : HasDerivAt (fun τ : ℂ => t + τ • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t
theorem matrix_det_factorization {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E k → F} {t : E k} (h : DifferentiableAt ℂ f t) (v : E k) : HasDerivAt (fun τ : ℂ => f (t + τ • v)) (fderiv ℂ f t v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (span_single t v) (by simp)
theorem of_target {O : Set (E k)} (o : IsOpen O) {t : E k} (m : t ∈ O) (v : E k) : ∀ᶠ τ : ℂ in 𝓝 0, t + τ • v ∈ O := (span_single t v).continuousAt.eventually_mem (o.mem_nhds (by simpa using m))
theorem constraint_derivative_identity [Fintype J] {a b : ℕ} {U : Set (E k)} {G : E k → J → hermitian_complex_structure N} (f : ideal_saturation_main_theorems.good_family_structure n d a b U G) {t : E k} (m : t ∈ U) {v : E k} {γ : E k → E N} {γ' : E N}
    (h : HasDerivAt (fun τ : ℂ => γ (t + τ • v)) γ' 0) (c : ∀ᶠ τ : ℂ in 𝓝 0, γ (t + τ • v) ∈ span_set (G (t + τ • v))) (j : J) : polynomial_evaluation_pairing (G t) (γ t) γ' j + eval (γ t) (tuple_l_a_P_Q_R d G t v j) = 0 := by
  have e := (HasDerivAt.fun_sum fun α (_ : α ∈ bounded_multi_indices N d) => (matrix_det_factorization (f.holo j α t m).differentiableAt v).fun_mul (computable_snd_snd_triple h (monomial α 1))).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ((c.and (of_target f.isOpen m v)).mono fun τ w => by
      have := w.1.2 j
      rw [sum_is_type_fn (f.form _ w.2 j)] at this
      simpa only [map_sum, map_mul, eval_C] using this))
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at e
  rw [add_comm, ← e, polynomial_evaluation_pairing, tuple_l_a_P_Q_R, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun α _ => by rw [eval_monomial, eval_monomial, one_mul]
  conv_lhs => rw [sum_is_type_fn (f.form t m j)]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem successor_via {P : hermitian_complex_structure N} (h : P.IsHomogeneous d) (s : ℂ) (x : E N) : eval (s • x) P = s ^ d * eval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m w => ?_
  simp only [eval_monomial, Pi.smul_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum,
    Pi.one_apply, smul_eq_mul, mul_one]
  ring
theorem theta_eq_zero_on_span {G ξ : J → hermitian_complex_structure N} (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {s : ℂ} (s0 : s ≠ 0) {x Y Y' : E N} (e : ∀ j, polynomial_evaluation_pairing G x Y j + eval x (ξ j) = 0)
    (e' : ∀ j, polynomial_evaluation_pairing G (s • x) Y' j + eval (s • x) (ξ j) = 0) : polynomial_evaluation_pairing G x (s⁻¹ • Y' - Y) = 0 := _root_.funext fun j => by
  rcases d with _ | d
  · rw [polynomial_evaluation_pairing, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 (h j))]
    simp
  replace e := e j
  replace e' := e' j
  simp only [polynomial_evaluation_pairing, successor_via (h j).pderiv, successor_via (h' j), Nat.add_sub_cancel, mul_assoc, ← Finset.mul_sum, pow_succ, ← mul_add, mul_eq_zero, pow_ne_zero d s0, false_or] at e e'
  simp only [polynomial_evaluation_pairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ s⁻¹, ← Finset.mul_sum, Pi.zero_apply]
  rw [eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e', mul_neg, inv_mul_cancel_left₀ s0, sub_self]
theorem fderiv_comp_T_n (L : E N →L[ℂ] E N) {p : E n → E N} {y : E n} (h : nondegenerate_analytic_point p y) (w : E n) : fderiv ℂ (fun y => L (p y)) y w = L (fderiv ℂ p y w) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv w
theorem injective_linear_preserves_rank {L : E N →L[ℂ] E N} (i : Function.Injective L) {p : E n → E N} {y : E n} (h : nondegenerate_analytic_point p y) : nondegenerate_analytic_point (fun y => L (p y)) y :=
  ⟨(L.analyticAt _).comp h.1, fun a w e => h.2 a w (i (by rw [map_add, map_smul, ← fderiv_comp_T_n L h, map_zero]; exact e))⟩
theorem trace_galois_sum_identity (fs : local_frame_properties) {p p' Y Y' : E n → E N} {y u : E n} {τ : E n → E n} {s : E n → ℂ} {a : ℂ} (h : nondegenerate_analytic_point p y) (h' : nondegenerate_analytic_point p' (τ y)) (pt_second_component : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) (e' : Y' (τ y) = s y • (Y y + fderiv ℂ p y u) + a • p y) : correction_direction p' Y' (τ y) = fderiv ℝ τ y (correction_direction p Y y + u) := by
  obtain ⟨-, -, -, -, b, -, -, c⟩ := fs n N p (fun _ => Y y + fderiv ℂ p y u) y h
  rw [(c p' Y' τ s a h' pt_second_component as e).2 e', (b _).2 fun w => ?_]
  rw [map_add, add_sub_add_right_eq_sub]
  exact ((fs n N p Y y h).2.2.2.2.1 _).1 rfl w
section
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] {c : refined_local_solution_data n M} {x : M}
theorem local_approximation_add {μ ν : M → E n →L[ℝ] E n} {V W : E n → E n} (a : schanuel_constants ν c V x) (b : schanuel_constants μ c W x) : schanuel_constants (ν + μ) c (V + W) x := ⟨a.1, a.2.1, (a.2.2.and b.2.2).mono fun y h => by
  have e : ∀ A B : E n →L[ℝ] E n, P_monotone_decreasing (A + B) = P_monotone_decreasing A + P_monotone_decreasing B := fun A B => by
    simp only [P_monotone_decreasing, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, smul_add]
    abel
  refine ⟨h.1.1.add h.2.1, ?_⟩
  rw [fderiv_add (h.1.1.differentiableAt (by simp)) (h.2.1.differentiableAt (by simp)), e, ← h.1.2, ← h.2.2, ← e]
  simp only [pullback_endomorphism, Pi.add_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]⟩
theorem normalized_domain_open {G ξ : J → hermitian_complex_structure N} {ε : M → sq_matrix N} {p Y : E n → E N} (h : Loc G ξ ε c p Y x) : ∀ᶠ x' in 𝓝 x, Loc G ξ ε c p Y x' := by
  filter_upwards [c.open_source.mem_nhds h.2.1.1, (c.continuousAt h.2.1.1).eventually (h.2.1.2.eventually_nhds.and (h.2.2.1.eventually_analyticAt.and h.2.2.2.eventually_nhds))] with x' m w
  exact ⟨h.1, ⟨m, w.1⟩, w.2⟩
end
theorem advance_and_pair (fs : local_frame_properties) (pt : chart_transition_homogeneous) (co : cochain_uniqueness) {G ξ : J → hermitian_complex_structure N} (hG : ∀ j, (G j).IsHomogeneous d) {Z : compact_riemannian_manifold_data n} {ε : Z.M → sq_matrix N} {μ} (v : homogeneous_ideal_vanishing_condition (n := n) d G ξ ε μ)
    (ex : ∀ x, ∃ (c : refined_local_solution_data n Z.M) (p Y : E n → E N), Loc G ξ ε c p Y x) {L : E N →L[ℂ] E N} (i : Function.Injective L) (L' : E N →L[ℂ] E N) : ∃ μ₀, global_connection_exists (μ₀ - μ) ∧
      ∀ (c : refined_local_solution_data n Z.M) p Y x, Loc G ξ ε c p Y x → schanuel_constants μ₀ c (-correction_direction (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := by
  have component_2 : ∀ (c c' : refined_local_solution_data n Z.M) p Y p' Y' x, Loc G ξ ε c p Y x → Loc G ξ ε c' p' Y' x → (-correction_direction (fun y => L (p' y)) (fun y => L' (p' y) + L (Y' y)) - -correction_direction p' Y') (c' x) =
      sqrt_eight_lambda_eta c c' (c x) ((-correction_direction (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -correction_direction p Y) (c x)) := fun c c' p Y p' Y' x h h' => by
    obtain ⟨-, pt_second_component, s, as, e⟩ := (pt n N d J _ G ε c c' p p' x).2 ((pt n N d J _ G ε c c p p x).1 h.2.1).1 ((pt n N d J _ G ε c' c p' p x).1 h'.2.1).1
    have q : c' x = (c' ∘ c.symm) (c x) := congrArg c' (c.left_inv h.2.1.1).symm
    have m := h.2.1.2.self_of_nhds
    have m' := h'.2.1.2.self_of_nhds.1
    have z := h'.2.2.2.self_of_nhds
    have e0 : s (c x) ≠ 0 ∧ p' ((c' ∘ c.symm) (c x)) = s (c x) • p (c x) := e.self_of_nhds
    rw [q] at m' z ⊢
    rw [e0.2] at z
    obtain ⟨a, u, w⟩ := (m.2.2.2 _).1 (theta_eq_zero_on_span hG v.1 e0.1 h.2.2.2.self_of_nhds z)
    rw [sub_eq_iff_eq_add, inv_smul_eq_iff₀ e0.1] at w
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [trace_galois_sum_identity fs (Y := Y) (u := u) (a := s (c x) * a) m.1 m' pt_second_component as (e.mono fun _ h => h.2) (by rw [w]; module),
      trace_galois_sum_identity fs (Y := fun y => L' (p y) + L (Y y)) (u := u) (a := s (c x) * a) (injective_linear_preserves_rank i m.1) (injective_linear_preserves_rank i m') pt_second_component as (e.mono fun _ h => (congrArg L h.2).trans (map_smul _ _ _)) (by
        simp only [w, e0.2, fderiv_comp_T_n L m.1, map_smul, map_add]
        module)]
    simp only [sqrt_eight_lambda_eta, map_add, map_sub, map_neg]
    abel
  obtain ⟨a, b⟩ := co n Z (fun c V x => ∃ p Y, Loc G ξ ε c p Y x ∧ V = -correction_direction (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -correction_direction p Y) (by
    rintro c _ x ⟨p, Y, h, rfl⟩
    refine ⟨h.1, h.2.1.1, ?_⟩
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually (normalized_domain_open h), h.2.1.2, h.2.2.1.eventually_analyticAt] with y w m a
    exact ⟨((fs n N _ _ y (injective_linear_preserves_rank i m.1)).2.2.2.2.2.1 ((((L'.analyticAt _).comp m.1.1).add ((L.analyticAt _).comp a)).contDiffAt.restrict_scalars ℝ)).neg.sub
      ((fs n N p Y y m.1).2.2.2.2.2.1 (a.contDiffAt.restrict_scalars ℝ)).neg, p, Y, w, rfl⟩)
  obtain ⟨ν, hν⟩ := a (by
    rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    refine (Eventually.eventually_nhds ?_).mono fun y w => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq w
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually ((normalized_domain_open h).and (normalized_domain_open h')), c.eventually_right_inverse' h.2.1.1] with y w e
    rw [component_2 c c' p Y p' Y' _ w.1 w.2, e, sub_self])
  have l : ∀ (c : refined_local_solution_data n Z.M) p Y x, Loc G ξ ε c p Y x → schanuel_constants (ν + μ) c (-correction_direction (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := fun c p Y x h => by
    simpa only [sub_add_cancel] using local_approximation_add (hν c _ x ⟨p, Y, h, rfl⟩) (v.2.2 c p Y x h)
  refine ⟨ν + μ, b ?_ _ _ fun x => ?_, l⟩
  · rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    exact component_2 c c' p Y p' Y' x h h'
  obtain ⟨c, p, Y, h⟩ := ex x
  exact ⟨c, _, _, l c p Y x h, v.2.2 c p Y x h, p, Y, h, rfl⟩
end directional_deriv_poly_homogeneous
open directional_deriv_poly_homogeneous in
theorem main_theorem_chain_of_hypotheses : local_frame_properties → chart_transition_homogeneous → local_trivialization_existence_spectral_sl2_analytic_3 → chart_construction_from_trivialization_spectral_sl2_analytic_3 → cochain_uniqueness → characteristic_class_existence → equivalence_under_linear_transform → analytic_family_equivalence := by
  intro fs pt ge gc co _ li n N k d a b J _ U G Z ε fg_implies_finite_span pr G' g t v Z' ε' μ μ' height_fintype_bind_le component_2 hg trans_basis_subset h_annihilator_2 ratio_le_sum_cross hv'
  obtain ⟨Φ, modular_j_invariant_p_integrality_derivatives, sc, hΦ⟩ := li n N d J _ _ Z' (Z t) ε' (ε t) (g t) h_annihilator_2 (pr t trans_basis_subset) (hg t trans_basis_subset).1 (hg t trans_basis_subset).2
  let L : sq_matrix N → E N →L[ℂ] E N := fun A => LinearMap.toContinuousLinearMap A.mulVecLin
  let g' : sq_matrix N := Matrix.of fun i j => fderiv ℂ (fun y => g y i j) t v
  have ex : ∀ x, ∃ (c : refined_local_solution_data n (Z t).M) (p Y : E n → E N), Loc (G' t) (tuple_l_a_P_Q_R d G' t v) ε' (lift_2 Φ c) p Y x ∧
      Loc (G t) (tuple_l_a_P_Q_R d G t v) (ε t) c (fun y => L (g t) (p y)) (fun y => L g' (p y) + L (g t) (Y y)) (Φ x) := fun x => by
    obtain ⟨z, m, e⟩ := h_annihilator_2.lines.2.le ⟨x, rfl⟩
    obtain ⟨Ω, D, O, l, Λ, P, subring_of_pairs, h_cover_eq, h_flat_case_cond, over_spec, l1⟩ := ge n N k d a b J U G' height_fintype_bind_le t trans_basis_subset z m
    obtain ⟨g_function_construction, transcendence_degree_inequalities⟩ := subring_of_pairs.mvpoly_eq_sum_monomials_from_support t h_flat_case_cond z ⟨m, h_cover_eq⟩ l1
    obtain ⟨A, -, f, -, h⟩ := gc n N k d J G' Ω D O l Λ P subring_of_pairs ⟨_, g_function_construction⟩
    obtain ⟨c, rfl, -, h⟩ := h t h_flat_case_cond h_annihilator_2.form _ ε' h_annihilator_2.lines
    have xs : x ∈ c.source := by
      have := (h _ (c.map_target g_function_construction)).2.1
      rw [c.right_inv g_function_construction, transcendence_degree_inequalities, e] at this
      exact h_annihilator_2.lines.1.injective this ▸ c.map_target g_function_construction
    obtain ⟨c, rfl⟩ : ∃ c', lift_2 Φ c' = c := ⟨lift_2 Φ.symm c, OpenPartialHomeomorph.ext _ _ (fun x => by simp [lift_2]) (fun x => by simp [lift_2]) (by ext; simp [lift_2])⟩
    have hc := (h_annihilator_2.c_prime_is_valid _).2 fun x m => ⟨_, (h x m).2.2⟩
    have nb := subring_of_pairs.open_cover_sets.2.1.mem_nhds ((lift_2 Φ c).map_source xs)
    have coefficient_with_base := subring_of_pairs.and_of_pred (_, t) ⟨(lift_2 Φ c).map_source xs, h_flat_case_cond⟩
    have coefficient_inl : AnalyticAt ℂ (fun y => fderiv ℂ P (y, t) (0, v)) (lift_2 Φ c x) :=
      ((ContinuousLinearMap.apply ℂ (E N) ((0 : E n), v)).analyticAt _).comp (coefficient_with_base.fderiv.comp₂ analyticAt_id analyticAt_const)
    have vec_val_pair : ∀ y ∈ (lift_2 Φ c).target, HasDerivAt (fun τ : ℂ => P (y, t + τ • v)) (fderiv ℂ P (y, t) (0, v)) 0 := fun y w =>
      (subring_of_pairs.and_of_pred (y, t) ⟨w, h_flat_case_cond⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ y).prodMk (span_single t v)) (by simp)
    refine ⟨c, fun y => P (y, t), _, ⟨hc, (h x xs).2.2, coefficient_inl, mem_of_superset nb fun y w => constraint_derivative_identity height_fintype_bind_le trans_basis_subset (γ := fun t => P (y, t)) (vec_val_pair y w)
      ((of_target subring_of_pairs.open_cover_sets.2.2 h_flat_case_cond v).mono fun τ o => (subring_of_pairs.mem y w _ o).1.1)⟩, (hΦ c).1.2 hc, ((hΦ c).2 _ x).1 (h x xs).2.2,
      (((L g').analyticAt _).comp (coefficient_with_base.comp₂ analyticAt_id analyticAt_const)).add (((L (g t)).analyticAt _).comp coefficient_inl), mem_of_superset nb fun y w =>
        constraint_derivative_identity fg_implies_finite_span trans_basis_subset (γ := fun t => g t *ᵥ P (y, t)) (hasDerivAt_pi.2 fun i => ?_) ((of_target subring_of_pairs.open_cover_sets.2.2 h_flat_case_cond v).mono fun τ o => ((hg _ (over_spec o)).2 _).1 (subring_of_pairs.mem y w _ o).1.1)⟩
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (matrix_det_factorization (component_2 i j t trans_basis_subset).differentiableAt v).fun_mul (hasDerivAt_pi.1 (vec_val_pair y w) j)).congr_deriv ?_
    simp only [zero_smul, add_zero, Finset.sum_add_distrib]
    rfl
  obtain ⟨μ₀, tuple_x, l⟩ := advance_and_pair fs pt co h_annihilator_2.form hv' (fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨_, p, Y, h.1⟩) (L := L (g t))
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (hg t trans_basis_subset).1))) (L g')
  exact ⟨Φ, μ₀, modular_j_invariant_p_integrality_derivatives, sc, fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨c, _, ratio_le_sum_cross.2.2 c _ _ _ h.2, l _ p Y x h.1⟩, tuple_x⟩
end ideal_saturation_main_theorems.spectral_sl2_analytic
