import Proofs.product_manifold_charts
import Proofs.unitary_trace_norm
import Proofs.holomorphic_linear_extension
import Proofs.chart_pullback_section
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace ComplexOrder
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace polynomial_height_bounds_2
variable {n r r' : ℕ}

theorem inner_product_via_star_dot (x y : Fin r → ℂ) : ⟪ev x, ev y⟫_ℂ = star x ⬝ᵥ y := by simp [PiLp.inner_apply, dotProduct, mul_comm]
theorem norm_sq_equals_ev_norm_squared (x : Fin r → ℂ) : squared_norm_vector x = ‖ev x‖ ^ 2 := by simp [squared_norm_vector, EuclideanSpace.norm_sq_eq]

theorem fin {S : Matrix (Fin r) (Fin r) ℂ} {S' : Matrix (Fin r') (Fin r') ℂ} {U : Matrix (Fin r') (Fin r) ℂ} {x : Fin r → ℂ}
    {ε : ℂ} (hε : ‖ε‖ = 1) (h1 : Uᴴ * S' * U = S) (h2 : S'ᴴ * S' = 1) (h3 : S *ᵥ x = ε • x) : squared_norm_vector x ≤ squared_norm_vector (U *ᵥ x) := by
  have a : star x ⬝ᵥ S *ᵥ x = star (U *ᵥ x) ⬝ᵥ S' *ᵥ (U *ᵥ x) := by
    rw [← h1, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  generalize U *ᵥ x = x' at a
  have b : ‖ev (S' *ᵥ x')‖ = ‖ev x'‖ :=
    operator_trace_invariance.norm_from_inner_product (by rw [inner_product_via_star_dot, inner_product_via_star_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec])
  have c := norm_inner_le_norm (𝕜 := ℂ) (ev x') (ev (S' *ᵥ x'))
  rw [inner_product_via_star_dot, ← a, h3, dotProduct_smul, ← inner_product_via_star_dot, b, norm_smul, hε, one_mul, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, ← sq] at c
  rw [norm_sq_equals_ev_norm_squared, norm_sq_equals_ev_norm_squared]
  exact c

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n}

theorem nil_list (K : cone_data_transcendence_cone_existence G Z) (b : Fin r → Completion K.S) (Ω : Z.M → ℂ) : K.mk_word b [] Ω = co b (K.top Ω) := one_mulVec _
theorem primrec_fin_cons (K : cone_data_transcendence_cone_existence G Z) (b : Fin r → Completion K.S) (μ : Z.M → E n →L[ℝ] E n) (l : List (Z.M → E n →L[ℝ] E n))
    (Ω : Z.M → ℂ) : K.mk_word b (μ :: l) Ω = self_matrix_representation b (K.a_component μ) *ᵥ K.mk_word b l Ω := by
  rw [cone_data_transcendence_cone_existence.mk_word, cone_data_transcendence_cone_existence.mk_word, List.map_cons, List.prod_cons, mulVec_mulVec]

theorem prop_to_sign [FiniteDimensional ℂ V] (H : full_hypotheses) (K : cone_data_transcendence_cone_existence G Z) {b : Fin r → Completion K.S} (f : K.P.matrix_submodule_retraction b) {Ω : Z.M → ℂ}
    (t : good_configuration_coupling_entropy_bounds (n := n) Ω) (l : List (Z.M → E n →L[ℝ] E n)) (w : ∀ μ ∈ l, weight_data (self_matrix_representation b K.P.T) (self_matrix_representation b (K.a_component μ)) (-2)) :
    self_matrix_representation b K.P.σ *ᵥ K.mk_word b l Ω = (-1 : ℂ) ^ l.length • K.mk_word b l Ω := by
  obtain ⟨-, -, implication_chain_14, -, transfer_integral_closure, galois_analytic_div, -⟩ := H.polynomial_structure_invariance K.S K.P ((H.ideal_witness_finite_set_property n V G Z).2 K).1 r b f
  rw [galois_analytic_div]
  induction l with
  | nil =>
    have h1 := (implication_chain_14 _ (holomorphic_family_and_linear_extension.T_in K.P)).2 ((K.top Ω : K.S) : Completion K.S)
    have h2 : K.P.T.completion ((K.top Ω : K.S) : Completion K.S) = (((n : ℂ) • K.top Ω : K.S) : Completion K.S) := by
      rw [← (H.complex_real_smoothness_bridge n V G Z K Ω t).2.2.2.1]
      simp
    rw [h2, holomorphic_family_and_linear_extension.co_commutes_with_smul] at h1
    rw [nil_list]
    exact ((H.A1 _ n (self_matrix_representation b K.P.T)).2.2.2 (Fin r → ℂ) (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom 0 _ n.zero_le
      (h1.symm.trans (by simp [pair_index_to_nat]))).2
  | cons μ l ih =>
    have a := (((H.A1 _ K.P.n (self_matrix_representation b K.P.T)).2.2.1 transfer_integral_closure).2.2.2.2.2.2.1 _ (w μ (List.mem_cons_self ..))).2.2
    rw [primrec_fin_cons, mulVec_mulVec, a, neg_mulVec, ← mulVec_mulVec, ih fun ν h => w ν (List.mem_cons_of_mem _ h), mulVec_smul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]

end polynomial_height_bounds_2

open polynomial_height_bounds_2 in
theorem main_implication_chain_spectral_sl2_analytic_18 : full_hypotheses → continuous_determinant_ratio → metric_change_integral_bound := by
  intro H commutator_N_d n V _ _ _ G Z K g h K'
  refine ⟨fun F hF => ?_, fun r r' b b' l Ω f f' t w => ?_⟩
  · have c1 := (commutator_N_d n Z g fun x => ⟨_, Z.c_prime_is_valid x, mem_chart_source _ x, continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
      (((H.ring_hom_valuation_descend n V G (Z.replace_form g h)).2.2.1 _ (Z.c_prime_is_valid x) _ (mem_chart_target _ x)).2.1 j k).continuousAt⟩).comp
      (Continuous.prodMk_right (0 : ℝ))
    have c2 : Continuous fun x => (g x).det.re / (Z.g x).det.re := c1.congr fun x => by simp
    have matrix_divisibility_implies_subspace_preservation : Continuous fun x => ((F x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hF
    have four_element_fin_vector : Continuous fun x => ((F x * ((g x).det.re / (Z.g x).det.re) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hF.mul c2)
    obtain ⟨m, c, A, hA, val_compatibility⟩ := lie_adjoint_and_bilinear_forms.exp_linear_map H.toextended_hypotheses_spectral_sl2_analytic_3 Z
    have v₀ := K'.atom_2.1
    have v₁ := K.atom_2.1
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    refine lie_adjoint_and_bilinear_forms.finsupp_from_box (X := (Z.replace_form g h).M) (Y := Z.M) K'.μ K.μ id continuous_id (fun l => (c l).source)
      (fun l => (c l).open_source) (fun z => (val_compatibility z).imp fun l h => h.1) matrix_divisibility_implies_subspace_preservation four_element_fin_vector fun l B hB power_bound_formula => ?_
    refine (K'.atom_2.2.2 (c l) (hA l).1 _ matrix_divisibility_implies_subspace_preservation B hB power_bound_formula).trans (Eq.trans ?_ (K.atom_2.2.2 (c l) (hA l).1 _ four_element_fin_vector B hB power_bound_formula).symm)
    refine congrArg _ (funext fun y => ?_)
    obtain ⟨p1, p2, -⟩ := (H.germ_at_zero n).2.1 _ (Z.pos ((c l).symm y))
    obtain ⟨-, existence_of_t_and_pi, -⟩ := (H.germ_at_zero n).2.1 _ (h.1 ((c l).symm y))
    have main_composite_result_height_bounds : (((Z.g ((c l).symm y)).det.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
    change _ * (g ((c l).symm y)).det * _ = _
    rw [Complex.ofReal_mul, Complex.ofReal_div, ← existence_of_t_and_pi, ← p2]
    rw [← p2] at main_composite_result_height_bounds
    field_simp
  · let Φ : Z.M ≃ₜ (Z.replace_form g h).M := Homeomorph.refl Z.M
    have make_tuple : ∀ c, lift_2 Φ c = c := fun c => OpenPartialHomeomorph.refl_trans c
    have rel_iff_char_equiv : all_charts_admissible Φ := fun z => by
      rw [make_tuple]
      exact ((H.D1 n Z).1 _ (Z.c_prime_is_valid z)).1
    obtain ⟨e, he, -⟩ := H.lie_adjoint_and_bilinear_forms n V G _ K' Z K Φ rel_iff_char_equiv
    obtain ⟨e', coroot_commutes_with_other_e, -⟩ := H.lie_adjoint_and_bilinear_forms n V G Z K _ K' Φ.symm ((H.poly_q n Z _ Φ).1 rel_iff_char_equiv).1
    have iso := (H.matrix_bound_from_data n V G _ K' Z K Φ rel_iff_char_equiv e e' he coroot_commutes_with_other_e).1
    have p := ((H.ideal_witness_finite_set_property n V G Z).2 K).1
    have p' := ((H.ideal_witness_finite_set_property n V G _).2 K').1
    have i_e_anticommutation : ∀ s x, K.ι (e s) x = K'.ι s x := fun s x => by
      have := he _ ((H.D1 n Z).1 _ (Z.c_prime_is_valid x)).1 s _ (mem_chart_target _ x)
      rw [make_tuple] at this
      exact ((H.D2 n V G Z).1 _ x).1.symm.trans (this.trans ((H.D2 n V G Z).1 _ x).1)
    have mv_poly_add_coeff : ∀ X' X a, K'.commutes_with_family X' a → K.commutes_with_family X a → conjugate_operator e e' X' = X := fun X' X a a' a₀ =>
      ContinuousLinearMap.ext fun u => K.inj (funext fun x => (i_e_anticommutation (X' (e' u)) x).trans ((a' _ x).trans
        ((congrArg (a x) ((i_e_anticommutation _ x).symm.trans (congrArg (K.ι · x) (iso.right u)))).trans (a₀ u x).symm)))
    have linear_factor_bound_expression_positivity : ∀ (Z : compact_riemannian_manifold_data n) (K : cone_data_transcendence_cone_existence G Z), K.commutes_with_family K.P.N fun _ => G.N := fun Z K =>
      (H.operator_lift_algebra n V G Z K).1 (fun _ => G.N) ((H.ring_hom_valuation_descend n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
    obtain ⟨-, -, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, -⟩ := H.p_adic_quotient_completion K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f
    obtain ⟨-, c2, matrix_divisibility_implies_subspace_preservation, -⟩ := H.gl_valuation_lift K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f (mv_poly_add_coeff _ _ _ (linear_factor_bound_expression_positivity _ K') (linear_factor_bound_expression_positivity Z K))
    have key : ∀ l : List (Z.M → E n →L[ℝ] E n), (∀ μ ∈ l, connection_exists_locally μ) → matrix_representation_spectral_sl2_analytic_2 b' b e' *ᵥ K.mk_word b l Ω = K'.mk_word b' l Ω := by
      intro l w
      induction l with
      | nil =>
        have o := H.complex_real_smoothness_bridge n V G Z K Ω t
        have o' := H.complex_real_smoothness_bridge n V G _ K' Ω t
        have q : e (K'.top Ω) = K.top Ω := K.inj (funext fun x => (i_e_anticommutation _ x).trans ((congrFun o'.1 x).trans (congrFun o.1 x).symm))
        rw [nil_list, nil_list K', ← q, matrix_divisibility_implies_subspace_preservation _ o'.2.2.1, mulVec_mulVec, bound_on_bind_one_pow_height_bound_parameters, one_mulVec]
      | cons μ l ih =>
        have k := w μ (List.mem_cons_self ..)
        obtain ⟨a1, -, a3, -⟩ := H.K1 n V G _ K' μ k
        have q := c2 _ a3
        rw [mv_poly_add_coeff _ _ _ a1 (H.K1 n V G Z K μ k).1] at q
        rw [primrec_fin_cons, primrec_fin_cons K', ← ih fun ν h => w ν (List.mem_cons_of_mem _ h), ← q, mulVec_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, bound_on_bind_one_pow_height_bound_parameters, Matrix.one_mul]
    obtain ⟨-, -, -, galois_division_valuation, transfer_integral_closure, galois_analytic_div, -⟩ := H.polynomial_structure_invariance K'.S K'.P p' r' b' f'
    rw [← key l fun μ m => (w μ m).1]
    refine fin (by simp) symplectic_action_implies_matrix_en ?_ (prop_to_sign H K f t l fun μ m => (w μ m).2)
    rw [← galois_division_valuation _ _ (H.symmetry_condition _ _ p'.1).2.2.2.1, galois_analytic_div]
    exact ((H.A1 _ _ _).2.2.1 transfer_integral_closure).2.2.2.2.1

end ideal_saturation_main_theorems.spectral_sl2_analytic
