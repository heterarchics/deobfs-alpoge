import Mathlib
import Proofs.complex_symmetric_bounds
import Proofs.linear_bound_lie_conclusion
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem over_preserved_by_rename {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {f : σ → τ}
    (hf : Function.Injective f) : Over K (MvPolynomial.rename f P) := fun d => by
  by_cases h0 : (MvPolynomial.rename f P).coeff d = 0
  · rw [h0]; exact K.zero_mem
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P d h0
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact h u

theorem eval2_mv_poly_in_S {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) {w : σ → ℂ} (hw : ∀ i, w i ∈ K) :
    MvPolynomial.eval w P ∈ K := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (h d) (prod_mem fun i _ => pow_mem (hw i) _)

theorem is_algebraic_monotone_subfield {K K' : Subfield ℂ} (h : K ≤ K') {t : ℂ} (ht : IsAlgebraic K t) : IsAlgebraic K' t := by
  obtain ⟨p, hp, h0⟩ := ht
  exact ⟨p.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hp, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h0⟩

theorem root_of_unity_in_k {K : Subfield ℂ} (hK : IsAlgClosed K) {p : Polynomial ℂ} (hp : p ≠ 0) (hc : ∀ n, p.coeff n ∈ K)
    {t : ℂ} (ht : p.eval t = 0) : t ∈ K := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts (f := algebraMap K ℂ) p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩)
  have hi : IsIntegral K t := IsAlgebraic.isIntegral
    ⟨q, fun h => hp (by rw [h, Polynomial.map_zero]), by rwa [Polynomial.eval_map_algebraMap] at ht⟩
  obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one K t
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi))
  exact y.2

theorem alg_closed_subfield_dense {K : Subfield ℂ} (hK : IsAlgClosed K) : Dense (K : Set ℂ) := by
  have hI : I ∈ K := root_of_unity_in_k hK (p := Polynomial.X ^ 2 + Polynomial.C 1) (Polynomial.X_pow_add_C_ne_zero two_pos 1)
    (fun n => by
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      exact add_mem (by split_ifs <;> simp) (by split_ifs <;> simp)) (by simp)
  refine Metric.dense_iff.2 fun z ε hε => ?_
  obtain ⟨p, hp⟩ := exists_rat_near z.re (half_pos hε)
  obtain ⟨q, hq⟩ := exists_rat_near z.im (half_pos hε)
  refine ⟨p + q * I, ?_, add_mem (SubfieldClass.ratCast_mem K p) (mul_mem (SubfieldClass.ratCast_mem K q) hI)⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re, add_re, ratCast_re, mul_re, I_re, mul_zero, ratCast_im, I_im, mul_one, sub_self, add_zero,
    sub_im, add_im, mul_im, zero_add]
  linarith

theorem hom_preserves_smul {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    MvPolynomial.eval (c • x) P = c ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = k := by
    have := h (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem directional_deriv_as_complex_deriv {G : ℕ} {ψ : upper_triangle_function G → ℂ} {v : upper_triangle_function G} (h : DifferentiableAt ℂ ψ v) (Δ : triplet_structure G) :
    deriv (fun t : ℂ => ψ (restrict_upper (sym v + t • Δ))) 0 = fderiv ℂ ψ v (restrict_upper Δ) := by
  have h1 : ∀ t : ℂ, restrict_upper (sym v + t • Δ) = v + t • restrict_upper Δ := fun t => by
    conv_rhs => rw [← sym_inv_x v]
    rfl
  have h2 : HasDerivAt (fun t : ℂ => v + t • restrict_upper Δ) (restrict_upper Δ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (restrict_upper Δ)).const_add v
  simp only [h1]
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)).deriv

theorem sum_scaled_identity {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    (a t : d → ℂ) : ∑ i, t i • alternating_bilinear_form_siegel_parabolic_covering c i a = matrix_fderiv ℂ c a t * (c a)⁻¹ := by
  conv_rhs => rw [pi_eq_sum_univ' t, fderiv_linear_in_direction, Finset.sum_mul]
  simp only [alternating_bilinear_form_siegel_parabolic_covering, Matrix.smul_mul]

theorem conjugation_preserves_structural_conditions {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ}
    {D : Set (d → ℂ)} {a : d → ℂ} (hD : IsOpen D) (ha : a ∈ D) (hc : matrix_analytic_on ℂ c D) {A : Matrix n n ℂ} (hA : A.det ≠ 0)
    (h1 : good_subalgebra_structure c a) (h2 : submodule_is_closed_under_commutator (Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a)))
    (h3 : ∀ w ∈ D, ∀ j, alternating_bilinear_form_siegel_parabolic_covering c j w ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a)) :
    (∀ i, alternating_bilinear_form_siegel_parabolic_covering (fun w => A * c w) i a = A * alternating_bilinear_form_siegel_parabolic_covering c i a * A⁻¹) ∧ good_subalgebra_structure (fun w => A * c w) a ∧
      submodule_is_closed_under_commutator (Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering (fun w => A * c w) i a)) ∧
      ∀ w ∈ D, ∀ j, alternating_bilinear_form_siegel_parabolic_covering (fun w => A * c w) j w ∈ Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering (fun w => A * c w) i a) := by
  have e : ∀ w ∈ D, ∀ i, alternating_bilinear_form_siegel_parabolic_covering (fun w => A * c w) i w = A * alternating_bilinear_form_siegel_parabolic_covering c i w * A⁻¹ := fun w hw i => by
    simp only [alternating_bilinear_form_siegel_parabolic_covering, fderiv_const_matrix_mul A fun i j => hc i j w hw, Matrix.mul_inv_rev, Matrix.mul_assoc]
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := LinearMap.mulRight ℂ A⁻¹ ∘ₗ LinearMap.mulLeft ℂ A
  have hs : Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering (fun w => A * c w) i a) =
      (Submodule.span ℂ (Set.range fun i => alternating_bilinear_form_siegel_parabolic_covering c i a)).map φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    simp only [e a ha]
    rfl
  refine ⟨e a ha, fun ψ p1 p2 two_pow_le_ack_three => h1 ψ p1 p2 ?_, ?_, fun w hw j => ?_⟩
  · filter_upwards [two_pow_le_ack_three, hD.mem_nhds ha] with w hw h_witness_67 z hz
    exact hw z (by rw [fderiv_const_matrix_mul A fun i j => hc i j w h_witness_67, hz, Matrix.mul_zero])
  · rw [hs]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨_, h2 x hx y hy, ?_⟩
    show A * (x * y - y * x) * A⁻¹ = A * x * A⁻¹ * (A * y * A⁻¹) - A * y * A⁻¹ * (A * x * A⁻¹)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left A _ hA.isUnit]
  · rw [hs, e w hw]
    exact ⟨_, h3 w hw j, rfl⟩

theorem normalized_invariant_le_original {κ : Type} [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ) (c₀ : κ) :
    algebraic_independence_degree K (fun k => x k / x c₀) ≤ rank_in_subset K x :=
  csSup_le_csSup' ⟨Fintype.card κ, by
    rintro n ⟨c, j, h⟩
    simpa using Fintype.card_le_of_injective j
      (Function.Injective.of_comp (f := fun k => x k / x c) h.injective)⟩ fun n ⟨j, h⟩ => ⟨c₀, j, h⟩

theorem countable_set_in_subfield (s : Set ℂ) (hs : s.Countable) : ∃ k : Subfield ℂ, Countable k ∧ F.algebraic_closure_Q_in_C ≤ k ∧ s ⊆ k := by
  have h1 : ((F.algebraic_closure_Q_in_C : Set ℂ) ∪ s).Countable := ((Algebraic.countable ℚ ℂ).mono fun x hx =>
    mem_algebraicClosure_iff.1 hx).union hs
  refine ⟨Subfield.closure (F.algebraic_closure_Q_in_C ∪ s), Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 h1) le_rfl)), fun x hx => Subfield.subset_closure (Or.inl hx),
    fun x hx => Subfield.subset_closure (Or.inr hx)⟩

theorem lie_group_analytic_existence (choice_q_H_pi_bound : symplectic_action_axiom) (action_preserves_subspace_and_rank : axiom_equivariance) (statement_bounded_integer_lifts_and_rational_submodules : symplectic_embedding_axioms) (hypothesis_9 : orbit_stabilizer_axioms) (h_submodule_prop : symplectic_action_axioms_theta_series_lie_algebra) (h_q_times_h1_exp_le_h1_pi : orbit_topology_axioms) (h_truncation_sub : analytic_range_containment) (germ : germ_existence_statement)
    (least : minimality_of_lie_algebra) {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (full_point (g + r) d e)} {Γ Λ : Subgroup (multiplicative_submultiplicative (g + r))} {𝔩 𝔮 : Lie (g + r)} {𝔫 : Lie g} (hM : lifted_set_structure h S Γ)
    (hn : good_period_domain_structure ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫) (hΛ : ∀ γ ∈ Λ, fixes_low_vectors γ) {D : Set (d → ℂ)} {a : d → ℂ}
    {σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds (g + r) e} (hD : IsOpen D) (hc : Convex ℝ D) (ha : a ∈ D) (hσ : AnalyticOnNhd ℂ σ D)
    (hS : ∀ w ∈ D, (w, σ w) ∈ S) {T₁ : triplet_structure (g + r)} (hq : theta_series_lie_algebra.good_sequence_properties 𝔮 T₁)
    (opaque_X_property_from_group_data : ∀ w ∈ D, sym (σ w).1 ∈ jet_universe_contains_special_set Λ (theta_series_lie_algebra.shifted_set 𝔮 T₁)) :
    ∃ γ ∈ Λ, ∃ exponential_size_witness, compatible_data (omega_is_good γ.1) 𝔩 exponential_size_witness ∧ exponential_size_witness ≤ 𝔮 ∧ theta_series_lie_algebra.good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 (sym (σ a).1)) := by
  have hpq : ∀ γ ∈ Λ, stabilizes_low_vectors (omega_is_good γ.1) := fun γ hγ => ((statement_bounded_integer_lifts_and_rational_submodules g r).2.2.1 γ (hΛ γ hγ)).1
  have hact : ∀ γ : multiplicative_submultiplicative (g + r), multiplicative_action_instance γ.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) := fun γ => funext ((choice_q_H_pi_bound _).1 γ.1)
  have pred_trace : ∀ γ ∈ Λ, ∃ h_lie_subalgebra, compatible_data (omega_is_good γ.1) 𝔮 h_lie_subalgebra ∧ theta_series_lie_algebra.compatible_tau_lie h_lie_subalgebra (multiplicative_action_instance γ.1 T₁) ∧ theta_series_lie_algebra.good_sequence_properties h_lie_subalgebra (multiplicative_action_instance γ.1 T₁) ∧
      multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set 𝔮 T₁ = theta_series_lie_algebra.shifted_set h_lie_subalgebra (multiplicative_action_instance γ.1 T₁) := fun γ hγ => by
    obtain ⟨h_lie_subalgebra, hC⟩ := (action_preserves_subspace_and_rank _ _ (hpq γ hγ).1).1 𝔮
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, -⟩ := ((h_submodule_prop g r _ (hpq γ hγ)).2.2.2 _ _ hC).2.2 _ hq.1
    rw [hact]
    exact ⟨h_lie_subalgebra, hC, matrix_right_inverse (((hypothesis_9 g r).2.2 _ hq.1).2.2.1 _ hq).1, matrix_left_inverse hq, unit_shift_lemma⟩
  have : Countable (matrix_over (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hX⟩ := h_truncation_sub g r d D (fun w => sym (σ w).1)
    ((fun γ : multiplicative_submultiplicative (g + r) => multiplicative_action_instance γ.1 '' theta_series_lie_algebra.shifted_set 𝔮 T₁) '' Λ) hD ⟨⟨a, ha⟩, hc.isPreconnected⟩
    (fun i j w hw => sym_entry_analytic (analyticAt_fst.comp (hσ w hw)) i j) ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨h_lie_subalgebra, -, matrix_right_inverse, -, unit_shift_lemma⟩ := pred_trace γ hγ
      exact ⟨h_lie_subalgebra, _, matrix_right_inverse, unit_shift_lemma⟩) (by
      rintro _ ⟨w, hw, rfl⟩
      exact hM.mem _ (hS w hw)) ⟨a, ha, by
      filter_upwards [hD.mem_nhds ha] with w hw
      obtain ⟨γ, hγ, T', hT', h1⟩ := opaque_X_property_from_group_data w hw
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', hT', h1.symm⟩⟩
  obtain ⟨h_lie_subalgebra, hC, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := pred_trace γ hγ
  beta_reduce at hX
  rw [unit_shift_lemma] at hX
  have h1 := (germ g r h_lie_subalgebra _).1 d e h S Γ hM ⟨a, σ, (hσ a ha).continuousAt,
    Filter.mem_of_superset (hD.mem_nhds ha) fun w hw => ⟨hS w hw, hX ⟨w, hw, rfl⟩⟩⟩
  have hT := hX ⟨a, ha, rfl⟩
  have h2 := least g r _ Γ 𝔩 𝔫 hn _ ⟨_, hS a ha, rfl⟩ h_lie_subalgebra (by
    rw [((h_q_times_h1_exp_le_h1_pi g r _ _ matrix_right_inverse).2.1 _ hT).2.1]
    rintro _ ⟨q, hq, rfl⟩
    exact h1 q hq)
  have hγ' := Λ.inv_mem hγ
  obtain ⟨exponential_size_witness, hC'⟩ := (action_preserves_subspace_and_rank _ _ (hpq _ hγ').1).1 𝔩
  have hk : ∀ (δ : multiplicative_submultiplicative (g + r)) A, omega_is_good δ.1 * (omega_is_good δ⁻¹.1 * A * (omega_is_good δ⁻¹.1)⁻¹) * (omega_is_good δ.1)⁻¹ = A := fun δ A => by
    rw [norm_inv_unit, norm_inv_unit, inv_inv]
    simp only [← Matrix.mul_assoc, character_value_inverse_product, Matrix.one_mul]
    rw [Matrix.mul_assoc, character_value_inverse_product, Matrix.mul_one]
  refine ⟨γ⁻¹, hγ', exponential_size_witness, hC', fun A hA => (hC A).2 (h2 ((hC' _).2 ?_)), ?_⟩
  · have := hk γ⁻¹ A
    rw [inv_inv] at this
    rwa [this]
  · rw [hact]
    refine (((h_submodule_prop g r _ (hpq _ hγ')).2.2.2 h_lie_subalgebra 𝔮 fun A => by rw [hC, hk]).2.2 _ hT.1).2.1 ⟨hT.1, matrix_left_inverse.2.1, ?_⟩
    simpa using Submodule.add_mem _ hT.2 matrix_left_inverse.2.2

end theta_series_lie_algebra.good_uniformization_hypotheses
