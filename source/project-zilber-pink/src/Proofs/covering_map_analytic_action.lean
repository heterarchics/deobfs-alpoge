import Proofs.analytic_chart_group_action
import Proofs.analytic_section_automorphic
import Proofs.poly_linear_substitution
import Proofs.analytic_path_lifting_transfer
import Proofs.number_theoretic_transfer_2
import Proofs.poly_function_degree
import Proofs.analytic_continuation_action
import Proofs.analytic_periodic_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core support_interval transfer_structure_embedding_tower_proportionality perturbed_point close_to_complement relation_base_case_iff_equality relation_path_successor_decomposition inf_dist_to_finite_set_positive close_pair_from_inf_dist_bound analytic_on_nhd_periodic periodic_integer_shift upper_half_plane_nat_add imaginary_unit_in_upper_half_plane)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)

def all_second_components_in_X {g : main_structure_unitary_approximation_setup} {d e : Type} (S : Set (full_point g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ g.X
theorem second_components_in_X_from_condition {g : main_structure_unitary_approximation_setup} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point g d e)} {Γ : Subgroup (multiplicative_submultiplicative g)}
    (hc : good_set_conditions h S Γ) : all_second_components_in_X S := fun p hp => (hc.mem p hp).2 1 Γ.one_mem
theorem covering_map_on_nonzero_locus_lemma : group_action_analytic_solution.projection_is_covering_map := group_action_analytic_solution.H.analyticity_implies_covering_map group_action_analytic_solution.prove_group_action_analyticity
theorem analytic_section_extension_lemma : group_action_analytic_solution.analytic_lift_along_path := group_action_analytic_solution.H.hypotheses_imply_analytic_extension group_action_analytic_solution.prove_group_action_analyticity covering_map_on_nonzero_locus_lemma
theorem action_is_analytic_on_X {g : main_structure_unitary_approximation_setup} (γ : multiplicative_submultiplicative g) : AnalyticOnNhd ℂ (extend_action γ) g.X := fun v h => ((group_action_analytic_solution.prove_group_action_analyticity g v).2 γ h).1
theorem action_preserves_X_derivation_property_equivalence {g : main_structure_unitary_approximation_setup} (γ : multiplicative_submultiplicative g) {v : upper_triangle_function g} (h : v ∈ g.X) : extend_action γ v ∈ g.X := (((group_action_analytic_solution.prove_group_action_analyticity g v).2 γ h).2.2.2 1).1
theorem action_is_multiplicative_derivation_property_equivalence {g : main_structure_unitary_approximation_setup} (γ δ : multiplicative_submultiplicative g) {v : upper_triangle_function g} (h : v ∈ g.X) : extend_action (γ * δ) v = extend_action γ (extend_action δ v) :=
  (((group_action_analytic_solution.prove_group_action_analyticity g v).2 δ h).2.2.2 γ).2
theorem action_of_identity_is_identity {g : main_structure_unitary_approximation_setup} (v : upper_triangle_function g) : extend_action 1 v = v := (group_action_analytic_solution.prove_group_action_analyticity g v).1
def analytic_continuation_uniqueness_number_theoretic_transfer_3 : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → approximation_structure_probabilistic_independence_bounds g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def jet_patch_extension : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)), good_set_conditions h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → approximation_structure_probabilistic_independence_bounds g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def preserves_trivial_subring : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)) (b o : d → ℂ), good_set_conditions h S Γ → all_second_components_in_X S → IsPreconnected S → (∀ o, eval o D ≠ 0 → weight_exception_sum_bound h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q')
def fiber_chain_relation : Prop := ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (full_point g d e))
  (Γ : Subgroup (multiplicative_submultiplicative g)) (b o : d → ℂ), good_set_conditions h S Γ → all_second_components_in_X S → (weight_ker_subgroup h b o).Finite → (weight_ker_subgroup h b o).Nonempty →
  ∃ σ : ℂ × approximation_structure_probabilistic_independence_bounds g e → ℂ → approximation_structure_probabilistic_independence_bounds g e, let P := weight_ker_subgroup h b o
    let el : ℂ × approximation_structure_probabilistic_independence_bounds g e → bounded_by_iterated g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × approximation_structure_probabilistic_independence_bounds g e → ℂ × approximation_structure_probabilistic_independence_bounds g e → Prop := fun p q => close_to_complement P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ matrix_compatibility_under_map S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ weight_split_data (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, fiber_action_on_point γ p.2) (q.1, fiber_action_on_point γ q.2)) ∧
      ∀ γ ∈ Γ, weight_split_data (el (p.1, fiber_action_on_point γ p.2)) ((el p).map_submodule_by_linear γ)) ∧
    ∀ A p q, JoinedIn (matrix_compatibility_under_map S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_compatibility_under_map S b o A ∧ y ∈ matrix_compatibility_under_map S b o A) p q
def bounded_analytic_extension : Prop := ∃ C : ℕ, ∀ (g : main_structure_unitary_approximation_setup) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)) (b o : d → ℂ) (ρ Y : ℝ), good_set_conditions h S Γ → all_second_components_in_X S → (weight_ker_subgroup h b o).Finite →
  (weight_ker_subgroup h b o).Nonempty → well_separated_set (weight_ker_subgroup h b o) ρ → 1 ≤ Y → ((weight_ker_subgroup h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  finite_covering_number Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : bounded_by_iterated g) (k : ℕ), a.integral_at_top ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | relation_path_of_length weight_split_data k a (a.map_submodule_by_linear γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', relation_path_of_length weight_split_data k a a' ∧ a'.β a'.c = extend_action γ q.1

theorem is_lift_unique : analytic_continuation_uniqueness_number_theoretic_transfer_3 := by
  intro g d e _ _ h S Γ hc Y _ D f β β' hD hf hβ hβ' hm u0 hu0 h0 u hu
  have key := hD.induction₂ (fun x y => β x = β' x ↔ β y = β' y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hu0 hu
  · exact key.1 h0
  by_cases hx0 : β x = β' x
  · obtain ⟨W, hW, hinj⟩ := hc.inj _ (hm x hx).1
    have h1 : ∀ᶠ y in 𝓝[D] x, (f y, β y) ∈ W := ((hf x hx).prodMk (hβ x hx)) hW
    have h2 : ∀ᶠ y in 𝓝[D] x, (f y, β' y) ∈ W := ((hf x hx).prodMk (hβ' x hx)) (by rw [hx0] at hW; exact hW)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y a1 a2 hy
    have := hinj ⟨(hm y hy).1, a1⟩ ⟨(hm y hy).2, a2⟩ rfl
    exact ⟨fun _ => congrArg Prod.snd this, fun _ => hx0⟩
  · have h1 : ∀ᶠ y in 𝓝[D] x, β y - β' y ≠ 0 :=
      ((hβ x hx).sub (hβ' x hx)).eventually_ne (sub_ne_zero.2 hx0)
    filter_upwards [h1] with y hy
    exact ⟨fun a => absurd a hx0, fun a => absurd a (sub_ne_zero.1 hy)⟩

theorem lift : jet_patch_extension := by
  intro g d e _ _ h S Γ hc c R f hR hf kernel_nonzero q hq
  have hI : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, u + I ≠ 0 := by
    intro u hu h0
    have := congrArg Complex.im h0
    have hu' : 0 < u.im := hu
    simp at this
    linarith
  have hφ : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, c + R * ((u - I) / (u + I)) ∈ ball c R := by
    intro u hu
    have hu' : 0 < u.im := hu
    have h1 : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have h2 : ‖u - I‖ / ‖u + I‖ < 1 := (div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1
    nlinarith
  have r_nonneg : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hden : ∀ t ∈ ball c R, (R : ℂ) - (t - c) ≠ 0 := by
    intro t ht h0
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_of_nonneg hR.le] at ht
    exact lt_irrefl _ ht
  have hψ : ∀ t ∈ ball c R, I * ((R + (t - c)) / (R - (t - c))) ∈ bounded_coefficient_condition_bounded_growth_radical := by
    intro t ht
    have hd := hden t ht
    rw [mem_ball, dist_eq_norm] at ht
    generalize t - c = s at ht hd
    have h1 : s.re * s.re + s.im * s.im < R * R := by
      have := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    show 0 < (I * ((R + s) / (R - s))).im
    have h2 : 0 < normSq (R - s) := normSq_pos.2 hd
    rw [I_mul_im, div_re, ← add_div]
    refine div_pos ?_ h2
    simp
    nlinarith
  have hinv : ∀ t ∈ ball c R, c + R * ((I * ((R + (t - c)) / (R - (t - c))) - I) /
      (I * ((R + (t - c)) / (R - (t - c))) + I)) = t := by
    intro t ht
    have hd := hden t ht
    have h2 := hI _ (hψ t ht)
    rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff h2]
    field_simp
    ring
  have h_bounded_growth_3 : I ∈ bounded_coefficient_condition_bounded_growth_radical := by show 0 < I.im; simp
  obtain ⟨β, hβ, beta_ne_zero, analytic_section_result⟩ := analytic_section_extension_lemma g d e h S Γ hc (fun u => f (c + R * ((u - I) / (u + I))))
    (fun u hu => (hf _ (hφ u hu)).comp_of_eq (f := fun u => c + R * ((u - I) / (u + I)))
      (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (hI u hu)))) rfl)
    (fun u hu => kernel_nonzero _ (hφ u hu)) I h_bounded_growth_3 q (by simpa using hq)
  refine ⟨fun t => β (I * ((R + (t - c)) / (R - (t - c)))), fun t ht => ?_, by simpa [r_nonneg] using beta_ne_zero,
    fun t ht => ?_⟩
  · exact (hβ _ (hψ t ht)).comp_of_eq (f := fun t => I * ((R + (t - c)) / (R - (t - c))))
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) (hden t ht))) rfl
  · have := analytic_section_result _ (hψ t ht)
    simp only [hinv t ht] at this
    exact this

theorem analytic_composition_gamma {g : main_structure_unitary_approximation_setup} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : multiplicative_submultiplicative g)
    {σ : E → approximation_structure_probabilistic_independence_bounds g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ g.X) :
    AnalyticAt ℂ (fun y => fiber_action_on_point γ (σ y)) x :=
  ((action_is_analytic_on_X γ _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem local_analytic_section_number_theoretic_transfer {g : main_structure_unitary_approximation_setup} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (full_point g d e)} {Γ : Subgroup (multiplicative_submultiplicative g)} (hc : good_set_conditions h S Γ) (hH : all_second_components_in_X S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => fiber_action_on_point γ (σ x), fun x hx => analytic_composition_gamma γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.u_range_countable γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem move : matrix_quadratic_form_bounds.number_theoretic_transfer.conjugate_symmetry_step := matrix_quadratic_form_bounds.number_theoretic_transfer.path_lifting_implies_joined_transfer_number_theoretic_transfer_2 matrix_quadratic_form_bounds.number_theoretic_transfer.path_lifting_property_number_theoretic_transfer_2 matrix_quadratic_form_bounds.number_theoretic_transfer.holds_number_theoretic_transfer_2

theorem zeta_eval_triple : preserves_trivial_subring := by
  have main_implication_transfer := matrix_quadratic_form_bounds.number_theoretic_transfer.main_implication_chain_number_theoretic_transfer_2 matrix_quadratic_form_bounds.good_uniformization_hypotheses.nonvanishing_set_of_polynomial_is_connected matrix_quadratic_form_bounds.number_theoretic_transfer.discriminant_bound_property_holds_number_theoretic_transfer matrix_quadratic_form_bounds.number_theoretic_transfer.holds_number_theoretic_transfer_3 move
  have nonvanishing_dense := matrix_quadratic_form_bounds.number_theoretic_transfer.nonvanishing_set_preconnected_dense_holds
  have joining_from_preconds := matrix_quadratic_form_bounds.number_theoretic_transfer.joining_from_preconditions_number_theoretic_transfer_2 matrix_quadratic_form_bounds.number_theoretic_transfer.path_lifting_property_number_theoretic_transfer_2 matrix_quadratic_form_bounds.number_theoretic_transfer.discriminant_bound_property_holds_number_theoretic_transfer
  intro g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have matrix_map_subtype : transfer_structure_embedding_tower_proportionality h S := ⟨fun p hp => (hc.mem p hp).1, covering_map_on_nonzero_locus_lemma g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := matrix_map_subtype.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := local_analytic_section_number_theoretic_transfer hc hH (matrix_map_subtype.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let approximation_class_valuation_derivation_core : full_point g d e → approximation_structure_probabilistic_independence_bounds g e → Prop := fun p q_bracket_bound =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (matrix_compatibility_under_map S b (p'.1 - b) Set.univ) (1, p'.2) (0, q_bracket_bound)
  have A1 : ∀ p ∈ S, ∃ q_bracket_bound, approximation_class_valuation_derivation_core p q_bracket_bound := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨q_bracket_bound, reduction_coordinate_height_dichotomy⟩ := joining_from_preconds d _ h S b p.1 r σ matrix_map_subtype hb hr h1 h2
    refine ⟨q_bracket_bound, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually reduction_coordinate_height_dichotomy] with p' a1 a2
    rwa [a1] at a2
  have coeff_map_ideal_image : ∀ p ∈ S, ∀ q_bracket_bound pm_identity, approximation_class_valuation_derivation_core p q_bracket_bound → approximation_class_valuation_derivation_core p pm_identity → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q_bracket_bound) (0, pm_identity) := by
    intro p hp q_bracket_bound pm_identity a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((nonvanishing_dense d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact main_implication_transfer d _ h D S b q_bracket_bound pm_identity matrix_map_subtype hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have prime_coprime_property : ∀ q, (b, q) ∈ S → approximation_class_valuation_derivation_core (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : support_interval, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ q_bracket_bound pm_identity, approximation_class_valuation_derivation_core p q_bracket_bound → approximation_class_valuation_derivation_core p' pm_identity → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q_bracket_bound) (0, pm_identity))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 q_bracket_bound pm_identity a1 a2 => ?_) (fun x y _ _ h1 q_bracket_bound pm_identity a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (prime_coprime_property q hq) (prime_coprime_property q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy q_bracket_bound pm_identity a1 a2
    exact (coeff_map_ideal_image x hx _ _ a1 h0).trans (coeff_map_ideal_image y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem fiber_chain_relation_proof : fiber_chain_relation := by
  intro g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, p.1 ∉ weight_ker_subgroup h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, 0 < infDist p.1 (weight_ker_subgroup h b o) := fun p hp => inf_dist_to_finite_set_positive hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∃ β : ℂ → approximation_structure_probabilistic_independence_bounds g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (weight_ker_subgroup h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (weight_ker_subgroup h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have integrality_conditions_main : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ q, r p q → q ∈ matrix_compatibility_under_map S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.scaled_real_in_ball hP hn)⟩
  have agree : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := integrality_conditions_main p hp q hr
    is_lift_unique g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.scaled_real_in_ball hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have witt_trunc_lift : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).scaled_real_in_ball hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ γ ∈ Γ, (p.1, fiber_action_on_point γ p.2) ∈ matrix_compatibility_under_map S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.u_range_countable γ hγ _ hp.2⟩
  have analytic : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ γ : multiplicative_submultiplicative g,
      AnalyticOnNhd ℂ (fun t => fiber_action_on_point γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    analytic_composition_gamma γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, fiber_action_on_point γ p.2)) (fun t => fiber_action_on_point γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    is_lift_unique g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (analytic p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.u_range_countable γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (fiber_action_on_point γ) (h2 p hp).symm))
  have ok : ∀ p ∈ matrix_compatibility_under_map S b o Set.univ, (el p).integral_at_top := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨close_pair_from_inf_dist_bound hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨witt_trunc_lift p hp q hr,
    ⟨ok p hp, ok q (integrality_conditions_main p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.scaled_real_in_ball hP hn)).trans (congrArg (fiber_action_on_point γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (analytic p hp γ t ht),
      fun t ht => hH _ (hc.u_range_countable γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
  rintro A p q ⟨c, preservation⟩
  have hu : ∀ t, c t ∈ matrix_compatibility_under_map S b o Set.univ := fun t => ⟨trivial, (preservation t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : support_interval =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_compatibility_under_map S b o A ∧ y ∈ matrix_compatibility_under_map S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have abs_le_one_cases : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    abs_le_one_cases.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t bound_iterated k_leq_R_bound card_le_two_pow_T
  have base_result_concludes_main_package := close_pair_from_inf_dist_bound hP hn (hnot _ (hu s)) bound_iterated.le
  have hr : r (c s) (c t) :=
    ⟨base_result_concludes_main_package, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (base_result_concludes_main_package.scaled_real_in_ball hP hn), card_le_two_pow_T⟩ ⟨(hu t).2, k_leq_R_bound⟩ rfl)⟩
  exact ⟨.single ⟨hr, preservation s, preservation t⟩, .single ⟨witt_trunc_lift _ (hu s) _ hr, preservation t, preservation s⟩⟩

theorem identity_is_identity_analytic_sections {g : main_structure_unitary_approximation_setup} {e : Type} {q : approximation_structure_probabilistic_independence_bounds g e} : fiber_action_on_point 1 q = q := by
  rw [fiber_action_on_point, action_of_identity_is_identity]
theorem group_action_mul_smul {g : main_structure_unitary_approximation_setup} {e : Type} {q : approximation_structure_probabilistic_independence_bounds g e} (hq : q.1 ∈ g.X) (γ δ : multiplicative_submultiplicative g) :
    fiber_action_on_point (γ * δ) q = fiber_action_on_point γ (fiber_action_on_point δ q) := by
  rw [fiber_action_on_point, fiber_action_on_point, fiber_action_on_point, action_is_multiplicative_derivation_property_equivalence γ δ hq]

@[reducible] def mul_action_instance_number_theoretic_transfer {g : main_structure_unitary_approximation_setup} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (full_point g d e)} {Γ : Subgroup (multiplicative_submultiplicative g)} (hc : good_set_conditions h S Γ) (hH : all_second_components_in_X S) (b o : d → ℂ) :
    MulAction Γ (matrix_compatibility_under_map S b o Set.univ) where
  smul γ x := ⟨(x.1.1, fiber_action_on_point γ.1 x.1.2), trivial, hc.u_range_countable γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, fiber_action_on_point 1 x.1.2) = x.1 by rw [identity_is_identity_analytic_sections])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, fiber_action_on_point (γ.1 * δ.1) x.1.2) = (x.1.1, fiber_action_on_point γ.1 (fiber_action_on_point δ.1 x.1.2)) by
    rw [group_action_mul_smul (q := x.1.2) (hH _ x.2.2)])

theorem nonexpansive : bounded_analytic_extension := by
  classical
  obtain ⟨C, two⟩ := matrix_quadratic_form_bounds.number_theoretic_transfer.complex_traversal_chain_holds matrix_quadratic_form_bounds.number_theoretic_transfer.relation_power_axioms_holds matrix_quadratic_form_bounds.number_theoretic_transfer.finite_set_linear_traversal_holds
  have submatrix_2 := matrix_quadratic_form_bounds.number_theoretic_transfer.main_result_95 matrix_quadratic_form_bounds.number_theoretic_transfer.relation_power_axioms_holds
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_sep hρ h_stability ⟨q₀, hq₀⟩ hj => ?_⟩
  have matrix_map_subtype : transfer_structure_embedding_tower_proportionality h S := ⟨fun p hp => (hc.mem p hp).1, covering_map_on_nonzero_locus_lemma g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := fiber_chain_relation_proof g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ matrix_compatibility_under_map S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [matrix_compatibility_under_map]
  let act := mul_action_instance_number_theoretic_transfer hc hH b o
  let el : matrix_compatibility_under_map S b o Set.univ → bounded_by_iterated g := fun p => ⟨p.1.1, infDist p.1.1 (weight_ker_subgroup h b o), fun t => (σ p.1 t).1⟩
  let r : matrix_compatibility_under_map S b o Set.univ → matrix_compatibility_under_map S b o Set.univ → Prop := fun p q =>
    close_to_complement (weight_ker_subgroup h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : matrix_compatibility_under_map S b o Set.univ) s, relation_path_of_length (close_to_complement (weight_ker_subgroup h b o)) k x.1.1 s →
      ∃ y : matrix_compatibility_under_map S b o Set.univ, y.1.1 = s ∧ relation_path_of_length r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, relation_base_case_iff_equality.1 hs, relation_base_case_iff_equality.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := relation_path_successor_decomposition.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.scaled_real_in_ball hP hn)⟩, rfl, relation_path_successor_decomposition.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, analytic_approx_3, -, implies_chain_step⟩ := h_stability b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (matrix_compatibility_under_map S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : matrix_compatibility_under_map S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) analytic_approx_3, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : matrix_compatibility_under_map S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := submatrix_2 Γ (matrix_compatibility_under_map S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ perturbed_point (weight_ker_subgroup h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_sep hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' matrix_map_subtype hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := implies_chain_step q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨h_main_conjunction, G2⟩ := key
  have adj : ∀ x y, r x y → weight_split_data (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, relation_path_of_length r k f₀ (γ • x) → relation_path_of_length weight_split_data (k + 1) (el f₀) ((el x).map_submodule_by_linear γ.1) :=
    fun k γ x a => relation_path_successor_decomposition.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (h_main_conjunction.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : approximation_structure_probabilistic_independence_bounds g e => extend_action γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

theorem main_analytic_bound_statement_derivation_property_equivalence : main_analytic_bound_statement_group_action_analytic_chart_data := nonexpansive.imp fun _ H g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds =>
  H g d e h S Γ b o ρ Y hc (second_components_in_X_from_condition hc) a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds (zeta_eval_triple g d e h Δ S Γ b o hc (second_components_in_X_from_condition hc) hS h1 h2)

variable {g : main_structure_unitary_approximation_setup}
theorem teichmuller_map_mul {e : Type} (γ δ : multiplicative_submultiplicative g) (q : approximation_structure_probabilistic_independence_bounds g e) (hq : q.1 ∈ g.X) : fiber_action_on_point (γ * δ) q = fiber_action_on_point γ (fiber_action_on_point δ q) := group_action_mul_smul hq γ δ
theorem group_action_inverse_number_theoretic_transfer {e : Type} (γ : multiplicative_submultiplicative g) (q : approximation_structure_probabilistic_independence_bounds g e) (hq : q.1 ∈ g.X) : fiber_action_on_point γ⁻¹ (fiber_action_on_point γ q) = q := by
  rw [← teichmuller_map_mul _ _ _ hq, inv_mul_cancel, identity_is_identity_analytic_sections]
theorem analytic_fst_projection {e : Type} [Fintype e] {β : ℂ → approximation_structure_probabilistic_independence_bounds g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem commutator_x : real_span_of_B := by
  classical
  intro g d e _ _ h S Γ X r y hS hO kernel_nonzero
  have hH := second_components_in_X_from_condition hS
  have hact : ∀ β, analytic_section_into_set S r y β → ∀ γ ∈ Γ, analytic_section_into_set S r y fun u => fiber_action_on_point γ (β u) := fun β hβ γ hγ =>
    ⟨((action_is_analytic_on_X γ).comp (analytic_fst_projection hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.u_range_countable γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', analytic_section_into_set S r y β → analytic_section_into_set S r y β' → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β u = β' u → Set.EqOn β β' bounded_coefficient_condition_bounded_growth_radical :=
    fun β β' h1 h2 => is_lift_unique g _ e h S Γ hS ℂ bounded_coefficient_condition_bounded_growth_radical (zero_t r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analytic_on_nhd_periodic r y bounded_coefficient_condition_bounded_growth_radical).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I imaginary_unit_in_upper_half_plane e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analytic_section_extension_lemma g _ e h S Γ hS _ (analytic_on_nhd_periodic r y bounded_coefficient_condition_bounded_growth_radical) kernel_nonzero u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, cubic_diophantine_bound_for_helper_fn⟩ := hO (zero_t r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, fiber_action_on_point γ (β (I + j)) ∈ T := fun j =>
    cubic_diophantine_bound_for_helper_fn _ (by rw [← periodic_integer_shift r y I j]; exact hβ.2 _ (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, fiber_action_on_point (γ j) (β (I + j)) = fiber_action_on_point (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = fiber_action_on_point ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => upper_half_plane_nat_add u hu m,
      fun u hu => by rw [← periodic_integer_shift r y u m]; exact hβ.2 _ (upper_half_plane_nat_add u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane j) ?_
    rw [teichmuller_map_mul _ _ _ (hH _ (hβ.2 _ (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane j))), e0, group_action_inverse_number_theoretic_transfer _ _ (hH _ (hβ.2 _ (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → fiber_action_on_point (γ j) (β (I + j)) = fiber_action_on_point (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = fiber_action_on_point T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => fiber_action_on_point (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
