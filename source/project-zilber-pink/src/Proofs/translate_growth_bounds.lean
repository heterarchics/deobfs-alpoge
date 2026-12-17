import Proofs.ultrafilter_summable_growth
import Proofs.inverse_branch_analyticity
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.B
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds (ex)
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition structural_axioms arc_relation_property)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V gamma_decomposition_galois_analytic_approximation)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (poly_eval_comp mono e2_is_unit hom_composition_action e2_at_zero_is_one)
variable {D : data_bundle_almost_complex_lattice_automorphic}

def nat_le_mul_bound (g : sq_matrix D.n ℂ) (C : ℝ) (c : ℕ) : Prop := ∀ y ∈ D.X,
  (∀ γ, preserves_structure D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
    (∀ φ ∈ s, ∃ γ, preserves_structure D.L D.y₀ γ ∧ (φ = fun x => D.twisted_determinant (g * integer_cast_bound_at_level D γ) x.1) ∧ ‖D.twisted_determinant (g * integer_cast_bound_at_level D γ) y‖ ≤ T) →
      (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
abbrev separating_model_data (M : ℕ) (g : sq_matrix D.n ℂ) : Type := {φ : D.X → ℂ // ∃ γ ∈ D.tag_of M, φ = fun x => D.twisted_determinant (g * integer_cast_bound_at_level D γ) x.1}
theorem mul_bound_bounded_arithmetic_instances_2 (γ δ : gl_int D.n) : integer_cast_bound_at_level D (γ * δ) = integer_cast_bound_at_level D γ * integer_cast_bound_at_level D δ := automorphic_forms_lie_algebra.B.gl_int_to_matrix_R_mul γ δ
theorem one_translate_growth_bounds : integer_cast_bound_at_level D 1 = 1 := automorphic_forms_lie_algebra.B.gl_int_to_matrix_R_one

theorem final_property (cn : image_density_property) (lv : F.theta_abelian_variety_heights) (submatrix_2 : domain_structural_conditions) (M : ℕ) {g : sq_matrix D.n ℂ} {C : ℝ} {c : ℕ} (h : nat_le_mul_bound g C c) :
    ∃ (ι : Type) (G : ι → sq_matrix D.n ℂ) (i₁ : ι), (∀ y ∈ D.X, D.twisted_determinant (G i₁) y = D.twisted_determinant g y ∧ ∀ i, D.twisted_determinant (G i) y ≠ 0) ∧
      ∀ k, 2 * c + 2 ≤ k → D.symplectic_change_of_basis M k (fun y => ∑' i, 1 / D.twisted_determinant (G i) y ^ k) ∧
        ∀ y ∈ D.X, Summable fun i => ‖1 / D.twisted_determinant (G i) y ^ k‖ := by
  choose γ hγ eγ using fun φ : separating_model_data M g => φ.2
  have ia := fun δ (h : δ ∈ D.tag_of M) => (((lv D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (gamma_decomposition_galois_analytic_approximation (ia δ h)).1 y hy _ ((gamma_decomposition_galois_analytic_approximation (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((gamma_decomposition_galois_analytic_approximation (ia δ h)).2.2 y hy).1
  refine ⟨_, fun i => g * integer_cast_bound_at_level D (γ i), ⟨_, 1, one_mem _, rfl⟩, fun y hy => ⟨?_, fun i e => ?_⟩, fun k hk => ?_⟩
  · refine (ev _ y hy).trans ?_
    show D.twisted_determinant (g * integer_cast_bound_at_level D 1) y = _
    rw [one_translate_growth_bounds, mul_one]
  · have := (h y hy).1 _ (ia _ (hγ i))
    rw [show D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) y = 0 from e, norm_zero, mul_zero] at this
    exact absurd this (by norm_num)
  obtain ⟨s1, s2⟩ := submatrix_2 D _ (fun i => g * integer_cast_bound_at_level D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1
    one_pos).elim fun _ h => (h y rfl).1⟩
  obtain ⟨r, int_to_real_add_hom⟩ : ∃ r : ∀ δ ∈ D.tag_of M, separating_model_data M g → separating_model_data M g, ∀ δ h i, ∀ x ∈ D.X,
      D.twisted_determinant (g * integer_cast_bound_at_level D (γ (r δ h i))) x = D.twisted_determinant (g * integer_cast_bound_at_level D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, int_to_real_add_hom _ _ _ _ x.2, mul_bound_bounded_arithmetic_instances_2, ← mul_assoc, (co δ' h' _ x.2).2.1, int_to_real_add_hom _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← mul_bound_bounded_arithmetic_instances_2, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) (multiplicative_action_instance δ y) ^ k = D.twisted_determinant (integer_cast_bound_at_level D δ) y ^ k * ∑' i, 1 / D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.twisted_determinant (g * integer_cast_bound_at_level D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, int_to_real_add_hom _ _ _ _ hy, mul_bound_bounded_arithmetic_instances_2, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

theorem val (property_N : structural_axioms) (cn : image_density_property) (lv : F.theta_abelian_variety_heights) (submatrix_2 : domain_structural_conditions) (M : ℕ) {g : sq_matrix D.n ℂ} {C : ℝ} {c : ℕ} (h : nat_le_mul_bound g C c)
    (a : D.cone_data_approximation_admissibility) (hg : ∀ z, D.filter_add_step D.y₀ * g * D.e2 (a.cone_vector z) = D.filter_add_step D.y₀ * g) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) :
    ∃ k f l, 0 < k ∧ D.symplectic_change_of_basis M k f ∧ l ≠ 0 ∧ ∀ y : ℝ → vec_2 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.structure_morphism_data (a.cone_vector fun _ => I * t) x (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.twisted_determinant (D.e2 (a.cone_vector fun _ => I * t)) x ^ k) atTop (𝓝 l) := by
  obtain ⟨ι, G, i₁, h1, h2⟩ := final_property cn lv submatrix_2 M h
  choose p hp using fun i => poly_eval_comp a (G i) 1 x
  have hp : ∀ i ζ, (p i).eval ζ = D.twisted_determinant (G i * D.e2 (a.cone_vector fun _ => ζ)) x := fun i ζ => (hp i ζ).trans (by
    rw [show (ζ • 1 : Fin a.m → ℂ) = fun _ => ζ from funext fun _ => mul_one ζ])
  choose l hl using fun i => ultralimit (p i)
  have co := fun z y t => (cn D).1 _ (e2_is_unit property_N a z) x hx y t
  have ne : ∀ i (ζ : ℂ), 0 ≤ ζ.im → (p i).eval ζ ≠ 0 := fun i ζ hζ => by
    obtain ⟨y, t⟩ := a.pos (fun _ => ζ) (fun _ => hζ) x hx
    rw [hp, (co _ y t).2.1]
    exact mul_ne_zero ((h1 y t.1).2 i) (co _ y t).1
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ t : ℝ, 0 ≤ t → ∀ i, ‖((p i).eval (I * t))⁻¹‖ ≤ ‖D.twisted_determinant (G i) x‖⁻¹ := fun t ht i => by
    have := mono ((p i).comp (Polynomial.X * Polynomial.C (t : ℂ))) fun ζ hζ => by
      rw [Polynomial.eval_comp]
      exact ne i _ (by simpa using mul_nonneg ht hζ)
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, zero_mul] at this
    rw [hp i 0, show (a.cone_vector fun _ => 0) = 0 by simp [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector], e2_at_zero_is_one, mul_one] at this
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 ((h1 x hx).2 i)) this
  have nm : ∀ k i, ‖D.twisted_determinant (G i) x‖⁻¹ ^ k = ‖1 / D.twisted_determinant (G i) x ^ k‖ := fun k i => by
    rw [one_div, norm_inv, norm_pow, inv_pow]
  have l1 : l i₁ ≠ 0 := by
    rw [tendsto_nhds_unique (hl i₁) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      congrArg Inv.inv (show D.twisted_determinant g x = _ from ?_)))]
    · exact inv_ne_zero ((h1 x hx).1 ▸ (h1 x hx).2 i₁)
    · obtain ⟨y, t⟩ := a.pos (fun _ => I * t) (fun _ => by simpa using ht) x hx
      rw [hp, (co _ y t).2.1, (h1 y t.1).1, ← (co _ y t).2.1, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, ← mul_assoc (D.filter_add_step D.y₀), hg]
  obtain ⟨m, hm⟩ := nat_poly_bound_growth_bound_predicates l (2 * c + 2) (Summable.of_nonneg_of_le (fun _ => by positivity) (fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto (hl i).norm ((eventually_ge_atTop 0).mono fun t ht => extract_witness_from_existential_bounded_field_degree_framework t ht i))
      _).trans_eq (nm _ i)) ((h2 _ le_rfl).2 x hx)) l1
  obtain ⟨f1, f2⟩ := h2 (2 * c + 2 + m) (Nat.le_add_right _ _)
  refine ⟨_, _, _, by omega, f1, hm, fun y hy => (tendsto_tsum_of_dominated_convergence (f2 x hx)
    (fun i => (hl i).pow _) ((eventually_ge_atTop 0).mono fun t ht i => ?_)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => ?_)⟩
  · rw [norm_pow, ← nm]
    exact pow_le_pow_left₀ (norm_nonneg _) (extract_witness_from_existential_bounded_field_degree_framework t ht i) _
  · refine Eq.trans (tsum_congr fun i => ?_) tsum_div_const
    rw [hp, (co _ _ (hy t ht)).2.1, inv_pow, mul_pow, div_div, one_div]

theorem frobenius_lift_existence_and_uniqueness (M : ℕ) (z : ℂ) : ‖ex (z / (2 * M))‖ = Real.exp (-(Real.pi / M * z.im)) := by
  rw [ex, norm_exp, show 2 * (Real.pi : ℂ) * I * (z / (2 * M)) = ((Real.pi / M : ℝ) : ℂ) * (I * z) by push_cast; ring,
    re_ofReal_mul]
  simp

theorem Z_satisfies_relation (ch : arc_relation_property) (property_N : structural_axioms) (cn : image_density_property) (block_embed : assignment_family) {M : ℕ} (M0 : 0 < M) (a : D.cone_data_approximation_admissibility) {x₀ : vec_2 D.n ℝ}
    (hx : x₀ ∈ D.X) {k f} {l : ℂ} (hf : D.symplectic_change_of_basis M k f) (p_adic_prime_nonzero : l ≠ 0)
    (h : ∀ y : ℝ → vec_2 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.structure_morphism_data (a.cone_vector fun _ => I * t) x₀ (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.twisted_determinant (D.e2 (a.cone_vector fun _ => I * t)) x₀ ^ k) atTop (𝓝 l)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, R ≤ (z j).im) → D.structure_morphism_data (a.cone_vector z) x y →
      ‖l‖ / 2 * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ^ k ≤ ‖f y‖ := by
  obtain ⟨η, eta_pos, O, one_le_I_one, one_le_two_pow_nat, -, H⟩ := block_embed D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  obtain ⟨Θ, analytic, e, -⟩ := H k f hf
  have positive_definite_preserved_by : D.co D.y₀ x₀ ∈ O := one_le_two_pow_nat ⟨_, rfl, rfl⟩
  have matrix_entry_bound_conjTranspose := (analytic (0, D.co D.y₀ x₀) ⟨mem_ball_self (Real.exp_pos _), positive_definite_preserved_by⟩).continuousAt
  have pM : 0 < Real.pi / M := div_pos Real.pi_pos (Nat.cast_pos.2 M0)
  have cartan_element_bracket_action : Tendsto (fun t : ℝ => Real.exp (-(Real.pi / M * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pM)
  choose! y hy using fun (t : ℝ) (ht : 0 ≤ t) => a.pos (fun _ => I * t) (fun _ => by simpa using ht) x₀ hx
  have v : Θ (0, D.co D.y₀ x₀) = l := by
    refine tendsto_nhds_unique ((matrix_entry_bound_conjTranspose.tendsto.comp ((tendsto_pi_nhds.2 fun _ => ?_ :
      Tendsto (fun (t : ℝ) (_ : Fin a.m) => ex (I * t / (2 * M))) atTop (𝓝 0)).prodMk_nhds tendsto_const_nhds)).congr'
        ((eventually_ge_atTop 0).mono fun t ht => ?_)) (h y hy)
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (cartan_element_bracket_action.congr fun t => by rw [frobenius_lift_existence_and_uniqueness]; simp)
    · exact eq_div_of_mul_eq (pow_ne_zero _ ((cn D).1 _ (e2_is_unit property_N a _) x₀ hx _ (hy t ht)).1)
        (e x₀ hx positive_definite_preserved_by (fun _ => I * t) _ (fun _ => by simpa using (neg_lt_zero.2 eta_pos).trans_le ht) (hy t ht))
  have := matrix_entry_bound_conjTranspose.norm.eventually (lt_mem_nhds (show ‖l‖ / 2 < ‖Θ (0, D.co D.y₀ x₀)‖ from v ▸ half_lt_self (norm_pos_iff.2 (v ▸ p_adic_prime_nonzero))))
  rw [nhds_prod_eq] at this
  obtain ⟨A, hA, B, hB, AB⟩ := eventually_prod_iff.1 this
  obtain ⟨r, height_zero_real, hr⟩ := Metric.eventually_nhds_iff.1 hA
  obtain ⟨R, pair_relation_def, hR⟩ := ((eventually_ge_atTop 0).and (cartan_element_bracket_action.eventually (gt_mem_nhds height_zero_real))).exists
  refine ⟨R, pair_relation_def, ?_⟩
  filter_upwards [(((ch D).1 _ zero_mem_V).1 x₀ hx).eventually (hB.and (one_le_I_one.mem_nhds positive_definite_preserved_by)), self_mem_nhdsWithin] with x b hX z y hz t
  rw [← e x hX b.2 z y (fun j => (neg_lt_zero.2 eta_pos).trans_le (pair_relation_def.trans (hz j))) t, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (AB (hr ?_) b.1).le (by positivity)
  rw [dist_zero_right, pi_norm_lt_iff height_zero_real]
  exact fun j => (frobenius_lift_existence_and_uniqueness M _).trans_lt
    ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hz j) pM.le))).trans_lt hR)

theorem comp (property_N : structural_axioms) (a : D.cone_data_approximation_admissibility) {z z' : Fin a.m → ℂ} {x x' y} (hx : x ∈ D.X) (t : D.structure_morphism_data (a.cone_vector z') x x') :
    D.structure_morphism_data (a.cone_vector z) x' y ↔ D.structure_morphism_data (a.cone_vector (z + z')) x y := by
  have := hom_composition_action property_N hx (e2_is_unit property_N a z') t (y' := y) (e2_is_unit property_N a z)
  rwa [← (property_N D).2.1] at this

def shift (hc : IsClosed D.X) (property_N : structural_axioms) (a : D.cone_data_approximation_admissibility) {R : ℝ} (pair_relation_def : 0 ≤ R) {K : Set (vec_2 D.n ℝ)} (hK : IsCompact K)
    (s : K ⊆ a.K) : D.cone_data_approximation_admissibility where
  m := a.m
  N := a.N
  K := {y | ∃ x ∈ K, D.structure_morphism_data (a.cone_vector fun _ => I * R) x y}
  annihilator_is_zero := ⟨by
    obtain ⟨B, hB⟩ := a.extract_witness_from_existential_bounded_field_degree_framework
    have c1 : Continuous (unit_conjugate : vec_2 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
    have c2 : Continuous D.embed_right_real := (automorphic_forms_lie_algebra.B.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).continuous_of_finiteDimensional.comp c1
    have abs_le_one_cases : Continuous D.filter_add_step := (((c2.const_smul I).add (c2.pow 2)).const_smul (2 : ℂ)⁻¹).neg.congr fun _ => rfl
    have main_result_step_three : Continuous fun p : vec_2 D.n ℝ × vec_2 D.n ℝ => unit_conjugate p.2 - D.e2 (a.cone_vector fun _ => I * R) *ᵥ unit_conjugate p.1 :=
      (c1.comp continuous_snd).sub (continuous_const.matrix_mulVec (c1.comp continuous_fst))
    have := ((hK.prod (isCompact_closedBall (-∑ j, (R / 2) • fun i => (a.N j i : ℝ)) B)).inter_right
      ((hc.preimage continuous_snd).inter (isClosed_eq ((abs_le_one_cases.comp continuous_snd).matrix_mulVec main_result_step_three) main_result_step_three))).image
        continuous_snd
    refine (congrArg IsCompact (Set.ext fun y => ⟨?_, ?_⟩)).mp this
    · rintro ⟨p, ⟨m, t⟩, rfl⟩
      exact ⟨p.1, m.1, t⟩
    · rintro ⟨x, hx, t⟩
      refine ⟨(x, y), ⟨⟨hx, ?_⟩, t⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact hB (fun _ => R) (fun _ => pair_relation_def) x (s hx) y t, fun _ ⟨_, _, t⟩ => t.1⟩
  ind := a.ind
  mapped_G_satisfies_condition := a.mapped_G_satisfies_condition
  pos := a.pos
  extract_witness_from_existential_bounded_field_degree_framework := by
    obtain ⟨B, hB⟩ := a.extract_witness_from_existential_bounded_field_degree_framework
    refine ⟨B + ‖∑ j, (R / 2) • fun i => (a.N j i : ℝ)‖, fun t ht x' ⟨x, hx, t1⟩ y t2 => ?_⟩
    have sum_bounded_by_next_growth := (comp property_N a (z := fun j => I * t j) (a.annihilator_is_zero.2 (s hx)) t1).1 t2
    rw [show ((fun j => I * t j) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * (t j + R : ℝ) from funext fun j => by
      simp [mul_add]] at sum_bounded_by_next_growth
    refine le_trans (le_of_eq_of_le (congrArg _ ?_) (norm_sub_le _ _)) (add_le_add
      (hB (fun j => t j + R) (fun j => add_nonneg (ht j) pair_relation_def) x (s hx) y sum_bounded_by_next_growth) le_rfl)
    simp only [add_div, add_smul, Finset.sum_add_distrib]
    abel

theorem conclusion_from_hypotheses_matrix_norm_approximation (hc : Lie.main_structural_properties) (ch : arc_relation_property) (property_N : structural_axioms) (lv : F.theta_abelian_variety_heights) (cn : image_density_property) (h_algebra_closure_prop : algebra_closure_property) (submatrix_2 : domain_structural_conditions) (block_embed : assignment_family) (sq : ultrafilter_limit_existence)
    (slice_decomposition_from_composition : slice_decomposition_height_growth_analytic) (x_eps_minus_p_factors : eigenform_growth_bound_property) : existence_of_spanning_family_with_growth_bound := by
  intro D M P c U y₁ M0 c0 hU
  refine (local_existence_power {y | y ∈ D.shifted_set U y₁ ∧ D.approximable_by_witness P c y} {a : D.cone_data_approximation_admissibility | a.K ⊆ D.shifted_set U y₁ ∧ (∀ j, cast_vec_int_to_rat (a.N j) ∈ U) ∧
    ∃ k f, 0 < k ∧ D.symplectic_change_of_basis M k f ∧ main_arithmetic_geometry_results a k f} data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.set fun 𝒰 hS => ?_).imp fun 𝒞 h =>
      ⟨h.2.1, fun y a b => h.2.2 y ⟨a, b⟩, h.1⟩
  obtain ⟨a, b, x₀, h, pb, hN, k_le_pred_submodule, img_of_X, -, ev⟩ := sq D P c U y₁ 𝒰 c0 hU hS
  obtain ⟨g, C, c', g1, g2⟩ := x_eps_minus_p_factors D b x₀ h pb
  have hx := pb.mem.1
  choose ρ hρ using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((pb.top _).1 (hN j).2)
  obtain ⟨k, f, l, kappa_injective, hf, p_adic_prime_nonzero, drop_prefix_x⟩ := val property_N cn lv submatrix_2 M g2 a (fun z => by
    refine (congrArg (D.filter_add_step D.y₀ * g * D.e2 ·) (funext fun q => ?_)).trans (g1 fun i => ∑ j, z j * ρ j i)
    have : ∀ j, (a.N j q : ℂ) = ∑ i, ρ j i * (b.N i q : ℂ) := fun j => by
      simpa [int_to_rat_coe, cast_vec_int_to_rat] using congrArg ofReal (congrFun (hρ j) q).symm
    simp only [data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.cone_vector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm) hx
  obtain ⟨R, pair_relation_def, fiber_norm_scaling⟩ := Z_satisfies_relation ch property_N cn block_embed M0 a hx hf p_adic_prime_nonzero drop_prefix_x
  have up := fun x hx => a.pos (fun _ => I * R) (fun _ => by simpa using pair_relation_def) x hx
  have co := fun x hx y t => (cn D).1 _ (e2_is_unit property_N a fun _ => I * R) x hx y t
  have ring_int_embedding : 0 < ‖D.twisted_determinant (D.e2 (a.cone_vector fun _ => I * R)) x₀‖ := (up x₀ hx).elim fun y t => norm_pos_iff.2 (co _ hx y t).1
  have matrix_conjugate : ContinuousOn (D.twisted_determinant (D.e2 (a.cone_vector fun _ => I * R))) D.X := by
    obtain ⟨φ, p1, p2⟩ := ((h_algebra_closure_prop D).2.1 (D.e2 (a.cone_vector fun _ => I * R))).1
    exact (p1.continuousOn.comp ((ch D).1 _ zero_mem_V).1 (Set.mapsTo_image _ _)).congr p2
  obtain ⟨r, height_zero_real, hr⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall D.X).mem_iff.1
    (fiber_norm_scaling.and ((matrix_conjugate x₀ hx).norm.eventually (lt_mem_nhds (half_lt_self ring_int_embedding))))
  obtain ⟨-, -, -, -, ws, -⟩ := slice_decomposition_from_composition D a U y₁ hU fun j => (hN j).1
  refine ⟨shift (hc _ _ _ D.mem).2.2.2.1 property_N a pair_relation_def (a.annihilator_is_zero.1.inter_left (isClosed_closedBall (x := x₀) (ε := r)))
    Set.inter_subset_right, ⟨fun y ⟨x, m, t⟩ => ws _ x y (k_le_pred_submodule m.2) t, fun j => (hN j).1, k, f, kappa_injective, hf, _,
      mul_pos (half_pos (norm_pos_iff.2 p_adic_prime_nonzero)) (pow_pos (half_pos ring_int_embedding) k), fun x' ⟨x, m, t⟩ (z : Fin a.m → ℂ) y
        (hz : ∀ j : Fin a.m, 0 ≤ (z j).im) (t' : D.structure_morphism_data (a.cone_vector z) x' y) => (?_ : _ * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x'‖ ^ k ≤ _)⟩,
    mem_of_superset (ev R _ (closedBall_mem_nhds x₀ height_zero_real)) fun y ⟨x, m, t, ht, tr⟩ => ?_⟩
  · have hX := a.annihilator_is_zero.2 m.2
    obtain ⟨n1, shift_two⟩ := hr ⟨m.1, hX⟩
    refine le_trans ?_ (n1 _ y (fun j => by simpa using hz j) ((comp property_N a (z := z) hX t).1 t'))
    rw [(property_N D).2.1 a z fun _ => I * R, (co x hX x' t).2.1 (D.e2 (a.cone_vector z)), norm_mul, mul_pow, mul_assoc, mul_comm (_ ^ k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos ring_int_embedding).le shift_two.le k)
      (pow_nonneg (norm_nonneg _) k)) (half_pos (norm_pos_iff.2 p_adic_prime_nonzero)).le
  · obtain ⟨x', t'⟩ := up x (a.annihilator_is_zero.2 m.2)
    refine ⟨fun j => t j - R, fun j => sub_nonneg.2 (ht j), x', ⟨x, m, t'⟩,
      (comp property_N a (z := fun j => I * (t j - R : ℝ)) (a.annihilator_is_zero.2 m.2) t').2 ?_⟩
    rwa [show ((fun j => I * (t j - R : ℝ)) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * t j from funext fun j => by
      simp [mul_sub]]

theorem sq_implies (sq : ultrafilter_limit_existence) : def_finite_stratification := fun D P c c0 =>
  (local_existence_power {y | D.approximable_by_witness P c y} Set.univ data_bundle_almost_complex_lattice_automorphic.cone_data_approximation_admissibility.set fun 𝒰 hS => by
    obtain ⟨a, -, x₀, -, -, -, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0 ⟨zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
      (mem_of_superset hS fun y h => ⟨⟨h.1, L.mem_real_span_top⟩, h⟩)
    exact ⟨a, trivial, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩).imp
      fun _ h => h.2

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.B
