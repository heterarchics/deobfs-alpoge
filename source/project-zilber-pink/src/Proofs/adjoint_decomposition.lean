import Proofs.ultrafilter_limit_existence
import Proofs.adjoint_weight_filtration

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
def base_change_data (𝔮 : Submodule ℝ G) (w : G) : Prop := w ∈ 𝔮 ∧ (∀ z ∈ 𝔮, ad_invariant_submodule_filtration_weight_decomposition z (ev w 2)) ∧
  ∀ v, (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0
omit [TopologicalSpace G] [FiniteDimensional ℝ G] in
theorem ad_polynomial_vanishes {w : G} (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) (v : G) :
    (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0 :=
  f (LinearMap.ker _) (fun c x a b => by
    simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, lie_smul, lie_sub, lie_add, b]
    linear_combination (norm := module) a • x) trivial
namespace structure_ambient_group_axioms
variable (M : structure_ambient_group_axioms κ θ ex X p T)
include M
variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, ad_invariant_submodule_filtration_weight_decomposition u S) (top_divides_y0 : ad_invariant_submodule_filtration_weight_decomposition z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * quasi_parallelogram_law κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ quasi_parallelogram_law κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → quasi_parallelogram_law κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → quasi_parallelogram_law κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub top_divides_y0 red

variable [T2Space G]
theorem main' {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : triangular_group_structure ρ φ₁) (fin24_to_fin4_integer_table : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      principal_element_conditions (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∃ a, base_change_data (analytic_continuation_data bs a 0) w ∧ ∀ k, auxiliary_structure_analytic_functions_and_graded_rings ρ (U k) ∧ ∃ w', U k = ev w' 2 ∧ base_change_data (analytic_continuation_data bs a 0) w') ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ eigenvalue_bound_set κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ eigenvalue_bound_set κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ quasi_parallelogram_law κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, tail_span, product_sum_eval, subalgebra_of_integral_elements⟩ := M.sq_implies bs 𝒰 c0 h0 sub top_divides_y0 red
  have P := M.theorem_combining_ld_tb x₀ m0
  obtain ⟨r, e, b, perm_cond_apply, O, E, analytic, hb, e0, id⟩ := M.param_matrix R F D (fun b φ v m => filtered_submodule_membership_filtration_weight_decomposition.2 fun i n =>
    filtered_submodule_membership_filtration_weight_decomposition.1 m i fun k => n (fin24_to_fin4_integer_table φ v i k)) m0
  obtain ⟨l1, choice_q_H_pi_bound⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (product_sum_eval.mono fun _ => And.left)
  have C_times_plus_T_pow := subalgebra_of_integral_elements x₀ m0 z0 r b e analytic (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have three_way_shifted_sum := fun k => O.three_way_shifted_sum P E (σ k)
  have monomial_to_poly : Monotone fun k => ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have S_maps_basis_into_U : ∀ k i, e i ∈ ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [J_mem_ev_J, O.bracket_with_basis_element, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨J_mem_ev_J.2 (three_way_shifted_sum k).top, sum_mem fun i _ => C_times_plus_T_pow i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  have ok : ∀ k, base_change_data (analytic_continuation_data bs a 0) (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) := fun k => ⟨sum_mem fun i _ => smul_mem _ _
    (add_neg_cancel (b i) ▸ F.commutator_x _ _ _ (hb i).2.2.1 _ (hb i).2.2.2), (id k).1, ad_polynomial_vanishes fun _ => E.step_2a5_reduction _⟩
  obtain ⟨B, hB⟩ := M.lift_preserves_property_probabilistic_independence_bounds m0 (three_way_shifted_sum r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, three_way_shifted_sum r, fun P => E.step_2a5_reduction _, monomial_to_poly, ?_, rfl, ⟨a, ok r, fun k => ⟨(id k).2, _, rfl, ok k⟩⟩, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      cone_zero_locally_from_positive P two_pos ((three_way_shifted_sum (k + 1)).lift_mul_invariance P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [J_mem_ev_J, period_domain_seminorm_axiom_bundle.shifted_set, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, S_maps_basis_into_U] at n
    exact n.false
  · simpa [t0.ne'] using cone_nonneg_combination_closed (N := fun _ : Unit => t • N) (fun _ => (three_way_shifted_sum (k + 1)).up P (three_way_shifted_sum r) (monomial_to_poly h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, sum_bounded_by_next_growth⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ analytic_continuation_data bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ analytic_continuation_data bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := ((lim.eventually ((M.lt _ fun y h => Iwasawa_decomposition (M.theorem_combining_ld_tb y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨a_le_t_minus_invR_times_J_with_Q, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have submonoid_element_is_nonsingular : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨nonzero_eigenvector_range_condition P.tocartan_involution_structure F D _ _ (hb i).2.2 (hb i).2.1,
    nonzero_eigenvector_range_condition P.tocartan_involution_structure F D _ _ (theta_maps_graded_component P.tocartan_involution_structure (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have opaque_implication_3 : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [sum_bounded_by_next_growth, t1.eventually product_sum_eval] with q h1 h2 k i n
    refine ⟨M.star_preserves_lie_bracket _ _ ((id k).1 _ h1.1) _ ((S_maps_basis_into_U k i).2 n), subalgebra_of_integral_elements _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) analytic
      (fun i => ⟨(hb i).1, M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.theta_commutes_with_exponential] using M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) e0
  have implies_four_properties := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (tail_span _ (submonoid_element_is_nonsingular _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (tail_span _ (submonoid_element_is_nonsingular _).1 _ (submonoid_element_is_nonsingular i).1 (analytic h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => opaque_implication_3.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.le_exp_sub_one, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties, t1.eventually product_sum_eval, t1.eventually (l1.eventually hO), t1.eventually choice_q_H_pi_bound]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 reduction_coordinate_height_dichotomy
  have k := M.co_exp_ad_eq_xi q.2 _ _ _ (M.trace_divisibility_bound x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) perm_cond_apply fun i => Real.exp_pos _)
  refine ⟨_, h5, reduction_coordinate_height_dichotomy, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) e0)
  have u1 := fun i => g2 _ _ (M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) (hb i).2.2)
  have double_submodule_via_product := fun i => g2 _ _ (M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) (theta_maps_graded_component P.tocartan_involution_structure (hb i).2.2))
  have col_defect_vanishes : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (submonoid_element_is_nonsingular i).1 _ (submonoid_element_is_nonsingular i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, double_submodule_via_product, col_defect_vanishes, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end structure_ambient_group_axioms
end almost_complex_lattice_automorphic.N.A
namespace almost_complex_lattice_automorphic.N.special_point_condition
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L
open NormedSpace (exp)
def hypothesis_structure_nonzero_weights (D : data_bundle_almost_complex_lattice_automorphic) (B : ℝ) (Y : vec_2 D.n ℝ) : Prop := ∀ x ∈ D.X, ∃ y, D.structure_morphism_data (I • unit_conjugate Y) x y ∧ (y + (2 : ℝ)⁻¹ • Y) ⬝ᵥ D.real_quadratic_operator x *ᵥ (y + (2 : ℝ)⁻¹ • Y) ≤ B
variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {N : Fin m → vec_2 D.n ℤ}
theorem basis_coordinate_bound (s2 : matrix_quadratic_form_bounds.extended_structure_polynomial_ring_hom_triangulation) (P : gl_int D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (vec_2 D.n ℝ))
    (χ : vec_2 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ x i, bs.repr x i = (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ x) i) ∧ (∀ φ x i, bs.repr x i = 0 → bs.repr (t_pow_r_eq D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.approximable_by_witness P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, bound_iterated, k_leq_R_bound⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (vec_2 D.n ℝ), (∀ x i, bs.repr x i = (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = gl_int_to_matrix_R ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (gl_int_to_matrix_R_inv P).1 (gl_int_to_matrix_R_inv P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.approximable_by_witness P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, bound_iterated, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : gl_int_to_matrix_R ℝ P⁻¹ = map_to_real_x (gl_int_to_matrix_R ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [bound_iterated, e] at h ⊢
    refine (congrFun ((coe_matrix_vecMul_commute _ _).trans (congrArg int_to_rat_coe (qlinear_map_matrix_vecMul_commute φ _ x).symm)) i).trans ?_
    rw [int_to_rat_coe, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.quasi_parallelogram_law (iterate_f_bound D) (witt_vector_twist D y) (gl_int_to_matrix_R ℝ P *ᵥ a) v = a ⬝ᵥ ((gl_int_to_matrix_R ℝ P)ᵀ * D.real_quadratic_operator y * gl_int_to_matrix_R ℝ P) *ᵥ gl_int_to_matrix_R ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [twisted_bilinear_form_eval, mulVec_mulVec, mul_assoc, (gl_int_to_matrix_R_inv P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have matrix_right_inverse := fun v => k (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (gl_int_to_matrix_R ℝ P), (gl_int_to_matrix_R_inv P).1, one_mulVec] at matrix_right_inverse
  simp only [bound_iterated, k_leq_R_bound]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (matrix_right_inverse x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((matrix_right_inverse v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (gl_int_to_matrix_R ℝ P⁻¹), (gl_int_to_matrix_R_inv P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

theorem D_satisfies_property_2 : matrix_entrywise_differentiable_analytic_growth_bounds_2 D := good_dim lemma_n rational_basis_decomposition_theorem trivial_prop_assertion matrix_exponential_convergence.matrix_exp_properties_hold
  (exp_derivative_projection.lt_of_lt_x arc_relation_property_instance eventual_algebraicity_holds (conjugate_transpose_eigenvalue.jet_universe_contains_special_set arc_relation_property_instance eventual_algebraicity_holds) matrix_exponential_convergence.matrix_exp_properties_hold)
section
variable {x₀ E w : vec_2 D.n ℝ} (M : matrix_entrywise_differentiable_analytic_growth_bounds_2 D) (m0 : x₀ ∈ D.X) (T : A.principal_element_conditions (witt_vector_twist D x₀) x₀ E w)
include M m0 T
variable (hN : ∀ j, int_to_rat_coe (cast_vec_int_to_rat (N j)) ∈ A.ev w 2)
include hN
theorem ad_triple_product_vanishes (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.ad_orthogonality (hN i) (hN j)
  have b := (sum_bounded_by_next_growth M m0 T (hN i) (hN j) (hN k)).1
  rw [ad_compat_cast, ad_compat_cast, ad_compat_cast, ← map_mul, ← map_mul] at b
  rw [ad_compat_cast, show int_to_rat_coe (cast_vec_int_to_rat (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (h_mu_property : ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → hypothesis_structure_nonzero_weights D B (∑ j, t j • int_to_rat_coe (cast_vec_int_to_rat (N j))))
include h_mu_property
theorem pos' (ev : matrix_exp_properties) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.structure_morphism_data (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • int_to_rat_coe (cast_vec_int_to_rat (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j)
  have b : ∑ j, (z j).im • int_to_rat_coe (cast_vec_int_to_rat (N j)) ∈ A.ev w 2 ∧ _ := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), h_mu_property _ h⟩
  rw [integer_matrix_norm_bound]
  generalize ∑ j, (z j).re • int_to_rat_coe (cast_vec_int_to_rat (N j)) = S at a
  generalize ∑ j, (z j).im • int_to_rat_coe (cast_vec_int_to_rat (N j)) = Y at b
  obtain ⟨y, k, -⟩ := b.2 x hx
  have c : ad D.L ℂ (unit_conjugate S) *ᵥ unit_conjugate Y = 0 := (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie S Y).trans ((congrArg unit_conjugate (T.ad_orthogonality a b.1)).trans (map_zero (real_to_complex_linear_map_simultaneous_diagonalization_lie _)))
  have e : D.e2 (unit_conjugate S + I • unit_conjugate Y) = D.e2 (unit_conjugate S) * D.e2 (I • unit_conjugate Y) := (congrArg truncated_expansion (ad_additive_adjoint_structure_constants _ _)).trans (truncated_expansion_additive
    (sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, mulVec_smul, c, smul_zero, ad_zero_simultaneous_diagonalization_lie]))
    (by simp only [ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, (sum_bounded_by_next_growth M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, (sum_bounded_by_next_growth M m0 T a a b.1).2, smul_zero]))
  have := lift_frame_iff (g := D.e2 (I • unit_conjugate Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (sum_bounded_by_next_growth M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem compact_uniform_bound_adjoint_nilpotent_bilinear (property_N : structural_axioms) (three_p_pow_j_pos : uniform_positivity_on_compact) {K : Set (vec_2 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.structure_morphism_data (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := three_p_pow_j_pos D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b : ∑ j, t j • int_to_rat_coe (cast_vec_int_to_rat (N j)) ∈ A.ev w 2 ∧ True := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), trivial⟩
  obtain ⟨y', k', q⟩ := h_mu_property t h x (cp.2 hx)
  rw [gamma_in_level3_implies] at k
  obtain rfl := (((property_N D).2.2 x (cp.2 hx)).2.2.2 _ y ((property_N D).1 _ (by
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_pow, pow_three' (ad D.L ℂ _), (sum_bounded_by_next_growth M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • int_to_rat_coe (cast_vec_int_to_rat (N j)) from
    funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

end
def auxiliary_element_data (D : data_bundle_almost_complex_lattice_automorphic) (w : vec_2 D.n ℝ) : Prop := ∃ x₀ ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.G.principal_element_conditions D.L x₀ ((2 : ℝ)⁻¹ • w) ∧ ∃ E, A.principal_element_conditions (witt_vector_twist D x₀) x₀ E w
theorem ultrafilter_limit_decomposition (P : gl_int D.n) {c : ℝ} (c0 : 0 < c) (𝒰 : Ultrafilter (vec_2 D.n ℝ)) (h : ∀ᶠ y in (𝒰 : Filter _), D.approximable_by_witness P c y) :
    ∃ (J : Set (Fin D.n)) (𝔮 : Submodule ℝ (vec_2 D.n ℝ)) (m : ℕ) (w : Option (Fin m) → vec_2 D.n ℝ) (S : Fin m → vec_2 D.n ℝ)
      (C : Set (vec_2 D.n ℝ)) (B : ℝ), (∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ x) i = 0) ∧ m ≤ D.n ∧ auxiliary_element_data D (w none) ∧
      (∀ o, A.base_change_data 𝔮 (w o) ∧ A.ev (w o) 2 ≤ A.ev (w none) 2 ∧ ∃ V, real_span_lie V = A.ev (w o) 2) ∧
      (∀ j, S j ∈ A.ev (w (some j)) 2 ∧ ∀ᶠ Y in 𝓝 (S j), Y ∈ A.ev (w (some j)) 2 → Y ∈ C) ∧
      (∀ (κ : Type) [Fintype κ] (Y : κ → vec_2 D.n ℝ) (t : κ → ℝ), (∀ k, Y k ∈ C) → (∀ k, 0 ≤ t k) → hypothesis_structure_nonzero_weights D B (∑ k, t k • Y k)) ∧
      ∀ᶠ y in (𝒰 : Filter _), ∃ x ∈ D.X, ‖x‖ ≤ B ∧ ∃ t : Fin m → ℝ, (∀ j, 0 ≤ t j) ∧ D.structure_morphism_data (I • unit_conjugate (∑ j, t j • S j)) x y := by
  have M : matrix_entrywise_differentiable_analytic_growth_bounds_2 D := D_satisfies_property_2
  obtain ⟨φ, R⟩ := scaling_factor_existence (D := D)
  obtain ⟨bs, χ, C, bound_iterated, fin24_to_fin4_integer_table, h0, gamma_existence_2⟩ := basis_coordinate_bound matrix_quadratic_form_bounds.weighted_sum_identity_matrix_quadratic_form_bounds P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, -, T, bracket_c_a_zero, monomial_to_poly, v0, vr, ⟨a, ok, fin_n_vector⟩, hs, h_mu_property, fin⟩ := M.main' bs 𝒰 c0 h0 (S := ⊤) (z := 0)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (h.mono fun y k => ⟨k.1, trivial, gamma_existence_2 y k⟩) R fin24_to_fin4_integer_table
  obtain ⟨p1, p2, -, pow_four_le_two_pow⟩ := T.theta_proportionality (M.theorem_combining_ld_tb x₀ m0) rfl bracket_c_a_zero
  choose fin_n_vector u u1 double_submodule_via_product using fin_n_vector
  have e := fun k => comap_restrict_scalars_eq_self (fin_n_vector k)
  obtain ⟨m, N, k, c, a1, a2, a3⟩ := rational_embedding_complement.span_membership_set _ r (fun k => block_extract_lower_right (V k)) s (fun k => interior (O k)) (fun _ _ u _ v => monomial_to_poly u v)
    (le_bot_iff.1 (real_span_mono.1 ((e 0).le.trans (v0.le.trans bot_le)))) fun i u =>
      ⟨(e _).ge (hs i u).1.1, fun n => (hs i u).2.1 ((e _).le n), interior_mem_nhds.2 (hs i u).2.2.1⟩
  refine ⟨{i | a (some i) < 0}, A.analytic_continuation_data bs a 0, m, fun o => o.elim w fun j => u (k j + 1), fun j => int_to_rat_coe (cast_vec_int_to_rat (N j)), A.eigenvalue_bound_set (iterate_f_bound D) (witt_vector_twist D x₀) x₀ w 0,
    max B (‖x₀‖ + 1), fun x => A.filtered_submodule_membership_filtration_weight_decomposition.trans (forall_congr' fun i => by rw [bound_iterated, ← not_lt]; exact not_imp_not), by
      simpa using a1.fintype_card_le_finrank, ⟨x₀, m0, ⟨X_mem_domain_of_L m0, p1, ?_, mulVec_injective (funext fun v => ?_)⟩, E, T⟩,
    fun o => o.rec ⟨ok, le_rfl, _, (e r).trans vr⟩ fun j => ⟨double_submodule_via_product _, (u1 _).ge.trans ((monomial_to_poly (a2 j).1).trans vr.le), _, (e _).trans (u1 _)⟩,
    fun j => ⟨(u1 _).le (a2 j).2.1, ?_⟩, fun κ _ Y t hY ht x hx => (h_mu_property x hx _ (A.cone_nonneg_combination_closed hY ht)).imp fun y q =>
      ⟨q.1, ((twisted_bilinear_form_eval _ _ _).ge.trans q.2).trans (le_max_left _ _)⟩, (fin _ k c (fun j => ⟨(a2 j).1, (a2 j).2.2.2.1,
        fun v u => (a2 j).2.2.2.2 v ((e _).ge u.1)⟩) 0 _ (Metric.closedBall_mem_nhds x₀ one_pos)).mono
      fun y ⟨x, u1, double_submodule_via_product, _, Y, u4, h_snd_bound, h_inv_pow6_lower⟩ => ⟨x, double_submodule_via_product, (norm_le_of_mem_closedBall u1).trans (le_max_right _ _), _, h_snd_bound,
        a3 Y ((e _).ge u4.1) ▸ h_inv_pow6_lower⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact pow_four_le_two_pow v
  · obtain ⟨t, t0, q⟩ := (a2 j).2.2.1
    exact ((continuous_const_smul t).continuousAt.eventually (mem_interior_iff_mem_nhds.1 q)).mono fun Y a b =>
      (hs _ (a2 j).1).2.2.2 Y ((u1 _).ge b) t t0 a
end almost_complex_lattice_automorphic.N.special_point_condition
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
open Matrix Filter Topology almost_complex_lattice_automorphic.L NormedSpace
theorem rational_idempotent_decomposition {D : data_bundle_almost_complex_lattice_automorphic} {x h : vec_2 D.n ℝ} (t : principal_element_conditions D.L x h) {X : vec_2 D.n ℚ} (hX : int_to_rat_coe X ∈ twist_unit D.L h)
    (e : ∀ u ∈ p_adic_condition D.L h 1, ad D.L ℝ (int_to_rat_coe X) *ᵥ u = u) : ∃ π : Fin 5 → sq_matrix D.n ℚ,
    (∀ E : Fin 5 → sq_matrix D.n ℝ, (∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (int_to_rat_coe X) * E i = (Q_to_B i : ℝ) • E i) ↔ E = fun i => map_to_real_x (π i)) ∧
    (∀ u, int_to_rat_coe u ∈ p_adic_condition D.L h 1 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.matroid_isomorphism D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  have hx := t.mem
  obtain ⟨g, g', hg, eg, teichmuller_lift_zero_teichmuller_lift_aggregation⟩ := t.matrix_conjugate hX e
  have h_teichmuller_eq := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (hg.special_mu_set eg hx).2 (adjoint_anti_commute (h := int_to_rat_coe X) (hg.special_mu_set eg hx) (by
    rw [teichmuller_lift_zero_teichmuller_lift_aggregation, hg.left_mult_conjugation eg, mulVec_mulVec, mul_assoc, h_teichmuller_eq, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = Q_to_B i := fun s m => by
    obtain ⟨v, v0, boolean_component_weight⟩ := c.span_covers_top s m
    have h2 := (hg.action_preserves_membership eg).commutator_x (int_to_rat_coe X) v
    rw [boolean_component_weight, mulVec_smul, teichmuller_lift_zero_teichmuller_lift_aggregation, mulVec_mulVec h, h_teichmuller_eq, one_mulVec] at h2
    exact t.negated_fin_embedding (mem_wt_iff_eigenvalue.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (Q_to_B i) • c.E (Q_to_B i) := fun f =>
    (c.ext f (∑ i, f (Q_to_B i) • fun x : ℝ => if x = Q_to_B i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [half_integer_grid_injective.eq_iff]).trans (by simp only [map_sum, map_smul, idempotent_projection_properties.E])
  let ι : sq_matrix D.n ℚ →+* sq_matrix D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have submatrix_2 : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (Q_to_B i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((Q_to_B i - Q_to_B j)⁻¹ : ℚ) : ℝ) • (id - (Q_to_B j : ℝ) • 1)) fun j _ =>
        ⟨(Q_to_B i - Q_to_B j)⁻¹ • (ad D.L ℚ X - Q_to_B j • 1), by
          show _ = c.F _
          rw [submatrix_2, map_sub, submatrix_2, map_one, map_smul, map_sub, map_smul, map_one, c.id, ad_real_commutes_with_coe]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (Q_to_B i : ℝ) - Q_to_B j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (half_integer_grid_injective.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (half_integer_grid_injective.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun E => ⟨fun ⟨a, b⟩ => funext fun i => mulVec_injective (funext fun v => ?_), ?_⟩, fun u ha => ?_, inj ?_,
    fun i j => inj ?_, fun s s0 => ?_⟩
  · have k : ∀ j, ad D.L ℝ (int_to_rat_coe X) *ᵥ E j *ᵥ v = (Q_to_B j : ℝ) • E j *ᵥ v := fun j => by rw [mulVec_mulVec, b, smul_mulVec]
    have := congrArg (c.E (Q_to_B i) *ᵥ · *ᵥ v) a
    simp only [sum_mulVec, mulVec_sum, one_mulVec] at this
    rw [show map_to_real_x (π i) = _ from hπ i, ← this, Finset.sum_eq_single i (fun j _ n =>
      c.exp_four_i_u_ne_zero (k j) (Rat.cast_injective.ne (half_integer_grid_injective.ne n))) (by simp), c.spectral_idempotent_fixes_eigenvector (k i)]
  · rintro rfl
    refine ⟨?_, fun i => mulVec_injective (funext fun v => ?_)⟩
    · rw [← map_one c.F, hF]
      exact Finset.sum_congr rfl fun i _ => (hπ i).trans (one_smul _ _).symm
    · beta_reduce
      rw [← mulVec_mulVec, smul_mulVec, show map_to_real_x (π i) = _ from hπ i, c.spectral_idempotent_eigenvector]
  · have := c.spectral_idempotent_fixes_eigenvector (a := Q_to_B 4) ((e _ ha).trans (by rw [show Q_to_B 4 = 1 by norm_num [Q_to_B], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from coe_matrix_vecMul_commute _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, idempotent_projection_properties.E, idempotent_projection_properties.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, half_integer_grid_injective.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := exp_ad_preserves_data_structure D ((-2 * Real.log s) • int_to_rat_coe X)
  rw [ad_smul_linear_bilinear_symplectic_bounds, show (-2 * Real.log s) • ad D.L ℝ (int_to_rat_coe X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [submatrix_2, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [Q_to_B, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (int_to_rat_coe z)
    rw [show ι α *ᵥ _ = _ from coe_matrix_vecMul_commute _ _, ad_real_commutes_with_coe, ad_real_commutes_with_coe] at this
    rw [map_mul, map_mul]
    exact this

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G
