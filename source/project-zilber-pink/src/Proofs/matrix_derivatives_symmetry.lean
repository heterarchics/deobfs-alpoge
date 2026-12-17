import Proofs.ultrafilter_limit_nonvanishing
import Proofs.exp_algebraic_monomials

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem has_deriv_at_composition_with_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E} (h : DifferentiableAt ℂ f x)
    (y : E) : HasDerivAt (fun t : ℂ => f (x + t • y)) (fderiv ℂ f x y) 0 := h.hasFDerivAt.hasLineDerivAt y

theorem symm_approx_neighborhood {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : ∀ᶠ T' : triplet_structure (g + r) in 𝓝 T, T'.IsSymm → T' ∈ extended_siegel_domain g r := by
  have hc : Continuous fun z : triplet_structure (g + r) × (Fin g → ℝ) => z.2 ⬝ᵥ ((delta_i z.1).map im) *ᵥ z.2 :=
    continuous_snd.dotProduct (((continuous_fst.matrix_submatrix _ _).matrix_map continuous_im).matrix_mulVec continuous_snd)
  have := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := T)
    (P := fun T' m => 0 < m ⬝ᵥ ((delta_i T').map im) *ᵥ m) fun m hm =>
      hc.continuousAt.eventually (lt_mem_nhds (by
        have : m ≠ 0 := by rintro rfl; simp at hm
        exact hT.2.2.dotProduct_mulVec_pos this))
  refine this.mono fun T' h hs => ⟨hs, hs.submatrix _, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · exact isHermitian_iff_isSymm.2 ((hs.submatrix _).map _)
  · have n0 : 0 < ‖m‖ := norm_pos_iff.2 hm
    have := h (‖m‖⁻¹ • m) (by simp [norm_smul, n0.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    have i0 := inv_pos.2 n0
    exact (mul_pos_iff_of_pos_left i0).1 ((mul_pos_iff_of_pos_left i0).1 this)
theorem tendsto_symmetric_perturbation {T Δ : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (hΔ : Δ.IsSymm) :
    Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝[extended_siegel_domain g r] T) := by
  have c : Tendsto (fun t : ℂ => T + t • Δ) (𝓝 0) (𝓝 T) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 T (by simp)
  exact tendsto_nhdsWithin_iff.2 ⟨c, (c.eventually (symm_approx_neighborhood hT)).mono fun t h => h (hT.1.add (hΔ.smul t))⟩
abbrev complex_matrix_GxG (G : ℕ) := Fin G → Fin G → ℂ
theorem fderiv_matrix_entrywise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → complex_matrix_GxG G} {w : E}
    (h : DifferentiableAt ℂ β w) (y : E) (i j : Fin G) : fderiv ℂ β w y i j = fderiv ℂ (fun s => β s i j) w y := by
  rw [((hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h.hasFDerivAt i)) j).fderiv]; rfl
theorem fderiv_preserves_symmetry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → complex_matrix_GxG G} {w : E}
    (h : DifferentiableAt ℂ β w) (hs : ∀ᶠ s in 𝓝 w, (Matrix.of (β s)).IsSymm) (y : E) :
    (Matrix.of (fderiv ℂ β w y)).IsSymm := by
  ext i j
  simp only [transpose_apply, of_apply, fderiv_matrix_entrywise h]
  have e : (fun s => β s j i) =ᶠ[𝓝 w] fun s => β s i j := hs.mono fun s e => e.apply i j
  rw [e.fderiv_eq]
theorem pi_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℕ} {β : E → triplet_structure G} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun s => β s i j) w) : AnalyticAt ℂ (fun s i j => β s i j) w :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j
theorem symmetric_element_from_lie_action (l : symplectic_orbit_axioms_bundle) {𝔩 : Lie (g + r)} {T Δ : triplet_structure (g + r)} (h : compatible_tau_lie 𝔩 T) (hΔ : Δ ∈ idempotent_trace_decomposition 𝔩 T) : Δ.IsSymm := by
  obtain ⟨D, Φ, Ξ, c⟩ := l.chart_existence g r 𝔩 T h
  obtain ⟨one_le_I_one, -, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩ := c.op
  obtain ⟨y, rfl⟩ := ((c.tan 0 positive_definite_preserved_by).2 Δ).1 (by rwa [k_times_Co_le])
  exact fderiv_preserves_symmetry (pi_analytic fun i j => c.analytic i j 0 positive_definite_preserved_by).differentiableAt
    (Filter.mem_of_superset (one_le_I_one.mem_nhds positive_definite_preserved_by) fun s hs => (n0_mul_pow_three_le_no ▸ Set.mem_image_of_mem Φ hs : Φ s ∈ shifted_set 𝔩 T).1.1) y
theorem coefficient_analytic (bound_iterated : germ_valuation_axioms) (M : ℕ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (k : coefficient_sum_type g r M) :
    AnalyticAt ℂ (fun T' : complex_matrix_GxG (g + r) => co M (Matrix.of T') k) T := ((bound_iterated g r).1 T hT).2.2.1 _
theorem f_composition_analytic (bound_iterated : germ_valuation_axioms) {M : ℕ} {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {c₀ : coefficient_sum_type g r M} (h0 : co M T c₀ ≠ 0) (k : coefficient_sum_type g r M) :
    AnalyticAt ℂ (fun T' : complex_matrix_GxG (g + r) => F.proportional_entries_from (co M) c₀ (Matrix.of T') k) T := (coefficient_analytic bound_iterated M hT k).div (coefficient_analytic bound_iterated M hT c₀) h0
theorem existence_of_nondegenerate_linear_form (bound_iterated : germ_valuation_axioms) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {T : triplet_structure (g + r)}
    (hT : T ∈ extended_siegel_domain g r) {c₀ : coefficient_sum_type g r M} (h0 : co M T c₀ ≠ 0) : ∃ L : triplet_structure (g + r) →ₗ[ℂ] coefficient_sum_type g r M → ℂ,
    (∀ Δ, one_point_from_gamma (F.proportional_entries_from (co M) c₀) T Δ = L Δ) ∧ ∀ Δ : triplet_structure (g + r), Δ.IsSymm → L Δ = 0 → Δ = 0 := by
  refine ⟨LinearMap.pi fun k => (fderiv ℂ (fun T' : complex_matrix_GxG (g + r) => F.proportional_entries_from (co M) c₀ (Matrix.of T') k) T).toLinearMap,
    fun Δ => funext fun k => (has_deriv_at_composition_with_line (f_composition_analytic bound_iterated hT h0 k).differentiableAt Δ).deriv, fun Δ hs h => ?_⟩
  have hd : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) _ 0 := fun k => has_deriv_at_composition_with_line (coefficient_analytic bound_iterated M hT k).differentiableAt Δ
  refine graded_alg_hom_iterated.derivative_injectivity T hT Δ (deriv (fun t : ℂ => co M (T + t • Δ) c₀) 0 / co M T c₀) hs fun k => ?_
  have e1 : HasDerivAt (fun t : ℂ => co M (T + t • Δ) k / co M (T + t • Δ) c₀) 0 0 := by
    have := has_deriv_at_composition_with_line (f_composition_analytic bound_iterated hT h0 k).differentiableAt Δ
    rwa [show fderiv ℂ (fun T' : complex_matrix_GxG (g + r) => F.proportional_entries_from (co M) c₀ (Matrix.of T') k) T Δ = 0 from congrFun h k] at this
  have e2 := e1.unique ((hd k).fun_div (hd c₀) (by simpa using h0))
  rw [(hd k).deriv, (hd c₀).deriv]
  simp only [zero_smul, add_zero] at e2
  have := (div_eq_zero_iff.1 e2.symm).resolve_right (pow_ne_zero _ h0)
  field_simp
  linear_combination this
def block_embedding_linear_map_theta_series_lie_algebra (g r : ℕ) : triplet_structure r →ₗ[ℂ] triplet_structure (g + r) where
  toFun := corner_pair g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [corner_pair]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [corner_pair]
theorem corner_map_injective {S : triplet_structure r} (h : corner_pair g S = 0) : S = 0 := by
  ext i j
  simpa [corner_pair] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
def option_elim_nat {M : ℕ} (S : neighborhood_structure r ℚ) (k : coefficient_sum_type g r M) : ℚ := fin_enum_to_poly_ring k.1 ⬝ᵥ S *ᵥ fin_enum_to_poly_ring k.1
theorem f_evaluation_formula (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) {M : ℕ} {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (c₀ : coefficient_sum_type g r M) {S : neighborhood_structure r ℚ}
    (hS : S.IsSymm) (k : coefficient_sum_type g r M) : one_point_from_gamma (F.proportional_entries_from (co M) c₀) T (corner_pair g ((Real.pi * I : ℂ)⁻¹ • real_cast_bound_at_level (map_to_real_x S))) k =
      ((option_elim_nat S k - option_elim_nat S c₀ : ℚ) : ℂ) * F.proportional_entries_from (co M) c₀ T k := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ (t : ℂ) k, co M (T + t • corner_pair g ((Real.pi * I : ℂ)⁻¹ • real_cast_bound_at_level (map_to_real_x S))) k = co M T k * cexp (option_elim_nat S k * t) :=
    fun t k => by
      obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three⟩ := add_symmetric_preserves_properties l hT (S := t • (Real.pi * I : ℂ)⁻¹ • real_cast_bound_at_level (map_to_real_x S)) ((((hS.map _).map _).smul _).smul _)
      have q : (fun j => (fin_enum_to_poly_ring k.1 j : ℂ)) ⬝ᵥ real_cast_bound_at_level (map_to_real_x S) *ᵥ (fun j => (fin_enum_to_poly_ring k.1 j : ℂ)) = option_elim_nat S k := by
        simp [option_elim_nat, real_cast_bound_at_level, map_to_real_x, dotProduct, mulVec]
      rw [show t • corner_pair g ((Real.pi * I : ℂ)⁻¹ • real_cast_bound_at_level (map_to_real_x S)) = corner_pair g _ from ((block_embedding_linear_map_theta_series_lie_algebra g r).map_smul t _).symm,
        (((bound_iterated g r).1 _ c1).2.2.2 M k).1, (((bound_iterated g r).1 _ hT).2.2.2 M k).1, c2, abs_le_one_cases, main_result_step_three, add_mulVec, dotProduct_add,
        add_div, exp_add_homomorphism, mul_assoc, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, q]
      congr 2
      rw [ex]; congr 1; simp only [smul_eq_mul]; field_simp
  have e2 : (fun t : ℂ => F.proportional_entries_from (co M) c₀ (T + t • corner_pair g ((Real.pi * I : ℂ)⁻¹ • real_cast_bound_at_level (map_to_real_x S))) k) =
      fun t => F.proportional_entries_from (co M) c₀ T k * cexp (((option_elim_nat S k - option_elim_nat S c₀ : ℚ) : ℂ) * t) := by
    ext t; simp only [F.proportional_entries_from, e]; push_cast; rw [sub_mul, Complex.exp_sub, mul_div_mul_comm]
  rw [one_point_from_gamma, e2, ((((hasDerivAt_id' (0 : ℂ)).const_mul _).cexp).const_mul _).deriv]
  simp [mul_comm]

end theta_series_lie_algebra
