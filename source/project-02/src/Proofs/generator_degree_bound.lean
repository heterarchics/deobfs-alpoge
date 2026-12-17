import Proofs.complexity_height_bounds
import Proofs.nonarchimedean_span_local_ring

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem gen_filtration_properties (cl : conjecture_bundle_reduced_basis_valuation) (re : analytic_extension_into_cone) {S : hyperbolic_graph_data} {k K : Type} [Field k] [Field K] [Algebra k K]
    [alg_closed_char_zero_with_transcendental_ext k K] {D : geometric_setup_linear_recurrence_and_polynomial_bounds k K S} (hD : D.frame_data_conditions) (ν : Fin S.g) (n : ℕ) (t : span_structure S) :
    D.gen ν n t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, compatibility_condition_extension_data_boundedness (D.Q (S.σ j)) (D.gen ν n t) ((D.stab_sup_pi ν).eval_term n j t) := by
  obtain ⟨m1, double_poly_map, implication_chain_7, galois_division_valuation, transfer_integral_closure⟩ := weight_ge_two S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ clamped_quantized_step D.X D.b S.L := hD.clamped_quantized_step.1.le ⟨j, rfl⟩
  have map_6 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : compatibility_condition_extension_data_boundedness (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have has_deriv_at_from_fderiv_nonvanishing_interpolation {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : compatibility_condition_extension_data_boundedness (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  rcases t with t | t | t
  · exact ⟨mul ((re _ _ (mem _ double_poly_map _)).2.1 _ (mem _ double_poly_map _)) (mem _ implication_chain_7 _) (by omega), fun j =>
      (((map_6 (mem _ double_poly_map _) _).mul cl (has_deriv_at_from_fderiv_nonvanishing_interpolation (mem _ double_poly_map _) _)).sub_2 cl
        ((map_6 (mem _ double_poly_map _) _).mul cl (has_deriv_at_from_fderiv_nonvanishing_interpolation (mem _ double_poly_map _) _))).mul cl (map_6 (mem _ implication_chain_7 _) _)⟩
  · simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.gen, coefficient_bundle.eval_term, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
    split_ifs
    · exact ⟨mul (mem _ m1 _) (mem _ galois_division_valuation _) e2, fun j => (map_6 (mem _ m1 _) _).mul cl (map_6 (mem _ galois_division_valuation _) _)⟩
    · exact ⟨zero_mem _, fun j => by simpa using compatibility_condition_extension_data_boundedness.const cl (y := D.Q (S.σ j)) 0⟩
  · exact ⟨Submodule.smul_mem _ _ (mem _ transfer_integral_closure _), fun j => (map_6 (mem _ transfer_integral_closure _) _).smul cl _⟩

theorem nonarchimedean_valuation_approximation_property_height_bound_main_theorems_2 (cl : conjecture_bundle_reduced_basis_valuation) (cartan_element_bracket_action : binary_tree.entropy_admissibility) (re : analytic_extension_into_cone) : local_multiplication_closure_localization_main_results := by
  intro S k K _ _ _ _ D hD v frame_derivative_formula ν n
  let g := D.gen ν n
  have g1 := gen_filtration_properties cl re hD ν n
  obtain ⟨m1, double_poly_map, implication_chain_7, galois_division_valuation, transfer_integral_closure⟩ := weight_ge_two S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ clamped_quantized_step D.X D.b S.L := hD.clamped_quantized_step.1.le ⟨j, rfl⟩
  have map_6 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : compatibility_condition_extension_data_boundedness (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have has_deriv_at_from_fderiv_nonvanishing_interpolation {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : compatibility_condition_extension_data_boundedness (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ transfer_integral_closure).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (compatibility_condition_extension_data_boundedness.growth_bound_finset_sum cl Finset.univ fun i _ => (map_6 (mem _ transfer_integral_closure i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((map_6 h _).sub_2 cl (map_6 h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < top_determinant_sup v ((D.stab_sup_pi ν).eval_term n) 1 := by
    refine lt_of_lt_of_le ?_ (((cartan_element_bracket_action.row_at_label k _ _ ((D.stab_sup_pi ν).eval_term n)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.stab_sup_pi ν).eval_term n).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.stab_sup_pi ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : span_structure S) : ∃ c, (1 : span_structure S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v n t = v c := by
    obtain ⟨c, hc⟩ := (cartan_element_bracket_action.value_group_threshold_2 k _ _ v ((D.stab_sup_pi ν).eval_term n) 1 frame_derivative_formula one).1
    rcases t with t | t
    exacts [⟨1, by simp [coefficient_bundle.weight_function_coefficient_bundle_construction_2]⟩, ⟨c⁻¹, by simp [coefficient_bundle.weight_function_coefficient_bundle_construction_2, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((cartan_element_bracket_action.row_at_label k _ _ ((D.stab_sup_pi ν).vanishing_step n)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.stab_sup_pi ν).vanishing_step n).submatrix id Sum.inl = 1 := by
      ext i j
      simp [coefficient_bundle.vanishing_step, Matrix.one_apply]
    simp [this, coefficient_bundle.weight_function_coefficient_bundle_construction_2]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : span_structure S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.stab_sup_pi ν).vanishing_step n l (.inr (j, σ, i))) * (D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v n (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((compatibility_condition_extension_data_boundedness.growth_bound_finset_sum cl Finset.univ fun i _ => (map_6 (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (map_6 (mem _ galois_division_valuation j) _)).2
    have h2 (c : span_structure S → k) (l) := (compatibility_condition_extension_data_boundedness.growth_bound_finset_sum cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : span_structure S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.stab_sup_pi ν).A i (S.σ l) * (D.stab_sup_pi ν).D j (S.σ l)) =
          ((D.stab_sup_pi ν).eval_term n).mulVec c := by
      rw [funext_iff]
      refine forall_congr' fun l => ?_
      rw [h1, h2, Finset.sum_mul, Finset.sum_apply]
      exact Eq.congr (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    refine Iff.trans (exists_congr fun c => and_congr_right fun _ => Iff.trans ⟨fun h l => by rw [h], inj
      (mul (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem _ m1 i)) (mem _ galois_division_valuation j) e2)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (g1 t).1)⟩ (h3 c))
      ((cartan_element_bracket_action.span k _ _ v _ 1 frame_derivative_formula one pos _).trans (forall₂_congr fun σ i => ?_))
    rw [← Matrix.cramer_apply, map_sum, Finset.sum_apply, coefficient_bundle.weight_function_coefficient_bundle_construction_2, Sum.elim_inr, mul_inv_le_iff₀ pos, one_mul]
    simp only [Matrix.cramer_apply, Matrix.det_updateCol_smul]
    rfl
  have galois_topology_filter (a : Fin (dim S.g 2) → k) : norm_from_origin v ((D.stab_sup_pi ν).vanishing_step n) ((D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v n) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.stab_sup_pi ν).vanishing_step n l (.inr (j, σ, i))) * (D.stab_sup_pi ν).weight_function_coefficient_bundle_construction_2 v n (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [coefficient_bundle.vanishing_step, coefficient_bundle.weight_function_coefficient_bundle_construction_2]
    · simp only [Prod.forall]
  have tuple_x (φ) := nonarchimedean_span_characterization frame_derivative_formula (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), n ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : n ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have shifted_computable_monotone_is := nonarchimedean_span_characterization frame_derivative_formula (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (shifted_computable_monotone_is η).mp h1
    exact ⟨a, (galois_topology_filter a).mpr ⟨ha, fun j => (key a j).mp ((tuple_x _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(shifted_computable_monotone_is _).mpr ⟨a, ((galois_topology_filter a).mp ha).1, rfl⟩, fun j => (tuple_x _).mpr ((key a j).mpr (((galois_topology_filter a).mp ha).2 j))⟩

theorem equivalence_property_height_bound_main_theorems_2 (cl : conjecture_bundle_reduced_basis_valuation) (re : analytic_extension_into_cone) : equivalence_property_height_bound_main_theorems_3 := by
  intro S k K _ _ _ _ D hD v ν n m
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  replace bas := bas _ (weight_ge_two S.n₀ S.n₁).2.2.2.2
  have hg (j) : D.Q j ∈ clamped_quantized_step D.X D.b S.L := hD.clamped_quantized_step.1.le ⟨j, rfl⟩
  have co (t) (c : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → k) (h : D.gen ν n t = ∑ j, c j • D.G ν _ j) (j) :
      (D.stab_sup_pi ν).mv_polynomial_var_image n t j = c j := by
    have : (fun l => (D.stab_sup_pi ν).eval_term n l t) = ∑ i, c i • (D.stab_sup_pi ν).E.submatrix id S.σ i := funext fun l => by
      rw [← ((gen_filtration_properties cl re hD ν n t).2 l).2, h, Finset.sum_apply]
      exact (compatibility_condition_extension_data_boundedness.growth_bound_finset_sum cl Finset.univ fun i _ => compatibility_condition_extension_data_boundedness.smul cl ⟨((re k K D.X S.s D.b hD.branch _ _
        (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 bas i)).2.2.2 _ (hg _).1 (hg _).2.1).1, rfl⟩ (c i)).2
    rw [coefficient_bundle.mv_polynomial_var_image, this, Matrix.det_updateRow_sum, smul_eq_mul, mul_div_cancel_right₀ _ hE]
  have key (t) (ρ : ℕ → ℝ) (hρ : ∀ j, 0 < ρ j) (δ : ℝ) :
      represents v (D.G ν (2 * S.n₀ + S.n₁ + 1)) n (fun j => Real.exp δ * ρ j) (D.gen ν n t) ↔
        ∀ j : {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < n},
          v ((D.stab_sup_pi ν).mv_polynomial_var_image n t j) * (ρ j.1)⁻¹ ≤ Real.exp δ := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (bas.2.ge (gen_filtration_properties cl re hD ν n t).1)
    simp only [mul_inv_le_iff₀ (hρ _)]
    exact ⟨fun ⟨c, h1, h2⟩ j => by rw [co t c h1]; exact h2 j j.2,
      fun h => ⟨c, hc.symm, fun j hj => by rw [← co t c hc.symm]; exact h ⟨j, hj⟩⟩⟩
  have ceiling_quotient_formula (t) := key (.inl t) _ fun j => pow_pos (v.pos q0) (m j)
  have degree_formula_local_embedding_approximation (t) := key (.inr (.inl t)) _ fun _ => v.pos q0
  refine ⟨Real.log_nonneg (le_max_left _ _), fun δ hδ => ?_⟩
  rw [coefficient_bundle.perturbed_point, Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos), max_le_iff, and_iff_right (Real.one_le_exp hδ)]
  refine ⟨fun h => ?_, fun h => Real.iSup_le (fun ⟨t, j⟩ => ?_) (Real.exp_pos δ).le⟩
  · have h' (t j) := (le_ciSup (Finite.bddAbove_range _) (t, j)).trans h
    refine ⟨fun i i' l => (ceiling_quotient_formula (i, i', l) δ).mpr (h' (.inl _)), fun i l hi => ?_⟩
    have := (degree_formula_local_embedding_approximation (i, l) δ).mpr (h' (.inr (.inl _)))
    rwa [show D.gen ν n (.inr (.inl (i, l))) = _ from if_pos hi] at this
  rcases t with t | t | t
  · exact (ceiling_quotient_formula t δ).mp (h.wr _ _ _) j
  · refine (degree_formula_local_embedding_approximation t δ).mp ?_ j
    by_cases hi : n ≤ t.1.1
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_pos hi]
      exact h.sq _ _ hi
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_neg hi]
      exact ⟨0, by simp, fun _ _ => (map_zero v).trans_le (mul_pos (Real.exp_pos δ) (v.pos q0)).le⟩
  · exact (mul_zero _).trans_le (Real.exp_pos δ).le

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup
