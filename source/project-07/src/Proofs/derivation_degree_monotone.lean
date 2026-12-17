module
public import Proofs.commuting_derivations_height
public import Proofs.matrix_derivation_combination
public import Proofs.fast_growing_iterate_bounds
public import Proofs.valuation_ring_hom_properties_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.pair_sum_zero_structure

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem independence_monotone_in_degree (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g g' : ℕ} (h : g ≤ g') (hX : X.size_bound_class g) : X.size_bound_class g' := by
  have hX' : basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h,
    ⟨fun j => approximation_monotone_in_degree_approximation_ring_operations h (hX'.size.1 j), fun l => approximation_monotone_in_degree_approximation_ring_operations h (hX'.size.2.1 l),
      fun i => approximation_monotone_in_degree_approximation_ring_operations h (hX'.size.2.2 i)⟩⟩

private theorem structure_combined_monotone (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.valuation_compatibility_state_machine_expansion g e J) : X.valuation_compatibility_state_machine_expansion g' e' J := by
  obtain ⟨hS, ⟨hT₁, hT₂⟩, ⟨hL₁, hL₂⟩, hG⟩ := hX
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hL₁
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) left_kernel_of_one_minus_eps
  refine ⟨independence_monotone_in_degree X hg hS, ⟨fun l => (hT₁ l).trans hgg, fun i => (hT₂ i).trans hgg⟩,
    ⟨le_trans (by exact_mod_cast he) hL₁, fun k => ?_⟩, fun f hf => hG f (approximation_monotone_in_degree_approximation_ring_operations he hf)⟩
  rcases le_or_gt 0 (ht (X.z.val (X.c k))) with h0 | h0
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) h0) (hL₂ k)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0.le) left_kernel_of_one_minus_eps

private def mk_alg_indep_extension (X : filtration_data_structure_submodule_filtration_floor_decomposition) (hy : AlgebraicIndependent ℚ X.y) : alg_indep_data_algebraic_independence_bounding :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hy }

private theorem cramer_rule_for_derivations {K : Type} [Field K] [CharZero K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (v : Fin r → Derivation ℚ K K) (b : Fin r) (x : K) :
    matrix_derivation_combination A⁻¹ v b x = (A.det)⁻¹ * (A.updateCol b fun c => v c x).det := by
  rw [matrix_derivation_combination_eval, Matrix.inv_def, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Ring.inverse_eq_inv', Finset.mul_sum, mul_assoc]

private theorem iterated_degree_preservation {G : ℕ → ℕ} (hS : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (E : alg_indep_data_algebraic_independence_bounding) {r h : ℕ}
    (A : Matrix (Fin r) (Fin r) E.K) (v : Fin r → Derivation ℚ E.K E.K) (b : Fin r) (x : E.K) (hr : r ≤ h)
    (hA : ∀ c d, bounded_dependence_with_constant h E.y (A c d)) (hx : ∀ c, bounded_dependence_with_constant h E.y (v c x)) :
    bounded_dependence_with_constant (G^[3] h) E.y (matrix_derivation_combination A⁻¹ v b x) := by
  classical
  rw [cramer_rule_for_derivations]
  have hcard : Fintype.card (Fin r) ≤ h := by simpa using hr
  have det_bound_divisibility : bounded_dependence_with_constant (G h) E.y A.det := (hS.2.1 E h (Fin r)).2 A hcard hA
  have h_update_col : bounded_dependence_with_constant (G h) E.y (A.updateCol b fun c => v c x).det := by
    refine (hS.2.1 E h (Fin r)).2 _ hcard fun c d => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hx c
    · exact hA c d
  have hinv : bounded_dependence_with_constant (G (G h)) E.y (A.det)⁻¹ := (hS.1 E (G h) _ _ det_bound_divisibility det_bound_divisibility).2.2.2.1
  have h_bounded_dependence_12 : bounded_dependence_with_constant (G (G h)) E.y (A.updateCol b fun c => v c x).det :=
    approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup (G h)).le h_update_col
  exact (hS.1 E (G (G h)) _ _ hinv h_bounded_dependence_12).2.1

theorem commuting_basis_from_transcendence : lift_preserves_property_derivation_lift_properties := by
  intro expansion G G' hL hS hV hD X r g e v J independent_on_Z hR boolean_component_weight
  classical
  obtain ⟨⟨hκ, hli, log_height_upper_bound_height_bounds_and_monotonicity⟩, commutator_in_r⟩ := boolean_component_weight
  have h_bounded : good_function_structure_probabilistic_independence_bounds G := hL.1
  have hXs : X.size_bound_class g := hR.1
  have h_field_ext_data_2 : basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hXs
  let E : alg_indep_data_algebraic_independence_bounding := mk_alg_indep_extension X h_field_ext_data_2.indep
  have hr : r ≤ g := by
    have h1 := (hD X g (Fin r) v hXs ⟨hκ, hli, log_height_upper_bound_height_bounds_and_monotonicity⟩).1
    have h2 := h_field_ext_data_2.card_le
    rw [Fintype.card_fin] at h1
    omega
  have h_matrix_identity_2 : derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let D : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have h_intro_44 : ∀ y, D y = ∑ a, x a * v a y := fun y => by
      simp only [D, sum_derivations_eval, Derivation.smul_apply, smul_eq_mul]
    have h_forall_b_y : ∀ y ∈ X.κ, D y = 0 := fun y hy => by
      rw [h_intro_44]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hD0 : D = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis h_matrix_identity_2 D h_forall_b_y]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [h_intro_44, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hD0 a
  obtain ⟨f, hf⟩ := injective_matrix_has_nonsingular_submatrix_matrix_derivation_combination M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have h_extra_19 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [h_extra_19, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  have bdd_dependence : ∀ c d, bounded_dependence_with_constant g X.y (A c d) := fun c d => log_height_upper_bound_height_bounds_and_monotonicity c (f d)
  let v' := matrix_derivation_combination A⁻¹ v
  have dual_basis_eval : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [matrix_derivation_combination_eval]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have h_deg : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [sum_derivations_eval, Derivation.smul_apply, smul_eq_mul, dual_basis_eval, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_deformation : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    matrix_derivation_invertible_span_eq A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ D ∈ Submodule.span X.K (Set.range v'), (∀ b, D (X.T (f b)) = 0) → D = 0 := by
    intro D hD hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hD
    have hβ : β = 0 := funext fun b => (h_deg β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    h_deformation ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_rk_apply : matrix_derivation_combination A v' = v := by
    rw [matrix_derivation_combination_mul, Matrix.mul_nonsing_inv A hA, matrix_derivation_combination_identity]
  refine ⟨v', ⟨fun a x hx => ?_, ?_, fun a i => ?_⟩, h_deformation, fun a b => house_zero_eq_zero_house_function_and_theta_polynomials _ ?_ fun d => ?_, ?_⟩
  · rw [matrix_derivation_combination_eval]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro β hβ b
    rw [← h_deg β b, hβ, Derivation.zero_apply]
  · have h3 : bounded_dependence_with_constant (G^[3] g) X.y (v' a (X.T i)) :=
      iterated_degree_preservation hS h_bounded E A v a (X.T i) hr bdd_dependence fun c => log_height_upper_bound_height_bounds_and_monotonicity c i
    exact approximation_monotone_in_degree_approximation_ring_operations (hL.le (i := 3) le_rfl (by norm_num)) h3
  · rw [h_deformation]
    exact lie_bracket_span_closed v commutator_in_r (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, dual_basis_eval, dual_basis_eval]
    split_ifs <;> simp
  · intro E₀ Φ Λ hΦ h_rho_short
    obtain ⟨e₀, he₀, hs⟩ := h_rho_short
    have hgen := hR.2.2.2
    have const_fn_bound : ∀ x, bounded_dependence_with_constant (G^[6] e) X.y x → x ∈ X.z.A := fun x hx =>
      hgen x (approximation_monotone_in_degree_approximation_ring_operations (hL.le (i := 6) le_rfl (by norm_num)) hx)
    have h_mem_set_5 : ∀ c d, A c d ∈ X.z.A := fun c d =>
      const_fn_bound _ (approximation_monotone_in_degree_approximation_ring_operations (independent_on_Z.trans (h_bounded.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 6 e)) (bdd_dependence c d))
    have bounded_dep_2 : bounded_dependence_with_constant (G g) X.y A.det :=
      (hS.2.1 E g (Fin r)).2 A (by simpa using hr) bdd_dependence
    have h_witness_4 : X.valuation_compatibility_state_machine_expansion (G g) (G (G g)) J :=
      structure_combined_monotone X (h_bounded.lower_tail_sup g).le (hL.le (x := G (G g)) (i := 2) (b := e)
        (h_bounded.iterate_monotone_in_exponent_height_bounds_transfer (i := 2) (j := 2) le_rfl independent_on_Z) (by norm_num)) hR
    have h_z_nonzero : X.z.val A.det ≠ 0 := ((hV X (G g) J).2 h_witness_4 A.det bounded_dep_2).1 hA.ne_zero
    have hXe : X.size_bound_class e := independence_monotone_in_degree X independent_on_Z hXs
    have h_generic : X.vertical_independent e v := ⟨hκ, hli, fun a i => approximation_monotone_in_degree_approximation_ring_operations independent_on_Z (log_height_upper_bound_height_bounds_and_monotonicity a i)⟩
    have hq : ∀ x ∈ Φ, ∀ b, v' b x / x ∈ X.z.A := by
      intro x hx b
      have hxe : bounded_dependence_with_constant e X.y x := hΦ.1.2 x hx
      have hvx : ∀ c, bounded_dependence_with_constant (G e) X.y (v c x) := fun c => (hD X e (Fin r) v hXe h_generic).2.1 c x hxe
      have hle : e ≤ G e := (h_bounded.lower_tail_sup e).le
      have h3 : bounded_dependence_with_constant (G^[3] (G e)) X.y (v' b x) :=
        iterated_degree_preservation hS h_bounded E A v b x (hr.trans (independent_on_Z.trans hle))
          (fun c d => approximation_monotone_in_degree_approximation_ring_operations (independent_on_Z.trans hle) (bdd_dependence c d)) hvx
      have h4 : e ≤ G^[3] (G e) := h_bounded.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 4 e
      have inv_in_set := (hS.1 E (G^[3] (G e)) _ _ (approximation_monotone_in_degree_approximation_ring_operations h4 hxe) (approximation_monotone_in_degree_approximation_ring_operations h4 hxe)).2.2.2.1
      have h_g3_fixed := approximation_monotone_in_degree_approximation_ring_operations (h_bounded.lower_tail_sup _).le h3
      have reduction_coordinate_height_dichotomy := (hS.1 E (G (G^[3] (G e))) _ _ h_g3_fixed inv_in_set).2.1
      rw [div_eq_mul_inv]
      refine const_fn_bound _ (approximation_monotone_in_degree_approximation_ring_operations ?_ reduction_coordinate_height_dichotomy)
      simp only [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply G]
      exact le_rfl
    have height_bound_bilinear : ∀ x ∈ Φ, X.row v x = (A.map X.z.val) *ᵥ X.row v' x := by
      intro x hx
      funext c
      have hvc : v c x / x = ∑ b, A c b * (v' b x / x) := by
        rw [← h_rk_apply, matrix_derivation_combination_eval, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => mul_div_assoc _ _ _
      simp only [filtration_data_structure_submodule_filtration_floor_decomposition.row, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [hvc, bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.val_sum_on_A X.z _ _ fun b _ => X.z.A.mul_mem (h_mem_set_5 c b) (hq x hx b)]
      exact Finset.sum_congr rfl fun b _ =>
        bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.valuation_preserves_multiplication_valuation_ring_hom_and_derivations X.z (h_mem_set_5 c b) (hq x hx b)
    refine ⟨e₀ * A.map X.z.val, ?_, fun w x hx hw a => ?_⟩
    · rw [det_mul, ← bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.val_map_det X.z A h_mem_set_5]
      exact mul_ne_zero he₀ h_z_nonzero
    · rw [← Matrix.mulVec_mulVec, ← height_bound_bilinear x hx]
      exact hs w x hx hw a

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
