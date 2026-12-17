module
public import Proofs.matrix_block_valuation_bounds
public import Proofs.valuation_ring_hom_properties_2
public import Proofs.derivation_ratio_matrix
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open diophantine_approximation_height_bounds Module Matrix bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.field_lifting_and_implicit_function (derivation_ratio_matrix derivation_ratio_matrix_det_nonzero_preserved derivation_action_matrix_product left_right_inverse_uniqueness
  derivation_ratio_vector_identity)
open Fintype (card)

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  let ⟨H, h0, hb, hz⟩ := hx; ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem succ_at_zero {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simpa [MvPolynomial.support_X, MvPolynomial.coeff_X] using Nat.one_le_two_pow

private theorem structure_degree_bound_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : g ≤ g') (hX : X.size_bound_class g) : X.size_bound_class g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => approximation_monotone_in_degree_approximation_ring_operations h (hX.size.1 j),
    fun l => approximation_monotone_in_degree_approximation_ring_operations h (hX.size.2.1 l), fun i => approximation_monotone_in_degree_approximation_ring_operations h (hX.size.2.2 i)⟩

private theorem property_monotone_nullstellensatz_lift_framework_4 {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (left_kernel_of_one_minus_eps : 0 ≤ J) (hX : X.height_bound_embedding_conditions_and_enumeration g J) :
    X.height_bound_embedding_conditions_and_enumeration g' J :=
  have e : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) left_kernel_of_one_minus_eps
  ⟨fun l => (hX.1 l).trans e, fun i => (hX.2 i).trans e⟩

private theorem finset_property_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g') (hΦ : X.fiber_data_structure g Φ) :
    X.fiber_data_structure g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => approximation_monotone_in_degree_approximation_ring_operations h (hΦ.1.2 x hx)⟩, hΦ.2⟩

private theorem has_derivatives_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : g ≤ g')
    (boolean_component_weight : X.vertical_independent g v) : X.vertical_independent g' v :=
  ⟨boolean_component_weight.1, boolean_component_weight.2.1, fun a i => approximation_monotone_in_degree_approximation_ring_operations h (boolean_component_weight.2.2 a i)⟩

private def mk_indep_data (X : filtration_data_structure_submodule_filtration_floor_decomposition) (h : AlgebraicIndependent ℚ X.y) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := h

private theorem height_closed_under_ring_ops {G : ℕ → ℕ} (hL : size_bound_class.entropy_admissibility G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    {a b : X.K} (ha : bounded_dependence_with_constant g X.y a) (hb : bounded_dependence_with_constant g X.y b) :
    bounded_dependence_with_constant (G g) X.y (a + b) ∧ bounded_dependence_with_constant (G g) X.y (a * b) ∧ bounded_dependence_with_constant (G g) X.y (-a) ∧
      bounded_dependence_with_constant (G g) X.y a⁻¹ ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_dependence_with_constant (G g) X.y (m : X.K) :=
  let ⟨h1, h2, h3, h4, _, reduction_coordinate_height_dichotomy⟩ := hL.1 (mk_indep_data X hi) g a b ha hb; ⟨h1, h2, h3, h4, reduction_coordinate_height_dichotomy⟩

private theorem height_zero_and_one {G : ℕ → ℕ} (hL : size_bound_class.entropy_admissibility G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    (hg : 1 ≤ g) : bounded_dependence_with_constant (G g) X.y (0 : X.K) ∧ bounded_dependence_with_constant (G g) X.y (1 : X.K) := by
  have hm := (height_closed_under_ring_ops hL hi (succ_at_zero hg) (succ_at_zero hg)).2.2.2.2
  exact ⟨by simpa using hm 0 (by simp), by simpa using hm 1 (by simpa using Nat.one_le_two_pow)⟩

private theorem height_log_derivative {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) (hD : derivation_extension_and_span_characterization G) {X : filtration_data_structure_submodule_filtration_floor_decomposition}
    {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.size_bound_class g) (boolean_component_weight : X.vertical_independent g v) {f : X.K}
    (hf : bounded_dependence_with_constant g X.y f) (a : Fin r) : bounded_dependence_with_constant (G^[3] g) X.y (v a f / f) := by
  have hf₁ : bounded_dependence_with_constant (G g) X.y f := approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup g).le hf
  have hvf : bounded_dependence_with_constant (G (G g)) X.y (v a f) :=
    approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup _).le ((hD X g (Fin r) v hX boolean_component_weight).2.1 a f hf)
  rw [div_eq_mul_inv]
  exact (height_closed_under_ring_ops hL hX.indep hvf (height_closed_under_ring_ops hL hX.indep hf₁ hf₁).2.2.2.1).2.1

private theorem height_linear_system_solution {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {X : filtration_data_structure_submodule_filtration_floor_decomposition}
    (hi : AlgebraicIndependent ℚ X.y) {g r : ℕ} (hg : 1 ≤ g) (hr : 2 * r ≤ G g)
    (M N : Matrix (Fin r) (Fin r) X.K) (γ : Fin r → X.K) (hM : M.det ≠ 0)
    (hMs : ∀ a k, bounded_dependence_with_constant g X.y (M a k)) (h_family_bound : ∀ a k, bounded_dependence_with_constant g X.y (N a k))
    (hγ : ∀ k, bounded_dependence_with_constant g X.y (γ k)) (k : Fin r) : bounded_dependence_with_constant (G^[4] g) X.y ((M⁻¹ *ᵥ (N *ᵥ γ)) k) := by
  classical
  set A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) X.K := Matrix.fromBlocks M (-N) 0 1 with ha_def_2
  set b : Fin r ⊕ Fin r → X.K := Sum.elim 0 γ with b_def_3
  set x : Fin r → X.K := M⁻¹ *ᵥ (N *ᵥ γ) with h_x_def
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 (by
    rwa [ha_def_2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one])
  have is_integral_y : A *ᵥ Sum.elim x γ = b := by
    rw [ha_def_2, Matrix.fromBlocks_mulVec]
    funext p
    rcases p with a | l
    · have hx : M *ᵥ x = N *ᵥ γ := by
        rw [h_x_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mulVec]
      have e1 : (Sum.elim x γ ∘ Sum.inl) = x := rfl
      have e2 : (Sum.elim x γ ∘ Sum.inr) = γ := rfl
      simp only [Sum.elim_inl, e1, e2, hx, Matrix.neg_mulVec, add_neg_cancel, b_def_3, Pi.zero_apply]
    · simp only [Sum.elim_inr, show (Sum.elim x γ ∘ Sum.inr) = γ from rfl, Matrix.zero_mulVec,
        Matrix.one_mulVec, zero_add, b_def_3]
  have hy : Sum.elim x γ = A.det⁻¹ • Matrix.cramer A b := by
    have : Sum.elim x γ = A⁻¹ *ᵥ b := by
      rw [← is_integral_y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
    rw [this, Matrix.inv_def, Matrix.smul_mulVec, Matrix.cramer_eq_adjugate_mulVec, Ring.inverse_eq_inv']
  have hxk : x k = A.det⁻¹ * (A.updateCol (Sum.inl k) b).det := by
    simpa [Matrix.cramer_apply] using congrFun hy (Sum.inl k)
  obtain ⟨h0, h1⟩ := height_zero_and_one hL hi hg
  have up : ∀ {z : X.K}, bounded_dependence_with_constant g X.y z → bounded_dependence_with_constant (G g) X.y z := fun hz => approximation_monotone_in_degree_approximation_ring_operations (good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG g).le hz
  have hAs : ∀ p q, bounded_dependence_with_constant (G g) X.y (A p q) := by
    intro p q
    rcases p with a | l <;> rcases q with c | c
    · exact up (hMs a c)
    · exact (height_closed_under_ring_ops hL hi (h_family_bound a c) (h_family_bound a c)).2.2.1
    · exact h0
    · simp only [ha_def_2, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs; exacts [h1, h0]
  have hbs : ∀ p, bounded_dependence_with_constant (G g) X.y (b p) := fun p => by
    rcases p with a | l; exacts [h0, up (hγ l)]
  have hcard : Fintype.card (Fin r ⊕ Fin r) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have det_bound_divisibility : bounded_dependence_with_constant (G (G g)) X.y A.det := (hL.2.1 (mk_indep_data X hi) (G g) (Fin r ⊕ Fin r)).2 A hcard hAs
  have h_det_eq_5 : bounded_dependence_with_constant (G (G g)) X.y (A.updateCol (Sum.inl k) b).det := by
    refine (hL.2.1 (mk_indep_data X hi) (G g) (Fin r ⊕ Fin r)).2 _ hcard fun p q => ?_
    rw [Matrix.updateCol_apply]
    split_ifs; exacts [hbs p, hAs p q]
  have hinv : bounded_dependence_with_constant (G (G (G g))) X.y A.det⁻¹ := (height_closed_under_ring_ops hL hi det_bound_divisibility det_bound_divisibility).2.2.2.1
  have bounded_dependence_8 : bounded_dependence_with_constant (G (G (G g))) X.y (A.updateCol (Sum.inl k) b).det := approximation_monotone_in_degree_approximation_ring_operations (good_function_structure_probabilistic_independence_bounds.lower_tail_sup hG _).le h_det_eq_5
  show bounded_dependence_with_constant (G (G (G (G g)))) X.y (x k)
  rw [hxk]
  exact (height_closed_under_ring_ops hL hi hinv bounded_dependence_8).2.1

private theorem ht_div_le (a b : ℚ) : ht (a / b) ≤ ht a + ht b := by
  simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
  rw [div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le a b⁻¹).trans (le_of_eq ?_)
  rw [Height.logHeight₁_inv]

private theorem valuation_commutes_with_matrix_vec {K : Type} [Field K] (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K ℚ) {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (x : Fin r → K) (hM : ∀ a k, M a k ∈ z.A) (hx : ∀ k, x k ∈ z.A) (a : Fin r) :
    z.val ((M *ᵥ x) a) = ((M.map z.val) *ᵥ fun k => z.val (x k)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.val_sum_on_A z _ _ fun k _ => z.A.mul_mem (hM a k) (hx k)]
  exact Finset.sum_congr rfl fun k _ => bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hM a k) (hx k)

private theorem growth_function_chain {G G₁ H G' : ℕ → ℕ} (hA : lift_chain G G₁ H G') :
    good_function_structure_probabilistic_independence_bounds G ∧ good_function_structure_probabilistic_independence_bounds H ∧ (∀ b, G^[99] b ≤ G₁ b) ∧ (∀ n b, G^[n] b ≤ H^[n] b) ∧ ∀ b, H^[99] b ≤ G' b := by
  obtain ⟨⟨hG, h_preimage_indices⟩, hg_mem, hH, matrix_left_inverse⟩ := hA
  have hle : ∀ b, G b ≤ H b := fun b =>
    (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 99) (by norm_num) le_rfl).trans ((h_preimage_indices b).trans (hg_mem b))
  refine ⟨hG, hH, h_preimage_indices, fun n => ?_, matrix_left_inverse⟩
  induction n with
  | zero => exact fun b => le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hle _).trans (hH.1 (ih b))

private theorem iterate99_bound_from_J {H G' : ℕ → ℕ} (hH : good_function_structure_probabilistic_independence_bounds H) (matrix_left_inverse : ∀ b, H^[99] b ≤ G' b) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} {J : ℝ}
    (hX : X.existence_condition_embedding_conditions_and_enumeration G' g J) : ((H^[99] g : ℕ) : ℝ) ≤ J ∧ 0 ≤ J ∧ 1 ≤ J := by
  obtain ⟨-, -, g', hg', hs, -⟩ := hX
  have h₁ : H^[99] g ≤ G' g' := (hH.iterate_monotone_in_exponent_height_bounds_transfer le_rfl hg').trans (matrix_left_inverse g')
  have h₂ : ((H^[99] g : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h₁) hs.1
  have h₄ : (1 : ℝ) ≤ J := le_trans (by exact_mod_cast le_trans (by omega) (hH.sum_le_iterate_bound 99 g)) h₂
  exact ⟨h₂, by linarith, h₄⟩

private theorem iterate_step_preserves_config (bound_transfer_under_inequalities : bound_transfer_lemma) {G G' : ℕ → ℕ} (values : ultrafilter_limit_field_axioms G) (hG : good_function_structure_probabilistic_independence_bounds G) {X : filtration_data_structure_submodule_filtration_floor_decomposition}
    {g k : ℕ} {J : ℝ} (hGG' : ∀ b ≥ g, G^[k + 4] b ≤ G' b) (hX : X.existence_condition_embedding_conditions_and_enumeration G' g J) :
    X.valuation_compatibility_state_machine_expansion (G^[k] g) (G (G^[k] g)) J ∧ X.existence_condition_embedding_conditions_and_enumeration G (G^[k + 1] g) J := by
  have hD : X.existence_condition_embedding_conditions_and_enumeration G (G^[k + 1] g) J :=
    bound_transfer_under_inequalities G G' X g (G^[k + 1] g) (k + 1) J hG (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg _ _) le_rfl
      (fun b hb => by simpa [show k + 1 + 3 = k + 4 by omega] using hGG' b hb) hX
  obtain ⟨-, -, group_action_jet_smoothness, hgen⟩ := (values X (G^[k + 1] g) J).1 hD
  have left_kernel_of_one_minus_eps : 0 ≤ J := let ⟨_, _, _, _, hs, _⟩ := hX; le_trans (Nat.cast_nonneg _) hs.1
  have he : G (G^[k] g) = G^[k + 1] g := (Function.iterate_succ_apply' G k g).symm
  exact ⟨⟨structure_degree_bound_monotone (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k g) hX.1, property_monotone_nullstellensatz_lift_framework_4 (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k g) left_kernel_of_one_minus_eps hX.2.1, he ▸ group_action_jet_smoothness,
    he ▸ hgen⟩, hD⟩

private theorem power_le_one_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g r n : ℕ} (hr : r ≤ g) (hn : n ≤ g) :
    n ^ r ≤ G^[1] g :=
  (Nat.pow_le_pow_left (by omega) r).trans ((Nat.pow_le_pow_right (by omega) (by omega :
    r ≤ g + 2)).trans (hG.2 g))

private theorem polynomial_inequality_twelve_iterates {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g r n : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (hr : r ≤ g)
    (hn : n ≤ g) : 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) ≤ ((G^[12] g : ℕ) : ℝ) * J := by
  have hP : n ^ r * r ≤ G^[9] g :=
    hG.up (hG.entropy_subadditive (power_le_one_iterate hG hr hn) (hr.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g))) (by norm_num)
  have hP' : n ^ r * r * G^[9] g ≤ G^[10] g := hG.entropy_subadditive hP le_rfl
  have h2 : 2 ≤ G^[1] g := by
    have := hG.frame_growth_lower_bound g
    simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[10] g := hG.up (hG.entropy_subadditive h2 (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g)) (by norm_num)
  have hs : 2 * g + n ^ r * r * G^[9] g ≤ G^[11] g := hG.c_plus_8_le_C h2g hP'
  have hN : 2 * (2 * g + n ^ r * r * G^[9] g) ≤ G^[12] g :=
    hG.entropy_subadditive (hG.up h2 (by norm_num)) hs
  have term_tavyeb : ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) ≤ ((G^[12] g : ℕ) : ℝ) := by exact_mod_cast hN
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have r_in_j : (r : ℝ) ≤ g * J := by
    have : (r : ℝ) ≤ g := by exact_mod_cast hr
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J))
      ≤ 2 * (g * J + g * J + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) := by linarith
    _ = ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ ((G^[12] g : ℕ) : ℝ) * J := mul_le_mul_of_nonneg_right term_tavyeb j_squared_eq_neg_one

private theorem ratio_bound_from_iterates {G H : ℕ → ℕ} (hH : good_function_structure_probabilistic_independence_bounds H) (hGH : ∀ n b, G^[n] b ≤ H^[n] b)
    {g g₁ : ℕ} {J : ℝ} (hg₁ : g₁ ≤ H (G^[12] g)) (left_kernel_of_one_minus_eps : ((H^[99] g : ℕ) : ℝ) ≤ J) :
    3 / 2 * ((G (G^[10] g₁) : ℕ) : ℝ) ≤ J / (g + 1) := by
  have ha : G (G^[10] g₁) ≤ H^[24] g := by
    rw [← Function.iterate_succ_apply' G 10 g₁]
    refine (hGH 11 g₁).trans ?_
    have h1 : g₁ ≤ H^[13] g := by
      refine hg₁.trans ?_
      rw [Function.iterate_succ_apply']
      exact hH.1 (hGH 12 g)
    have h2 := (hH.1.iterate 11) h1
    rwa [← Function.iterate_add_apply] at h2
  have hg : g + 1 ≤ H^[24] g := le_trans (by omega) (hH.sum_le_iterate_bound 24 g)
  have h2 : 2 ≤ H^[25] g := le_trans (by omega) (hH.sum_le_iterate_bound 25 g)
  have hm : (g + 1) * H^[24] g ≤ H^[25] g := hH.entropy_subadditive hg le_rfl
  have exponential_inverse_for_level_two : 2 * ((g + 1) * H^[24] g) ≤ H^[99] g := hH.up (hH.entropy_subadditive h2 hm) (by norm_num)
  have finrank_eq_2 : (2 : ℝ) * ((g + 1) * ((G (G^[10] g₁) : ℕ) : ℝ)) ≤ J := by
    have h3 : ((2 * ((g + 1) * G (G^[10] g₁)) : ℕ) : ℝ) ≤ ((H^[99] g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (g + 1) ha)).trans exponential_inverse_for_level_two
    push_cast at h3
    linarith
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rw [le_div_iff₀ hg0]
  have hx : (0 : ℝ) ≤ ((G (G^[10] g₁) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem sum_power_le_eight_iterates {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g r n g₁ : ℕ} (hr : r ≤ g) (hn : n ≤ g)
    (hg₁ : G^[12] g ≤ g₁) : n + n ^ r * (r * r * 2) ≤ G^[8] g₁ := by
  have house_pow_le_pow_house := power_le_one_iterate hG hr hn
  have h2 : 2 ≤ G^[1] g := by
    have := hG.frame_growth_lower_bound g
    simp only [Function.iterate_one]; omega
  have h_r_le_r_prime : r * r ≤ G^[1] g := hG.entropy_subadditive (i := 0) (by simpa using hr) (by simpa using hr)
  have entropy_subadditive_bound_2 : r * r * 2 ≤ G^[2] g := hG.entropy_subadditive h_r_le_r_prime h2
  have hp : n ^ r * (r * r * 2) ≤ G^[3] g := hG.entropy_subadditive (hG.up house_pow_le_pow_house (by norm_num)) entropy_subadditive_bound_2
  have hs : n + n ^ r * (r * r * 2) ≤ G^[4] g :=
    hG.c_plus_8_le_C (hG.up (i := 0) (by simpa using hn) (by norm_num)) hp
  exact (hG.up hs (by norm_num : 4 ≤ 12)).trans (hg₁.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g₁))

private theorem linear_lower_bound_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 4 * x + 2 ≤ G x := by
  have h1 : 4 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 x))

private theorem bound_monotone_in_Lambda {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w <;> [exact Real.exp_le_exp.2 h; exact le_rfl]

private theorem matrix_map_mul_commutes_nullstellensatz_lift_framework {K : Type} [Field K] (z : bounded_height_framework.V.valuation_data_diophantine_approximation_framework_2 K ℚ) {r : ℕ} (M N : Matrix (Fin r) (Fin r) K)
    (hM : ∀ a k, M a k ∈ z.A) (hN : ∀ a k, N a k ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  ext a k
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.val_sum_on_A z _ _ fun l _ => z.A.mul_mem (hM a l) (hN l k)]
  exact Finset.sum_congr rfl fun l _ => bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hM a l) (hN l k)

private theorem algebraic_independent_ratio_closure {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {X : filtration_data_structure_submodule_filtration_floor_decomposition}
    (hi : AlgebraicIndependent ℚ X.y) {n : ℕ} (hn : 1 ≤ n) {a b : X.K} (ha : bounded_dependence_with_constant n X.y a)
    (hb : bounded_dependence_with_constant n X.y b) : bounded_dependence_with_constant (G^[2] n) X.y (a / b) ∧ bounded_dependence_with_constant (G^[3] n) X.y (1 + a / b) := by
  have hinv : bounded_dependence_with_constant (G n) X.y b⁻¹ := (height_closed_under_ring_ops hL hi hb hb).2.2.2.1
  have ha' : bounded_dependence_with_constant (G n) X.y a := approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup n).le ha
  have log_height_division_bound : bounded_dependence_with_constant (G (G n)) X.y (a / b) := by
    rw [div_eq_mul_inv]; exact (height_closed_under_ring_ops hL hi ha' hinv).2.1
  exact ⟨log_height_division_bound, (height_closed_under_ring_ops hL hi (approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup _).le (height_zero_and_one hL hi hn).2) log_height_division_bound).1⟩

theorem main_result_nullstellensatz_lift_framework : prop_complex_lift_statement := by
  intro bound_transfer_under_inequalities lie_algebra_derivation second_order_difference h_transfer_3 G G₁ H G' hA growth_implies_bound h_growth_bound_7 values bounded_length_list_set h_deriv_bound polynomial_system_ideal sum_elim_reindex power_param adjoin
    X E Φ r g v Λ J h_intro_hypothesis_2 hΦ boolean_component_weight hΛ group_convolution_form
  obtain ⟨hG, hH, h_preimage_indices, hGH, matrix_left_inverse⟩ := growth_function_chain hA
  obtain ⟨iterated_bound, j_squared_eq_neg_one, hJ1⟩ := iterate99_bound_from_J hH matrix_left_inverse h_intro_hypothesis_2
  have hGG' : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (hGH k b).trans ((hH.iterate_monotone_in_exponent_height_bounds_transfer hk le_rfl).trans (matrix_left_inverse b))
  obtain ⟨h_val_compat_2, -⟩ := iterate_step_preserves_config (k := 8) bound_transfer_under_inequalities values hG (fun b _ => hGG' 12 (by norm_num) b) h_intro_hypothesis_2
  have hsize : X.size_bound_class g := h_intro_hypothesis_2.1
  have hi : AlgebraicIndependent ℚ X.y := hsize.indep
  have hrs : r ≤ g := by
    have h1 := (bounded_length_list_set X g (Fin r) v hsize boolean_component_weight.1).1
    have := hsize.card_le; rw [Fintype.card_fin] at h1; omega
  have hgen : ∀ x, bounded_dependence_with_constant (G^[8] g) X.y x → x ∈ X.z.A := fun x hx =>
    h_val_compat_2.2.2.2 x (approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup _).le hx)
  have h_intro_var_20 := (values X (G^[8] g) J).2 h_val_compat_2
  have h_p_divides : ∀ f : X.K, f ∈ Φ → ∀ a, bounded_dependence_with_constant (G^[3] g) X.y (v a f / f) := fun f hf a =>
    height_log_derivative hG growth_implies_bound bounded_length_list_set hsize boolean_component_weight.1 (hΦ.1.2 f hf) a
  have deriv_matrix_in_z : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, derivation_ratio_matrix v f a k ∈ X.z.A := fun f hf a k =>
    hgen _ (approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) (h_p_divides _ (hf k) a))
  have matrix_bound : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 →
      ((derivation_ratio_matrix v f).map X.z.val).det ≠ 0 := by
    intro f hf hj
    rw [← bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.val_map_det X.z _ (deriv_matrix_in_z f hf)]
    have hs : bounded_dependence_with_constant (G (G^[3] g)) X.y (derivation_ratio_matrix v f).det :=
      (growth_implies_bound.2.1 (mk_indep_data X hi) (G^[3] g) (Fin r)).2 (M := (derivation_ratio_matrix v f : Matrix (Fin r) (Fin r) X.K))
        (by rw [Fintype.card_fin]; exact hrs.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 g)) fun a k => h_p_divides _ (hf k) a
    exact (h_intro_var_20 _ (approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 4) (j := 8) (by norm_num) le_rfl) hs)).1 hj
  obtain ⟨θ, hθ, h_rho_short⟩ := group_convolution_form
  obtain ⟨f₀, h_f0_exists, f_property, hf₀, -⟩ := h_rho_short none
  have h_in_set_2 : ∀ k, f₀ k ∈ Φ := fun k => (f_property k).1
  have det_nonzero_2 : ((derivation_ratio_matrix v f₀).map X.z.val).det ≠ 0 := matrix_bound f₀ h_in_set_2 hf₀
  have det_ne_zero_3 : (derivation_ratio_matrix v f₀).det ≠ 0 := hf₀
  obtain ⟨c₀, h_coeff_eq_theta⟩ : ∃ c₀ : Fin r → ℚ, (derivation_ratio_matrix v f₀).map X.z.val *ᵥ c₀ = θ :=
    ⟨((derivation_ratio_matrix v f₀).map X.z.val)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 det_nonzero_2), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hθ (by rw [← h_coeff_eq_theta, show c₀ = 0 from funext h, mulVec_zero])
  have height_bound_bilinear : ∀ f : Fin r → X.K, ∀ c : Fin r → ℚ, (∀ a, θ a = ∑ k, c k * X.row v (f k) a) →
      (derivation_ratio_matrix v f).map X.z.val *ᵥ c = θ := fun f c h => funext fun a => by
    rw [h a]; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h_bound_21 : ∀ k, ht (c₀ k) ≤ g * J + r + ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
    have h_bounded_dep_17 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) → ∀ k l,
        bounded_dependence_with_constant (G^[8] g) X.y (((derivation_ratio_matrix v f₀)⁻¹ * derivation_ratio_matrix v f) k l) := by
      intro f hf k l
      have h4 := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 4 g
      have h1 : 1 ≤ G^[3] g := le_trans (by omega) (hG.sum_le_iterate_bound 3 g)
      have hc := height_zero_and_one growth_implies_bound hi h1
      have hs := height_linear_system_solution hG growth_implies_bound hi (g := G^[4] g) (le_trans (by omega) (hG.sum_le_iterate_bound 4 g))
        (le_trans (by omega : 2 * r ≤ 4 * G^[4] g + 2) (linear_lower_bound_G hG _)) (derivation_ratio_matrix v f₀) (derivation_ratio_matrix v f)
        (Pi.single l 1) det_ne_zero_3
        (fun a i => approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup _).le (h_p_divides _ (h_in_set_2 i) a))
        (fun a i => approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup _).le (h_p_divides _ (hf i) a))
        (fun i => by
          rcases eq_or_ne i l with rfl | h
          · rw [Pi.single_eq_same]; exact hc.2
          · rw [Pi.single_eq_of_ne h]; exact hc.1) k
      rwa [mulVec_mulVec, mulVec_single_one] at hs
    have derivative_decomp_result : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) →
        ((derivation_ratio_matrix v f₀)⁻¹ * derivation_ratio_matrix v f).map X.z.val =
          ((derivation_ratio_matrix v f₀).map X.z.val)⁻¹ * (derivation_ratio_matrix v f).map X.z.val := by
      intro f hf
      have hA : ∀ a l, ((derivation_ratio_matrix v f₀)⁻¹ * derivation_ratio_matrix v f) a l ∈ X.z.A := fun a l => hgen _ (h_bounded_dep_17 f hf a l)
      have hmul : derivation_ratio_matrix v f₀ * ((derivation_ratio_matrix v f₀)⁻¹ * derivation_ratio_matrix v f) = derivation_ratio_matrix v f :=
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 det_ne_zero_3)
      have is_unit_preserved_under_ring_map := congrArg (fun M => Matrix.map M X.z.val) hmul
      rw [matrix_map_mul_commutes_nullstellensatz_lift_framework X.z _ _ (deriv_matrix_in_z f₀ h_in_set_2) hA] at is_unit_preserved_under_ring_map
      rw [← is_unit_preserved_under_ring_map, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 det_nonzero_2)]
    intro k
    have derivation_comb_zero : ∀ w, ∃ (l : Fin r → (Fin r → Φ) × Fin r) (c : Fin r → ℚ),
        (∀ i, weighted_norm_adelic_transcendence_setup w (c i) ≤ bound (g * J) w) ∧
        c₀ k = ∑ i, c i * (fun p : (Fin r → Φ) × Fin r =>
          X.z.val (((derivation_ratio_matrix v f₀)⁻¹ * derivation_ratio_matrix v fun i' => (p.1 i' : X.K)) k p.2)) (l i) := by
      intro w
      obtain ⟨f, c, hfc, hf, h_continuous_theta⟩ := h_rho_short w
      let F : Fin r → Φ := fun i => ⟨f i, (hfc i).1⟩
      refine ⟨fun i => (F, i), c, fun i => (hfc i).2.2.trans (bound_monotone_in_Lambda (by linarith) w), ?_⟩
      have h_deriv_bound_7 : c₀ = ((derivation_ratio_matrix v f₀).map X.z.val)⁻¹ *ᵥ θ := by
        rw [← h_coeff_eq_theta, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 det_nonzero_2), one_mulVec]
      have c_zero_eq_transform : c₀ = (((derivation_ratio_matrix v f₀)⁻¹ * derivation_ratio_matrix v f).map X.z.val) *ᵥ c := by
        rw [derivative_decomp_result f (fun i => (hfc i).1), ← mulVec_mulVec, height_bound_bilinear f c h_continuous_theta, h_deriv_bound_7]
      rw [c_zero_eq_transform]
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h := second_order_difference ((Fin r → Φ) × Fin r) r (fun p : (Fin r → Φ) × Fin r =>
      X.z.val (((derivation_ratio_matrix v f₀)⁻¹ * derivation_ratio_matrix v fun i' => (p.1 i' : X.K)) k p.2)) (c₀ k) (g * J)
      (mul_nonneg (Nat.cast_nonneg _) j_squared_eq_neg_one) derivation_comb_zero
    have hsum : ∑ p : (Fin r → Φ) × Fin r,
        ht (X.z.val (((derivation_ratio_matrix v f₀)⁻¹ * derivation_ratio_matrix v fun i => (p.1 i : X.K)) k p.2)) ≤
          ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
      calc _ ≤ ∑ _p : (Fin r → Φ) × Fin r, ((G^[9] g : ℕ) * J : ℝ) := Finset.sum_le_sum fun p _ => by
            have := (h_intro_var_20 _ (h_bounded_dep_17 _ (fun i => (p.1 i).2) k p.2)).2.1
            rwa [← Function.iterate_succ_apply' G 8 g] at this
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [Fintype.card_prod, Fintype.card_coe]
    linarith [h, hsum]
  let ω : {k : Fin r // k ≠ i₀} → ℚ := fun k => c₀ k / c₀ i₀
  have h_iterate_bound_2 : ∀ k, ht (ω k) ≤ ((G^[12] g : ℕ) : ℝ) * J := fun k => by
    linarith [h_bound_21 k, h_bound_21 i₀, polynomial_inequality_twelve_iterates hG hJ1 hrs hΦ.1.1 (r := r), ht_div_le (c₀ k) (c₀ i₀)]
  have h_commutator_sq : X.existence_condition_embedding_conditions_and_enumeration H (G^[12] g) J :=
    bound_transfer_under_inequalities H G' X g (G^[12] g) 12 J hH (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 12 g) (hGH 12 g)
      (fun b _ => (hH.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl).trans (matrix_left_inverse b)) h_intro_hypothesis_2
  have hcard : card {k : Fin r // k ≠ i₀} ≤ G^[12] g :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hrs.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 12 g))
  obtain ⟨X', ε, g₁, ⟨a, h_adjoin_property_2, h_adjoin_witness⟩, adjoin_property, h_remainder_4, h_remaining_7⟩ := adjoin X (G^[12] g) J _ ω hcard h_iterate_bound_2 h_commutator_sq
  obtain ⟨h_germ_reduction, h_iterate_result⟩ := iterate_step_preserves_config (k := 10) bound_transfer_under_inequalities values hG
    (fun b _ => (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl).trans (h_preimage_indices b)) h_remaining_7
  have hsize' : X'.size_bound_class g₁ := h_remaining_7.1
  have hi' : AlgebraicIndependent ℚ X'.y := hsize'.indep
  have hg₁ : 1 ≤ g₁ := le_trans (by have := hG.sum_le_iterate_bound 12 g; omega) adjoin_property
  have h_g_leq : g + 12 ≤ g₁ := (hG.sum_le_iterate_bound 12 g).trans adjoin_property
  have h_ratio_well_def : ∀ x, bounded_dependence_with_constant (G^[10] g₁) X'.y x → x ∈ X'.z.A := fun x hx =>
    h_germ_reduction.2.2.2 x (approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup _).le hx)
  have h_val_eq_2 : ∀ x ∈ X.z.A, X'.z.val (ε.j x) = X.z.val x := fun x hx => (ε.val x hx).2
  let γ : Fin r → X'.K := fun k => if h : k = i₀ then 1 else X'.w (a ⟨k, h⟩)
  have h_bounded_dependence_3 : ∀ k, bounded_dependence_with_constant (G g₁) X'.y (γ k) := fun k => by
    simp only [γ]; split_ifs
    exacts [(height_zero_and_one growth_implies_bound hi' hg₁).2, approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup g₁).le (hsize'.size.2.1 _)]
  have h_gamma_4 : ∀ k, X'.z.val (γ k) * c₀ i₀ = c₀ k := fun k => by
    simp only [γ]; split_ifs with h
    · subst h; rw [bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.valuation_maps_one_to_one_valuation_ring_hom_and_derivations, one_mul]
    · rw [h_adjoin_property_2]; exact div_mul_cancel₀ _ hi₀
  obtain ⟨r', v', h_surj_witness, h_surj_2, hsurj, hinv⟩ := lie_algebra_derivation X X' ε r g v boolean_component_weight.1
  have hA₀ := derivation_ratio_matrix_det_nonzero_preserved ε.j v f₀ hf₀
  have h_normal_form : ∀ y : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'),
      ∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, h_tendsto_sum⟩ := hsurj (y ᵥ* ((derivation_ratio_matrix v f₀).map ε.j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [derivation_ratio_vector_identity ε.j v u _ h_tendsto_sum, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ Submodule.span X'.K (Set.range v'),
      (∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = 0 ∧ u (γ k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨h_forall_b_y, c, hc⟩ := (h_surj_2 u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← derivation_ratio_vector_identity ε.j v u c hc]
      exact (h k).1)
    refine h_adjoin_witness u h_forall_b_y (fun x => by rw [hc x, hc0]; simp) fun t => ?_
    simpa only [γ, dite_eq_right t.2] using (h t.1).2
  have h_condition_2 : r ≤ G g₁ := hrs.trans ((by omega : g ≤ g₁).trans (hG.lower_tail_sup g₁).le)
  obtain ⟨uniform_exponent_for_power_equality_in_number_fields, cn, b, h_reduce, derivation_valuation_transfer_from_hypotheses, admissible_data_cond, h_deformation, height_prop, existence_of_differentiable_determinant_function, h_form_2, delta_bound_hypothesis, det_bound_divisibility⟩ :=
    polynomial_system_ideal X' (G g₁) r r' v' (fun k => ε.j (f₀ k)) γ (structure_degree_bound_monotone (hG.lower_tail_sup g₁).le hsize')
      (has_derivatives_monotone (by have := hG.lower_tail_sup g₁; omega) h_surj_witness) h_condition_2
      (fun i => ⟨approximation_monotone_in_degree_approximation_ring_operations ((by omega : g ≤ g₁).trans (hG.lower_tail_sup g₁).le)
        (ε.size g _ (hΦ.1.2 _ (h_in_set_2 i))), h_bounded_dependence_3 i⟩)
      (hinv boolean_component_weight) ⟨i₀, dite_eq_left rfl⟩ h_normal_form hsep
  let approximate_eigen_valuation : (Fin r → X.K) → Matrix (Fin r) (Fin r) X'.K := fun f => (derivation_ratio_matrix v f).map ε.j
  let set_matrix_gamma : (Fin r → X.K) → Fin r → X'.K := fun f => (approximate_eigen_valuation f)⁻¹ *ᵥ (approximate_eigen_valuation f₀ *ᵥ γ)
  have h_in_subfield : ∀ f, wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 → approximate_eigen_valuation f *ᵥ set_matrix_gamma f = approximate_eigen_valuation f₀ *ᵥ γ := fun f hf => by
    simp only [set_matrix_gamma]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (derivation_ratio_matrix_det_nonzero_preserved ε.j v f hf)), one_mulVec]
  have h_bounded_dependence_2 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, bounded_dependence_with_constant (G g₁) X'.y (approximate_eigen_valuation f a k) :=
    fun f hf a k => approximation_monotone_in_degree_approximation_ring_operations ((hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num : 3 ≤ 12) le_rfl).trans
      (adjoin_property.trans (hG.lower_tail_sup g₁).le)) (ε.size _ _ (h_p_divides _ (hf k) a))
  have wronskian_nonzero : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 →
      ∀ k, bounded_dependence_with_constant (G^[5] g₁) X'.y (set_matrix_gamma f k) := fun f hf differentiability_of_specific_matrix_map k =>
    height_linear_system_solution hG growth_implies_bound hi' (g := G g₁) (le_trans hg₁ (hG.lower_tail_sup g₁).le)
      (le_trans (by omega) (linear_lower_bound_G hG (G g₁))) (approximate_eigen_valuation f) (approximate_eigen_valuation f₀) γ (derivation_ratio_matrix_det_nonzero_preserved ε.j v f differentiability_of_specific_matrix_map)
      (h_bounded_dependence_2 f hf) (h_bounded_dependence_2 f₀ h_in_set_2) h_bounded_dependence_3 k
  let 𝒢 : Finset (Fin r → Φ) := by
    classical exact Finset.univ.filter fun F => wronskian_determinant_diophantine_approximation_framework_2_2 v (fun k => (F k : X.K)) ≠ 0
  let q : (Fin r → Φ) → Fin r × Fin r → X'.K := fun F kl =>
    set_matrix_gamma (fun k => (F k : X.K)) kl.1 / set_matrix_gamma (fun k => (F k : X.K)) kl.2
  let S' : Finset X'.K := by
    classical exact Φ.image ε.j ∪ 𝒢.biUnion fun F => Finset.univ.biUnion fun kl => {q F kl, 1 + q F kl}
  have hS' : bounded_family_operations (G^[8] g₁) X'.y S' := by
    classical
    have iterate_lower_bound : g ≤ G^[8] g₁ := (by omega : g ≤ g₁).trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g₁)
    refine ⟨?_, fun x hx => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      refine le_trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_))
        (sum_power_le_eight_iterates hG hrs hΦ.1.1 adjoin_property)
      refine (Finset.sum_le_card_nsmul _ _ (r * r * 2) fun F _ => ?_).trans ?_
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 2 fun kl _ => Finset.card_le_two).trans ?_
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans
          (by simp [Fintype.card_coe, Fintype.card_fin]))
    · rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
        exact approximation_monotone_in_degree_approximation_ring_operations iterate_lower_bound (ε.size g f (hΦ.1.2 f hf))
      · obtain ⟨F, hF, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨kl, -, h⟩ := Finset.mem_biUnion.1 h
        have hs := wronskian_nonzero (fun k => (F k : X.K)) (fun k => (F k).2) (Finset.mem_filter.1 hF).2
        obtain ⟨h1, h2⟩ := algebraic_independent_ratio_closure hG growth_implies_bound hi' (n := G^[5] g₁) (hg₁.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 5 g₁))
          (hs kl.1) (hs kl.2)
        rcases Finset.mem_insert.1 h with rfl | h
        · exact approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 7) (j := 8) (by norm_num) le_rfl) h1
        · rw [Finset.mem_singleton.1 h]; exact h2
  obtain ⟨Φ', phi_exists, h_phi_5⟩ := h_transfer_3 X' (G^[8] g₁) S' (structure_degree_bound_monotone (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g₁) hsize') hS'
  have fiber_data_struct : X'.fiber_data_structure (G^[10] g₁) Φ' := finset_property_monotone ((linear_lower_bound_G hG _).trans
    (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 9) (j := 10) (by norm_num) le_rfl)) phi_exists
  have h_eps_bound : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => h_phi_5 _ (by
    classical
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero ε.j).2 (hΦ.2.1 f hf))
  have b_bound : X'.vertical_independent (G^[10] g₁) b := has_derivatives_monotone
    (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 2) (j := 10) (by norm_num) le_rfl) admissible_data_cond
  have pos_log_bound : ∀ w, ∃ f γ' : Fin r → X'.K, (∀ x, log_deriv_pairing f γ' (b x) = log_deriv_pairing (fun k => ε.j (f₀ k)) γ (b x)) ∧
      (∀ k l, (γ' k / γ' l = 0 ∨ γ' k / γ' l ∈ Φ') ∧ (1 + γ' k / γ' l = 0 ∨ 1 + γ' k / γ' l ∈ Φ')) ∧
      ∀ k, f k ∈ Φ' ∧ X'.valid_row_add_condition E w (f k) ∧ bounded_dependence_with_constant (G^[10] g₁) X'.y (γ' k) ∧
        weighted_norm_adelic_transcendence_setup w (c₀ i₀ * X'.z.val (γ' k)) ≤ bound (-Λ) w := by
    intro w
    obtain ⟨f, option_indexed_sequence, hfc, hf, h_continuous_theta⟩ := h_rho_short w
    have h_hex_exists : ∀ k, f k ∈ Φ := fun k => (hfc k).1
    let F : Fin r → Φ := fun k => ⟨f k, h_hex_exists k⟩
    have hF : F ∈ 𝒢 := by simpa only [𝒢, Finset.mem_filter, Finset.mem_univ, true_and] using hf
    have image_in_set_a : ∀ k, set_matrix_gamma f k ∈ X'.z.A := fun k =>
      h_ratio_well_def _ (approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 5) (j := 10) (by norm_num) le_rfl) (wronskian_nonzero f h_hex_exists hf k))
    have card_bound_7 : ∀ k, γ k ∈ X'.z.A := fun k =>
      h_ratio_well_def _ (approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 10) (by norm_num) le_rfl) (h_bounded_dependence_3 k))
    have approx_eigen_valuation_mem : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) → ∀ a k, approximate_eigen_valuation f' a k ∈ X'.z.A := fun f' hf' a k =>
      (ε.val _ (deriv_matrix_in_z f' hf' a k)).1
    have forall_f_in_phi : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) →
        (approximate_eigen_valuation f').map X'.z.val = (derivation_ratio_matrix v f').map X.z.val := fun f' hf' =>
      Matrix.ext fun a k => h_val_eq_2 _ (deriv_matrix_in_z f' hf' a k)
    have hsum : ∀ a, ∑ k, option_indexed_sequence k * (derivation_ratio_matrix v f).map X.z.val a k =
        ∑ k, (derivation_ratio_matrix v f).map X.z.val a k * (c₀ i₀ * X'.z.val (set_matrix_gamma f k)) := by
      intro a
      have h1 : ∑ k, option_indexed_sequence k * (derivation_ratio_matrix v f).map X.z.val a k = θ a := (h_continuous_theta a).symm
      have h4 : X'.z.val ((approximate_eigen_valuation f *ᵥ set_matrix_gamma f) a) = X'.z.val ((approximate_eigen_valuation f₀ *ᵥ γ) a) := by rw [h_in_subfield f hf]
      rw [valuation_commutes_with_matrix_vec X'.z _ _ (approx_eigen_valuation_mem f h_hex_exists) image_in_set_a, valuation_commutes_with_matrix_vec X'.z _ _ (approx_eigen_valuation_mem f₀ h_in_set_2) card_bound_7,
        forall_f_in_phi f₀ h_in_set_2, forall_f_in_phi f h_hex_exists] at h4
      rw [h1, ← h_coeff_eq_theta]
      have h5 : ((derivation_ratio_matrix v f₀).map X.z.val *ᵥ c₀) a =
          c₀ i₀ * ((derivation_ratio_matrix v f₀).map X.z.val *ᵥ fun k => X'.z.val (γ k)) a := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← h_gamma_4 k]; ring
      rw [h5, ← h4]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h_deg : ∀ k, c₀ i₀ * X'.z.val (set_matrix_gamma f k) = option_indexed_sequence k := fun k =>
      (congrFun (left_right_inverse_uniqueness _ (matrix_bound f h_hex_exists hf) option_indexed_sequence _ hsum) k).symm
    refine ⟨fun k => ε.j (f k), set_matrix_gamma f, fun x => ?_, fun k l => ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨-, c, hc⟩ := (h_surj_2 (b x)).1 (h_deformation ▸ Submodule.subset_span ⟨x, rfl⟩)
      rw [derivation_action_matrix_product ε.j v (b x) c hc f (set_matrix_gamma f), derivation_action_matrix_product ε.j v (b x) c hc f₀ γ]
      exact congrArg (c ⬝ᵥ ·) (h_in_subfield f hf)
    · classical
      have mem : ∀ y ∈ ({q F (k, l), 1 + q F (k, l)} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (h_phi_5 y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨F, hF, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (Finset.mem_insert_self _ _), mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · exact h_eps_bound _ (h_hex_exists k)
    · intro p hp hE
      rw [h_val_eq_2 _ (hgen _ (approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g) (hΦ.1.2 _ (h_hex_exists k))))]
      exact (hfc k).2.1 p hp hE
    · exact approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 5) (j := 10) (by norm_num) le_rfl) (wronskian_nonzero f h_hex_exists hf k)
    · rw [h_deg k]
      exact (hfc k).2.2
  have cl_plus_aj_bound := power_param X' E Φ' (G^[10] g₁) r uniform_exponent_for_power_equality_in_number_fields cn (fun k => ε.j (f₀ k)) γ b (c₀ i₀) Λ J h_germ_reduction fiber_data_struct b_bound
    (h_condition_2.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 10) (by norm_num) le_rfl))
    (fun i => ⟨approximation_monotone_in_degree_approximation_ring_operations ((by omega : g ≤ g₁).trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 10 g₁))
        (ε.size g _ (hΦ.1.2 _ (h_in_set_2 i))),
      approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (j := 10) (by norm_num) le_rfl) (h_bounded_dependence_3 i)⟩)
    hi₀ (by rw [h_deformation]; exact hinv boolean_component_weight) existence_of_differentiable_determinant_function h_form_2 delta_bound_hypothesis det_bound_divisibility pos_log_bound
  let e := Fintype.equivFin ((Fin uniform_exponent_for_power_equality_in_number_fields ⊕ Fin cn) ⊕ Unit)
  have h_b_prime : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = Submodule.span X'.K (Set.range b) :=
    congrArg _ (e.symm.surjective.range_comp b)
  have h_poly_bounds : X'.vertical_independent (G^[10] g₁) fun a => b (e.symm a) :=
    ⟨fun a => b_bound.1 _, b_bound.2.1.comp _ e.symm.injective, fun a i => b_bound.2.2 _ i⟩
  have h_g_le_n_3 : G^[8] g ≤ G^[10] g₁ :=
    (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num : 8 ≤ 12) le_rfl).trans (adjoin_property.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 10 g₁))
  have size_bound_3 := sum_elim_reindex X X' ε E Φ Φ' r _ (G^[8] g) (G^[10] g₁) v (fun a => b (e.symm a)) J h_g_le_n_3 h_val_compat_2 h_germ_reduction
    (finset_property_monotone (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g) hΦ) fiber_data_struct h_eps_bound (has_derivatives_monotone (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g) boolean_component_weight.1) h_poly_bounds
    (fun u => by rw [h_b_prime, h_deformation]; exact h_surj_2 u)
  have hvol := (h_deriv_bound X' E Φ' (G^[10] g₁) _ (fun a => b (e.symm a)) J h_germ_reduction fiber_data_struct h_poly_bounds).2.2.2 _ b b_bound h_b_prime.symm
  have hconst := ratio_bound_from_iterates hH hGH h_remainder_4 iterated_bound
  refine ⟨X', Φ', uniform_exponent_for_power_equality_in_number_fields, G^[11] g₁, fun a => b (.inl (.inl a)), h_reduce,
    (by have := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 11 g₁; omega), h_iterate_result, finset_property_monotone (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) fiber_data_struct,
    ⟨⟨fun a => b_bound.1 _, b_bound.2.1.comp _ (Sum.inl_injective.comp Sum.inl_injective),
      fun a i => approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) (b_bound.2.2 _ i)⟩,
      fun a a' => height_prop _ (Submodule.subset_span ⟨a, rfl⟩) _ (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast derivation_valuation_transfer_from_hypotheses
  have key : 2 * min Λ (r * Λ) ≤ (cn + 2) * Λ := by
    rcases le_total 0 Λ with h | h
    · nlinarith [min_le_left Λ (r * Λ), Nat.cast_nonneg (α := ℝ) cn]
    · nlinarith [min_le_right Λ (r * Λ)]
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.defect_at_b at size_bound_3 ⊢
  rw [hvol] at cl_plus_aj_bound
  linarith

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
