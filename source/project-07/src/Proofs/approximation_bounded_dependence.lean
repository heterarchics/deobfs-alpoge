module
public import Proofs.commuting_derivations_height
public import Proofs.fast_growing_iterate_bounds
public import Proofs.derivation_independence_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.main_implication_framework bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain.derivation_restrict_and_independence Matrix

section approximation_condition_weighted_triple_approximation
variable {τ K : Type} [Field K]

private theorem approximation_monotone_in_degree_approximation_ring_operations (y : τ → K) {a a' : ℕ} {x : K} (h : bounded_dependence_with_constant a y x)
    (ha : a ≤ a') : bounded_dependence_with_constant a' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans ha, hs.trans (Nat.pow_le_pow_right (by norm_num) ha)⟩, he⟩

private theorem succ_at_zero (y : τ → K) : bounded_dependence_with_constant 1 y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  norm_num

end approximation_condition_weighted_triple_approximation

variable {G : ℕ → ℕ}

private theorem approx_relation_at_zero (hL : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (E : alg_indep_data_algebraic_independence_bounding) {a : ℕ} (ha : G 1 ≤ a) :
    bounded_dependence_with_constant a E.y 0 ∧ bounded_dependence_with_constant a E.y 1 := by
  have h0 := succ_at_zero E.y
  have h1 := (hL.1 E 1 0 0 h0 h0).2.2.2.2.2 1 (by norm_num)
  rw [Int.cast_one] at h1
  exact ⟨approximation_monotone_in_degree_approximation_ring_operations E.y h0 ((hG.lower_tail_sup 1).trans_le ha).le, approximation_monotone_in_degree_approximation_ring_operations E.y h1 ha⟩

private theorem approx_relation_matrix_inverse (hL : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (E : alg_indep_data_algebraic_independence_bounding) {n a : ℕ}
    (M : Matrix (Fin n) (Fin n) E.K) (hn : n ≤ a) (height_zero_one_bound : bounded_dependence_with_constant a E.y 0 ∧ bounded_dependence_with_constant a E.y 1)
    (hM : ∀ i j, bounded_dependence_with_constant a E.y (M i j)) (i j : Fin n) :
    bounded_dependence_with_constant (G (G (G a))) E.y (M⁻¹ i j) := by
  have hn' : Fintype.card (Fin n) ≤ a := by simpa using hn
  have hadj : bounded_dependence_with_constant (G a) E.y (M.adjugate i j) := by
    rw [adjugate_apply]
    refine (hL.2.1 E a (Fin n)).2 _ hn' fun k l => ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [height_zero_one_bound.2, height_zero_one_bound.1]
    · exact hM k l
  have det_bound_divisibility : bounded_dependence_with_constant (G a) E.y M.det := (hL.2.1 E a (Fin n)).2 M hn' hM
  have hinv := (hL.1 E (G a) _ _ det_bound_divisibility det_bound_divisibility).2.2.2.1
  have obtain_second_component := approximation_monotone_in_degree_approximation_ring_operations E.y hadj (hG.lower_tail_sup (G a)).le
  rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (hL.1 E (G (G a)) _ _ hinv obtain_second_component).2.1

private theorem fintype_card_bound_derivation_lift_properties (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hS : X.size_bound_class g) :
    Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

private theorem approx_relation_under_D (hL : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ}
    (hS : X.size_bound_class g) (a : Fin X.s) {x : X.K} (hx : bounded_dependence_with_constant g X.y x) :
    bounded_dependence_with_constant (G (G g)) X.y (X.D a x) := by
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := fintype_card_bound_derivation_lift_properties X hS
  have h_antidiag_card_bound : Fintype.card E.τ ≤ G g := hcard.trans (hG.lower_tail_sup g).le
  refine (hL.2.2.2.2.2.2.2.1 E (G g) (X.D a) x ⟨h_antidiag_card_bound, h_antidiag_card_bound, fun l => ?_⟩
    (approximation_monotone_in_degree_approximation_ring_operations X.y hx (hG.lower_tail_sup g).le))
  have hg : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨l⟩) hcard
  have height_zero_one_bound := approx_relation_at_zero hL hG E (hG.1 hg)
  change bounded_dependence_with_constant (G g) X.y (X.D a (X.y l))
  rcases l with k | i
  · have hk : X.y (.inl k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    rw [X.vertical a _ hk]
    exact height_zero_one_bound.1
  · change bounded_dependence_with_constant (G g) X.y (X.D a (X.T i))
    rw [X.dual]
    split_ifs
    exacts [height_zero_one_bound.2, height_zero_one_bound.1]

private theorem derivations_linear_independent_derivation_lift_properties {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (D : ι → Derivation ℚ K K) (u w : ι → K) (hw : ∀ l, w l ≠ 0)
    (h : ∀ k l, D k (u l) = if k = l then w l else 0) : LinearIndependent K D := by
  refine Fintype.linearIndependent_iff.mpr fun c hc l => ?_
  have h1 := congrArg (fun d : Derivation ℚ K K => d (u l)) hc
  simp only [sum_smul_deriv_apply, h, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Derivation.zero_apply] at h1
  exact (mul_eq_zero.mp h1).resolve_right (hw l)

private theorem left_inverse_implies_nonsingular_submatrix {K : Type} [Field K] {m n : ℕ} (N : Matrix (Fin n) (Fin m) K)
    (P : Matrix (Fin m) (Fin n) K) (h : N * P = 1) :
    ∃ R : Fin n → Fin m, (P.submatrix R id).det ≠ 0 := by
  have height_bound_bilinear : N * P = fun i => ∑ j, N i j • P j := by
    ext i l
    simp [mul_apply, Finset.sum_apply]
  have key :
      (N * P).det = ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det := by
    rw [height_bound_bilinear]
    change (detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap
      (fun i => ∑ j, N i j • P j) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have h1 : ∑ f : Fin n → Fin m, (∏ i, N i (f i)) * (P.submatrix f id).det ≠ 0 := by
    rw [← key, h, det_one]
    exact one_ne_zero
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨f, right_ne_zero_of_mul hf⟩

theorem lift_preserves_derivation_existence : transcendence_implication := by
  intro dual h_norm_bound_8 G G' h_inj_result hL X g hS
  have hG := h_inj_result.1
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hS.indep⟩
  have hcard := fintype_card_bound_derivation_lift_properties X hS
  have hsg : X.s ≤ g := le_trans (by simp) hcard
  have bound_monotone_exponent : ∀ {x : X.K} (i : ℕ), i ≤ 99 → bounded_dependence_with_constant (G^[i] g) X.y x →
      bounded_dependence_with_constant (G' g) X.y x :=
    fun i hi hx => approximation_monotone_in_degree_approximation_ring_operations X.y hx (h_inj_result.le le_rfl hi)
  refine ⟨fun ξ hξ det_bound_divisibility => ?_, fun b t ht hind => ?_⟩
  · set M : Matrix (Fin X.s) (Fin X.s) X.K := Matrix.of fun a i => X.D a (ξ i) / ξ i with hM
    have hdet' : M.det ≠ 0 := det_bound_divisibility
    let D : Fin X.s → Derivation ℚ X.K X.K := fun c => ∑ a, M⁻¹ c a • X.D a
    have hD : dual_derivations_property X.κ D ξ := by
      refine ⟨fun c x hx => ?_, fun c j => ?_⟩
      · change (∑ a, M⁻¹ c a • X.D a) x = 0
        rw [sum_smul_deriv_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [X.vertical a x hx, mul_zero]
      · change (∑ a, M⁻¹ c a • X.D a) (ξ j) / ξ j = _
        have h2 := congrFun (congrFun (nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet')) c) j
        rw [mul_apply, one_apply] at h2
        rw [sum_smul_deriv_apply, Finset.sum_div]
        simp_rw [mul_div_assoc]
        exact h2
    have xi_ne_zero : ∀ j, ξ j ≠ 0 := fun j hj => by
      have h1 := hD.2 j j
      rw [hj, div_zero] at h1
      simp at h1
    have norm_sum_pos : ∀ c j, D c (ξ j) = if c = j then ξ j else 0 := fun c j => by
      have h1 := hD.2 c j
      rw [div_eq_iff (xi_ne_zero j)] at h1
      rw [h1]
      split_ifs <;> simp
    refine ⟨D, hD, hD.1, derivations_linear_independent_derivation_lift_properties D ξ ξ xi_ne_zero norm_sum_pos, fun c i => ?_⟩
    have complex_sign_to_zmod2 : D c (X.T i) = M⁻¹ c i := by
      change (∑ a, M⁻¹ c a • X.D a) (X.T i) = _
      simp [X.dual]
    rw [complex_sign_to_zmod2]
    have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos c).ne') hsg
    have h_p_divides : ∀ a i, bounded_dependence_with_constant (G (G (G (G g)))) X.y (M a i) := fun a i => by
      have algebra_map_prod := approx_relation_under_D hL hG X hS a (hξ i)
      have neg_varpi_le_xi := approximation_monotone_in_degree_approximation_ring_operations X.y (hξ i) (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)
      have hinv := (hL.1 E (G (G g)) _ _ neg_varpi_le_xi neg_varpi_le_xi).2.2.2.1
      have h_eval_divisibility := approximation_monotone_in_degree_approximation_ring_operations X.y algebra_map_prod (hG.lower_tail_sup _).le
      have := (hL.1 E (G (G (G g))) _ _ h_eval_divisibility hinv).2.1
      rw [hM, of_apply, div_eq_mul_inv]
      exact this
    have height_zero_one_bound := approx_relation_at_zero hL hG E (a := G (G (G (G g))))
      ((hG.1 hg1).trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 (G g)))
    exact bound_monotone_exponent 7 (by norm_num) (approx_relation_matrix_inverse hL hG E M (hsg.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 4 g)) height_zero_one_bound h_p_divides c i)
  · classical
    obtain ⟨B, hsub, hB⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) hind.to_subtype_range
    obtain ⟨D', hD'⟩ := dual X.K X.κ B Subtype.val hB
    let F : Fin b → Derivation ℚ X.K X.K := fun k => D' ⟨t k, hsub ⟨k, rfl⟩⟩
    have hF : ∀ k l, F k (t l) = if k = l then 1 else 0 := fun k l => by
      have h := hD'.2 ⟨t k, hsub ⟨k, rfl⟩⟩ ⟨t l, hsub ⟨l, rfl⟩⟩
      by_cases exists_compatible_beta : k = l
      · subst exists_compatible_beta
        simpa using h
      · have kernel_nonzero : (⟨t k, hsub ⟨k, rfl⟩⟩ : B) ≠ ⟨t l, hsub ⟨l, rfl⟩⟩ :=
          fun e => exists_compatible_beta (hind.injective (congrArg Subtype.val e))
        simpa [exists_compatible_beta, kernel_nonzero] using h
    have exp_nilpotent_intertiner := h_norm_bound_8 X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩
    let P : Matrix (Fin X.s) (Fin b) X.K := Matrix.of fun j l => X.D j (t l)
    let N : Matrix (Fin b) (Fin X.s) X.K := Matrix.of fun k j => F k (X.T j)
    have scalar_point_eq_zero : N * P = 1 := by
      ext k l
      have h := congrArg (fun d : Derivation ℚ X.K X.K => d (t l)) (exp_nilpotent_intertiner (F k) (hD'.1 _))
      simp only [sum_smul_deriv_apply] at h
      rw [mul_apply, one_apply, ← hF, h]
      rfl
    obtain ⟨R, hR⟩ := left_inverse_implies_nonsingular_submatrix N P scalar_point_eq_zero
    have r_injective : Function.Injective R := by
      intro r₁ r₂ h
      by_contra kernel_nonzero
      exact hR (det_zero_of_row_eq kernel_nonzero (by ext l; simp [h]))
    have hbs : b ≤ X.s := by simpa using Fintype.card_le_of_injective R r_injective
    set Q := P.submatrix R id with hQ
    let D : Fin b → Derivation ℚ X.K X.K := fun k => ∑ r, Q⁻¹ k r • X.D (R r)
    have h_diff_det_2 : ∀ k l, D k (t l) = if k = l then 1 else 0 := fun k l => by
      have h2 := congrFun (congrFun (nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hR)) k) l
      rw [mul_apply, one_apply] at h2
      change (∑ r, Q⁻¹ k r • X.D (R r)) (t l) = _
      rw [sum_smul_deriv_apply]
      exact h2
    refine ⟨D, ⟨fun k x hx => ?_, h_diff_det_2⟩, fun k x hx => ?_,
      derivations_linear_independent_derivation_lift_properties D t 1 (fun _ => one_ne_zero) (by simpa using h_diff_det_2), fun k i => ?_⟩
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_smul_deriv_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · change (∑ r, Q⁻¹ k r • X.D (R r)) x = 0
      rw [sum_smul_deriv_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [X.vertical _ x hx, mul_zero]
    · have hg1 : 1 ≤ g := le_trans (Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne') hsg
      by_cases h : ∃ r, R r = i
      · obtain ⟨r₀, rfl⟩ := h
        have complex_sign_to_zmod2 : D k (X.T (R r₀)) = Q⁻¹ k r₀ := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T (R r₀)) = _
          simp [X.dual, r_injective.eq_iff]
        rw [complex_sign_to_zmod2]
        have h_p_divides : ∀ r l, bounded_dependence_with_constant (G (G g)) X.y (Q r l) := fun r l =>
          approx_relation_under_D hL hG X hS (R r) (ht l)
        have height_zero_one_bound := approx_relation_at_zero hL hG E (a := G (G g)) ((hG.1 hg1).trans (hG.lower_tail_sup _).le)
        exact bound_monotone_exponent 5 (by norm_num)
          (approx_relation_matrix_inverse hL hG E Q ((hbs.trans hsg).trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g)) height_zero_one_bound h_p_divides k r₀)
      · simp only [not_exists] at h
        have complex_sign_to_zmod2 : D k (X.T i) = 0 := by
          change (∑ r, Q⁻¹ k r • X.D (R r)) (X.T i) = _
          rw [sum_smul_deriv_apply]
          exact Finset.sum_eq_zero fun r _ => by simp [X.dual, h r]
        rw [complex_sign_to_zmod2]
        exact approximation_monotone_in_degree_approximation_ring_operations X.y (succ_at_zero X.y)
          (h_inj_result.le (i := 0) hg1 (by norm_num))

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
