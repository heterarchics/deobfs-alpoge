import Proofs.power_series_valuation
import Proofs.differential_order_condition
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions.monomial_basis_wronskian_transcendence
open height_chain_conjectures MvPolynomial Module reduction_valuation_roth canonical_height_and_annihilator_conjectures.growth_param_conditions
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem linear_combination_derivations_apply_monomial_basis_wronskian_transcendence {ι : Type} (M : ι → K) (D' : ι → Derivation κ K K) (s : Finset ι) (g : K) :
    (∑ c ∈ s, M c • D' c) g = ∑ c ∈ s, M c * D' c g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem change_of_basis_derivations (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) {u : Fin ν → K}
    (hu : witness_determinant D u ≠ 0) : ∃ D' : Fin ν → Derivation κ K K, (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ pairwise_orthogonality D' ∧
      ∀ u', witness_determinant D u' = witness_determinant D u * witness_determinant D' u' := by
  classical
  set M : Matrix (Fin ν) (Fin ν) K := Matrix.of fun a b => D a (u b) with hM
  have det_bound_divisibility : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  set Q := M⁻¹ with hQ
  have le_maximal : Q * M = 1 := Matrix.nonsing_inv_mul M det_bound_divisibility
  have m_q_transpose_inv : M * Q = 1 := Matrix.mul_nonsing_inv M det_bound_divisibility
  have h_matrix_identity_2 : ∀ a b, (∑ c, Q a c • D c) (u b) = if a = b then 1 else 0 := by
    intro a b
    rw [linear_combination_derivations_apply_monomial_basis_wronskian_transcendence]
    have := congrFun (congrFun le_maximal a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  refine ⟨fun a => ∑ c, Q a c • D c, h_matrix_identity_2, ?_, ?_⟩
  · intro a b g
    show (∑ c, Q a c • D c) ((∑ c, Q b c • D c) g) = (∑ c, Q b c • D c) ((∑ c, Q a c • D c) g)
    set E := ⁅(∑ c, Q a c • D c), (∑ c, Q b c • D c)⁆ with h_e_def_2
    have trunc_error_bound_2 : ∀ b', E (u b') = 0 := by
      intro b'
      rw [h_e_def_2, Derivation.commutator_apply, h_matrix_identity_2 a b', h_matrix_identity_2 b b']
      split_ifs <;> simp
    let e : Fin ν → K := fun c => E (y c)
    have h0 : Matrix.vecMul e M = 0 := by
      funext b'
      show ∑ c, E (y c) * D c (u b') = 0
      rw [← (dual_derivations_exist_and_expand hy hD).2 E (u b')]
      exact trunc_error_bound_2 b'
    have he : e = Matrix.vecMul (Matrix.vecMul e M) Q := by
      rw [Matrix.vecMul_vecMul, m_q_transpose_inv, Matrix.vecMul_one]
    rw [h0, Matrix.zero_vecMul] at he
    have h_eval_factorization : E g = 0 := by
      rw [(dual_derivations_exist_and_expand hy hD).2 E g]
      have : ∀ c, E (y c) = 0 := fun c => congrFun he c
      simp [this]
    rw [h_e_def_2, Derivation.commutator_apply, sub_eq_zero] at h_eval_factorization
    exact h_eval_factorization
  · intro u'
    have hm : (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)) = Q * Matrix.of fun a b => D a (u' b) := by
      ext a b
      rw [Matrix.of_apply, linear_combination_derivations_apply_monomial_basis_wronskian_transcendence, Matrix.mul_apply]
      rfl
    show (Matrix.of fun a b => D a (u' b)).det = M.det * (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)).det
    rw [hm, Matrix.det_mul, ← mul_assoc, ← Matrix.det_mul, m_q_transpose_inv, Matrix.det_one, one_mul]

theorem jacobian_cons_formula (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (c : Fin (ν + 1)) :
    witness_determinant D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) (c.succAbove b) / (Fin.cons 1 y : Fin (ν + 1) → K) c) *
      (Fin.cons 1 y : Fin (ν + 1) → K) c ^ (ν + 1) = (-1) ^ (c : ℕ) := by
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  cases c using Fin.cases with
  | zero =>
    have e : witness_determinant D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) ((0 : Fin (ν + 1)).succAbove b) /
        (Fin.cons 1 y : Fin (ν + 1) → K) 0) = 1 := by
      unfold witness_determinant
      convert (Matrix.det_one : (1 : Matrix (Fin ν) (Fin ν) K).det = 1) using 2
      ext a b
      simp [hD, Matrix.one_apply]
    rw [e]
    simp
  | succ c' =>
    obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by have := c'.2; omega⟩
    have height_of_finite_family_nonneg : y c' ≠ 0 := hy0 c'
    have hxc : (Fin.cons 1 y : Fin (n + 1 + 1) → K) c'.succ = y c' := Fin.cons_succ _ _ _
    rw [hxc]
    have e : witness_determinant D (fun b => (Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c') =
        (-1) ^ (c' : ℕ) * (-((y c')⁻¹ ^ 2)) * ((y c')⁻¹ ^ n) := by
      unfold witness_determinant
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single c']
      · have exists_orthogonal_nilpotent_element : (Matrix.of fun a b => D a ((Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c')).submatrix
            c'.succAbove Fin.succ = (y c')⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := by
          ext a b
          have kernel_nonzero : c'.succAbove a ≠ c' := Fin.succAbove_ne c' a
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_succAbove_succ, Fin.cons_succ,
            Derivation.leibniz_div, smul_eq_mul, hD, if_neg kernel_nonzero, Fin.succAbove_right_inj, Matrix.smul_apply,
            Matrix.one_apply, mul_zero, sub_zero]
          split_ifs <;> simp only [mul_one, mul_zero, sub_zero, zero_mul] <;> field_simp
        rw [exists_orthogonal_nilpotent_element, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
        simp only [Matrix.of_apply, Fin.succ_succAbove_zero, Fin.cons_zero, Derivation.leibniz_div, smul_eq_mul,
          Derivation.map_one_eq_zero, hD, if_pos rfl, ↓reduceIte]
        ring
      · intro i _ hi
        simp [Fin.succ_succAbove_zero, Derivation.leibniz_div, hD, hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [e, Fin.val_succ, pow_succ]
    have h2 : (y c')⁻¹ ^ (2 + n) * y c' ^ (2 + n) = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ height_of_finite_family_nonneg)]
    linear_combination (-(-1 : K) ^ (c' : ℕ)) * h2

theorem iterated_deriv_algebraMap_vanishes (D' : Fin ν → Derivation κ K K) (a : κ) (l : List (Fin ν)) (hl : l ≠ []) :
    shift_deriv D' l (algebraMap κ K a) = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    rw [iterated_derivation_cons_reduction_valuation_roth_2]
    by_cases h : l = []
    · subst h
      rw [iterated_derivation_nil_reduction_valuation_roth_2]
      exact (D' i).map_algebraMap a
    · rw [ih h, map_zero]
theorem finsupp_degree_eq_list_length (α : Fin ν →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
  rfl
theorem finsupp_prod_pow_eq_degree_pow (ρ : K) (α : Fin ν →₀ ℕ) : (α.prod fun _ m => ρ ^ m) = ρ ^ α.degree := by
  rw [Finsupp.degree_apply, Finsupp.prod]
  exact Finset.prod_pow_eq_pow_sum _ _ _
theorem taylor_map_existence {D' : Fin ν → Derivation κ K K} (h : pairwise_orthogonality D') (ρ : K) : ∃ T : K →+* integer_matrix_properties ν K,
    (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧ (∀ g, (T g).coeff 0 = g) ∧
    (∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D' a g) ∧ ∀ (O : ValuationSubring K) (N : ℕ) (g : K), (∀ q : ℚ, (q : K) ∈ O) →
      (∀ l : List (Fin ν), l.length ≤ N → O.valuation (ρ ^ l.length * shift_deriv D' l g) ≤ 1) → bounded_by_m O N (T g) 1 := by
  obtain ⟨valuation_subring_integral, valuation_subring_integral_2⟩ := exists_ring_hom_exp (k := κ) h
  have := char_zero_of_algebra κ K
  have hc : ∀ g (α : Fin ν →₀ ℕ), MvPowerSeries.coeff α (valuation_subring_integral g) =
      shift_deriv D' α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K) := fun g α => by
    rw [eq_div_iff (factorial_prod_ne_zero κ K α), mul_comm, valuation_subring_integral_2]
  refine ⟨(MvPowerSeries.rescale (fun _ => ρ)).comp valuation_subring_integral, ?_, ?_, ?_, ?_⟩
  · intro a
    ext α
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C, hc]
    by_cases hα : α = 0
    · subst hα
      simp [iterated_derivation_nil_reduction_valuation_roth_2]
    · simp only [hα, ↓reduceIte]
      rw [iterated_deriv_algebraMap_vanishes D' a _ (fun h' => hα (by simpa using congrArg Multiset.toFinsupp (Multiset.toList_eq_nil.mp h'))), zero_div, mul_zero]
  · intro g
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc]
    simp [iterated_derivation_nil_reduction_valuation_roth_2]
  · intro g a
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, Finsupp.toMultiset_single]
    simp [iterated_derivation_cons_reduction_valuation_roth_2, iterated_derivation_nil_reduction_valuation_roth_2]
  · intro O N g hq hg α hα
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, finsupp_prod_pow_eq_degree_pow, mul_div_assoc', div_eq_mul_inv]
    have h1 := hg α.toMultiset.toList (by rw [finsupp_degree_eq_list_length]; exact hα)
    rw [finsupp_degree_eq_list_length] at h1
    have h2 : (((α.prod fun _ n => n.factorial : ℕ) : K))⁻¹ ∈ O := by
      have := hq (((α.prod fun _ n => n.factorial : ℕ) : ℚ))⁻¹
      push_cast at this ⊢
      exact this
    exact (O.valuation_le_one_iff _).2 (mul_mem ((O.valuation_le_one_iff _).1 h1) h2)
theorem derivation_eq_valuation_lemmas (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) :
    normalized_jacobian_ratio D₁ u = (∏ i, (u i)⁻¹) * witness_determinant D₁ u := by
  rw [normalized_jacobian_ratio, witness_determinant, ← Matrix.det_mul_row]
  congr 1
  ext a i
  simp [div_eq_inv_mul]
theorem wronskian_nonvanishing_implies_u_nonzero (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) (h : normalized_jacobian_ratio D₁ u ≠ 0) :
    witness_determinant D₁ u ≠ 0 ∧ ∀ i, u i ≠ 0 := by
  rw [derivation_eq_valuation_lemmas] at h
  refine ⟨right_ne_zero_of_mul h, fun i hi => ?_⟩
  apply left_ne_zero_of_mul h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, inv_zero])
theorem wronskian_valuation_equality_monomial_basis_wronskian_transcendence (O : ValuationSubring K) (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K)
    (h : ∀ i, O.valuation (u i) = 1) : O.valuation (normalized_jacobian_ratio D₁ u) = O.valuation (witness_determinant D₁ u) := by
  rw [derivation_eq_valuation_lemmas, map_mul, map_prod]
  simp [map_inv₀, h]
theorem valuation_power_bound_monomial_basis_wronskian_transcendence (O : ValuationSubring K) (a b : K) (n : ℕ) (ha : a ≠ 0)
    (h : O.valuation b ≤ O.valuation a ^ (2 * n)) : O.valuation (((a ^ 2)⁻¹) ^ n * b) ≤ 1 := by
  have fatou_component : O.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [map_mul, map_pow, map_inv₀, map_pow]
  calc ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation b ≤ ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation a ^ (2 * n) :=
        by gcongr
    _ = 1 := by rw [inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ fatou_component)]
theorem sup_submodule (T : K →+* integer_matrix_properties ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (r : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hr : r c = 1) :
    (linearized_coefficient_matrix fun a => T (r a)).det = (-1) ^ (c : ℕ) * ρ ^ ν * witness_determinant D₁ (fun b => r (c.succAbove b)) := by
  rw [Matrix.det_succ_row _ c, Finset.sum_eq_single 0]
  · have height_bound_bilinear : (linearized_coefficient_matrix fun a => T (r a)) c 0 = 1 := by simp [linearized_coefficient_matrix, h0, hr]
    have hsub : (linearized_coefficient_matrix fun a => T (r a)).submatrix c.succAbove (0 : Fin (ν + 1)).succAbove =
        Matrix.transpose (ρ • Matrix.of fun a b => D₁ a      (r (c.succAbove b))) := by
      ext b i
      rw [Matrix.submatrix_apply, Matrix.transpose_apply,    Matrix.smul_apply, Fin.succAbove_zero]
      simp only [linearized_coefficient_matrix, Matrix.of_apply, Fin.cons_succ,    h1, smul_eq_mul]
    rw [height_bound_bilinear, hsub, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin]
    simp only [Fin.val_zero, add_zero, mul_one, witness_determinant]
    ring
  · intro j _ hj
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ i => simp [linearized_coefficient_matrix, h1, hr]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem wronskian_determinant_ratio_formula_monomial_basis_wronskian_transcendence (T : K →+* integer_matrix_properties ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (x : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hc : x c ≠ 0) :
    (linearized_coefficient_matrix fun a => T (x a / x c)).det = (-1) ^ (c : ℕ) * ρ ^ ν * witness_determinant D₁ (fun b => x (c.succAbove b) / x c) :=
  sup_submodule T ρ D₁ h0 h1 (fun a => x a / x c) c (div_self hc)
theorem value_group_inequality (O : ValuationSubring K) (W r a b : O.ValueGroup) (j : ℕ)
    (h : W * r ^ (2 * ν) * a = 1) (hr : r ^ j ≤ b) (ha : a ≤ b) : 1 ≤ W ^ j * b ^ (j + 2 * ν) := by
  calc (1 : O.ValueGroup) = (W * r ^ (2 * ν) * a) ^ j := by rw [h, one_pow]
    _ = W ^ j * (r ^ j) ^ (2 * ν) * a ^ j := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * ν) j]
    _ ≤ W ^ j * b ^ (2 * ν) * b ^ j := by gcongr
    _ = W ^ j * b ^ (j + 2 * ν) := by rw [pow_add, mul_assoc, mul_comm (b ^ (2 * ν))]

theorem valuation_subring_power_series_existence (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, normalized_jacobian_ratio D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* integer_matrix_properties ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, bounded_by_m O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → bounded_by_m O N (T g) 1) ∧
        1 ≤ O.valuation (linearized_coefficient_matrix fun a => T (x a / x c)).det ^ j * O.valuation (normalized_jacobian_ratio D u * x c ^ (ν + 1)) ^ (j + 2 * ν) := by
  classical
  subst hx
  set x : Fin (ν + 1) → K := Fin.cons 1 y with hxd
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  have hx0 : ∀ a, x a ≠ 0 := fun a => by
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [x]
    · simp [x, hy0]
  have hjc : ∀ c : Fin (ν + 1), witness_determinant D (fun b => x (c.succAbove b) / x c) * x c ^ (ν + 1) = (-1) ^ (c : ℕ) :=
    fun c => jacobian_cons_formula hD c
  have wronskian_nonzero : ∀ c : Fin (ν + 1), witness_determinant D (fun b => x (c.succAbove b) / x c) ≠ 0 := fun c h => by
    have h' := hjc c
    rw [h, zero_mul] at h'
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h'.symm
  choose power_fourteen schmidt_subspace_bound h_schmidt_cond h_schmidt_subspace using
    (fun u hu => change_of_basis_derivations hy hD hu : ∀ u : Fin ν → K, witness_determinant D u ≠ 0 → ∃ D' : Fin ν → Derivation κ K K,
      (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ pairwise_orthogonality D' ∧ ∀ u', witness_determinant D u' = witness_determinant D u * witness_determinant D' u')
  obtain ⟨S', hS'⟩ : ∃ S' : Set K, S' = S₀ ∪ {1} ∪ Set.range (fun q : Fin (ν + 1) × Fin (ν + 1) => x q.1 / x q.2) :=
    ⟨_, rfl⟩
  have h_finite_5 : S'.Finite := hS' ▸ (hS.union (Set.finite_singleton 1)).union (Set.finite_range _)
  have h_one_mem_2 : (1 : K) ∈ S' := by rw [hS']; exact Or.inl (Or.inr rfl)
  have h_ratio_in_s : ∀ a c, x a / x c ∈ S' := fun a c => by rw [hS']; exact Or.inr ⟨(a, c), rfl⟩
  have s0_subset_s_prime : ∀ g ∈ S₀, g ∈ S' := fun g hg => by rw [hS']; exact Or.inl (Or.inl hg)
  choose bounded_integer_matrix_independent_structure h_indep_structure bounded_matrix using fun (u : Fin ν → K) (hu : witness_determinant D u ≠ 0) =>
    main_valuation_bound_existence_reduction_valuation_roth (power_fourteen u hu) u (schmidt_subspace_bound u hu) ⊤ (fun _ _ _ => Subfield.mem_top _) (fun _ => Subfield.mem_top _) S' h_finite_5
      (fun _ _ => Subfield.mem_top _) N
  obtain ⟨compose_choice, h_compose⟩ : ∃ compose_choice : (Fin ν → K) → Finset (Fin ν → K),
      compose_choice = fun u => if hu : witness_determinant D u ≠ 0 then bounded_integer_matrix_independent_structure u hu else ∅ := ⟨_, rfl⟩
  have h_compose_le : ∀ u u', u' ∈ compose_choice u → ∃ hu : witness_determinant D u ≠ 0, u' ∈ bounded_integer_matrix_independent_structure u hu := fun u u' h => by
    by_cases hu : witness_determinant D u ≠ 0
    · refine ⟨hu, ?_⟩
      have e : compose_choice u = bounded_integer_matrix_independent_structure u hu := by rw [h_compose]; exact dif_pos hu
      rwa [e] at h
    · have e : compose_choice u = ∅ := by rw [h_compose]; exact dif_neg hu
      rw [e] at h
      simp at h
  obtain ⟨Lv, h_lv, h_coverage_2⟩ : ∃ Lv : Fin (ν + 1) → ℕ → Finset (Fin ν → K),
      (∀ c, Lv c 0 = {fun b => x (c.succAbove b) / x c}) ∧ ∀ c i, Lv c (i + 1) = (Lv c i).biUnion compose_choice :=
    ⟨fun c i => Nat.rec {fun b => x (c.succAbove b) / x c} (fun _ s => s.biUnion compose_choice) i, fun _ => rfl, fun _ _ => rfl⟩
  have hinv : ∀ c i, ∀ u ∈ Lv c i, witness_determinant D u ≠ 0 ∧ ∀ k, u k ≠ 0 := by
    intro c i
    induction i with
    | zero =>
      intro u hu
      rw [h_lv, Finset.mem_singleton] at hu
      subst hu
      exact ⟨wronskian_nonzero c, fun k => div_ne_zero (hx0 _) (hx0 _)⟩
    | succ i ih =>
      intro u' hu'
      rw [h_coverage_2, Finset.mem_biUnion] at hu'
      obtain ⟨u, hu, h'⟩ := hu'
      obtain ⟨hu0, h''⟩ := h_compose_le u u' h'
      obtain ⟨h1, h2⟩ := wronskian_nonvanishing_implies_u_nonzero _ _ (h_indep_structure u hu0 u' h'').1
      exact ⟨by rw [h_schmidt_subspace u hu0 u']; exact mul_ne_zero hu0 h1, h2⟩
  refine ⟨Finset.univ.biUnion fun c => Lv c j, fun u hu => ?_, fun O hO c hc => ?_⟩
  · rw [Finset.mem_biUnion] at hu
    obtain ⟨c, -, hu⟩ := hu
    obtain ⟨h1, h2⟩ := hinv c j u hu
    rw [derivation_eq_valuation_lemmas]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (h2 k)) h1
  have reduce_polynomial_identity_to_S : ∀ u : Fin ν → K, ∃ u' : Fin ν → K, witness_determinant D u ≠ 0 → (∀ k, u k ∈ O) → ∃ hu : witness_determinant D u ≠ 0,
      u' ∈ compose_choice u ∧ (∀ k, O.valuation (u' k) = 1) ∧ 1 ≤ O.valuation (normalized_jacobian_ratio (power_fourteen u hu) u') ∧
      ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (shift_deriv (power_fourteen u hu) l g) ≤ O.valuation (normalized_jacobian_ratio (power_fourteen u hu) u') ^ (2 * l.length) := by
    intro u
    by_cases hu : witness_determinant D u ≠ 0
    · by_cases h_comap_bound : ∀ k, u k ∈ O
      · obtain ⟨u', hu', h1, h2, h3⟩ := bounded_matrix u hu O h_comap_bound 1 h_one_mem_2 one_ne_zero
        refine ⟨u', fun _ _ => ⟨hu, ?_, fun k => ?_, h2, fun l hl g hg integral_g_j => (h3 l hl).1 g hg integral_g_j⟩⟩
        · have e : compose_choice u = bounded_integer_matrix_independent_structure u hu := by rw [h_compose]; exact dif_pos hu
          rw [e]
          exact hu'
        · rcases h1 k with e | e
          · exact e
          · rw [e, map_one]
      · exact ⟨u, fun _ h => absurd h h_comap_bound⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose f hf using reduce_polynomial_identity_to_S
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → Fin ν → K, p 0 = (fun b => x (c.succAbove b) / x c) ∧ ∀ i, p (i + 1) = f (p i) :=
    ⟨fun i => f^[i] (fun b => x (c.succAbove b) / x c), rfl, fun i => Function.iterate_succ_apply' f i _⟩
  have hQ : ∀ i, p i ∈ Lv c i ∧ ∀ k, p i k ∈ O := by
    intro i
    induction i with
    | zero => exact ⟨by rw [hp0, h_lv]; exact Finset.mem_singleton_self _, fun k => by rw [hp0]; exact hc _⟩
    | succ i ih =>
      obtain ⟨hu, h1, h2, -⟩ := hf (p i) (hinv c i _ ih.1).1 ih.2
      rw [hpS]
      refine ⟨?_, fun k => (O.valuation_le_one_iff _).1 (h2 k).le⟩
      rw [h_coverage_2, Finset.mem_biUnion]
      exact ⟨p i, ih.1, h1⟩
  have hG : ∀ i, ∃ hu : witness_determinant D (p i) ≠ 0, p (i + 1) ∈ compose_choice (p i) ∧ (∀ k, O.valuation (p (i + 1) k) = 1) ∧
      1 ≤ O.valuation (normalized_jacobian_ratio (power_fourteen (p i) hu) (p (i + 1))) ∧ ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (shift_deriv (power_fourteen (p i) hu) l g) ≤ O.valuation (normalized_jacobian_ratio (power_fourteen (p i) hu) (p (i + 1))) ^ (2 * l.length) :=
    fun i => by rw [hpS]; exact hf (p i) (hinv c i _ (hQ i).1).1 (hQ i).2
  choose hu hnx hunit hR1 homogeneous_poly_deriv_at_zero using hG
  obtain ⟨weakly_in_subalgebra, mul_inv_cancel_3⟩ : ∃ weakly_in_subalgebra : ℕ → O.ValueGroup, ∀ i, weakly_in_subalgebra i = O.valuation (normalized_jacobian_ratio (power_fourteen (p i) (hu i)) (p (i + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : ℕ → O.ValueGroup, ∀ i, J i = O.valuation (witness_determinant D (p i)) * O.valuation (x c) ^ (ν + 1) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : O.valuation ((-1 : K) ^ (c : ℕ)) = 1 := by rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have j_squared_eq_neg_one : J 0 = 1 := by rw [left_kernel_of_one_minus_eps, hp0, ← map_pow, ← map_mul, hjc, hv1]
  have h_smooth_perturbation : ∀ i, J (i + 1) = J i * weakly_in_subalgebra i := fun i => by
    rw [left_kernel_of_one_minus_eps, left_kernel_of_one_minus_eps, mul_inv_cancel_3, h_schmidt_subspace (p i) (hu i) (p (i + 1)), map_mul, ← wronskian_valuation_equality_monomial_basis_wronskian_transcendence O _ _ (hunit i)]
    exact mul_right_comm _ _ _
  have h_r_exists : ∀ i, 1 ≤ weakly_in_subalgebra i := fun i => by rw [mul_inv_cancel_3]; exact hR1 i
  have h_j_product : ∀ m, J m = ∏ i ∈ Finset.range m, weakly_in_subalgebra i := by
    intro m
    induction m with
    | zero => rw [j_squared_eq_neg_one, Finset.prod_range_zero]
    | succ m ih => rw [h_smooth_perturbation, ih, Finset.prod_range_succ]
  have h_monotone_j : Monotone J := monotone_nat_of_le_succ fun i => by
    rw [h_smooth_perturbation]
    exact le_mul_of_one_le_right' (h_r_exists i)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, exists_orthogonal_nilpotent_element⟩ := (Finset.range (j' + 1)).exists_min_image weakly_in_subalgebra ⟨0, by simp⟩
  have house_pow_le_pow_house : weakly_in_subalgebra i0 ^ (j' + 1) ≤ J (j' + 1) := by
    rw [h_j_product]
    have h := Finset.pow_card_le_prod (Finset.range (j' + 1)) weakly_in_subalgebra (weakly_in_subalgebra i0) exists_orthogonal_nilpotent_element
    rwa [Finset.card_range] at h
  have h_j_le_integral : J i0 ≤ J (j' + 1) := h_monotone_j (Finset.mem_range.1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi).le
  have jacobian_ratio_nonzero : normalized_jacobian_ratio (power_fourteen (p i0) (hu i0)) (p (i0 + 1)) ≠ 0 := by
    obtain ⟨hu', h'⟩ := h_compose_le _ _ (hnx i0)
    exact (h_indep_structure (p i0) hu' _ h').1
  obtain ⟨T, h_analyticity_3, valuation_subring_integral_2, analytic_approx, h_equivariant_perm⟩ := taylor_map_existence (h_schmidt_cond (p i0) (hu i0)) ((normalized_jacobian_ratio (power_fourteen (p i0) (hu i0)) (p (i0 + 1)) ^ 2)⁻¹)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ g ∈ S', g ∈ O → bounded_by_m O N (T g) 1 := fun g hg integral_g_j =>
    h_equivariant_perm O N g hO fun l hl => valuation_power_bound_monomial_basis_wronskian_transcendence O _ _ _ jacobian_ratio_nonzero (homogeneous_poly_deriv_at_zero i0 l hl g hg integral_g_j)
  refine ⟨p (j' + 1), Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, (hQ _).1⟩, hunit j', T, h_analyticity_3, valuation_subring_integral_2,
    fun a => homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (h_ratio_in_s a c) (hc a), fun g hg integral_g_j => homogeneous_poly_eval_bound_galois_valuation_analytic_structure g (s0_subset_s_prime g hg) integral_g_j, ?_⟩
  have hlast : O.valuation (normalized_jacobian_ratio D (p (j' + 1)) * x c ^ (ν + 1)) = J (j' + 1) := by
    rw [left_kernel_of_one_minus_eps, map_mul, wronskian_valuation_equality_monomial_basis_wronskian_transcendence O _ _ (hunit j'), map_pow]
  rw [hlast]
  refine value_group_inequality O _ (weakly_in_subalgebra i0) (J i0) _ _ ?_ house_pow_le_pow_house h_j_le_integral
  rw [wronskian_determinant_ratio_formula_monomial_basis_wronskian_transcendence T _ _ valuation_subring_integral_2 analytic_approx x c (hx0 c), left_kernel_of_one_minus_eps, mul_inv_cancel_3]
  have hch := hjc c
  rw [h_schmidt_subspace (p i0) (hu i0) (fun b => x (c.succAbove b) / x c)] at hch
  have fatou_component := congrArg O.valuation hch
  rw [hv1, map_mul, map_mul, map_pow] at fatou_component
  have hr0 : O.valuation (normalized_jacobian_ratio (power_fourteen (p i0) (hu i0)) (p (i0 + 1))) ≠ 0 := (Valuation.ne_zero_iff _).2 jacobian_ratio_nonzero
  simp only [map_mul, map_pow, map_inv₀, Valuation.map_neg, map_one, one_pow, one_mul]
  calc ((O.valuation (normalized_jacobian_ratio (power_fourteen (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
        O.valuation (witness_determinant (power_fourteen (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
        O.valuation (normalized_jacobian_ratio (power_fourteen (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν) *
        (O.valuation (witness_determinant D (p i0)) * O.valuation (x c) ^ (ν + 1))
      = (((O.valuation (normalized_jacobian_ratio (power_fourteen (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
          O.valuation (normalized_jacobian_ratio (power_fourteen (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν)) *
        (O.valuation (witness_determinant D (p i0)) * O.valuation (witness_determinant (power_fourteen (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
          O.valuation (x c) ^ (ν + 1)) := by ac_rfl
    _ = 1 := by rw [fatou_component, mul_one, inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hr0)]

end
end canonical_height_and_annihilator_conjectures.growth_param_conditions.monomial_basis_wronskian_transcendence
