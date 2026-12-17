module
public import Proofs.derivation_basis_decomposition
import Proofs.mv_polynomial_l1_norm_2
import Proofs.aeval_option_substitution

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_basis_and_linear_systems
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 1 y 0 :=
  ⟨X none, X_ne_zero _, poly_variable_degree_bound _, by simp⟩

private theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 1 y 1 := by
  have hX : mv_polynomial_l1_norm_polynomial_l1_norm_height (X none : MvPolynomial (Option τ) ℤ) = 1 := mv_polynomial_l1_norm_monomial _ _
  have h1 : mv_polynomial_l1_norm_polynomial_l1_norm_height (1 : MvPolynomial (Option τ) ℤ) = 1 := by
    simpa using mv_polynomial_l1_norm_monomial (0 : Option τ →₀ ℕ) (1 : ℤ)
  refine ⟨X none - 1, fun h => ?_, (bounded_iff_degree_and_coeff_sum).2 ⟨(totalDegree_sub _ _).trans ?_, ?_⟩, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · simp
  · rw [sub_eq_add_neg]
    refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
    rw [mv_polynomial_l1_norm_neg, hX, h1]
    norm_num

theorem iterate_ten_height_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (S : number_field_setup) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (σ : Fin n → Fin S.ω.g) (complex_sign_to_zmod2 : ∀ i j, S.derivation_component (D i) P (σ j) = if i = j then 1 else 0)
    (h_dual_deriv_2 : ∀ i j, D i (algebraMap C Ω (Γ.u j)) = 0)
    (h_deformation : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      D' = ∑ s, S.derivation_component D' P (σ s) • D s) (i : Fin n) (l : Fin (S.r + 1)) :
    bounded_dependence_with_constant (G^[3] g) (Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t) (D i (ξ l)) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨-, h_intro_var_38, -, -, -, -, -, h_theta_transform, -⟩ := hT.1
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t
  let E : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := y, indep := Γ.basis.1 }
  have h_g_dominates : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have place_log_norm_eq : S.r + 1 ≤ g := hD.2.2.2.1
  have h_symplectic_invariance : Fintype.card Γ.T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using Finset.card_le_univ Γ.T
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ g := by
    have h1 := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hg1 : 1 ≤ g := by omega
  have hθ : bounded_dependence_with_constant g y (algebraMap S.k Ω θ) := by
    obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, mu_factor.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k Ω).toIntAlgHom μ
      rw [poly_vanishing_at_theta, map_zero] at h
      exact h.symm
  have : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have h_exists_16 : ∀ f : S.E, IsAlgebraic ℚ (algebraMap S.E Ω f) := fun f =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
  have hb : ∀ t : Γ.T, ∃ v : Derivation S.E Ω Ω,
      ∀ s, v (y s) = Sum.elim (fun _ => (0 : Ω)) (fun t' : Γ.T => if t' = t then 1 else 0) s := by
    intro t
    obtain ⟨D₀, h_eventually_2⟩ := derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (E := ℚ) (C := Ω) (K := Ω) Γ.basis.1
      (Sum.elim (fun _ => (0 : Ω)) fun t' : Γ.T => if t' = t then 1 else 0)
    obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := ℚ) (C := S.E) (K := Ω) D₀ fun f =>
      derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure D₀ (h_exists_16 f)
    exact ⟨v, fun s => (boolean_component_weight _).trans (h_eventually_2 s)⟩
  choose b hb using hb
  have hbu : ∀ t j, b t (algebraMap C Ω (Γ.u j)) = 0 := fun t j => hb t (Sum.inl j)
  have h_kahler_eq : ∀ t t' : Γ.T, b t (ξ t') = if t' = t then 1 else 0 := fun t t' => hb t (Sum.inr t')
  have h_log_bound_32 : ∀ (t : Γ.T) (l : Fin (S.r + 1)), bounded_dependence_with_constant (G g) y (b t (ξ l)) := by
    intro t l
    refine h_theta_transform E g ((b t).restrictScalars ℚ) (ξ l) ⟨hcard, hcard, fun s => ?_⟩ (Γ.size l)
    change bounded_dependence_with_constant g y (b t (y s))
    rw [hb t s]
    rcases s with j | t'
    · exact (divisibility_at_zero_divisibility_degree_wronskian_bound y).mono hg1
    · simp only [Sum.elim_inr]
      split_ifs
      · exact (base_case_schanuel_main_existence y).mono hg1
      · exact (divisibility_at_zero_divisibility_degree_wronskian_bound y).mono hg1
  have exp_nilpotent_intertiner : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      ∀ x, D' x = ∑ t : Γ.T, D' (ξ t) * b t x := by
    intro D' hD' x
    let D'' : Derivation S.E Ω Ω := D' - ∑ t : Γ.T, D' (ξ t) • b t
    have size_l_bound : ∀ z, D'' z = D' z - ∑ t : Γ.T, D' (ξ t) * b t z := fun z => by
      simp only [D'', Derivation.sub_apply, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul]
    have h0 : D'' x = 0 := by
      refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D''.restrictScalars ℚ) (S := Set.range y) ?_
        (Γ.basis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j | t', rfl⟩
      · change D'' (algebraMap C Ω (Γ.u j)) = 0
        rw [size_l_bound, hD' j, Finset.sum_eq_zero fun t _ => by rw [hbu t j, mul_zero], sub_zero]
      · change D'' (ξ t') = 0
        rw [size_l_bound, Finset.sum_eq_single t' (fun t _ ht => by rw [h_kahler_eq t t', if_neg (Ne.symm ht), mul_zero])
          (by simp), h_kahler_eq, if_pos rfl, mul_one, sub_self]
    rw [size_l_bound] at h0
    exact sub_eq_zero.1 h0
  have h_tuple_eq_2 : ∀ (D' : Derivation S.E Ω Ω) a, S.derivation_component D' P a = ∑ l, aeval ξ (S.ω.c a o l) * D' (ξ l) :=
    fun D' a => derivation_evaluation_formula_derivation_basis_and_linear_systems S Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds Γ.map_4 D' a
  let M : Matrix (Fin n) Γ.T Ω := fun s t => S.derivation_component (b t) P (σ s)
  let N : Matrix Γ.T (Fin n) Ω := fun t i => D i (ξ t)
  have hNM : N * M = 1 := by
    ext t' t
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := DFunLike.congr_fun (h_deformation (b t) (hbu t)) (ξ t')
    rw [sum_derivations_apply_pointwise_growth_derivations_and_transcendence, h_kahler_eq] at h
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    simp only [N, M]
    rw [h]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hMN : M * N = 1 := by
    ext s i'
    have h1 : (if s = i' then (1 : Ω) else 0) = S.derivation_component (D i') P (σ s) := by
      rw [complex_sign_to_zmod2 i' s]
      by_cases h : s = i'
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [Matrix.mul_apply, Matrix.one_apply, h1]
    simp only [M, N, h_tuple_eq_2, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [exp_nilpotent_intertiner (D i') (h_dual_deriv_2 i') (ξ l), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have finrank_eq_card_x : Fintype.card Γ.T = n := by
    let f : (Γ.T → Ω) ≃ₗ[Ω] (Fin n → Ω) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  have hn : n ≤ g := by omega
  let e : Fin n ≃ Γ.T := (Fintype.equivFinOfCardEq finrank_eq_card_x).symm
  let M' : Matrix (Fin n) (Fin n) Ω := M.submatrix id e
  have m_bound : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have det_bound_divisibility : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse m_bound
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv m_bound, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  choose q hq hqc using fun s l => hD.2.2.2.2.2.2.2 (σ s) o l
  let option_eval : Option (Fin (S.r + 1)) → Ω := fun o' => o'.elim (algebraMap S.k Ω θ) ξ
  have hc : ∀ s l, aeval ξ (S.ω.c (σ s) o l) = aeval option_eval (q s l) := fun s l => by
    rw [derivations_and_power_series_independence.aeval_option_elimination θ (q s l) option_eval rfl, hqc s l]
    rfl
  let w : Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1)) → Ω := Sum.elim option_eval fun p => b p.1 (ξ p.2)
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ) :=
    fun s s' => ∑ l, rename Sum.inl (q s l) * X (Sum.inr (e s', l))
  have hA : A.map (aeval w) = M' := by
    ext s s'
    change aeval w (A s s') = S.derivation_component (b (e s')) P (σ s)
    rw [h_tuple_eq_2]
    simp only [A, map_sum, map_mul, aeval_rename, aeval_X]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hc s l]
    rfl
  have prod_in_weight_submodule : ∀ s s', bounded_height_number_field_structure (2 * g + 1) (A s s') := by
    intro s s'
    have h := bounded_height_number_field_structure.finsum_x Finset.univ (fun l => rename Sum.inl (q s l) *
      (X (Sum.inr (e s', l)) : MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ))
      (fun l _ => ((hq s l).rename Sum.inl).mul (poly_variable_degree_bound _))
    refine h.mono ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have det_bound : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      (∀ s s', bounded_height_number_field_structure (2 * g + 1) (B s s')) → bounded_height_number_field_structure (G g) B.det := by
    intro B hB
    refine (bounded_height_number_field_structure.det B hB).mono ?_
    rw [Fintype.card_fin]
    calc n * (2 * g + 1 + n) ≤ (g + 2) * (3 * (g + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) * (g + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have is_unit_preserved_under_ring_map : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      aeval w B.det = (B.map (aeval w)).det := fun B => RingHom.map_det (aeval w).toRingHom B
  have h_log_le_transfer : ∀ t, bounded_rational_expression (G g) w (N t i) := by
    intro t
    let B := A.updateRow i (Pi.single (e.symm t) 1)
    have hB : B.map (aeval w) = M'.updateRow i (Pi.single (e.symm t) 1) := by
      ext s s'
      simp only [B, Matrix.map_apply, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      · exact congrFun (congrFun hA s) s'
    have h_extra_bound_4 : ∀ s s', bounded_height_number_field_structure (2 * g + 1) (B s s') := by
      intro s s'
      simp only [B, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact one_is_approximable_at_every_degree _
        · exact height_zero_polynomial_l1_norm_height _
      · exact prod_in_weight_submodule s s'
    refine ⟨B.det, A.det, det_bound B h_extra_bound_4, det_bound A prod_in_weight_submodule, ?_, ?_⟩
    · rw [is_unit_preserved_under_ring_map, hA]
      exact det_bound_divisibility
    · rw [is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, hA, hB, hN t, mul_inv_cancel_left₀ det_bound_divisibility]
  have hw : ∀ v, bounded_dependence_with_constant (G g) y (w v) := by
    rintro ((_ | l) | ⟨t, l⟩)
    · exact hθ.mono (h_g_dominates g)
    · exact (Γ.size l).mono (h_g_dominates g)
    · exact h_log_bound_32 t l
  have h_family_bound : ∀ t, bounded_dependence_with_constant (G (G g)) y (N t i) := fun t => (h_intro_var_38 E (G g) _).1 w (N t i) hw (h_log_le_transfer t)
  have g_le_g_g : g ≤ G (G g) := (h_g_dominates g).trans (h_g_dominates (G g))
  show bounded_dependence_with_constant (G (G (G g))) y (D i (ξ l))
  refine h_theta_transform E (G (G g)) ((D i).restrictScalars ℚ) (ξ l) ⟨hcard.trans g_le_g_g, hcard.trans g_le_g_g, fun v => ?_⟩
    ((Γ.size l).mono g_le_g_g)
  rcases v with j | t
  · change bounded_dependence_with_constant (G (G g)) y (D i (algebraMap C Ω (Γ.u j)))
    rw [h_dual_deriv_2 i j]
    exact (divisibility_at_zero_divisibility_degree_wronskian_bound y).mono (hg1.trans g_le_g_g)
  · exact h_family_bound t

end valuation_height_bounds_4.derivation_height_main.derivation_basis_and_linear_systems
