module
public import Proofs.valuation_height_bound_2
public import Proofs.derivation_extension_kernel
import Proofs.mv_polynomial_l1_norm_2
import Proofs.aeval_option_substitution

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace growth_derivations_and_transcendence
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))

theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (monotone_growth_bound hG) d _

theorem lower_bound_linear_growth_derivations_and_transcendence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h1 : 2 * b + 2 ≤ (b + 2) ^ 2 := by nlinarith
  exact h1.trans ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ b + 2)).trans (hG.2 b))

private theorem derivation_sum_apply_growth_derivations_and_transcendence {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem derivation_action_expansion {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.good_basis_structure_derivation_height_main o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.gen_element_of_index_schanuel_main_existence a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [derivation_sum_apply_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.coloring_product_expansion, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 2 y 1 := by
  refine ⟨X none - 1, fun h => ?_, (poly_variable_degree_bound _).sub_2 (one_is_approximable_at_every_degree 1), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 1 y 0 :=
  ⟨X none, X_ne_zero _, poly_variable_degree_bound _, by simp⟩

theorem iterate_ten_height_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : size_bound_class.entropy_admissibility G) {g m : ℕ} {k : Type} [Field k] [NumberField k]
    {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
    (hD : bounded_complexity_condition_derivation_height_main g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.good_basis_structure_derivation_height_main o ξ) {a : Fin Φ.n → Fin ω.g}
    (ha : ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) {T : Finset (Fin (r + 1))}
    (hT : IsTranscendenceBasis ℚ (fun t : T => ξ t)) (hm : g ≤ m) (hξ : ∀ l, bounded_dependence_with_constant m (fun t : T => ξ t) (ξ l))
    (i : Fin Φ.n) (l : Fin (r + 1)) : bounded_dependence_with_constant (G^[10] m) (fun t : T => ξ t) (Φ.D i (ξ l)) := by
  classical
  obtain ⟨h_extra_34, h_intro_var_38, -, -, -, -, -, h_theta_transform, -⟩ := hL
  set y : T → K := fun t => ξ t with hy
  let E : alg_indep_data_algebraic_independence_bounding := { K := K, τ := T, y := y, indep := hT.1 }
  have bound_monotone_exponent : ∀ {i j : ℕ} {x : K}, i ≤ j → bounded_dependence_with_constant (G^[i] m) y x → bounded_dependence_with_constant (G^[j] m) y x :=
    fun hij h => h.mono (iterate_monotone_teichmuller_lift_construction_3 hG hij m)
  have reduce_polynomial_identity_to_S : ∀ {i : ℕ} {x : K}, bounded_dependence_with_constant (G (G^[i] m)) y x → bounded_dependence_with_constant (G^[i + 1] m) y x := fun h => by
    rwa [Function.iterate_succ_apply']
  have place_log_norm_eq : r + 1 ≤ g := hD.2.2.2.1
  have finrank_eq_card_x : Fintype.card T ≤ m := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    rw [Fintype.card_coe]
    omega
  have subgroup_index_finite : ∀ i, m ≤ G^[i] m := fun i => Function.id_le_iterate_of_id_le (monotone_growth_bound hG) i m
  have h2 : 2 ≤ G m := le_trans (by omega) (lower_bound_linear_growth_derivations_and_transcendence hG m)
  have hθ : bounded_dependence_with_constant g y (algebraMap k K θ) := by
    obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, mu_factor.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
      rw [poly_vanishing_at_theta, map_zero] at h
      exact h.symm
  obtain ⟨b, hb⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (E := ℚ) (C := K) (K := K) hT
  have exp_nilpotent_intertiner : ∀ (D : Derivation ℚ K K) x, D x = ∑ t, D (y t) * b t x := by
    intro D x
    have hr : ∀ s, b.repr D s = D (y s) := by
      intro s
      have h := congrArg (fun D' : Derivation ℚ K K => D' (y s)) (b.sum_repr D)
      simp only [derivation_sum_apply_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul, hb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h
    conv_lhs => rw [← b.sum_repr D]
    simp only [derivation_sum_apply_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul, hr]
  have h_log_bound_32 : ∀ t l, bounded_dependence_with_constant (G^[2] m) y (b t (ξ l)) := by
    intro t l
    refine reduce_polynomial_identity_to_S (h_theta_transform E (G m) (b t) (ξ l) ⟨(finrank_eq_card_x.trans (subgroup_index_finite 1)), (finrank_eq_card_x.trans (subgroup_index_finite 1)), fun s => ?_⟩
      ((hξ l).mono (subgroup_index_finite 1)))
    change bounded_dependence_with_constant (G m) y (b t (y s))
    rw [hb]
    split_ifs
    · exact (base_case_schanuel_main_existence y).mono h2
    · exact (divisibility_at_zero_divisibility_degree_wronskian_bound y).mono (by omega)
  let M : Matrix (Fin Φ.n) T K := fun j t => ω.gen_element_of_index_schanuel_main_existence (a j) o ξ (b t)
  have hM : ∀ j t, bounded_dependence_with_constant (G^[3] m) y (M j t) := by
    intro j t
    choose q hq hqc using fun l => hD.2.2.2.2.2.2.2 (a j) o l
    let option_eval : Option (Fin (r + 1)) → K := fun o' => o'.elim (algebraMap k K θ) ξ
    have hc : ∀ l, aeval ξ (ω.c (a j) o l) = aeval option_eval (q l) := fun l => by
      rw [derivations_and_power_series_independence.aeval_option_elimination θ (q l) option_eval rfl, hqc l]
      rfl
    let w : Option (Fin (r + 1)) ⊕ Fin (r + 1) → K := Sum.elim option_eval fun l => b t (ξ l)
    let P : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ := ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
    have hP : bounded_height_number_field_structure (G^[2] m) P := by
      have h := bounded_height_number_field_structure.finsum_x Finset.univ (fun l => rename Sum.inl (q l) *
        (X (Sum.inr l) : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ))
        (fun l _ => ((hq l).rename Sum.inl).mul (poly_variable_degree_bound _))
      refine h.mono ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have wronskian_valuation_bounds_2 : G m ≤ G^[2] m := by simpa using iterate_monotone_teichmuller_lift_construction_3 hG (by omega : 1 ≤ 2) m
      have := lower_bound_linear_growth_derivations_and_transcendence hG m
      omega
    have hx : M j t = aeval w P := by
      simp only [M, P, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc l]
      rfl
    refine reduce_polynomial_identity_to_S ((h_intro_var_38 E (G^[2] m) _).1 w (M j t) (fun v => ?_)
      ⟨P, 1, hP, one_is_approximable_at_every_degree _, by simp, by rw [map_one, one_mul, hx]⟩)
    rcases v with (_ | l) | l
    · exact hθ.mono (hm.trans (subgroup_index_finite 2))
    · exact (hξ l).mono (subgroup_index_finite 2)
    · exact h_log_bound_32 t l
  let N : Matrix T (Fin Φ.n) K := fun t i => Φ.D i (ξ t)
  have complex_sign_to_zmod2 : ∀ (D : Derivation k K K) j, ω.gen_element_of_index_schanuel_main_existence (a j) o ξ D = ∑ t, M j t * D (y t) := by
    intro D j
    have hx : ∀ x, D x = ∑ t, D (y t) * b t x := fun x => exp_nilpotent_intertiner (D.restrictScalars ℚ) x
    calc ω.gen_element_of_index_schanuel_main_existence (a j) o ξ D = ∑ l', aeval ξ (ω.c (a j) o l') * ∑ t, D (y t) * b t (ξ l') :=
          Finset.sum_congr rfl fun l' _ => by rw [hx (ξ l')]
      _ = ∑ t, M j t * D (y t) := by
          simp only [M, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l' _ => by ring
  have hMN : M * N = 1 := by
    ext j i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := complex_sign_to_zmod2 (Φ.D i') j
    rw [Φ.coloring_product_expansion, ha] at h
    rw [← h]
    by_cases hij : i' = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hNM : N * M = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := ℚ) (C := k) (K := K) (b t) fun f =>
      derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure (b t) (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
    have hvb : (⇑v : K → K) = ⇑(b t) := funext boolean_component_weight
    have hrep : ∀ j, Φ.D.repr v j = M j t := by
      intro j
      have h := derivation_action_expansion Φ v (a j)
      simp only [ha, apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h
      rw [← h]
      change ω.gen_element_of_index_schanuel_main_existence (a j) o ξ v = ω.gen_element_of_index_schanuel_main_existence (a j) o ξ (b t)
      rw [hvb]
    have hvx : v (ξ s) = ∑ j, M j t * Φ.D j (ξ s) := by
      conv_lhs => rw [← Φ.D.sum_repr v]
      simp only [derivation_sum_apply_growth_derivations_and_transcendence, Derivation.smul_apply, smul_eq_mul, hrep]
    rw [boolean_component_weight] at hvx
    change b t (y s) = _ at hvx
    rw [hb] at hvx
    simp only [N]
    rw [show (∑ j, Φ.D j (ξ s) * M j t) = ∑ j, M j t * Φ.D j (ξ s) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, ← hvx]
    by_cases hst : s = t
    · subst hst
      simp
    · simp [hst, Ne.symm hst]
  have hcard : Fintype.card T = Φ.n := by
    let f : (T → K) ≃ₗ[K] (Fin Φ.n → K) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one]) (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  let e : Fin Φ.n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let M' : Matrix (Fin Φ.n) (Fin Φ.n) K := M.submatrix id e
  have m_bound : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have det_bound_divisibility : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse m_bound
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv m_bound, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  have h_card_le_n : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin, ← hcard]
    exact finrank_eq_card_x.trans (subgroup_index_finite 3)
  have h3 : 2 ≤ G^[3] m := h2.trans (by simpa using iterate_monotone_teichmuller_lift_construction_3 hG (by omega : 1 ≤ 3) m)
  have hM' : ∀ (A : Matrix (Fin Φ.n) (Fin Φ.n) K), (∀ j j', A j j' = M' j j' ∨ A j j' = 0 ∨ A j j' = 1) →
      bounded_dependence_with_constant (G^[4] m) y A.det := by
    intro A hA
    refine reduce_polynomial_identity_to_S ((h_intro_var_38 E (G^[3] m) (Fin Φ.n)).2 A h_card_le_n fun j j' => ?_)
    rcases hA j j' with h | h | h <;> rw [h]
    · exact hM j (e j')
    · exact (divisibility_at_zero_divisibility_degree_wronskian_bound y).mono (by omega)
    · exact (base_case_schanuel_main_existence y).mono h3
  have h_bounded_dep_28 : ∀ t, bounded_dependence_with_constant (G^[6] m) y (N t i) := by
    intro t
    rw [hN t]
    have hd := hM' M' fun j j' => Or.inl rfl
    have hu := hM' (M'.updateRow i (Pi.single (e.symm t) 1)) fun j j' => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have hinv := reduce_polynomial_identity_to_S (h_extra_34 E (G^[4] m) _ _ hd hd).2.2.2.1
    exact reduce_polynomial_identity_to_S (h_extra_34 E (G^[5] m) _ _ hinv (bound_monotone_exponent (by omega) hu)).2.1
  refine bound_monotone_exponent (by omega : 7 ≤ 10) (reduce_polynomial_identity_to_S (h_theta_transform E (G^[6] m) ((Φ.D i).restrictScalars ℚ) (ξ l)
    ⟨finrank_eq_card_x.trans (subgroup_index_finite 6), finrank_eq_card_x.trans (subgroup_index_finite 6), fun s => h_bounded_dep_28 s⟩ ((hξ l).mono (subgroup_index_finite 6))))

end growth_derivations_and_transcendence
end valuation_height_bounds_4.derivation_height_main
