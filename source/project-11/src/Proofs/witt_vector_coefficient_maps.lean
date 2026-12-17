import Proofs.witt_bound_pred_props
import Proofs.teichmuller_lift_precision
import Proofs.teichmuller_monomial_valuation
import Proofs.graded_submodule_witt_vectors
import Proofs.witt_verschiebung_frobenius

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem witt_pow_coeff_zero {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply]

private abbrev witt_vector_eval_at_index (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev witt_vector_const_map : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_proj_eq (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (witt_vector_eval_at_index i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem witt_vector_eval_injective {a b : WittVector p (Fin N → Ω)}
    (h : ∀ i, witt_vector_eval_at_index i a = witt_vector_eval_at_index i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_proj_eq, coeff_proj_eq, h]

private theorem witt_vector_eval_const_roundtrip (i : Fin N) (a : WittVector p Ω) :
    witt_vector_eval_at_index i (witt_vector_const_map a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_vector_mk_coeff_roundtrip (i : Fin N) (f : Fin N → WittVector p Ω) :
    witt_vector_eval_at_index i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem witt_vector_map_eval_commute (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    witt_vector_eval_at_index i ((q.map witt_vector_const_map).eval t) = q.eval (witt_vector_eval_at_index i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (witt_vector_eval_at_index (p := p) (Ω := Ω) i).comp witt_vector_const_map = RingHom.id _ :=
    RingHom.ext (witt_vector_eval_const_roundtrip i)
  rw [this, Polynomial.map_id]

private theorem coeff_zero_of_sum_powers {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), witt_vector_const_map (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← WittVector.constantCoeff_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff]
  rfl

end Roots

private theorem field_polynomial_division_identity {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem main_existence_bound_theorem_valuation_filtration_witt_vectors (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type)
      [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : computable_with_exp_bound K fun _ : ζ => n) (y : Ω),
      (∀ i, (derivative_product_eval_times_element ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, derivative_product_eval_times_element ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ witt_vector_weight_submodule p K n x k' := by
  obtain ⟨c₂, hc₂⟩ := teichmuller_lift_bound_result N 2 n
  obtain ⟨c₄, hc₄⟩ := teichmuller_lift_bound_result 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p _ K _ _ η ζ Ω _ _ x ε Z a R y hw hx morphism_evaluation_at_points h_intro_var_17 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have gen : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)) (l : ι),
      witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (F l) := fun F l => by
    rw [Nat.cast_one]; exact one_in_finite_support_ideal K n F l
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have h_g_le_n : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : Fin N → Ω, v = fun i => (derivative_product_eval_times_element ε i).coeff 0 := ⟨_, rfl⟩
  have v_eq_de : ∀ i, v i = d i * e i := fun i => by
    simp only [boolean_component_weight, hd, he, derivative_product_eval_times_element, ← hg, WittVector.mul_coeff_zero]
  have cons_le_sum_pairs : ∀ i, v i ≠ 0 := fun i => by rw [boolean_component_weight]; exact hw i
  have moller_character_formula : ∀ i, d i ≠ 0 := fun i => left_ne_zero_of_mul (v_eq_de i ▸ cons_le_sum_pairs i)
  have he0 : ∀ i, e i ≠ 0 := fun i => right_ne_zero_of_mul (v_eq_de i ▸ cons_le_sum_pairs i)
  obtain ⟨u₀, h_u0_le_u⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, h_u0_le_u]; exact mul_inv_cancel₀ (cons_le_sum_pairs i)
  have h_deg : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (witt_vector_const_map (x l))) →
        ∀ m, witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) ((g.map witt_vector_const_map).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · rw [hm, show g.coeff N = 1 from h_g_le_n ▸ hgm.coeff_natDegree, map_one]
      simpa using (zero_in_finite_support_ideal K n F 1).mono (Nat.cast_nonneg 1)
    · rw [coeff_eq_zero_of_natDegree_lt (h_g_le_n ▸ hm), map_zero]; exact witt_bound_zero K n F _
  have h_witt_vector : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (witt_vector_const_map (x l))) →
        ∀ m, witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (((derivative g).map witt_vector_const_map).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using zero_in_finite_support_ideal K n F (m + 1)
    simpa using (h_deg F hF (m + 1)).mul h1
  have nat_degree_bound_2 : (g.map (witt_vector_const_map (N := N))).natDegree ≤ N := natDegree_map_le.trans h_g_le_n.le
  have term_vblmqd : ((derivative g).map (witt_vector_const_map (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [h_g_le_n]; exact Nat.sub_le N 1))
  have h_witt_vector_prop_3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((1 : ℕ) : ℝ) (witt_vector_const_map (x l))) →
        witt_coefficient_membership_valuation_filtration_witt_vectors p K n F ((N + 1) * 1 : ℕ)
          (((derivative g).map witt_vector_const_map).eval (WittVector.teichmuller p e)) :=
    fun F coroot_commutes_with_other_e hF => witt_coefficient_membership_valuation_filtration_witt_vectors.eval _ (h_witt_vector F hF) coroot_commutes_with_other_e term_vblmqd
  have h_divides : (((derivative g).map witt_vector_const_map).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [coeff_proj_eq, witt_vector_map_eval_commute]
      simp only [witt_vector_eval_at_index, WittVector.map_teichmuller, hd]
      exact multivariate_polynomial_homogeneous.witt_vector_arithmetic.eval_coeff_zero_depends_on_coeff_zero_witt_vector_arithmetic _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map witt_vector_const_map).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, h_divides, WittVector.teichmuller_coeff_zero]
    funext i; exact (v_eq_de i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => witt_vector_const_map (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have h_tich_coeff_bound : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₁ none
  have teichmuller_coeff_bound : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := gen F₂ none
  have h_teichmuller_bound : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₂ (some none)
  have h_poly_comb_heights_2 : ∀ l, witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₁ ((1 : ℕ) : ℝ) (witt_vector_const_map (x l)) := fun l => gen F₁ (some l)
  have poly_comb_prop_heights : ∀ l, witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ ((1 : ℕ) : ℝ) (witt_vector_const_map (x l)) :=
    fun l => gen F₂ (some (some l))
  have hv₁ : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := ((h_witt_vector_prop_3 F₁ h_tich_coeff_bound h_poly_comb_heights_2).mul h_tich_coeff_bound).witt_bound_teichmuller_valuation_filtration_witt_vectors
    rw [hΛ] at h
    exact h.mono (Nat.cast_le.2 (by omega))
  set matrix_inverse_pair := ((derivative g).map witt_vector_const_map).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with h_matrix_inverse
  have hI : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ ((N + 2 : ℕ) : ℝ) matrix_inverse_pair :=
    ((h_witt_vector_prop_3 F₂ h_teichmuller_bound poly_comb_prop_heights).mul teichmuller_coeff_bound).mono (Nat.cast_le.2 (by omega))
  have hI0 : matrix_inverse_pair.coeff 0 = fun i => (e i)⁻¹ := by
    rw [h_matrix_inverse, WittVector.mul_coeff_zero, h_divides, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, h_u0_le_u]
    rw [v_eq_de i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (moller_character_formula i), one_mul]
  set witt_vector : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with h_witt_vector_def
  have hε0 : witt_vector.coeff 0 = e := by rw [h_witt_vector_def, WittVector.coeff_mk, he]
  have h_coeff_zero_7 : (((derivative g).map witt_vector_const_map).eval witt_vector).coeff 0 = d := funext fun i => by
    rw [coeff_proj_eq, witt_vector_map_eval_commute, h_witt_vector_def, witt_vector_mk_coeff_roundtrip, hd]
  have h_epsilon_bound : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ c₂ witt_vector := by
    refine hc₂ p K _ _ F₂ (g.map witt_vector_const_map) witt_vector (e * u₀) nat_degree_bound_2
      (fun m => (h_deg F₂ poly_comb_prop_heights m).mono (by norm_num)) ?_ ?_ ?_ ?_
    · refine witt_vector_eval_injective fun i => ?_
      rw [witt_vector_map_eval_commute, h_witt_vector_def, witt_vector_mk_coeff_roundtrip, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, h_coeff_zero_7]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, h_u0_le_u]
      rw [v_eq_de i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (moller_character_formula i)]
    · rw [hε0]; exact h_teichmuller_bound.mono (by norm_num)
    · rw [map_mul]; exact (h_teichmuller_bound.mul teichmuller_coeff_bound).mono (by norm_num)
  set modular_family_torsion : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with h_is_hermitian
  have h_z_nonneg : ∀ w, (∑ j : Fin (M + 1), witt_vector_const_map (x (a w j)) * matrix_inverse_pair ^ (j : ℕ)).coeff 0 =
      (modular_family_torsion w).coeff 0 := fun w => by
    funext i
    rw [coeff_zero_of_sum_powers, hI0]
    simp only [h_is_hermitian, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (morphism_evaluation_at_points i w)
    simp only [map_mul, map_pow, map_sum, WittVector.constantCoeff_apply] at hz
    exact field_polynomial_division_identity _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ c₄ (modular_family_torsion w) := fun w => by
    have hA : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ (M * c₂ : ℕ) (witt_vector ^ M) := h_epsilon_bound.pow M
    have hB : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), witt_vector_const_map (x (a w j)) * witt_vector ^ (M - j))) :=
      witt_coefficient_membership_valuation_filtration_witt_vectors.tag_negate <| predicate_additive_on_finset_sum _ _ fun j _ => ((poly_comb_prop_heights _).mul (h_epsilon_bound.pow (M - j))).mono
        (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : witt_coefficient_membership_valuation_filtration_witt_vectors p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), witt_vector_const_map (x (a w j)) * matrix_inverse_pair ^ (j : ℕ)) :=
      predicate_additive_on_finset_sum _ _ fun j _ => ((poly_comb_prop_heights _).mul (hI.pow j)).mono (Nat.cast_le.2
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _))
    refine hc₄ p K _ _ F₂
      (C (witt_vector ^ M) * X + C (-(∑ j : Fin (M + 1), witt_vector_const_map (x (a w j)) * witt_vector ^ (M - j))))
      (modular_family_torsion w) ((matrix_inverse_pair ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine witt_coefficient_membership_valuation_filtration_witt_vectors.add ?_ ?_
      · split_ifs
        · exact hA.mono (Nat.cast_le.2 ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)))
        · exact witt_bound_zero K n F₂ _
      · split_ifs
        · exact hB.mono (Nat.cast_le.2 (Nat.le_add_right _ _))
        · exact witt_bound_zero K n F₂ _
    · refine witt_vector_eval_injective fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, h_witt_vector_def, h_is_hermitian, witt_vector_mk_coeff_roundtrip,
        witt_vector_eval_const_roundtrip]
      rw [morphism_evaluation_at_points i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [witt_pow_coeff_zero, witt_pow_coeff_zero, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← h_z_nonneg w]
      exact hΨ.witt_bound_teichmuller_valuation_filtration_witt_vectors.mono
        (Nat.cast_le.2 (Nat.add_le_add_right (Nat.le_add_right 1 _) _))
    · exact (hI.pow M).witt_bound_teichmuller_valuation_filtration_witt_vectors.mono (Nat.cast_le.2 (Nat.le_add_left _ _))
  have h_ev_eq_3 : ev K (fun _ : ζ => n) modular_family_torsion R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ modular_family_torsion R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ witt_vector_weight_submodule p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := norm_inequality_finite_support hZc k (Submodule.mem_map_of_mem h_intro_var_17)
    rw [AlgHom.toLinearMap_apply, h_ev_eq_3] at h
    exact valuation_monotone_witt_vector_valuation_filtration_2 p K n F₂ (by push_cast; linarith) h
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := inverse_teichmuller_submodule_bound_holds p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have h_coeff_exists : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, WittVector.constantCoeff_apply]
  have h1 : (∑ i, derivative_product_eval_times_element ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_pow, WittVector.constantCoeff_apply, boolean_component_weight]
  rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
  convert witt_vector_transfer_valuation_filtration_witt_vectors x e hn h_coeff_exists nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat using 2 with i
  simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
