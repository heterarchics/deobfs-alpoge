module

public import Proofs.jacobian_krull_dimension

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private lemma aeval_mem_gen {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K)
    (P : MvPolynomial (Fin a) ℤ) : aeval y P ∈ gen y := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp =>
    simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)

private lemma gen_element_is_fraction {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) {c : K}
    (hc : c ∈ gen y) :
    ∃ P D : MvPolynomial (Fin a) ℤ, aeval y D ≠ 0 ∧ aeval y P = aeval y D * c := by
  change c ∈ IntermediateField.adjoin ℚ (Set.range y) at hc
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, by simp, by simp⟩
  | algebraMap q =>
    have hd : ((q.den : ℤ) : K) ≠ 0 := by exact_mod_cast q.den_nz
    refine ⟨C q.num, C (q.den : ℤ), by simp, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast at hd ⊢
    field_simp
  | add x z hx hz ihx ihz =>
    obtain ⟨P₁, D₁, h₁, e₁⟩ := ihx
    obtain ⟨P₂, D₂, h₂, e₂⟩ := ihz
    refine ⟨P₁ * D₂ + P₂ * D₁, D₁ * D₂, by simp [h₁, h₂], ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | inv x hx ih =>
    obtain ⟨P, D, h, e⟩ := ih
    by_cases hx0 : x = 0
    · exact ⟨0, 1, by simp, by simp [hx0]⟩
    · refine ⟨D, P, ?_, ?_⟩
      · rw [e]
        exact mul_ne_zero h hx0
      · rw [e]
        field_simp
  | mul x z hx hz ihx ihz =>
    obtain ⟨P₁, D₁, h₁, e₁⟩ := ihx
    obtain ⟨P₂, D₂, h₂, e₂⟩ := ihz
    refine ⟨P₁ * P₂, D₁ * D₂, by simp [h₁, h₂], ?_⟩
    simp only [map_mul, e₁, e₂]
    ring

private lemma lift_gen_poly_to_fraction {K : Type} [Field K] [CharZero K] {a N : ℕ} (y : Fin a → K)
    (p : MvPolynomial (Fin N) (gen y)) :
    ∃ (D : MvPolynomial (Fin a) ℤ) (G : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ)),
      aeval y D ≠ 0 ∧
        map (aeval y).toRingHom G = C (aeval y D) * map (algebraMap (gen y) K) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    obtain ⟨P, D, hD, e⟩ := gen_element_is_fraction y c.2
    refine ⟨D, monomial u P, hD, ?_⟩
    rw [map_monomial, map_monomial, C_mul_monomial]
    exact congrArg _ e
  | add p q hp hq =>
    obtain ⟨D₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨D₂, G₂, h₂, e₂⟩ := hq
    refine ⟨D₁ * D₂, C D₂ * G₁ + C D₁ * G₂, by simp [h₁, h₂], ?_⟩
    simp only [map_add, map_mul, map_C, e₁, e₂]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

private lemma pderiv_chain_rule_kahler_differential_scheme_theory {R V ι : Type} [CommRing R] [Fintype ι]
    (f : R →+* MvPolynomial V ℤ) (ξ : ι → MvPolynomial V ℤ) (z : V)
    (hz : ∀ r, pderiv z (f r) = 0) (p : MvPolynomial ι R) :
    pderiv z (eval₂Hom f ξ p) = ∑ j, eval₂Hom f ξ (pderiv j p) * pderiv z (ξ j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [hz]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h1 : ∀ i, pderiv i (p * X j) =
        p * Pi.single (M := fun _ => MvPolynomial ι R) i 1 j + X j * pderiv i p := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
    simp only [h1, map_mul, map_add, eval₂Hom_X', Derivation.leibniz, smul_eq_mul, hp, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, apply_ite (eval₂Hom f ξ), map_zero,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.mul_sum]
    ring_nf

private lemma pderiv_rename_inl_zero_kahler_differential_scheme_theory {α β : Type} (z : β) (r : MvPolynomial α ℤ) :
    pderiv (Sum.inr z) (rename (Sum.inl : α → α ⊕ β) r) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename Sum.inl r h
  simp at this

theorem valuation_ring_jacobian_property_main : valuation_ring_jacobian_property := by
  classical
  intro K _ _ a n N y x htop g e hg hΔ
  choose D G hD hG using fun i => lift_gen_poly_to_fraction y (g i)
  set φ : MvPolynomial (Fin a) ℤ →+* K := (aeval y).toRingHom with hφ
  set ψ : (gen y) →+* K := algebraMap (gen y) K with hψ
  set Dc : MvPolynomial (Fin a) ℤ := ∏ i, D i with hdc_2
  have h_phi_nonzero_2 : φ Dc ≠ 0 := by
    rw [hdc_2, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hD i
  set Gc : Fin (N - n) → MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) :=
    fun k => C (∏ j ∈ Finset.univ.erase k, D j) * G k with h_prod_factor
  have h_continuous_on_2 : ∀ k, map φ (Gc k) = C (φ Dc) * map ψ (g k) := by
    intro k
    simp only [h_prod_factor, map_mul, map_C]
    rw [hG k, ← mul_assoc, ← C_mul]
    congr 2
    rw [hdc_2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), map_mul]
    rfl
  set ev : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) →+* K := eval₂Hom φ x with eval_eq_2
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ q, ev q = eval x (map φ q) := fun q => (eval_map _ _ _).symm
  have h_aeval_zero_8 : ∀ q : MvPolynomial (Fin N) (gen y), aeval x q = eval x (map ψ q) := by
    intro q
    rw [aeval_def, eval_map]
  have hentry : ∀ k l, ev (pderiv (e l) (Gc k)) = φ Dc * aeval x (pderiv (e l) (g k)) := by
    intro k l
    rw [homogeneous_form_eval_diophantine_approximation_main_2, ← pderiv_map, h_continuous_on_2, pderiv_C_mul, pderiv_map, map_mul, eval_C, h_aeval_zero_8]
  have complex_sign_to_zmod2 : ∀ k, ev (Gc k) = 0 := by
    intro k
    rw [homogeneous_form_eval_diophantine_approximation_main_2, h_continuous_on_2, map_mul, eval_C, ← h_aeval_zero_8, hg k, mul_zero]
  set pderiv_det := (Matrix.of fun k l => pderiv (e l) (Gc k)).det with h_is_homogeneous_2
  set δ := ev pderiv_det with h_det_eq_6
  have hδ : δ = φ Dc ^ (N - n) * aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det := by
    rw [h_det_eq_6, h_is_homogeneous_2, RingHom.map_det, AlgHom.map_det]
    have : ev.mapMatrix (Matrix.of fun k l => pderiv (e l) (Gc k)) =
        φ Dc • (aeval x).mapMatrix (Matrix.of fun i j => pderiv (e j) (g i)) := by
      ext k l
      simp [hentry]
    rw [this, Matrix.det_smul, Fintype.card_fin]
  have h_delta_nonneg : δ ≠ 0 := by
    rw [hδ]
    exact mul_ne_zero (pow_ne_zero _ h_phi_nonzero_2) hΔ
  set char_zero_extension : Fin N → ℤ := fun j => if x j = 0 then 1 else 0 with hcz
  set x' : Fin N → K := fun j => x j + char_zero_extension j with x_prime_def_2
  have h_log_height_nonneg : ∀ j, x' j ≠ 0 := by
    intro j
    by_cases h : x j = 0 <;> simp [x_prime_def_2, hcz, h]
  have hcard : Fintype.card {j : Fin N // j ∉ Set.range e} ≤ n := by
    have hinj : Function.Injective
        (Sum.elim (fun j : {j : Fin N // j ∉ Set.range e} => j.1) e) :=
      Function.Injective.sumElim Subtype.val_injective e.injective
        (fun j l h => j.2 ⟨l, h.symm⟩)
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (hcard.trans (Fintype.card_fin n).symm.le)
  set ξ : Fin N → Fin n ⊕ Fin (N - n + 1) := fun j =>
    if h : j ∈ Set.range e then Sum.inr (Fin.succ (Classical.choose h)) else Sum.inl (ι ⟨j, h⟩)
    with h_xi_def
  have xi_comp_inl_eq : ∀ l, ξ (e l) = Sum.inr l.succ := by
    intro l
    have h : e l ∈ Set.range e := ⟨l, rfl⟩
    simp only [h_xi_def, h, ↓reduceDIte, Sum.inr.injEq, Fin.succ_inj]
    exact e.injective (Classical.choose_spec h)
  have hξ : ∀ j l, ξ j = Sum.inr l.succ → j = e l := by
    intro j l hj
    by_cases h : j ∈ Set.range e
    · simp only [h_xi_def, h, ↓reduceDIte, Sum.inr.injEq, Fin.succ_inj] at hj
      rw [← hj]
      exact (Classical.choose_spec h).symm
    · simp only [h_xi_def, h, ↓reduceDIte, reduceCtorEq] at hj
  have xi_ne_zero : ∀ j, ξ j ≠ Sum.inr 0 := by
    intro j
    by_cases h : j ∈ Set.range e
    · simp only [h_xi_def, h, ↓reduceDIte, ne_eq, Sum.inr.injEq]
      exact Fin.succ_ne_zero _
    · simp only [h_xi_def, h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]
  set u : Fin n → K := Function.extend (fun j : {j : Fin N // j ∉ Set.range e} => ι j)
    (fun j => x' j.1) (fun _ => 1) with hu_def
  set X'' : Fin n ⊕ Fin (N - n + 1) → K :=
    Sum.elim u (Fin.cons δ⁻¹ (fun l => x' (e l)) : Fin (N - n + 1) → K) with h_sum_elim_2
  have h_compat_bounded_8 : ∀ j, X'' (ξ j) = x' j := by
    intro j
    by_cases h : j ∈ Set.range e
    · obtain ⟨l, rfl⟩ := h
      rw [xi_comp_inl_eq]
      simp [h_sum_elim_2]
    · simp only [h_xi_def, h, ↓reduceDIte, h_sum_elim_2, Sum.elim_inl, hu_def]
      exact ι.injective.extend_apply _ _ ⟨j, h⟩
  set Ψ : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) →+*
      MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (N - n + 1)) ℤ :=
    eval₂Hom (rename Sum.inl).toRingHom (fun j => X (Sum.inr (ξ j)) - C (char_zero_extension j)) with h_psi_def
  set v : Fin a ⊕ Fin n ⊕ Fin (N - n + 1) → K := Sum.elim y X'' with v_def_2
  have h_aeval_psi_eq_ev : ∀ q, aeval v (Ψ q) = ev q := by
    intro q
    have : (aeval v).toRingHom.comp Ψ = ev := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [h_psi_def, eval_eq_2, hφ, aeval_rename, v_def_2]
      · intro j
        simp [h_psi_def, eval_eq_2, v_def_2, h_compat_bounded_8, x_prime_def_2]
    exact RingHom.congr_fun this q
  have h_total_degree_bound : ∀ (z : Fin (N - n + 1)) q, pderiv (Sum.inr (Sum.inr z)) (Ψ q) =
      ∑ j, Ψ (pderiv j q) * (if ξ j = Sum.inr z then 1 else 0) := by
    intro z q
    rw [h_psi_def, pderiv_chain_rule_kahler_differential_scheme_theory _ _ _ (fun r => pderiv_rename_inl_zero_kahler_differential_scheme_theory _ r)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp [pderiv_X, Pi.single_apply]
  have pderiv_zero : ∀ q, pderiv (Sum.inr (Sum.inr 0)) (Ψ q) = 0 := by
    intro q
    rw [h_total_degree_bound]
    simp [xi_ne_zero]
  have pderiv_psi_commute : ∀ l q, pderiv (Sum.inr (Sum.inr l.succ)) (Ψ q) = Ψ (pderiv (e l) q) := by
    intro l q
    rw [h_total_degree_bound, Finset.sum_eq_single (e l)]
    · simp [xi_comp_inl_eq]
    · intro j _ hj
      have kernel_nonzero : ¬ ξ j = Sum.inr l.succ := fun h => hj (hξ j l h)
      simp [kernel_nonzero]
    · simp
  set ρ : Fin (N - n + 1) → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (N - n + 1)) ℤ :=
    Fin.cons (X (Sum.inr (Sum.inr 0)) * Ψ pderiv_det - 1) (fun k => Ψ (Gc k)) with h_rho_def_2
  have hvw : v (Sum.inr (Sum.inr 0)) = δ⁻¹ := by simp [v_def_2, h_sum_elim_2]
  have bounded_integral_power_and_root : ∀ i, aeval v (ρ i) = 0 := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [h_rho_def_2, Fin.cons_zero, map_sub, map_mul, aeval_X, map_one, h_aeval_psi_eq_ev, hvw]
      rw [← h_det_eq_6, inv_mul_cancel₀ h_delta_nonneg, sub_self]
    · simp only [h_rho_def_2, Fin.cons_succ, h_aeval_psi_eq_ev, complex_sign_to_zmod2]
  set M := Matrix.of fun i j : Fin (N - n + 1) => pderiv (Sum.inr (Sum.inr j)) (ρ i) with hM
  have det_bound_divisibility : aeval v M.det = δ * δ := by
    rw [AlgHom.map_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol : ∀ k : Fin (N - n), (aeval v).mapMatrix M k.succ 0 = 0 := by
      intro k
      simp [hM, h_rho_def_2, pderiv_zero]
    have h_val_bound_13 : (aeval v).mapMatrix M 0 0 = δ := by
      simp [hM, h_rho_def_2, Derivation.leibniz, pderiv_zero, h_aeval_psi_eq_ev, h_det_eq_6]
    have h_det_formula : (((aeval v).mapMatrix M).submatrix (Fin.succAbove 0) Fin.succ).det = δ := by
      rw [h_det_eq_6, h_is_homogeneous_2, RingHom.map_det]
      congr 1
      ext k l
      simp [hM, h_rho_def_2, pderiv_psi_commute, h_aeval_psi_eq_ev]
    simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h_val_bound_13, h_det_formula,
      Fin.val_zero, pow_zero, one_mul]
  have hunit : aeval v (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 0)) * M.det) = 1 := by
    rw [map_mul, det_bound_divisibility, map_mul, aeval_X, hvw]
    field_simp
  have h_in_ideal_prod : gen (Sum.elim y X'') = ⊤ := by
    rw [eq_top_iff, ← htop]
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨i, rfl⟩
    rcases i with i | j
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · have h1 : X'' (ξ j) ∈ gen (Sum.elim y X'') :=
        IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr (ξ j), rfl⟩
      rw [h_compat_bounded_8] at h1
      have h2 := sub_mem h1 (intCast_mem (gen (Sum.elim y X'')) (char_zero_extension j))
      simpa [x_prime_def_2] using h2
  have kernel_nonzero : ∀ i, X'' i ≠ 0 := by
    rintro (i | z)
    · simp only [h_sum_elim_2, Sum.elim_inl, hu_def]
      by_cases h : ∃ j, ι j = i
      · obtain ⟨j, rfl⟩ := h
        rw [ι.injective.extend_apply]
        exact h_log_height_nonneg _
      · rw [Function.extend_apply' _ _ _ h]
        exact one_ne_zero
    · refine Fin.cases ?_ (fun l => ?_) z
      · simp [h_sum_elim_2, h_delta_nonneg]
      · simp [h_sum_elim_2, h_log_height_nonneg]
  refine ⟨⟨N - n + 1, X'', ρ, X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 0)), kernel_nonzero, bounded_integral_power_and_root,
    hunit, h_in_ideal_prod⟩, ?_⟩
  intro O h_key_input h_x_ne_zero delta_in_o i
  change X'' i ∈ O
  have h_x_in_o : ∀ j, x' j ∈ O := fun j => add_mem (h_x_ne_zero j) (intCast_mem O _)
  have h_open_set_2 : δ⁻¹ ∈ O := by
    rw [hδ, mul_inv, ← inv_pow]
    exact mul_mem (pow_mem (h_key_input _ (inv_mem (aeval_mem_gen y Dc))) _) delta_in_o
  rcases i with i | z
  · simp only [h_sum_elim_2, Sum.elim_inl, hu_def]
    by_cases h : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := h
      rw [ι.injective.extend_apply]
      exact h_x_in_o _
    · rw [Function.extend_apply' _ _ _ h]
      exact one_mem O
  · refine Fin.cases ?_ (fun l => ?_) z
    · simpa [h_sum_elim_2] using h_open_set_2
    · simpa [h_sum_elim_2] using h_x_in_o (e l)

end bounded_height_framework.V.extended_scheme_height_properties
