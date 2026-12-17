module
public import Proofs.polynomial_reduction_system

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {n : ℕ}

private def mv_polynomial_rename_cast_succ (S : Finset (Fin n)) :
    MvPolynomial S ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  rename fun i : S => (i : Fin n).castSucc

private def polynomial_eval_at_last_var (S : Finset (Fin n)) :
    Polynomial (MvPolynomial S ℤ) →+* MvPolynomial (Fin (n + 1)) ℤ :=
  Polynomial.eval₂RingHom (mv_polynomial_rename_cast_succ S).toRingHom (X (Fin.last n))

private theorem eval_monomial_image_gaussian_theta_transformations (S : Finset (Fin n)) (k : ℕ) (a : MvPolynomial S ℤ) :
    polynomial_eval_at_last_var S (Polynomial.monomial k a) =
      mv_polynomial_rename_cast_succ S a * X (Fin.last n) ^ k := by
  simp only [polynomial_eval_at_last_var, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

private def mv_to_poly_split_last (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] Polynomial (MvPolynomial (Fin n) ℤ) :=
  aeval (Fin.lastCases Polynomial.X fun i => Polynomial.C (X i))

private theorem degree_of_absent_var_is_zero {σ : Type*} {i : σ} {f : MvPolynomial σ ℤ}
    (h : i ∉ f.vars) : f.degreeOf i = 0 := by
  apply Nat.le_zero.mp
  rw [degreeOf_le_iff]
  intro m hm
  by_contra kernel_nonzero
  exact h ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩)

private theorem rename_vars_avoid_last_and_complement (S : Finset (Fin n)) (a : MvPolynomial S ℤ) :
    ∀ v ∈ (mv_polynomial_rename_cast_succ S a).vars,
      v ≠ Fin.last n ∧ ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc := by
  classical
  intro v boolean_component_weight
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ a boolean_component_weight)
  refine ⟨Fin.castSucc_ne_last _, fun x hx heq => ?_⟩
  have hix : (i : Fin n) = x := Fin.castSucc_injective _ heq
  exact (Finset.mem_sdiff.mp hx).2 (hix ▸ i.2)

private theorem eval_image_supported_vars (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    polynomial_eval_at_last_var S p ∈
      supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} := by
  simp only [polynomial_eval_at_last_var, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · exact mem_supported.mpr fun v boolean_component_weight => (rename_vars_avoid_last_and_complement S _ v boolean_component_weight).2
  · exact X_mem_supported.mpr fun x _ h => Fin.castSucc_ne_last x h.symm

private theorem degree_of_last_var_bound (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    (polynomial_eval_at_last_var S p).degreeOf (Fin.last n) ≤ p.natDegree := by
  classical
  simp only [polynomial_eval_at_last_var, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degree_of_absent_var_is_zero fun h =>
    (rename_vars_avoid_last_and_complement S _ _ h).1 rfl, zero_add]
  refine (degreeOf_pow_le _ _ _).trans ?_
  simp only [degreeOf_X, ↓reduceIte, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem pderiv_commutes_with_eval (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    pderiv (Fin.last n) (polynomial_eval_at_last_var S p) =
      polynomial_eval_at_last_var S (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
    have h0 : pderiv (Fin.last n) (mv_polynomial_rename_cast_succ S a) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun h => (rename_vars_avoid_last_and_complement S a _ h).1 rfl
    simp only [polynomial_eval_at_last_var, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, pderiv_mul, h0, pderiv_pow, pderiv_X_self,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_natCast]
    ring

private theorem linear_form_eval_at_last_var (lam : Fin n → ℤ) :
    aeval_substitution lam (X (Fin.last n)) = ∑ l, C (lam l) * X l := by
  rw [aeval_substitution, aeval_X, Fin.lastCases_last]

private theorem eval_var_cast_succ (lam : Fin n → ℤ) (i : Fin n) :
    aeval_substitution lam (X i.castSucc) = X i := by
  rw [aeval_substitution, aeval_X, Fin.lastCases_castSucc]

private theorem eval_inclusion_map (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (a : MvPolynomial S ℤ) :
    aeval_substitution lam (mv_polynomial_rename_cast_succ S a) = rename (fun i : S => (i : Fin n)) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [mv_polynomial_rename_cast_succ, aeval_substitution]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, mv_polynomial_rename_cast_succ, rename_X, rename_X,
      eval_var_cast_succ]

private theorem eval_poly_of_mv (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (p : Polynomial (MvPolynomial S ℤ)) :
    aeval_substitution lam (polynomial_eval_at_last_var S p) =
      p.eval₂ (rename fun i : S => (i : Fin n)).toRingHom (∑ l, C (lam l) * X l) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | monomial k a =>
    simp only [polynomial_eval_at_last_var, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      eval_inclusion_map, linear_form_eval_at_last_var]

private theorem coeff_map_of_poly_of_mv (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    mv_to_poly_split_last n (polynomial_eval_at_last_var S p) =
      p.map (rename fun i : S => (i : Fin n)).toRingHom := by
  have h_generic : ∀ a : MvPolynomial S ℤ, mv_to_poly_split_last n (mv_polynomial_rename_cast_succ S a) =
      Polynomial.C (rename (fun i : S => (i : Fin n)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp [mv_polynomial_rename_cast_succ, mv_to_poly_split_last]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      simp [mv_polynomial_rename_cast_succ, mv_to_poly_split_last]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | monomial k a =>
    rw [eval_monomial_image_gaussian_theta_transformations, map_mul, map_pow, h_generic, Polynomial.map_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mv_to_poly_split_last]

private theorem natDegree_le_degreeOf_last (f : MvPolynomial (Fin (n + 1)) ℤ) :
    (mv_to_poly_split_last n f).natDegree ≤ f.degreeOf (Fin.last n) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine le_trans ?_ (monomial_le_degreeOf _ hm)
  have hsplit : mv_to_poly_split_last n (monomial m (f.coeff m)) =
      Polynomial.C (C (f.coeff m) * ∏ i : Fin n, X i ^ m i.castSucc) *
        Polynomial.X ^ m (Fin.last n) := by
    rw [mv_to_poly_split_last, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
      Fin.prod_univ_castSucc]
    simp [map_prod]
    ring
  rw [hsplit]
  exact Polynomial.natDegree_C_mul_X_pow_le _ _

private theorem natDegree_le_degreeOf_last_of_poly (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    p.natDegree ≤ (polynomial_eval_at_last_var S p).degreeOf (Fin.last n) := by
  calc p.natDegree = (p.map (rename fun i : S => (i : Fin n)).toRingHom).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective
          (rename_injective _ Subtype.val_injective) p).symm
    _ = (mv_to_poly_split_last n (polynomial_eval_at_last_var S p)).natDegree := by
        rw [coeff_map_of_poly_of_mv]
    _ ≤ _ := natDegree_le_degreeOf_last _

private theorem exists_lift_when_vars_avoid (S : Finset (Fin n))
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : ∀ v ∈ f.vars, ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc) :
    ∃ r, polynomial_eval_at_last_var S r = f := by
  have hmem : f ∈ supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} :=
    mem_supported.mpr fun v boolean_component_weight => hf v boolean_component_weight
  clear hf
  rw [supported_eq_adjoin_X] at hmem
  induction hmem using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨v, boolean_component_weight, rfl⟩ := hy
    induction v using Fin.lastCases with
    | last => exact ⟨Polynomial.X, by simp [polynomial_eval_at_last_var]⟩
    | cast u =>
      have hu : u ∈ S := by
        by_contra hu
        exact boolean_component_weight u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩) rfl
      exact ⟨Polynomial.C (X ⟨u, hu⟩), by simp [polynomial_eval_at_last_var, mv_polynomial_rename_cast_succ]⟩
  | algebraMap c => exact ⟨Polynomial.C (C c), by simp [polynomial_eval_at_last_var, mv_polynomial_rename_cast_succ]⟩
  | add y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r + t, by rw [map_add, hr, ht]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r * t, by rw [map_mul, hr, ht]⟩

private theorem clear_denominator_subfield {A L : Type} [CommRing A] [Field L]
    (ι : A →+* L) {c : L} (hc : c ∈ Subfield.closure (Set.range ι)) :
    ∃ d, ι d ≠ 0 ∧ ι d * c ∈ Set.range ι := by
  rw [Subfield.mem_closure_iff] at hc
  obtain ⟨y, hy, z, hz, rfl⟩ := hc
  have hr : Subring.closure (Set.range ι) = ι.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hr] at hy hz
  obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hy
  obtain ⟨d, rfl⟩ := RingHom.mem_range.mp hz
  by_cases hd : ι d = 0
  · exact ⟨1, by simp, 0, by simp [hd]⟩
  · exact ⟨d, hd, a, by field_simp⟩

private theorem lift_root_to_integer_poly {A L : Type} [CommRing A] [Field L] (ι : A →+* L)
    (w : L) (p : Polynomial L) (hp : p ≠ 0) (hw : p.eval w = 0)
    (hc : ∀ i, ∃ d, ι d ≠ 0 ∧ ι d * p.coeff i ∈ Set.range ι) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.eval₂ ι w = 0 := by
  classical
  choose d moller_character_formula hdc using hc
  have he : ι (∏ i ∈ p.support, d i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => moller_character_formula i
  have hlift : Polynomial.C (ι (∏ i ∈ p.support, d i)) * p ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · obtain ⟨a, ha⟩ := hdc i
      refine ⟨(∏ j ∈ p.support.erase i, d j) * a, ?_⟩
      rw [map_mul, ha, ← Finset.mul_prod_erase p.support d hi, map_mul]
      ring
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    rcases mul_eq_zero.mp hq.symm with h | h
    · exact he (Polynomial.C_eq_zero.mp h)
    · exact hp h
  · rw [← Polynomial.eval_map, hq, Polynomial.eval_mul, Polynomial.eval_C, hw, mul_zero]

private theorem main_construction_step_gaussian_theta_transformations {L : Type} [Field L]
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (ι : MvPolynomial S ℤ →+* L)
    (hι : ι = ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
    (hinj : Function.Injective ι) (w : L) (hw : ψ (∑ l, C (lam l) * X l) = w)
    (g : Polynomial (MvPolynomial S ℤ)) (hg : 0 < g.natDegree) (h_approx_bound_9 : g.eval₂ ι w = 0)
    (exists_orthogonal_nilpotent_element : ∀ r : Polynomial (MvPolynomial S ℤ), r.eval₂ ι w = 0 →
      r.natDegree < g.natDegree → r = 0)
    (δ : MvPolynomial S ℤ) (h : Fin n → Polynomial (MvPolynomial S ℤ)) (hδ : δ ≠ 0)
    (hh : ∀ i, ι δ * ψ (X i) = (h i).eval₂ ι w) (D : MvPolynomial S ℤ)
    (U B : Polynomial (MvPolynomial S ℤ)) (hD : D ≠ 0)
    (h_dep_2 : U * g + B * Polynomial.derivative g = Polynomial.C D) :
    ∃ s : reduction_data_gaussian_theta_transformations n, s.hyperbolic_graph_data P := by
  subst hι hw
  have v_le_bound_expr : ∀ p, ψ (aeval_substitution lam (polynomial_eval_at_last_var S p)) =
      p.eval₂ (ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
        (ψ (∑ l, C (lam l) * X l)) := by
    intro p
    rw [eval_poly_of_mv, Polynomial.hom_eval₂]
  have kernel_nonzero : ∀ a, a ≠ 0 → aeval_substitution lam (mv_polynomial_rename_cast_succ S a) ∉ P := by
    intro a ha hmem
    apply ha
    apply hinj
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_zero]
    rw [← eval_inclusion_map S lam]
    exact (hψ _).mpr hmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have q_exists : mv_polynomial_rename_cast_succ S g.leadingCoeff * X (Fin.last n) ^ g.natDegree +
      polynomial_eval_at_last_var S g.eraseLead = polynomial_eval_at_last_var S g := by
    conv_rhs => rw [← g.eraseLead_add_C_mul_X_pow]
    simp only [polynomial_eval_at_last_var, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
    ring
  refine ⟨reduction_data_gaussian_theta_transformations.mk lam (Finset.univ \ S) g.natDegree (mv_polynomial_rename_cast_succ S g.leadingCoeff)
    (polynomial_eval_at_last_var S g.eraseLead) (mv_polynomial_rename_cast_succ S δ)
    (fun i => polynomial_eval_at_last_var S (h i)) (mv_polynomial_rename_cast_succ S D) (polynomial_eval_at_last_var S U)
    (polynomial_eval_at_last_var S B), ?_⟩
  unfold reduction_data_gaussian_theta_transformations.hyperbolic_graph_data reduction_data_gaussian_theta_transformations.monic_homogeneous_degree_condition reduction_data_gaussian_theta_transformations.evaluate_polynomial
    reduction_data_gaussian_theta_transformations.side_polynomial reduction_data_gaussian_theta_transformations.is_main_variable_polynomial_reduction_system reduction_data_gaussian_theta_transformations.is_secondary_variable
  dsimp only
  rw [q_exists]
  refine ⟨⟨hg, fun v boolean_component_weight => rename_vars_avoid_last_and_complement S _ v boolean_component_weight,
    fun v boolean_component_weight => mem_supported.mp (eval_image_supported_vars S _) boolean_component_weight, ?_,
    fun v boolean_component_weight => rename_vars_avoid_last_and_complement S _ v boolean_component_weight,
    fun x _ v boolean_component_weight => mem_supported.mp (eval_image_supported_vars S _) boolean_component_weight,
    fun v boolean_component_weight => rename_vars_avoid_last_and_complement S _ v boolean_component_weight, ?_⟩, ?_, ?_,
    kernel_nonzero _ (Polynomial.leadingCoeff_ne_zero.mpr hg0), kernel_nonzero _ hδ, kernel_nonzero _ hD, ?_⟩
  · rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero g with hlt | h0
    · exact (degree_of_last_var_bound S _).trans_lt hlt
    · rw [h0, map_zero, degreeOf_zero]
      exact hg
  · rw [pderiv_commutes_with_eval, ← map_mul, ← map_mul, ← map_add, h_dep_2]
    simp only [polynomial_eval_at_last_var, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  · exact (hψ _).mp (by rw [v_le_bound_expr]; exact h_approx_bound_9)
  · intro x _
    apply (hψ _).mp
    rw [map_sub, map_mul, eval_var_cast_succ, map_sub, map_mul, v_le_bound_expr,
      eval_inclusion_map, ← hh x]
    simp
  · intro f hf total_coeff_degree hmem
    obtain ⟨r, rfl⟩ := exists_lift_when_vars_avoid S f hf
    have hr : r.natDegree < g.natDegree :=
      (natDegree_le_degreeOf_last_of_poly S r).trans_lt total_coeff_degree
    rw [exists_orthogonal_nilpotent_element r (by rw [← v_le_bound_expr]; exact (hψ _).mpr hmem) hr, map_zero]

private theorem main_existence_char_zero {L : Type} [Field L] [CharZero L]
    (h_indep_pair_7 : algebraic_independence_decomposition_gaussian_theta_transformations_3) (h_denom_clearing : integral_element_denominator_clearing)
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) : ∃ s : reduction_data_gaussian_theta_transformations n, s.hyperbolic_graph_data P := by
  set x : Fin n → L := fun i => ψ (X i) with hx
  have psi_eq_aeval : ∀ f, ψ f = aeval x f := by
    have h : ψ = (aeval x).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp) (fun i => by simp [x])
    intro f
    rw [h]
    rfl
  obtain ⟨S, lam, hind, halg, hmem⟩ := h_indep_pair_7 L n x
  set ι : MvPolynomial S ℤ →+* L :=
    ψ.comp (rename fun i : S => (i : Fin n)).toRingHom with h_renamed_2
  have h_injective_8 : Function.Injective ι := by
    intro a b hab
    apply algebraicIndependent_iff_injective_aeval.mp hind
    simpa [ι, psi_eq_aeval, aeval_rename, Function.comp_def] using hab
  set w : L := ∑ i, (lam i : L) * x i with h_w_def_2
  have hw : ψ (∑ l, C (lam l) * X l) = w := by simp [w, x, map_sum]
  have hK : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
      c ∈ Subfield.closure (Set.range ι) := by
    intro c hc
    let F : IntermediateField ℚ L := (Subfield.closure (Set.range ι)).toIntermediateField
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
    have hle : IntermediateField.adjoin ℚ (x '' ↑S) ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact Subfield.subset_closure ⟨X ⟨i, hi⟩, by simp [ι, x]⟩
    exact hle hc
  let _ : Algebra (MvPolynomial S ℤ) L := ι.toAlgebra
  have is_algebraic_w : IsAlgebraic (MvPolynomial S ℤ) w := by
    obtain ⟨p, hp0, h_submodule_pow_le⟩ := halg
    obtain ⟨q, zero_character_bounded_denominator, hqw⟩ := lift_root_to_integer_poly ι w (p.map (algebraMap _ L))
      (Polynomial.map_ne_zero hp0)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact h_submodule_pow_le)
      fun i => clear_denominator_subfield ι
        (by rw [Polynomial.coeff_map]; exact hK _ (p.coeff i).2)
    exact ⟨q, zero_character_bounded_denominator, by rw [Polynomial.aeval_def]; exact hqw⟩
  have h_forall_i_2 : ∀ i,
      x i ∈ Subfield.closure (Set.range (algebraMap (MvPolynomial S ℤ) L) ∪ {w}) := by
    intro i
    have hKG : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
        c ∈ Subfield.closure (Set.range ι ∪ {w}) :=
      fun c hc => Subfield.closure_mono Set.subset_union_left (hK c hc)
    let G : IntermediateField (IntermediateField.adjoin ℚ (x '' ↑S)) L :=
      (Subfield.closure (Set.range ι ∪ {w})).toIntermediateField fun k => hKG _ k.2
    have hle : IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' ↑S)) {w} ≤ G :=
      IntermediateField.adjoin_simple_le_iff.mpr (Subfield.subset_closure (Or.inr rfl))
    exact hle (hmem i)
  obtain ⟨g, hg, h_approx_bound_9, h_delta_bound_8, δ, h, hδ, hh, D, U, B, hD, h_dep_2⟩ :=
    h_denom_clearing (MvPolynomial S ℤ) L h_injective_8 w is_algebraic_w n x h_forall_i_2
  rw [Polynomial.aeval_def] at h_approx_bound_9
  refine main_construction_step_gaussian_theta_transformations P ψ hψ S lam ι rfl h_injective_8 w hw g hg h_approx_bound_9
    (fun r hr hd => h_delta_bound_8 r (by rw [Polynomial.aeval_def]; exact hr) hd) δ h hδ
    (fun i => ?_) D U B hD h_dep_2
  have hhi := hh i
  rw [Polynomial.aeval_def] at hhi
  exact hhi

theorem main_theorem_implication_chain_one_gaussian_theta_transformations : implication_chain_one_gaussian_theta_transformations := by
  intro h_indep_pair_7 h_denom_clearing n P hP hchar
  have := hP
  let ψ : MvPolynomial (Fin n) ℤ →+* FractionRing (MvPolynomial (Fin n) ℤ ⧸ P) :=
    (algebraMap (MvPolynomial (Fin n) ℤ ⧸ P) _).comp (Ideal.Quotient.mk P)
  have hψ : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => by
    simp only [ψ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have : CharZero (FractionRing (MvPolynomial (Fin n) ℤ ⧸ P)) :=
    charZero_of_inj_zero fun m hm => by
      have h1 : ψ (C (m : ℤ)) = 0 := by
        rw [show (C (m : ℤ) : MvPolynomial (Fin n) ℤ) = (m : MvPolynomial (Fin n) ℤ) by simp,
          map_natCast]
        exact hm
      exact_mod_cast hchar _ ((hψ _).mp h1)
  exact main_existence_char_zero h_indep_pair_7 h_denom_clearing P ψ hψ

end bounded_height_framework.gaussian_theta_transformations
