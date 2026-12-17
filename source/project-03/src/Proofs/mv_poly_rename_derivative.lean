module
public import Proofs.nullstellensatz_modular_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding

variable {ι : Type}

private theorem coeff_bound_of_height {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (n : σ →₀ ℕ) : |P.coeff n| ≤ 2 ^ g := by
  by_cases hn : n ∈ P.support
  · have h := Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hn
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h.trans hP.2
  · rw [notMem_support_iff.mp hn]
    positivity

private theorem coeff_bound_rename_subset {T : Finset ι} {g : ℕ} {q : MvPolynomial T ℤ} (hq : main_estimates_and_descent g q)
    (n : ι →₀ ℕ) : |(rename Subtype.val q).coeff n| ≤ 2 ^ g := by
  classical
  by_cases h : ∃ u : T →₀ ℕ, Finsupp.mapDomain Subtype.val u = n
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain _ Subtype.val_injective]
    exact coeff_bound_of_height hq u
  · rw [coeff_rename_eq_zero _ _ _ (fun u hu => (h ⟨u, hu⟩).elim)]
    positivity

private theorem rename_coeff_zero_outside_vars {T : Finset ι} (q : MvPolynomial T ℤ) {l : ι}
    (hl : l ∉ T) {n : ι →₀ ℕ} (hn : n l ≠ 0) : (rename Subtype.val q).coeff n = 0 := by
  refine coeff_rename_eq_zero _ _ _ fun u hu => ?_
  exfalso
  apply hn
  rw [← hu, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨t, rfl⟩
  exact hl t.2

private theorem pderiv_zero_outside_vars {T : Finset ι} (q : MvPolynomial T ℤ) {j : ι}
    (hj : j ∉ T) : pderiv j (rename Subtype.val q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
  exact hj t.2

private theorem aeval_X_eq_rename {T : Finset ι} (q : MvPolynomial T ℤ) :
    aeval (fun i : T => (X i.1 : MvPolynomial ι ℤ)) q = rename Subtype.val q := by
  have h : (aeval fun i : T => (X i.1 : MvPolynomial ι ℤ)) = rename Subtype.val :=
    algHom_ext fun i => by simp
  rw [h]

private theorem rel_expansion (𝒟 : decomposition_data_ball_containment_transcendence ι) (l : {l // l ∉ 𝒟.T}) :
    𝒟.rel l = ∑ k ∈ (𝒟.ν l).support, rename Subtype.val ((𝒟.ν l).coeff k) * X l.1 ^ k := by
  unfold decomposition_data_ball_containment_transcendence.rel eval_multivar_poly_at_point
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (aeval_X_eq_rename _)

private theorem rel_derivative_expansion (𝒟 : decomposition_data_ball_containment_transcendence ι) (l : {l // l ∉ 𝒟.T}) :
    eval_multivar_poly_at_point (fun i : 𝒟.T => (X i.1 : MvPolynomial ι ℤ)) (X l.1)
        (Polynomial.derivative (𝒟.ν l)) =
      ∑ k ∈ (𝒟.ν l).support,
        rename Subtype.val ((𝒟.ν l).coeff k) * ((k : MvPolynomial ι ℤ) * X l.1 ^ (k - 1)) := by
  unfold eval_multivar_poly_at_point
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [AlgHom.toRingHom_eq_coe, map_mul, map_natCast, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, RingHom.coe_coe, Polynomial.eval₂_natCast, Polynomial.eval₂_X_pow]
  rw [mul_assoc]
  exact congrArg (· * _) (aeval_X_eq_rename _)

private theorem pderiv_rel_by_variable [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι) (l : {l // l ∉ 𝒟.T}) {j : ι}
    (hj : j ∉ 𝒟.T) :
    pderiv j (𝒟.rel l) = if l.1 = j then eval_multivar_poly_at_point (fun i : 𝒟.T => (X i.1 : MvPolynomial ι ℤ))
      (X l.1) (Polynomial.derivative (𝒟.ν l)) else 0 := by
  rw [rel_expansion, map_sum]
  split_ifs with h
  · subst h
    rw [rel_derivative_expansion]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, pderiv_zero_outside_vars _ hj, Derivation.leibniz_pow, pderiv_X_self]
    simp [smul_eq_mul, nsmul_eq_mul]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [Derivation.leibniz, pderiv_zero_outside_vars _ hj, Derivation.leibniz_pow, pderiv_X_of_ne h]
    simp

private theorem rel_coeff_decomp (𝒟 : decomposition_data_ball_containment_transcendence ι) (l : {l // l ∉ 𝒟.T}) (m : ι →₀ ℕ) :
    (𝒟.rel l).coeff m = (rename Subtype.val ((𝒟.ν l).coeff (m l.1))).coeff
      (m - Finsupp.single l.1 (m l.1)) := by
  classical
  rw [rel_expansion, coeff_sum]
  have log_height_bound_2 : ∀ k, (rename Subtype.val ((𝒟.ν l).coeff k) * X l.1 ^ k).coeff m =
      if k = m l.1 then (rename Subtype.val ((𝒟.ν l).coeff (m l.1))).coeff
        (m - Finsupp.single l.1 (m l.1)) else 0 := by
    intro k
    rw [X_pow_eq_monomial, coeff_mul_monomial', mul_one]
    split_ifs with h1 h2 h2
    · rw [h2]
    · refine rename_coeff_zero_outside_vars _ l.2 ?_
      rw [Finsupp.single_le_iff] at h1
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    · exact absurd (by rw [h2, Finsupp.single_le_iff]) h1
    · rfl
  rw [Finset.sum_congr rfl fun k _ => log_height_bound_2 k, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [Polynomial.notMem_support_iff.mp h]

variable [Fintype ι] [DecidableEq ι]

private theorem rel_total_degree_bound {g : ℕ} (𝒟 : decomposition_data_ball_containment_transcendence ι) (hs : 𝒟.conditions g)
    (l : {l // l ∉ 𝒟.T}) : (𝒟.rel l).totalDegree ≤ 2 * g := by
  rw [rel_expansion]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 := (totalDegree_rename_le Subtype.val ((𝒟.ν l).coeff k)).trans ((hs.bounded l).2 k).1
  have h2 : k ≤ g := (Polynomial.le_natDegree_of_mem_supp k hk).trans (hs.bounded l).1
  rw [totalDegree_X_pow]
  omega

private theorem pderiv_matrix_det_divides_E {g : ℕ} (𝒟 : decomposition_data_ball_containment_transcendence ι) (hs : 𝒟.conditions g) :
    (Matrix.of fun i j : ↥(𝒟.Tᶜ) =>
      pderiv (j : ι) (𝒟.rel ⟨i.1, Finset.mem_compl.mp i.2⟩)).det ∣ 𝒟.E := by
  have hdiag : (Matrix.of fun i j : ↥(𝒟.Tᶜ) =>
      pderiv (j : ι) (𝒟.rel ⟨i.1, Finset.mem_compl.mp i.2⟩)) =
      Matrix.diagonal fun i => eval_multivar_poly_at_point (fun t : 𝒟.T => (X t.1 : MvPolynomial ι ℤ)) (X i.1)
        (Polynomial.derivative (𝒟.ν ⟨i.1, Finset.mem_compl.mp i.2⟩)) := by
    ext i j
    rw [Matrix.of_apply, pderiv_rel_by_variable _ _ (Finset.mem_compl.mp j.2), Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp
    · have h' : (i : ι) ≠ j := fun h' => h (Subtype.ext h')
      simp [h, h']
  rw [hdiag, Matrix.det_diagonal]
  refine dvd_trans (dvd_of_eq ?_) hs.wronskian_dvd_e
  unfold decomposition_data_ball_containment_transcendence.wronskian_bracket
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun x => Finset.mem_compl) _ _ fun i => rfl

end bounded_height_framework.gaussian_theta_transformations

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding

theorem diophantine_solution_existence_main : diophantine_solution_existence := by
  intro ι _ _ 𝒟 g hs
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  have hsize : ((2 ^ g : ℕ) : ℤ) ≤ (aux_bound_nwdl g : ℤ) := by
    unfold aux_bound_nwdl
    push_cast
    linarith
  let V : implicit_function_data_gaussian_theta_transformations ι :=
    { dependent := 𝒟.Tᶜ
      eqn := fun i => 𝒟.rel ⟨i.1, Finset.mem_compl.mp i.2⟩
      Δ := 𝒟.E
      det_divides_delta := pderiv_matrix_det_divides_E 𝒟 hs }
  refine ⟨V, ?_, rfl, ?_⟩
  · unfold implicit_function_data_gaussian_theta_transformations.bounded_size_condition
    refine ⟨?_, fun i => ⟨?_, fun a => ?_⟩, ?_, fun a => ?_⟩
    · have := hs.card_le
      unfold aux_bound_nwdl
      omega
    · have := rel_total_degree_bound 𝒟 hs ⟨i.1, Finset.mem_compl.mp i.2⟩
      unfold aux_bound_nwdl
      exact this.trans (by omega)
    · refine le_trans ?_ hsize
      change |(𝒟.rel _).coeff a| ≤ _
      rw [rel_coeff_decomp]
      exact_mod_cast coeff_bound_rename_subset ((hs.bounded _).2 _) _
    · have := hs.field_ext_data_2.1
      unfold aux_bound_nwdl
      exact this.trans (by omega)
    · exact le_trans (by exact_mod_cast coeff_bound_of_height hs.field_ext_data_2 a) hsize
  · congr 1
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨⟨l.1, Finset.mem_compl.mpr l.2⟩, rfl⟩

end bounded_height_framework.gaussian_theta_transformations
