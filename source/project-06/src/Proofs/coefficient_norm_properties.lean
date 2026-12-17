import Proofs.nonvanishing_factorization_chain
import Proofs.derivation_independence
import Proofs.poly_coefficient_norms

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_valuation_framework bounded_height_framework.height_bound_counting_lift

private def polynomial_coefficient_norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : polynomial_coefficient_norm P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors {σ : Type} (P Q : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (P + Q) ≤ polynomial_coefficient_norm P + polynomial_coefficient_norm Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (support_add (p := P) (q := Q)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem nat_degree_monomial_eq_nat_abs_coeff {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    polynomial_coefficient_norm (monomial m c) = c.natAbs := by
  classical
  unfold polynomial_coefficient_norm
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem polynomial_coefficient_norm_of_one {σ : Type} : polynomial_coefficient_norm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, nat_degree_monomial_eq_nat_abs_coeff]; rfl

private theorem norm_of_variable_is_one {σ : Type} (a : σ) : polynomial_coefficient_norm (X a : MvPolynomial σ ℤ) = 1 := by
  rw [show (X a : MvPolynomial σ ℤ) = monomial (Finsupp.single a 1) 1 from rfl, nat_degree_monomial_eq_nat_abs_coeff]; rfl

private theorem sum_le_algebraic_independence_bounding {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, polynomial_coefficient_norm (f j) := by
  classical
  refine Finset.induction_on s (by simp [polynomial_coefficient_norm]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private theorem maxCoeff_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (P * Q) ≤ polynomial_coefficient_norm P * polynomial_coefficient_norm Q := by
  calc polynomial_coefficient_norm (P * Q)
      = polynomial_coefficient_norm (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, polynomial_coefficient_norm (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := sum_le_algebraic_independence_bounding _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_algebraic_independence_bounding _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => nat_degree_monomial_eq_nat_abs_coeff _ _))
    _ = polynomial_coefficient_norm P * polynomial_coefficient_norm Q := by
        unfold polynomial_coefficient_norm
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem weight_pow_le {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) :
    polynomial_coefficient_norm (P ^ k) ≤ polynomial_coefficient_norm P ^ k := by
  induction k with
  | zero => simp [polynomial_coefficient_norm_of_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (maxCoeff_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem maxCoeff_finset_prod_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (∏ j ∈ s, f j) ≤ ∏ j ∈ s, polynomial_coefficient_norm (f j) := by
  classical
  refine Finset.induction_on s (by simp [polynomial_coefficient_norm_of_one]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (maxCoeff_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem total_degree_bound_under_aeval {σ τ R : Type} [CommRing R] (P : MvPolynomial σ ℤ)
    (s : σ → MvPolynomial τ R) (hs : ∀ i, (s i).totalDegree ≤ 1) :
    (aeval s P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m i) (hs i)))
    (le_trans (le_of_eq ?_) (le_totalDegree hm))
  simp only [mul_one]
  rfl

private theorem aeval_preserves_weight_bound_transcendence_height_bound_framework {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (s : σ → MvPolynomial τ ℤ) (hs : ∀ i, (s i).totalDegree ≤ 1 ∧ polynomial_coefficient_norm (s i) ≤ 1) :
    main_estimates_and_descent g (aeval s P) := by
  refine ⟨(total_degree_bound_under_aeval P s fun i => (hs i).1).trans hP.1, ?_⟩
  show polynomial_coefficient_norm _ ≤ _
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_algebraic_independence_bounding _ _).trans (le_trans (Finset.sum_le_sum fun m _ => ?_) hP.2)
  rw [aeval_monomial, algebraMap_eq]
  refine (maxCoeff_mul_le _ _).trans ?_
  rw [C_apply, nat_degree_monomial_eq_nat_abs_coeff]
  refine le_trans (Nat.mul_le_mul_left _ ((maxCoeff_finset_prod_le _ _).trans ?_)) (le_of_eq (mul_one _))
  calc ∏ i ∈ m.support, polynomial_coefficient_norm (s i ^ m i) ≤ ∏ i ∈ m.support, 1 :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ =>
          (weight_pow_le _ _).trans ((Nat.pow_le_pow_left (hs i).2 _).trans (le_of_eq (one_pow _)))
    _ = 1 := Finset.prod_const_one

private theorem eval2_aeval_comm {σ τ R L : Type} [CommRing R] [CommRing L] (ρ : R →+* L) (v : τ → L)
    (s : σ → MvPolynomial τ R) (f : MvPolynomial σ ℤ) :
    eval₂ ρ v (aeval s f) = aeval (fun i => eval₂ ρ v (s i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp; exact map_intCast (eval₂Hom ρ v) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_aeval_comm {σ τ L : Type} [CommRing L] (w : τ → L) (s : σ → MvPolynomial τ ℤ)
    (f : MvPolynomial σ ℤ) : aeval w (aeval s f) = aeval (fun i => aeval w (s i)) f :=
  eval2_aeval_comm (algebraMap ℤ L) w s f

private theorem aeval_ring_hom_map_commute {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (v : σ → R)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (v i)) H = φ (aeval v H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem pderiv_aeval_comm {σ R : Type} [CommRing R] [DecidableEq σ] (θ : R) (i : σ)
    (Φ : MvPolynomial (Option σ) ℤ) :
    pderiv i (aeval (fun o : Option σ => o.elim (C θ) X) Φ : MvPolynomial σ R) =
      aeval (fun o : Option σ => o.elim (C θ) X) (pderiv (some i) Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Derivation.leibniz, hp]
    | some j => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply]; split_ifs <;> simp

private def cons_one_snoc_extend {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : Fin (n + 2) → L :=
  Fin.cons (α := fun _ => L) 1 (Fin.snoc (α := fun _ => L) (fun j => v (some j)) (v none))

private theorem cons_one_snoc_zero_eq_one {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) : cons_one_snoc_extend v 0 = 1 := by
  simp [cons_one_snoc_extend]

private theorem cons_one_snoc_last_eq_none {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) :
    cons_one_snoc_extend v (Fin.last _) = v none := by
  rw [← Fin.succ_last]; simp [cons_one_snoc_extend]

private theorem cons_one_snoc_succ_castSucc {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    cons_one_snoc_extend v j.succ.castSucc = v (some j) := by
  rw [← Fin.succ_castSucc]; simp [cons_one_snoc_extend]

private theorem cons_one_snoc_castSucc_succ {L : Type} [One L] {n : ℕ} (v : Option (Fin n) → L) (j : Fin n) :
    cons_one_snoc_extend v j.castSucc.succ = v (some j) := by
  simp [cons_one_snoc_extend]

private theorem fin_succ_last_elim {n : ℕ} {p : Fin (n + 2) → Prop} (h0 : p 0) (hl : p (Fin.last _))
    (hs : ∀ j : Fin n, p j.succ.castSucc) (i : Fin (n + 2)) : p i := by
  refine Fin.cases h0 (fun k => ?_) i
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [Fin.succ_last]; exact hl
  · rw [Fin.succ_castSucc]; exact hs j

private theorem cons_one_snoc_surjective {L : Type} [One L] {n : ℕ} (u : Fin (n + 2) → L) (hu : u 0 = 1) :
    cons_one_snoc_extend (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc) = u := by
  funext i
  refine fin_succ_last_elim (p := fun i => cons_one_snoc_extend _ i = u i) ?_ ?_ (fun j => ?_) i
  · rw [cons_one_snoc_zero_eq_one, hu]
  · rw [cons_one_snoc_last_eq_none]; rfl
  · rw [cons_one_snoc_succ_castSucc]; rfl

private def option_elim_mv_poly_map (n : ℕ) : Option (Fin (n + 2)) → MvPolynomial (Option (Option (Fin n))) ℤ :=
  fun o => o.elim (X none) (cons_one_snoc_extend fun o' => X (some o'))

private theorem option_elim_poly_degree_bound (n : ℕ) (o : Option (Fin (n + 2))) :
    (option_elim_mv_poly_map n o).totalDegree ≤ 1 ∧ polynomial_coefficient_norm (option_elim_mv_poly_map n o) ≤ 1 := by
  cases o with
  | none => exact ⟨(totalDegree_X _).le, (norm_of_variable_is_one _).le⟩
  | some i =>
    refine fin_succ_last_elim (p := fun i => (option_elim_mv_poly_map n (some i)).totalDegree ≤ 1 ∧
      polynomial_coefficient_norm (option_elim_mv_poly_map n (some i)) ≤ 1) ?_ ?_ (fun j => ?_) i
    · simp only [option_elim_mv_poly_map, Option.elim, cons_one_snoc_zero_eq_one, totalDegree_one, polynomial_coefficient_norm_of_one]; omega
    · simp only [option_elim_mv_poly_map, Option.elim, cons_one_snoc_last_eq_none]
      exact ⟨(totalDegree_X _).le, (norm_of_variable_is_one _).le⟩
    · simp only [option_elim_mv_poly_map, Option.elim, cons_one_snoc_succ_castSucc]
      exact ⟨(totalDegree_X _).le, (norm_of_variable_is_one _).le⟩

private theorem aeval_eval2_commute_option_elim {k L : Type} [Field k] [CommRing L] {n : ℕ} (θ : k)
    (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ) (ρ : k →+* L) (v : Option (Fin n) → L) :
    eval₂ ρ v (aeval (fun o : Option (Option (Fin n)) => o.elim (C θ) X) (aeval (option_elim_mv_poly_map n) Φ)) =
      eval₂ ρ (cons_one_snoc_extend v) (aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ) := by
  rw [eval2_aeval_comm, aeval_aeval_comm, eval2_aeval_comm]
  refine congrArg (fun w => aeval w Φ) (funext fun o => ?_)
  cases o with
  | none => simp [option_elim_mv_poly_map]
  | some i =>
    refine fin_succ_last_elim (p := fun i => aeval (fun o => eval₂ ρ v (Option.elim o (C θ) X))
      (option_elim_mv_poly_map n (some i)) = eval₂ ρ (cons_one_snoc_extend v) (Option.elim (some i) (C θ) X)) ?_ ?_ (fun j => ?_) i
    · simp [option_elim_mv_poly_map, cons_one_snoc_zero_eq_one]
    · simp [option_elim_mv_poly_map, cons_one_snoc_last_eq_none]
    · simp [option_elim_mv_poly_map, cons_one_snoc_succ_castSucc, cons_one_snoc_castSucc_succ]

private theorem homogeneous_vanishing_on_hyperplane {k : Type} [Field k] [Infinite k] {n N : ℕ}
    {Ψ : MvPolynomial (Fin (n + 2)) k} (hΨ : Ψ.IsHomogeneous N)
    (h : ∀ u : Fin (n + 2) → k, u 0 = 1 → eval u Ψ = 0) : Ψ = 0 := by
  have hX : X 0 * Ψ = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, eval_X, map_zero]
    by_cases hw : w 0 = 0
    · rw [hw, zero_mul]
    have hu : w = w 0 • fun i => w i / w 0 := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := height_bound_specialization.eval2_smul_homogeneous_height_bound_specialization hΨ (RingHom.id k) (w 0) fun i => w i / w 0
    rw [← hu] at h2
    have h3 : eval (fun i => w i / w 0) Ψ = 0 := h _ (div_self hw)
    change w 0 * eval₂ (RingHom.id k) w Ψ = 0
    rw [h2]
    change w 0 * (w 0 ^ N * eval (fun i => w i / w 0) Ψ) = 0
    rw [h3, mul_zero, mul_zero]
  exact (mul_eq_zero.1 hX).resolve_left (X_ne_zero _)

private theorem exists_homogeneous_agree_on_hyperplane {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin (n + 2)) k) :
    ∃ (D : ℕ) (H : MvPolynomial (Fin (n + 2)) k), H.IsHomogeneous D ∧
      ∀ (L : Type) [CommRing L] (ρ : k →+* L) (u : Fin (n + 2) → L), u 0 = 1 →
        eval₂ ρ u H = eval₂ ρ u p := by
  refine ⟨p.totalDegree, ∑ d ∈ Finset.range (p.totalDegree + 1),
    X 0 ^ (p.totalDegree - d) * homogeneousComponent d p, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun d hd => ?_
    have hd' : d ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have := (isHomogeneous_X_pow (R := k) (0 : Fin (n + 2)) (p.totalDegree - d)).mul
      (homogeneousComponent_isHomogeneous d p)
    rwa [Nat.sub_add_cancel hd'] at this
  · intro L _ ρ u hu
    conv_rhs => rw [← sum_homogeneousComponent p]
    simp [hu]

private theorem valuation_subring_ratio_existence {K : Type} [Field K] {m : ℕ} (O : ValuationSubring K) (x : Fin (m + 1) → K)
    (hx : ∀ b, x b ≠ 0) : ∃ b, ∀ i, x i / x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (x i)) ⟨0, Finset.mem_univ _⟩
  refine ⟨b, fun i => ?_⟩
  have hvb : O.valuation (x b) ≠ 0 := (Valuation.ne_zero_iff _).2 (hx b)
  rw [← ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x i) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        by gcongr ?_ * _; exact hb i (Finset.mem_univ _)
    _ = 1 := mul_inv_cancel₀ hvb

private theorem mono_valuation_growth_transfer {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (h : g ≤ g') :
    main_estimates_and_descent g' P := (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem variable_transcendence_height_bound_framework {σ : Type} (a : σ) : main_estimates_and_descent 1 (X a : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 a

private theorem valuation_one_ge_one {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  have := (bounded_poly_closure_properties_holds σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at this

private theorem variable_minus_low_degree {σ : Type} (a : σ) {Q : MvPolynomial σ ℤ} (hQ : main_estimates_and_descent 1 Q) :
    main_estimates_and_descent 2 (X a - Q) := by
  rw [sub_eq_add_neg]
  exact (bounded_poly_closure_properties_holds σ σ 1 1 (X a) (-Q)).2.2.2.2.2.1 (variable_transcendence_height_bound_framework a) ((bounded_poly_closure_properties_holds σ σ 1 1 Q Q).2.2.2.2.1 hQ)

private theorem mul_transcendence_height_bound_framework {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) := (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem product_variables {σ : Type} {n : ℕ} (t : Fin n → σ) :
    main_estimates_and_descent n (∏ l, (X (t l) : MvPolynomial σ ℤ)) := by
  have := ((bounded_poly_closure_properties_holds σ (Fin n) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun l => X (t l))
    fun l _ => variable_transcendence_height_bound_framework (t l)).2
  simpa using this

private theorem partial_derivative_transcendence_height_bound_framework {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (i : σ) :
    main_estimates_and_descent (2 * g) (pderiv i P) := (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem rename_transcendence_height_bound_framework {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (f : σ → τ) :
    main_estimates_and_descent g (rename f P) := (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private def pair_construction_from_data (P : Pair) (z : Fin (P.n + 2) → P.K) (t : P.K) (norm_nonneg_z : z 0 = 1) (hz : ∀ i, z i ≠ 0)
    (ht : t ≠ 0) (hadj : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) z t)) = ⊤) :
    Pair where
  K := P.K
  M := P.n + 2
  x := Fin.snoc (α := fun _ => P.K) z t
  x_zero := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact norm_nonneg_z
  x_ne b := by
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [Fin.snoc_last]; exact ht
    · rw [Fin.snoc_castSucc]; exact hz i
  adjoin_eq_top := hadj
  n := P.n
  shift_deriv := P.shift_deriv
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem main_algorithmic_consequence_transcendence_height_bound_framework_2 : main_algorithmic_consequence_transcendence_height_bound_framework_3 := by
  unfold main_algorithmic_consequence_transcendence_height_bound_framework_3 height_bound_framework_transcendence_height_bound_framework
  intro prime model residue valuation_transcendence_2 combined_height_bound_conclusion_valuation_transcendence A e err lang g k _ _ θ n N Φ Ψ hadj h_siegel_exists hθ hΦ hn hnN hhom aeval_homogeneous_scaling_span_integrality_transcendence
    F _ _ _ x hx hx0
  have hΨ : Ψ = aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ := rfl
  clear_value Ψ
  beta_reduce
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have h_exponent_ge_six : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h_poly_bound : 2 * g ≤ (g + 2) ^ 6 :=
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have has_fderiv_at : Ψ ≠ 0 := by
    rintro rfl
    have := aeval_homogeneous_scaling_span_integrality_transcendence (fun _ => 1) fun i => by simp
    exact one_ne_zero (congrFun this 0)
  have hN2 : 2 ≤ N := by omega
  have h_param_bound_4 : N ≤ g := by
    rw [← hhom.totalDegree has_fderiv_at, hΨ]
    refine (total_degree_bound_under_aeval Φ _ fun o => ?_).trans hΦ.1
    cases o with
    | none => simp
    | some i => exact (totalDegree_X _).le
  have hprime : Prime Ψ := prime k (n + 2) N Ψ (by omega) (by omega) hhom aeval_homogeneous_scaling_span_integrality_transcendence
  have hlast : pderiv (Fin.last _) Ψ ≠ 0 := height_bound_specialization.homogeneous_nonzero_pderiv hhom hN2 aeval_homogeneous_scaling_span_integrality_transcendence _
  obtain ⟨P, h, ⟨W⟩⟩ := model k n N Ψ hN2 hhom hprime hlast
  subst h
  have h_aeval_eq_8 : ∀ h : P.n + 2 = P.n + 2, rename (Fin.cast h) Ψ = Ψ := fun h => by
    rw [Fin.cast_refl]; exact rename_id_apply Ψ
  rw [h_aeval_eq_8] at W
  have eval_zero_2 : eval₂ W.ι W.z Ψ = 0 := (W.lifted_polynomial N Ψ hhom).2 dvd_rfl
  have hD0 : eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := (W.lifted_polynomial (N - 1) _ hhom.pderiv).1 h0
    have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hlast hq
    have h1 := hhom.pderiv.totalDegree hlast
    rw [hq, totalDegree_mul_of_isDomain hprime.ne_zero zero_character_bounded_denominator, hhom.totalDegree hprime.ne_zero] at h1
    omega
  have hz : ∀ i, W.z i ≠ 0 := by
    intro i
    obtain ⟨b, hb⟩ := W.surjective_cover i
    have := P.x_ne b
    rw [W.x_inl_formula, hb] at this
    exact right_ne_zero_of_mul this
  have residue_map_compat : W.ι θ ≠ 0 := (map_ne_zero W.ι).2 h_siegel_exists
  have obtain_second_component : IntermediateField.adjoin ℚ (Set.range (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))) = ⊤ := by
    rw [eq_top_iff, ← P.adjoin_eq_top, IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    rw [W.x_inl_formula b]
    refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨(W.e b).castSucc, by simp⟩)
    have hγ : W.γ b ∈ IntermediateField.adjoin ℚ {θ} := by rw [hadj]; trivial
    have h1 : W.ι.toRatAlgHom (W.γ b) ∈ (IntermediateField.adjoin ℚ {θ}).map W.ι.toRatAlgHom :=
      (IntermediateField.mem_map _).2 ⟨_, hγ, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
    refine IntermediateField.adjoin_le_iff.2 ?_ h1
    rw [Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin _ _ ⟨Fin.last _, by rw [Fin.snoc_last]; rfl⟩
  set D := eval₂ W.ι W.z (pderiv (Fin.last _) Ψ) with hD
  obtain ⟨f, hf⟩ : ∃ f : Fin (P.n + 1) → P.K, ∀ i, f i = W.z i.castSucc / D := ⟨_, fun _ => rfl⟩
  have h_valuation_bound_15 : ∀ i, valuation_ring_condition_height_bound_valuation_framework P 1 0 (f i) := fun i => by
    rw [hf]; exact combined_height_bound_conclusion_valuation_transcendence P _ (residue k P N Ψ W hnN hhom aeval_homogeneous_scaling_span_integrality_transcendence (Fin.castSucc i))
  set P' := pair_construction_from_data P W.z (W.ι θ) W.z_zero hz residue_map_compat obtain_second_component
  obtain ⟨T, hT⟩ : ∃ T : Fin P.n → Fin (P.n + 2 + 1), ∀ l, T l = l.succ.castSucc.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hxc : ∀ i, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have h_bounded_dependence_8 : ∀ i : Fin P'.M, P'.x i.castSucc = W.z i := fun i => Fin.snoc_castSucc (α := fun _ => P.K) _ _ i
  have hxl : P'.x (Fin.last _) = W.ι θ := Fin.snoc_last (α := fun _ => P.K) _ _
  have h_prod_ne_zero : P'.x ∘ T = fun l => W.z l.succ.castSucc := by funext l; show P'.x (T l) = _; rw [hT, hxc]
  have hv1 : ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)),
      ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1 := fun O b => by
    obtain ⟨j, -⟩ := P.proper; exact ⟨j, by rw [W.empty j, map_one, Valuation.map_one]⟩
  have log_height_division_bound : ∀ i, valuation_ring_condition_height_bound_valuation_framework P' 1 0 (f i) := by
    intro i O b' hO _
    obtain ⟨b, hb⟩ := valuation_subring_ratio_existence O P.x P.x_ne
    obtain ⟨u, hu0, hfu, hunit⟩ := h_valuation_bound_15 i O b hO hb
    refine ⟨u, hu0, ?_, fun _ => hunit (hv1 O b)⟩
    rw [pow_zero, one_mul, pow_one] at hfu ⊢
    exact hfu
  have h_alg_independent : AlgebraicIndependent ℚ (fun l : Fin P.n => W.z l.succ.castSucc) :=
    height_bound_specialization.algebraic_independent_via_derivations_height_bound_specialization _ (fun j => P.shift_deriv j) fun i j => W.dual i j
  have hind : AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) := by
    have : (fun i : Fin P.n => f i.succ / f 0) = fun i => W.z i.succ.castSucc := by
      funext i
      rw [hf, hf, Fin.castSucc_zero, W.z_zero, div_div_div_cancel_right₀ hD0, div_one]
    rw [this]; exact h_alg_independent
  have diagonalize_cover_result : main_estimates_and_descent g (aeval (option_elim_mv_poly_map P.n) Φ) := aeval_preserves_weight_bound_transcendence_height_bound_framework hΦ _ (option_elim_poly_degree_bound P.n)
  have h_ne_zero_4 : aeval (fun o : Option (Option (Fin P.n)) => o.elim (C θ) X) (aeval (option_elim_mv_poly_map P.n) Φ) ≠ 0 := by
    intro h0
    apply has_fderiv_at
    refine homogeneous_vanishing_on_hyperplane hhom fun u hu => ?_
    have := aeval_eval2_commute_option_elim θ Φ (RingHom.id k) (fun o => o.elim (u (Fin.last _)) fun j => u j.succ.castSucc)
    rw [h0, eval₂_zero, cons_one_snoc_surjective u hu, ← hΨ] at this
    exact this.symm
  obtain ⟨H, h_alg_indep_apply, h_second_component_11, hdvd⟩ := valuation_transcendence_2 g k (Option (Fin P.n)) θ _ hθ diagonalize_cover_result h_ne_zero_4
  have h_coeff_degree_2 : aeval (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc) H = 0 := by
    obtain ⟨r, hr⟩ := hdvd
    have h1 := congrArg
      (eval₂ W.ι (fun o : Option (Fin P.n) => o.elim (W.z (Fin.last _)) fun j => W.z j.succ.castSucc)) hr
    rw [eval₂_mul, aeval_eval2_commute_option_elim, cons_one_snoc_surjective _ W.z_zero, ← hΨ, eval_zero_2, zero_mul, eval₂_map] at h1
    rw [aeval_def, show algebraMap ℤ P.K = W.ι.comp (Int.castRingHom k) from Subsingleton.elim _ _]
    exact h1
  have hrel : ∀ b, bounded_dependence_with_constant ((g + 2) ^ 6) (P'.x ∘ T) (P'.x b) := by
    rw [h_prod_ne_zero]
    intro b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [hxl]
      obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_exists_h⟩ := hθ
      unfold bounded_dependence_with_constant has_small_degree_annihilator
      refine ⟨rename (fun _ => none) H, fun h0 => h_alg_indep_apply (rename_injective _ (fun a b _ => Subsingleton.elim a b)
        (by rw [h0, map_zero])), mono_valuation_growth_transfer (rename_transcendence_height_bound_framework h_second_component_11 _) (by omega), ?_⟩
      rw [aeval_rename]
      have h1 := aeval_ring_hom_map_commute W.ι (fun _ => θ) H
      rw [h_exists_h, map_zero] at h1
      exact h1
    · rw [h_bounded_dependence_8]
      refine fin_succ_last_elim (p := fun i => bounded_dependence_with_constant ((g + 2) ^ 6) (fun l : Fin P.n => W.z l.succ.castSucc) (W.z i))
        ?_ ?_ (fun j => ?_) i
      · rw [W.z_zero]
        unfold bounded_dependence_with_constant has_small_degree_annihilator
        exact ⟨X none - 1, fun h0 => by simpa using congrArg (eval fun _ => (0 : ℤ)) h0,
          mono_valuation_growth_transfer (variable_minus_low_degree none (valuation_one_ge_one 1)) (by omega), by simp⟩
      · unfold bounded_dependence_with_constant has_small_degree_annihilator
        exact ⟨H, h_alg_indep_apply, mono_valuation_growth_transfer h_second_component_11 le_rfl, h_coeff_degree_2⟩
      · unfold bounded_dependence_with_constant has_small_degree_annihilator
        exact ⟨X none - X (some j), fun h0 => by simpa using congrArg (eval fun o => o.elim (1 : ℤ) fun _ => 0) h0,
          mono_valuation_growth_transfer (variable_minus_low_degree none (variable_transcendence_height_bound_framework (some j))) (by omega), by simp⟩
  have j_squared_eq_neg_one : P.determinant_ratio (fun l => W.z l.succ.castSucc) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ := by
    show (Matrix.of fun a b => P.shift_deriv b (W.z a.succ.castSucc) / W.z a.succ.castSucc).det = _
    rw [← Matrix.det_diagonal]
    congr 1
    ext a b
    rw [Matrix.of_apply, W.dual, Matrix.diagonal_apply]
    split_ifs <;> simp
  have left_kernel_of_one_minus_eps : P'.determinant_ratio (P'.x ∘ T) = ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹ :=
    (congrArg P.determinant_ratio h_prod_ne_zero).trans j_squared_eq_neg_one
  obtain ⟨bp, uniform_height_bound_for_large_k⟩ : ∃ bp : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, bp = rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ) :=
    ⟨_, rfl⟩
  have hb : aeval P'.x bp = D := by
    rw [uniform_height_bound_for_large_k]
    show aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (rename
      (fun o : Option (Fin (P.n + 2)) => o.elim (Fin.last (P.n + 2)) Fin.castSucc) (pderiv (some (Fin.last _)) Φ)) = D
    have hpd : pderiv (Fin.last _) Ψ =
        aeval (fun o : Option (Fin (P.n + 2)) => o.elim (C θ) X) (pderiv (some (Fin.last _)) Φ) := by
      rw [hΨ, pderiv_aeval_comm]
    rw [aeval_rename, hD, hpd, eval2_aeval_comm]
    refine congrArg (fun w => aeval w _) (funext fun o => ?_)
    cases o with
    | none => simp
    | some j => simp
  have h_witness_44 : good_index_and_degree_bound ((g + 2) ^ 6) P' T 1 0 f := by
    unfold good_index_and_degree_bound pair_good_condition
    refine ⟨⟨?_, ?_, hrel, fun _ => valuation_one_ge_one _⟩, ?_, fun i => ?_⟩
    · show P.n + 2 + 1 ≤ _; omega
    · have h := h_alg_independent; rw [← h_prod_ne_zero] at h; exact h
    · show 1 + 0 + (P.n + 1) ≤ _; omega
    · unfold bounded_rational_expression
      refine ⟨X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l), bp,
        mono_valuation_growth_transfer (mul_transcendence_height_bound_framework (variable_transcendence_height_bound_framework _) (product_variables T)) (by omega),
        by rw [uniform_height_bound_for_large_k]; exact mono_valuation_growth_transfer (rename_transcendence_height_bound_framework (partial_derivative_transcendence_height_bound_framework hΦ _) _) h_poly_bound, by rw [hb]; exact hD0, ?_⟩
      rw [hb, pow_one, hf]
      erw [left_kernel_of_one_minus_eps]
      show D * (W.z i.castSucc / D / ∏ l : Fin P.n, (W.z l.succ.castSucc)⁻¹) =
        aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ))
          (X (Fin.castSucc (n := P.n + 2) i.castSucc) * ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ)
      have hA : aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) (X (Fin.castSucc (n := P.n + 2) i.castSucc) *
          ∏ l, X (T l) : MvPolynomial (Fin (P.n + 2 + 1)) ℤ) =
          W.z i.castSucc * ∏ l : Fin P.n, W.z l.succ.castSucc := by
        simp only [map_mul, map_prod, aeval_X, hT, Fin.snoc_castSucc]
      refine Eq.trans ?_ hA.symm
      rw [Finset.prod_inv_distrib]
      have H_product_rule : ∏ l : Fin P.n, W.z l.succ.castSucc ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hz _
      field_simp
  set y : Fin (P.n + 2 + 1) → F := Fin.snoc (α := fun _ => F) (fun i => x i / x 0) (algebraMap k F θ) with hy
  have hspec : zero_preserving_map P'.x y := by
    show ∀ p : MvPolynomial (Fin (P.n + 2 + 1)) ℤ, aeval (Fin.snoc (α := fun _ => P.K) W.z (W.ι θ)) p = 0 →
      aeval y p = 0
    intro p hp
    obtain ⟨Dg, H, hH, h_bounded_scaling_eq⟩ := exists_homogeneous_agree_on_hyperplane
      (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p)
    have hq : ∀ (L : Type) [CommRing L] (ρ : k →+* L) (v : Fin (P.n + 2) → L),
        eval₂ ρ v (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (P.n + 2)) k) X (C θ)) p) =
          aeval (Fin.snoc (α := fun _ => L) v (ρ θ)) p := by
      intro L _ ρ v
      rw [eval2_aeval_comm]
      refine congrArg (fun w => aeval w p) (funext fun j => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    have h_mem_9 : eval₂ W.ι W.z H = 0 := by
      rw [h_bounded_scaling_eq _ W.ι W.z W.z_zero, hq]
      exact hp
    obtain ⟨r, hr⟩ := (W.lifted_polynomial Dg H hH).1 h_mem_9
    have hxH : aeval x H = 0 := by rw [hr, map_mul, hx, zero_mul]
    have hu0 : (fun i => x i / x 0) 0 = 1 := div_self hx0
    have hxu : (x 0 • fun i => x i / x 0) = x := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h2 := height_bound_specialization.eval2_smul_homogeneous_height_bound_specialization hH (algebraMap k F) (x 0) fun i => x i / x 0
    rw [hxu, ← aeval_def, hxH, h_bounded_scaling_eq F (algebraMap k F) (fun i => x i / x 0) hu0,
      hq F (algebraMap k F) (fun i => x i / x 0)] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hx0)
  have hyT : y ∘ T = fun l => x l.succ.castSucc / x 0 := by
    funext l; show y (T l) = _; rw [hT, hy, Fin.snoc_castSucc]
  have htc : P'.height_from_valuations y = 0 := by
    unfold Pair.height_from_valuations
    rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
    intro v
    simp only [finsum_eq_if, ite_eq_right_iff]
    intro boolean_component_weight
    obtain ⟨b, hb⟩ := boolean_component_weight ⟨0, Nat.one_pos⟩
    rw [show P'.g ⟨0, Nat.one_pos⟩ = 1 from rfl, show P'.deg ⟨0, Nat.one_pos⟩ = 0 from rfl, map_one, map_one,
      pow_zero] at hb
    exact absurd hb (lt_irrefl _)
  have hxy : Height.logHeight x ≤ Height.logHeight y := by
    have h1 : x = x 0 • (y ∘ Fin.castSucc) := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, hy, Fin.snoc_castSucc]
      field_simp
    calc Height.logHeight x = Height.logHeight (y ∘ Fin.castSucc) := by
          conv_lhs => rw [h1]
          exact Height.logHeight_smul_eq_logHeight _ hx0
      _ ≤ Height.logHeight y := Height.logHeight_comp_le _ _
  rcases lang ((g + 2) ^ 6) P' T 1 f h_witness_44 log_height_division_bound hind F y hspec with hex | hle
  · left
    exact (congrArg (fun w : Fin P.n → F => has_small_degree_annihilator (e ((g + 2) ^ 6) (Module.finrank ℚ F)) w) hyT).mp hex
  · right
    rw [htc, mul_zero, zero_add] at hle
    exact (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg _)).trans hle

end bounded_height_framework.transcendence_height_bound_framework
