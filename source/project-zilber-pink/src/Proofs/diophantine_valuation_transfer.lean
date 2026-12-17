import Proofs.algebraic_independence_transfer_3
import Proofs.gauss_sum_transcendence_2
import Proofs.complex_automorphism_extension
import Proofs.polynomial_growth_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.polynomial_degree_bounds_approximation
open Polynomial

theorem to_witness : primitive_root_conjugation := by
  intro k _ O z π t l E j lp mu_prime_at_base conditional_vector_map h_property_2 pi_ne_zero_3 h_step_2 max_bound_bounded_arithmetic_instances_3_2 indicator_index auxiliary_approximation_existence_transcendence_valuation_bounds _ ht
  by_cases lE : l ∣ E
  swap
  · exact ⟨.refl ℂ, fun a _ _ => by simp, fun _ _ => rfl, fun ε i h h' => ⟨0, (pow_eq_one_iff_of_coprime
      ((lp.coprime_iff_not_dvd.2 lE).pow_left i)).1 ⟨h', h⟩⟩⟩
  obtain ⟨E', rfl⟩ := lE
  have v0 : 0 < O.valuation π := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 pi_ne_zero_3)
  have z0 : z ≠ 0 := fun e => (pow_pos v0 j).ne' (by rw [← indicator_index, e, map_zero])
  have t0 : t ≠ 0 := fun e => z0 (by rw [← ht, e, zero_pow mu_prime_at_base.ne'])
  have t1 : (t ^ E') ^ l = z := by rw [← pow_mul, mul_comm, ht]
  have t2 : ∀ b ∈ k, O.valuation b ≠ O.valuation (t ^ E') := fun b hb e => by
    have a1 : O.valuation (b / π ^ (j / l)) ^ l = O.valuation π ^ (j % l) := by
      rw [map_div₀, div_pow, e, ← map_pow, t1, indicator_index, map_pow, ← pow_mul, div_eq_iff (pow_pos v0 _).ne', ← pow_add, Nat.mod_add_div']
    have a2 := max_bound_bounded_arithmetic_instances_3_2 _ (div_mem hb (pow_mem h_property_2 (j / l))) ((pow_lt_one_iff_of_nonneg zero_le' lp.ne_zero).1
      (a1.trans_lt (pow_lt_one₀ v0.le h_step_2 fun e => auxiliary_approximation_existence_transcendence_valuation_bounds (Nat.dvd_of_mod_eq_zero e))))
    exact (pow_lt_pow_right_of_lt_one₀ v0 h_step_2 (Nat.mod_lt j lp.pos)).not_ge (a1.ge.trans (pow_le_pow_left₀ zero_le' a2 l))
  obtain ⟨q, q0, p_adic_val⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_lt_one_implies_natural_lt_one O (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k h_property_2) pi_ne_zero_3 h_step_2
  obtain ⟨σ, fx, iterated_f_final_property, ne⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.div_p_in_V k (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) O q0 p_adic_val
    ((t1 ▸ matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k conditional_vector_map : IsAlgebraic ℚ ((t ^ E') ^ l)).of_pow lp.pos) t2
  refine ⟨σ, iterated_f_final_property, fx, fun ε i h h' => ?_⟩
  obtain ⟨m, hm⟩ : orderOf (σ t / t) ∣ l * E' := orderOf_dvd_of_pow_eq_one (by rw [div_pow, ← map_pow, ht, fx z conditional_vector_map, div_self z0])
  have lm : ¬ l ∣ m := fun ⟨m', e⟩ => ne (by
    rw [← div_eq_one_iff_eq (pow_ne_zero _ t0), map_pow, ← div_pow, ← orderOf_dvd_iff_pow_eq_one]
    exact ⟨m', Nat.eq_of_mul_eq_mul_left lp.pos (by rw [hm, e]; ring)⟩)
  haveI : NeZero (orderOf (σ t / t)) := ⟨fun e => mu_prime_at_base.ne' (by rw [hm, e, zero_mul])⟩
  obtain ⟨r, -, hr⟩ := (IsPrimitiveRoot.orderOf (σ t / t)).eq_pow_of_pow_eq_one (ξ := ε) ((pow_eq_one_iff_of_coprime
    ((lp.coprime_iff_not_dvd.2 lm).pow_left i)).1 ⟨by rw [← pow_mul, mul_comm, pow_mul, h', one_pow], by rw [← pow_mul, ← hm, h]⟩)
  exact ⟨r, hr.symm⟩

theorem partial_in_weierstrass : h_prime_avoidance_finite_basis := fun R _ _ h hh => by
  classical
  suffices H : ∀ I : Ideal R, ∃ s : Finset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧
      ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → ∃ P ∈ s, P ≤ Q ∧ h P ∉ Q from (H ⊥).imp fun s hs => ⟨hs.1, fun Q hQ => hs.2 Q hQ bot_le⟩
  refine IsNoetherian.induction fun (I : Ideal R) ih => ?_
  have st := fun a (ha : a ∉ I) => ih (I ⊔ Ideal.span {a}) (Submodule.lt_sup_iff_notMem.2 ha)
  have le : ∀ {Q : Ideal R} {a}, I ≤ Q → a ∈ Q → I ⊔ Ideal.span {a} ≤ Q := fun h h' =>
    sup_le h ((Ideal.span_singleton_le_iff_mem _).2 h')
  by_cases hI : I.IsPrime
  · obtain ⟨s, s1, s2⟩ := st _ (hh I hI)
    refine ⟨insert I s, Finset.forall_mem_insert _ _ _ |>.2 ⟨hI, s1⟩, fun Q hQ e => ?_⟩
    by_cases e' : h I ∈ Q
    · exact (s2 Q hQ (le e e')).imp fun P hP => ⟨Finset.mem_insert_of_mem hP.1, hP.2⟩
    · exact ⟨I, Finset.mem_insert_self _ _, e, e'⟩
  rcases Ideal.not_isPrime_iff.1 hI with rfl | ⟨a, ha, b, hb, e⟩
  · exact ⟨∅, by simp, fun Q hQ e => absurd (top_le_iff.1 e) hQ.ne_top⟩
  obtain ⟨s, s1, s2⟩ := st a ha
  obtain ⟨t, t1, t2⟩ := st b hb
  exact ⟨s ∪ t, Finset.forall_mem_union.2 ⟨s1, t1⟩, fun Q hQ e' => (hQ.mem_or_mem (e' e)).elim
    (fun c => (s2 Q hQ (le e' c)).imp fun P hP => ⟨Finset.mem_union_left _ hP.1, hP.2⟩)
    fun c => (t2 Q hQ (le e' c)).imp fun P hP => ⟨Finset.mem_union_right _ hP.1, hP.2⟩⟩

theorem valuation_minimizer_exists {O : ValuationSubring ℂ} (hO : ∀ a, IsAlgebraic ℚ a → O.valuation a ≤ 1) {ι : Type} [Fintype ι] {r : ι → ℂ} {i : ι}
    (hr : r i ≠ 0) : ∃ a : ι → ℂ, (∀ i, IsAlgebraic ℚ (a i)) ∧ a ≠ 0 ∧ ∀ e : ι → ℂ, (∀ i, IsAlgebraic ℚ (e i)) →
      ∑ i, a i * e i ≠ 0 → O.valuation (r i) ≤ O.valuation (∑ i, r i * e i) := by
  let m : Submodule (algebraicClosure ℚ ℂ) ℂ :=
    { carrier := {x | O.valuation x < O.valuation (r i)}
      add_mem' := O.valuation.map_add_lt
      zero_mem' := O.valuation.map_zero.trans_lt (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hr))
      smul_mem' c x hx := (map_mul O.valuation c.1 x).trans_lt
        ((mul_le_of_le_one_left' (hO _ (mem_algebraicClosure_iff.1 c.2))).trans_lt hx) }
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem (p := m) (v := r i) (lt_irrefl (O.valuation (r i)))
  refine ⟨fun j => f (r j), fun j => mem_algebraicClosure_iff.1 (f (r j)).2, fun e => f1 (Subtype.ext (congrFun e i)),
    fun e he h => not_lt.1 fun c => h ?_⟩
  have := congrArg (algebraicClosure ℚ ℂ).val (f2 (show ∑ j, (⟨e j, mem_algebraicClosure_iff.2 (he j)⟩ :
    algebraicClosure ℚ ℂ) • r j ∈ m from (Finset.sum_congr rfl fun j _ => mul_comm (r j) (e j)) ▸ c))
  simpa [mul_comm] using this
theorem algebraic_independence_transfer_polynomial_degree_bounds_approximation : algebraic_independence_transfer_transcendence_main_hypotheses := fun P ι κ _ _ e f r s h1 h2 i j => by
  by_cases c : r i * s j = 0
  · exact c ▸ isAlgebraic_zero
  have : (algebraMap (algebraicClosure ℚ ℂ) ℂ).IsIntegralElem (r i * s j) := (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.den_one_iff_int_mul _).2 fun O hO => by
    have h_comap_bound : ∀ a, IsAlgebraic ℚ a → O.valuation a ≤ 1 := fun a h =>
      (O.valuation_le_one_iff _).2 (hO ⟨a, mem_algebraicClosure_iff.2 h⟩)
    obtain ⟨a, a1, a2, a3⟩ := valuation_minimizer_exists h_comap_bound (left_ne_zero_of_mul c)
    obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := valuation_minimizer_exists h_comap_bound (right_ne_zero_of_mul c)
    obtain ⟨p, hp⟩ := not_forall.1 fun h => (h2 a b a1 bound_iterated h).elim a2 k_leq_R_bound
    rw [← O.valuation_le_one_iff, map_mul]
    exact (mul_le_mul' (a3 _ (h1 p).1 (left_ne_zero_of_mul hp)) (card_le_two_pow_T _ (h1 p).2.1 (right_ne_zero_of_mul hp))).trans
      ((map_mul _ _ _).ge.trans (h_comap_bound _ (h1 p).2.2.2))
  exact (isIntegral_trans (R := ℚ) (A := algebraicClosure ℚ ℂ) _ this).isAlgebraic

section
variable {σ : Type}
def cyclic_vector_property_cartan_subalgebra_spectral (e : ℕ) (p : (MvPolynomial σ ℂ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e
theorem cyclic_vector_property_cartan_subalgebra_spectral.mul {e e' : ℕ} {p q : (MvPolynomial σ ℂ)[X]} (h : cyclic_vector_property_cartan_subalgebra_spectral e p) (h' : cyclic_vector_property_cartan_subalgebra_spectral e' q) : cyclic_vector_property_cartan_subalgebra_spectral (e + e') (p * q) := fun i => by
  rw [coeff_mul]
  exact MvPolynomial.totalDegree_finsetSum_le fun c _ => (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (h _) (h' _))
theorem const_is_poly_of_degree_le {e : ℕ} {r : MvPolynomial σ ℂ} (h : r.totalDegree ≤ e) : cyclic_vector_property_cartan_subalgebra_spectral e (C r) := fun i => by
  rw [coeff_C]
  split_ifs <;> simp [h]
theorem charpoly_bounded_coeff_degree {m : Type} [Fintype m] [DecidableEq m] {e : ℕ} {M : Matrix m m (MvPolynomial σ ℂ)}
    (h : ∀ i j, (M i j).totalDegree ≤ e) : cyclic_vector_property_cartan_subalgebra_spectral (Fintype.card m * e) M.charpoly := fun k => by
  have h1 : ∀ i j, cyclic_vector_property_cartan_subalgebra_spectral e (M.charmatrix i j) := fun i j k => by
    rw [Matrix.charmatrix_apply, coeff_sub, Matrix.diagonal_apply]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (const_is_poly_of_degree_le (h i j) k))
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  have h2 : ∀ (f : m → m) (s : Finset m), cyclic_vector_property_cartan_subalgebra_spectral (s.card * e) (∏ i ∈ s, M.charmatrix (f i) i) := fun f s => by
    induction s using Finset.induction_on with
    | empty => exact const_is_poly_of_degree_le (r := 1) (by simp)
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]; exact (h1 _ _).mul ih
  rw [Matrix.charpoly, Matrix.det_apply, finset_sum_coeff]
  refine MvPolynomial.totalDegree_finsetSum_le fun g _ => ?_
  rw [Units.smul_def, coeff_smul]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (h2 g _ k)
variable {A m : Type} [CommRing A] [Algebra (MvPolynomial σ ℂ) A] [Fintype m] (b : m → A)
def structure_lt_m (e : ℕ) (y : A) : Prop := ∃ M : Matrix m m (MvPolynomial σ ℂ), (∀ i j, (M i j).totalDegree ≤ e) ∧
  (M.map (algebraMap _ A)).mulVec b = y • b
variable {b} {e e' : ℕ} {y y' : A}
theorem structure_lt_m.add (h : structure_lt_m (σ := σ) b e y) (h' : structure_lt_m (σ := σ) b e y') : structure_lt_m (σ := σ) b e (y + y') :=
  h.elim fun M h => h'.elim fun M' h' => ⟨M + M', fun i j => (MvPolynomial.totalDegree_add _ _).trans (max_le (h.1 i j) (h'.1 i j)),
    by rw [Matrix.map_add _ (map_add _), Matrix.add_mulVec, h.2, h'.2, add_smul]⟩
theorem structure_lt_m.mul (h : structure_lt_m (σ := σ) b e y) (h' : structure_lt_m (σ := σ) b e' y') : structure_lt_m (σ := σ) b (e + e') (y * y') :=
  h.elim fun M h => h'.elim fun M' h' => ⟨M * M', fun i j => MvPolynomial.totalDegree_finsetSum_le fun k _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (h.1 i k) (h'.1 k j)),
    by rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h'.2, Matrix.mulVec_smul, h.2, smul_smul, mul_comm]⟩
theorem bounded_degree_scalar_action_algebra_map {r : MvPolynomial σ ℂ} (h : r.totalDegree ≤ e) : structure_lt_m (σ := σ) b e (algebraMap _ A r) := by
  classical
  refine ⟨.diagonal fun _ => r, fun i j => ?_, funext fun i => by simp [Matrix.mulVec_diagonal]⟩
  rw [Matrix.diagonal_apply]
  split_ifs <;> simp [h]
theorem structure_lt_m.pow (h : structure_lt_m (σ := σ) b e y) (n : ℕ) : structure_lt_m (σ := σ) b (e * n) (y ^ n) := by
  induction n with
  | zero => simpa using bounded_degree_scalar_action_algebra_map (σ := σ) (b := b) (r := 1) (e := 0) (by simp)
  | succ n ih => exact pow_succ y n ▸ ih.mul h
theorem structure_lt_m.divisibility_lift_from_elements [IsDomain A] (h : structure_lt_m (σ := σ) b e y) (hb : b ≠ 0) (hy : y ≠ 0) :
    ∃ r : MvPolynomial σ ℂ, r ≠ 0 ∧ r.totalDegree ≤ Fintype.card m * e ∧ y ∣ algebraMap _ A r := by
  classical
  obtain ⟨M, h1, h2⟩ := h
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ M.charpoly_monic.ne_zero 0
  rw [C_0, sub_zero] at q_bracket_bound pm_identity
  have h3 : aeval y M.charpoly = 0 := by
    rw [← eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨b, hb, funext fun i => by simp [Matrix.sub_mulVec, h2, Matrix.mulVec_diagonal]⟩
  refine ⟨q.coeff 0, mt X_dvd_iff.2 pm_identity, ?_, -aeval y q.divX, ?_⟩
  · rw [← coeff_X_pow_mul q (rootMultiplicity 0 M.charpoly), ← q_bracket_bound]
    exact charpoly_bounded_coeff_degree h1 _
  · rw [q_bracket_bound, map_mul, aeval_X_pow, mul_eq_zero_iff_left (pow_ne_zero _ hy), ← X_mul_divX_add q, map_add, map_mul, aeval_X, aeval_C] at h3
    linear_combination h3
end
theorem exists_gamma_beta_factorization {n : ℕ} {κ A : Type} [Fintype κ] [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra (MvPolynomial (Fin n) ℂ) A]
    (hC : ∀ c, algebraMap (MvPolynomial (Fin n) ℂ) A (.C c) = algebraMap ℂ A c)
    (inj : ∀ r, algebraMap (MvPolynomial (Fin n) ℂ) A r = 0 → r = 0) {φ : κ → A}
    (h : ∀ i, IsAlgebraic (MvPolynomial (Fin n) ℂ) (φ i)) : ∃ c : ℕ, ∀ P : MvPolynomial κ ℂ, MvPolynomial.aeval φ P ≠ 0 →
      ∃ r : MvPolynomial (Fin n) ℂ, r ≠ 0 ∧ r.totalDegree ≤ c * P.totalDegree ∧ MvPolynomial.aeval φ P ∣ algebraMap _ A r := by
  classical
  choose d d0 d1 using fun i => (h i).exists_integral_multiple
  have d2 : ∀ i, IsIntegral (MvPolynomial (Fin n) ℂ) ((∏ j, d j) • φ i) := fun i => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    exact (d1 i).smul _
  have zero_pos_def := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => d0 i
  generalize ∏ j, d j = D at d2 zero_pos_def
  obtain ⟨m, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (fg_adjoin_of_finite (Set.finite_range _) (Set.forall_mem_range.2 d2))
  have index_three : b ≠ 0 := fun e => one_ne_zero (Submodule.span_le (p := ⊥).2 (Set.forall_mem_range.2 (congrFun e)) (hb.ge (Subalgebra.one_mem _)))
  have bound_iterated : ∀ i j, ∃ c : Fin m → MvPolynomial (Fin n) ℂ, ∑ k, c k • b k = (D • φ i) * b j := fun i j =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hb.ge (Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨i, rfl⟩)
      (hb.le (Submodule.subset_span ⟨j, rfl⟩))))
  choose M hM using bound_iterated
  obtain ⟨c, hc⟩ := Finite.exists_le fun o : Option (κ × Fin m × Fin m) => (o.elim D fun x => M x.1 x.2.1 x.2.2).totalDegree
  have r1 : ∀ i, structure_lt_m (σ := Fin n) b c (algebraMap _ _ D * φ i) := fun i => ⟨.of (M i), fun j k => hc (some (i, j, k)), funext fun j => by
    simpa [Matrix.mulVec, dotProduct, Algebra.smul_def] using hM i j⟩
  have r2 : ∀ (ν : κ → ℕ) (s : Finset κ), structure_lt_m (σ := Fin n) b (c * ∑ i ∈ s, ν i) (∏ i ∈ s, (algebraMap _ _ D * φ i) ^ ν i) := fun ν s => by
    induction s using Finset.induction_on with
    | empty => simpa using bounded_degree_scalar_action_algebra_map (σ := Fin n) (b := b) (r := 1) (e := 0) (by simp)
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_add]; exact ((r1 i).pow _).mul ih
  refine ⟨m * c, fun P y0_in_domain_X => ?_⟩
  have minimum_exponential_sum_implies_zero_derivative : structure_lt_m (σ := Fin n) b (c * P.totalDegree) (algebraMap _ _ D ^ P.totalDegree * MvPolynomial.aeval φ P) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_induction _ _ (fun _ _ => structure_lt_m.add) (by simpa using bounded_degree_scalar_action_algebra_map (σ := Fin n) (b := b) (r := 0) (by simp))
      fun ν hν => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (MvPolynomial.le_totalDegree hν)
    convert ((r2 ν ν.support).mul ((bounded_degree_scalar_action_algebra_map (r := D) (hc none)).pow k)).mul (bounded_degree_scalar_action_algebra_map (MvPolynomial.totalDegree_C (P.coeff ν)).le) using 1
    · rw [hk, mul_add]
      rfl
    · rw [hk, pow_add, hC]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      ring
  obtain ⟨r, height_zero_real, fin24_to_fin4_integer_table, hz⟩ := minimum_exponential_sum_implies_zero_derivative.divisibility_lift_from_elements index_three (mul_ne_zero (pow_ne_zero _ (mt (inj D) zero_pos_def)) y0_in_domain_X)
  exact ⟨r, height_zero_real, by rwa [Fintype.card_fin, ← mul_assoc] at fin24_to_fin4_integer_table, (dvd_mul_left _ _).trans hz⟩
theorem prime_exponent_existence : power_series_order_bound := fun n κ _ φ h => by
  haveI : IsDomain (MvPowerSeries (Fin n) ℂ) := NoZeroDivisors.to_isDomain _
  refine (exists_gamma_beta_factorization (MvPolynomial.coeToMvPowerSeries.algHom ℂ).commutes (fun r e => MvPolynomial.ext _ _ fun ν =>
    congrArg (MvPowerSeries.coeff ν) e) h).imp fun c hc P hP => by_contra fun y0_in_domain_X => ?_
  obtain ⟨r, height_zero_real, fin24_to_fin4_integer_table, z, hz⟩ := hc P y0_in_domain_X
  obtain ⟨ν, hν⟩ := MvPolynomial.ne_zero_iff.1 height_zero_real
  have := MvPowerSeries.order_le (f := algebraMap _ (MvPowerSeries (Fin n) ℂ) r) (d := ν) hν
  rw [hz] at this
  refine hP.not_ge (((le_self_add.trans MvPowerSeries.le_order_mul).trans this).trans (Nat.cast_le.2 ?_))
  exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hν)).trans fin24_to_fin4_integer_table

theorem monic_poly_divisibility_difference {f : ℤ[X]} (hf : f.Monic) : ∃ R : ℤ[X], R ≠ 0 ∧ ∀ (m : ℕ) (a b : ℤ), (m : ℤ) ∣ f.eval a → (m : ℤ) ∣ f.eval b →
    (m : ℤ) ∣ R.eval (a - b) := by
  let I := {x : ℕ × ℤ × ℤ // (x.1 : ℤ) ∣ f.eval x.2.1 ∧ (x.1 : ℤ) ∣ f.eval x.2.2}
  have ev : ∀ (g : ℤ[X]) (u : I → ℤ), g.eval₂ (algebraMap ℤ _) (fun i : I => (u i : ZMod i.1.1)) = 0 ↔
      ∀ i : I, (i.1.1 : ℤ) ∣ g.eval (u i) := fun g u => funext_iff.trans (forall_congr' fun i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast ((Pi.evalRingHom (fun i : I => ZMod i.1.1) i).comp (algebraMap ℤ _)),
      ← eval₂_at_apply, eq_intCast]
    exact (hom_eval₂ g _ (Pi.evalRingHom (fun i : I => ZMod i.1.1) i) _).congr_left)
  have it : ∀ u : I → ℤ, (∀ i : I, (i.1.1 : ℤ) ∣ f.eval (u i)) → IsIntegral ℤ fun i : I => (u i : ZMod i.1.1) :=
    fun u h => ⟨f, hf, (ev f u).2 h⟩
  obtain ⟨R, bad_reduction_condition, galois_root_adjoin⟩ := (it _ fun i => i.2.1).sub (it _ fun i => i.2.2)
  exact ⟨R, bad_reduction_condition.ne_zero, fun m a b h h' => (ev R fun i => i.1.2.1 - i.1.2.2).1
    ((congrArg (R.eval₂ _) (_root_.funext fun i => Int.cast_sub _ _)).trans galois_root_adjoin) ⟨(m, a, b), h, h'⟩⟩
theorem eigenvalue_bound_integer_matrix (R : ℤ[X]) : ∃ c : ℕ, ∀ (U : ℕ) (h : ℤ), 2 ≤ U → h.natAbs ≤ U → (R.eval h).natAbs ≤ U ^ c := by
  induction R using Polynomial.induction_on with
  | C a => exact ⟨a.natAbs, fun U h u _ => by rw [eval_C]; exact (Nat.lt_pow_self u).le⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun U h u e => ?_⟩
    have h1 := (ha U h u e).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb U h u e).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    have h3 := Nat.mul_le_mul_left (U ^ (a + b)) u
    rw [eval_add, pow_succ]
    omega
  | monomial n a hp =>
    refine hp.elim fun c hc => ⟨c + 1, fun U h u e => ?_⟩
    rw [pow_succ, ← mul_assoc, eval_mul_X, Int.natAbs_mul, pow_succ]
    exact Nat.mul_le_mul (hc U h u e) e
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds in
theorem p_prime_in_ring : monic_separable_prime_divisibility := fun f hf hd _ => by
  classical
  obtain ⟨R, pair_relation_def, bad_reduction_condition⟩ := monic_poly_divisibility_difference hf
  obtain ⟨c, hc⟩ := eigenvalue_bound_integer_matrix R
  have g_at_base : R * f.divX ≠ 0 := mul_ne_zero pair_relation_def fun e => hd.ne' (by rw [divX_eq_zero_iff.1 e, natDegree_C])
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ h : ℤ, T ≤ h.natAbs → R.eval h ≠ 0 ∧ f.divX.eval h ≠ 0 :=
    ⟨(R * f.divX).roots.toFinset.sup Int.natAbs + 1, fun h e => mul_ne_zero_iff.1 fun e' => Nat.not_succ_le_self _ (e.trans
      (Finset.le_sup (Multiset.mem_toFinset.2 ((mem_roots g_at_base).2 (eval_mul.trans e')))))⟩
  obtain ⟨c', hc'⟩ : rho_structure fun Z => (T * (4 * Z) + 2) ^ (c * 4) + ((f.coeff 0).natAbs + T + 1) + T * (4 * Z) :=
    have := (rho_structure.const T).mul ((rho_structure.const 4).mul rho_structure.identity_is_polynomial_growth)
    (((this.add (.const 2)).pow _).add (.const _)).add this
  refine ⟨c', fun Z N one_point_weighted_sum_probabilistic_independence_bounds triangular_action_conditions hN => by_contra fun H => ?_⟩
  specialize hc (T * (4 * Z) + 2)
  specialize hc' Z one_point_weighted_sum_probabilistic_independence_bounds
  have beta_representation_prop : ∀ h : ℤ, h.natAbs ≤ 4 * Z → (R.eval (T * h)).natAbs ≤ (T * (4 * Z) + 2) ^ c := fun h e =>
    hc _ (Nat.le_add_left _ _) (by rw [Int.natAbs_mul]; exact (Nat.mul_le_mul_left T e).trans (Nat.le_add_right _ _))
  have derivation_integrality : 0 < (T * (4 * Z) + 2) ^ c := by positivity
  simp only [pow_mul] at hc'
  generalize (T * (4 * Z) + 2) ^ c = U at hc' beta_representation_prop derivation_integrality
  let a := fun i : ℕ => U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i
  let F := fun i => (f.eval (a i : ℤ)).natAbs
  have solve_linear_system : ∀ i, U ^ 4 + 1 ≤ F i := fun i => by
    have h1 := Nat.le_mul_of_pos_right (a i) (Int.natAbs_pos.2 (hT (a i) (by simp only [a, Int.natAbs_natCast]; omega)).2)
    have h2 := congrArg (eval (a i : ℤ)) (X_mul_divX_add f)
    have h3 := Int.natAbs_mul (a i) (f.divX.eval (a i : ℤ))
    rw [eval_add, eval_mul, eval_X, eval_C] at h2
    have h4 : a i = U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i := rfl
    rw [Int.natAbs_natCast] at h3
    simp only [F, ← h2]
    omega
  have ackermann_13 : ∀ i, F i ≠ 0 := fun i => (Nat.succ_pos _).trans_le (solve_linear_system i) |>.ne'
  let S := Finset.range Z ∪ N.natAbs.primeFactors
  have S1 : S.card ≤ 2 * Z := by
    have h1 : 2 ^ N.natAbs.primeFactors.card ≤ 2 ^ Z := (Finset.pow_card_le_prod _ id 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le).trans ((Nat.le_of_dvd (Int.natAbs_pos.2 triangular_action_conditions) (Nat.prod_primeFactors_dvd _)).trans
        (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast hN))
    have h2 := Finset.card_union_le (Finset.range Z) N.natAbs.primeFactors
    rw [Nat.pow_le_pow_iff_right one_lt_two] at h1
    rw [Finset.card_range] at h2
    exact h2.trans (by omega)
  have extended_structure_polynomial_ring_hom_triangulation : ∀ p, p.Prime → p ∉ S → ∀ i < 4 * Z, ¬ p ∣ F i := fun p hp hS i hi e => H ⟨p, a i, hp,
    not_lt.1 fun c => hS (Finset.mem_union_left _ (Finset.mem_range.2 c)), fun c => hS (Finset.mem_union_right _
      (hp.mem_primeFactors (Int.natCast_dvd.1 c) (Int.natAbs_ne_zero.2 triangular_action_conditions))), by
        rw [Nat.abs_cast]
        exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_left T hi.le) _).trans hc', Int.natAbs_ne_zero.1 (ackermann_13 i), Int.natCast_dvd.2 e⟩
  choose j delta_x_expansion_sum delta_eq_difference using fun p : ℕ => Finset.exists_max_image (Finset.range (4 * Z)) (fun i => (F i).factorization p)
    ⟨0, Finset.mem_range.2 (by omega)⟩
  let W := (Finset.Icc (-(4 * Z) : ℤ) (4 * Z)).erase 0
  have vanishing_propagation : ∀ h ≠ 0, (R.eval (T * h : ℤ)).natAbs ≠ 0 := fun h e => Int.natAbs_ne_zero.2 (hT _ (by
    rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_right T (Int.natAbs_pos.2 e))).1
  have ax_schining_main := Finset.prod_ne_zero_iff.2 fun h (e : h ∈ W) => vanishing_propagation h (Finset.mem_erase.1 e).1
  have dvd_map : ∏ i ∈ Finset.range (4 * Z) \ S.image j, F i ∣ ∏ h ∈ W, (R.eval (T * h : ℤ)).natAbs := by
    refine (Nat.factorization_prime_le_iff_dvd (Finset.prod_ne_zero_iff.2 fun i _ => ackermann_13 i) ax_schining_main).1 fun p hp => ?_
    rw [Nat.factorization_prod_apply fun i _ => ackermann_13 i, Nat.factorization_prod_apply fun h e => vanishing_propagation h (Finset.mem_erase.1 e).1]
    by_cases hS : p ∈ S
    swap
    · exact (Finset.sum_eq_zero fun i hi => Nat.factorization_eq_zero_of_not_dvd
        (extended_structure_polynomial_ring_hom_triangulation p hp hS i (Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1))).trans_le (Nat.zero_le _)
    have ne : ∀ i ∈ Finset.range (4 * Z) \ S.image j, (i : ℤ) - j p ≠ 0 := fun i hi e =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_image.2 ⟨p, hS, by omega⟩)
    refine (Finset.sum_le_sum (g := fun i : ℕ => (R.eval (T * ((i : ℤ) - j p))).natAbs.factorization p) fun i hi => ?_).trans
      ((Finset.sum_image (f := fun h => (R.eval (T * h : ℤ)).natAbs.factorization p) (g := fun i : ℕ => (i : ℤ) - j p)
        fun i _ i' _ e => by simpa using e).ge.trans (Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun i hi => ?_)))
    · have := bad_reduction_condition _ (a i) (a (j p)) (Int.natCast_dvd.2 (Nat.ordProj_dvd (F i) p)) (Int.natCast_dvd.2
        ((hp.pow_dvd_iff_le_factorization (ackermann_13 _)).2 (delta_eq_difference p i (Finset.mem_sdiff.1 hi).1)))
      rw [show (a i : ℤ) - a (j p) = T * (i - j p) by simp only [a]; push_cast; ring] at this
      exact (hp.pow_dvd_iff_le_factorization (vanishing_propagation _ (ne i hi))).1 (Int.natCast_dvd.1 this)
    · have h1 := Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1
      have h2 := Finset.mem_range.1 (delta_x_expansion_sum p)
      exact Finset.mem_erase.2 ⟨ne i hi, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have c1 : 2 * Z ≤ (Finset.range (4 * Z) \ S.image j).card := by
    have h1 := Finset.le_card_sdiff (S.image j) (Finset.range (4 * Z))
    have h2 := Finset.card_image_le (s := S) (f := j)
    rw [Finset.card_range] at h1
    omega
  have c2 : W.card = 4 * (2 * Z) := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
    omega
  refine (Nat.pow_lt_pow_left (Nat.lt_succ_self (U ^ 4)) (n := 2 * Z) (by omega)).not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos _) c1).trans ((Finset.pow_card_le_prod _ _ _ fun i _ => solve_linear_system i).trans
      ((Nat.le_of_dvd ax_schining_main.bot_lt dvd_map).trans ((Finset.prod_le_pow_card _ _ U fun h e => beta_representation_prop h ?_).trans_eq (by rw [c2, pow_mul])))))
  have := Finset.mem_Icc.1 (Finset.mem_erase.1 e).2
  omega

end almost_complex_lattice_automorphic.H.polynomial_degree_bounds_approximation
