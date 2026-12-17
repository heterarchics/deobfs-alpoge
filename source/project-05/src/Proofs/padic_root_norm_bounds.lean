import Proofs.companion_matrix_basis
import Proofs.gauss_norm_divisibility

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.solution_search_encoding

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (short_element_data f)} {φ : short_element_data f →+* algebraic_closure_Q_galois_scheme_definitions}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℕ} {z : ι → short_element_data f} {u δ : short_element_data f}

section
variable {p : ℕ} [Fact p.Prime] {P : Polynomial ℤ} {x : PadicAlgCl p}

private theorem int_norm_eq_padic_norm (m : ℤ) : ‖(m : PadicAlgCl p)‖ = ‖(m : ℚ_[p])‖ := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']

private theorem padic_integer_norm_lower_bound {m : ℤ} (m₀ : m ≠ 0) :
    1 ≤ m.natAbs * ‖(m : PadicAlgCl p)‖ := by
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [int_norm_eq_padic_norm, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.2 m₀),
    Padic.valuation_intCast, zpow_neg,
    zpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 m₀) (pow_padicValNat_dvd (p := p) (n := m.natAbs))

private theorem kernel_shifted_product_bound (e : Polynomial.aeval x P = 0) (k : ℕ) {C : ℝ} (C₀ : 0 ≤ C)
    (h : ∀ j ≠ k, ‖(P.coeff j : PadicAlgCl p)‖ * ‖x‖ ^ j ≤ C) :
      ‖(P.coeff k : PadicAlgCl p)‖ * ‖x‖ ^ k ≤ C := by
  rw [Polynomial.aeval_eq_sum_range' (n := P.natDegree + k + 1) (by omega),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : k < _)), add_eq_zero_iff_eq_neg] at e
  rw [← norm_pow, ← norm_mul, ← zsmul_eq_mul, e, norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg C₀ fun j hj => ?_
  rw [zsmul_eq_mul, norm_mul, norm_pow]
  exact h j (Finset.ne_of_mem_erase hj)

private theorem int_norm_le_one_mul (m : ℤ) {t : ℝ} (t₀ : 0 ≤ t) : ‖(m : PadicAlgCl p)‖ * t ≤ t :=
  mul_le_of_le_one_left t₀ (IsUltrametricDist.norm_intCast_le_one _ m)

private theorem monic_root_norm_le_one (e : Polynomial.aeval x P = 0) (hP : P.Monic) : ‖x‖ ≤ 1 := by
  refine not_lt.1 fun h => ?_
  have x₀ := one_pos.trans h
  have k := kernel_shifted_product_bound e P.natDegree (C := ‖x‖ ^ P.natDegree / ‖x‖) (by positivity) fun j hj => by
    rcases hj.lt_or_gt with hj | hj
    · refine (int_norm_le_one_mul _ (by positivity)).trans ((le_div_iff₀ x₀).2 ?_)
      exact pow_succ ‖x‖ j ▸ pow_le_pow_right₀ h.le hj
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, Int.cast_zero, norm_zero, zero_mul]
      positivity
  rw [hP.coeff_natDegree, Int.cast_one, norm_one, one_mul] at k
  exact k.not_gt (div_lt_self (by positivity) h)

private theorem constant_coeff_norm_le_root_norm (e : Polynomial.aeval x P = 0) (h : ‖x‖ ≤ 1) :
    ‖(P.coeff 0 : PadicAlgCl p)‖ ≤ ‖x‖ := by
  simpa using kernel_shifted_product_bound e 0 (norm_nonneg x) fun j hj =>
    (int_norm_le_one_mul _ (by positivity)).trans (pow_le_of_le_one (norm_nonneg x) h hj)

private theorem p_adic_root_coefficient_bound (e : Polynomial.aeval x P = 0) (h : ‖x‖ < 1) {n : ℕ}
    (hn : ¬(p : ℤ) ∣ P.coeff n) :
    ‖x‖ ^ n ≤ (p : ℝ)⁻¹ := by
  classical
  have ex : ∃ n, ¬(p : ℤ) ∣ P.coeff n := ⟨n, hn⟩
  refine (pow_le_pow_of_le_one (norm_nonneg x) h.le (Nat.find_min' ex hn)).trans ?_
  have k := kernel_shifted_product_bound e (Nat.find ex) (C := max (‖x‖ ^ Nat.find ex * ‖x‖) (p : ℝ)⁻¹) (by
    positivity) fun j hj => by
    rcases hj.lt_or_gt with hj | hj
    · refine le_max_of_le_right ((mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg x) h.le)).trans ?_)
      simpa [int_norm_eq_padic_norm] using (Padic.norm_int_le_pow_iff_dvd (P.coeff j) 1).2
        (by simpa using Nat.find_min ex hj)
    · refine le_max_of_le_left ((int_norm_le_one_mul _ (by positivity)).trans ?_)
      exact pow_succ ‖x‖ _ ▸ pow_le_pow_of_le_one (norm_nonneg x) h.le hj
  rw [int_norm_eq_padic_norm, (Padic.norm_int_le_one _).eq_of_not_lt
    (mt Padic.norm_intCast_lt_one_iff.1 (Nat.find_spec ex)), one_mul] at k
  rcases le_max_iff.1 k with k | k
  · rw [(pow_nonneg (norm_nonneg x) _).eq_of_not_lt' fun o => k.not_gt (mul_lt_of_lt_one_right o h)]
    positivity
  · exact k

end

private theorem charpoly_eval_self_zero (x : short_element_data f) : Polynomial.aeval x x.1.charpoly = 0 := by
  let val : short_element_data f →ₐ[ℚ] Matrix _ _ ℚ := (Algebra.adjoin ℚ {companion_matrix_solution_search_encoding f}).val
  refine Subtype.val_injective ((Polynomial.aeval_algHom_apply val x _).symm.trans ?_)
  exact Matrix.aeval_self_charpoly x.1

private theorem padic_algcl_injective_norm_bounds {p : ℕ} [Fact p.Prime] {ψ : short_element_data f →+* PadicAlgCl p}
    (hψ : Function.Injective ψ)
    (x : short_element_data f) : 1 ≤ complexity_measure_of_matrix x ∧ ‖ψ x‖ ≤ complexity_measure_of_matrix x ∧
      (x ≠ 0 → 1 ≤ complexity_measure_of_matrix x * ‖ψ x‖) := by
  obtain ⟨D, hD⟩ : ∃ D, D = (∑ i, ∑ j, (x.1 i j).den).factorial := ⟨_, rfl⟩
  have D₀ : 0 < D := hD ▸ Nat.factorial_pos _
  have dvd (i j) : (x.1 i j).den ∣ D := hD ▸ Nat.dvd_factorial (x.1 i j).pos
    ((Finset.single_le_sum (f := fun j => (x.1 i j).den) (fun _ _ =>
      Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, (x.1 i j).den) (fun _ _ =>
        Nat.zero_le _) (Finset.mem_univ i)))
  choose c hc using dvd
  let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ := fun i j => c i j * (x.1 i j).num
  have hM : M.map (algebraMap ℤ ℚ) = ((D : ℚ) • x).1 := by
    ext i j
    change ((c i j * (x.1 i j).num : ℤ) : ℚ) = D * x.1 i j
    rw [hc i j, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
    push_cast
    ring
  have e : Polynomial.aeval ((D : ℤ) * ψ x) M.charpoly = 0 := by
    have : IsScalarTower ℤ ℚ (short_element_data f) := .of_algebraMap_eq' (RingHom.ext_int _ _)
    have k := charpoly_eval_self_zero ((D : ℚ) • x)
    rw [← hM, Matrix.charpoly_map, Polynomial.aeval_map_algebraMap] at k
    have k' := Polynomial.aeval_algHom_apply ψ.toIntAlgHom ((D : ℚ) • x) M.charpoly
    rw [k, map_zero, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul] at k'
    exact_mod_cast k'
  have one := monic_root_norm_le_one e M.charpoly_monic
  have le : D ≤ complexity_measure_of_matrix x := by
    rw [complexity_measure_of_matrix, ← hD]
    exact (Nat.le_self_pow s.succ_ne_zero D).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨D₀.trans_le le, ?_, fun x₀ => ?_⟩
  · have k := padic_integer_norm_lower_bound (p := p) (Int.natCast_ne_zero.2 D₀.ne')
    rw [norm_mul] at one
    rw [Int.natAbs_natCast] at k
    have le' : (D : ℝ) ≤ complexity_measure_of_matrix x := Nat.cast_le.2 le
    nlinarith [norm_nonneg (ψ x), mul_le_mul_of_nonneg_left one (D.cast_nonneg (α := ℝ))]
  · have := hψ.isDomain ψ
    obtain ⟨b, -, hb⟩ := exists_wronskian_pair_injective (f := f)
    have d₀ : x.1.det ≠ 0 := by
      rw [← hb, ← Algebra.norm_eq_matrix_det]
      exact (Algebra.norm_ne_zero_iff_of_basis b).2 x₀
    have d : (M.det : ℚ) = D ^ (s + 1) * x.1.det := by
      rw [← eq_intCast (algebraMap ℤ ℚ), RingHom.map_det, RingHom.mapMatrix_apply, hM]
      exact (Matrix.det_smul x.1 _).trans (by rw [Fintype.card_fin])
    have M₀ : M.det ≠ 0 := Int.cast_ne_zero.1 (d ▸ mul_ne_zero (by positivity) d₀)
    have d' : M.det * x.1.det.den = D ^ (s + 1) * x.1.det.num := by
      rw [← Int.cast_inj (α := ℚ), Int.cast_mul, d, mul_assoc, Int.cast_natCast, Rat.mul_den_eq_num]
      norm_cast
    have le' : M.det.natAbs ≤ complexity_measure_of_matrix x := by
      have k := congrArg Int.natAbs d'
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
        Int.natAbs_natCast] at k
      rw [complexity_measure_of_matrix, ← hD, mul_add, ← k]
      exact (Nat.le_mul_of_pos_right _ x.1.det.pos).trans le_self_add
    have k := constant_coeff_norm_le_root_norm e one
    rw [norm_mul] at k
    refine (padic_integer_norm_lower_bound (p := p) M₀).trans (mul_le_mul (Nat.cast_le.2 le') ?_
      (norm_nonneg _) (by positivity))
    simpa [Matrix.det_eq_sign_charpoly_coeff] using k.trans (int_norm_le_one_mul _ (norm_nonneg _))

theorem ring_aut_extension_structure.algebraic_independence_equiv (h : ring_aut_extension_structure Z φ) (hw : Function.Injective w) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (φ δ)) :
    scaled_approximation_condition_solution_search_encoding Z w z δ u ↔ p_adic_approximation_property_matrix_quadratic_forms (φ δ) (φ u) (Set.range fun i => φ (z i)) := by
  rw [scaled_approximation_condition_solution_search_encoding, h.injective_map_iff_range_condition hw]
  refine ⟨fun k p _ j e => ?_, fun k p _ j _ => ?_⟩
  · simpa [e] using k p j (by simp)
  have φ₀ : φ δ ≠ 0 := (map_ne_zero_iff φ h.injective).2 δ₀
  have hP := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have root {q : ℕ} [Fact q.Prime] (j : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl q) :
    Polynomial.aeval (j (φ δ)) (minpoly ℤ (φ δ)) = 0 :=
    (Polynomial.aeval_algHom_apply j.toIntAlgHom _ _).trans
      ((congrArg j (minpoly.aeval ℤ (φ δ))).trans j.map_zero)
  have deg : (minpoly ℤ (φ δ)).natDegree ≤ s + 1 := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← hP]
    refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _ (p := δ.1.charpoly) ?_)
      δ.1.charpoly_monic.ne_zero).trans_eq (by simp)
    exact (Polynomial.aeval_algHom_apply φ.toRatAlgHom δ _).trans (by rw [charpoly_eval_self_zero, map_zero])
  rcases (monic_root_norm_le_one (root j) (minpoly.monic int)).eq_or_lt with e | e
  · simpa [e] using k p j e
  obtain ⟨i, hi⟩ : ∃ i, φ (z i) ≠ 0 := by
    have a₀ : (minpoly ℤ (φ δ)).coeff 0 ≠ 0 := fun o =>
      minpoly.coeff_zero_ne_zero (int.tower_top (A := ℚ)) φ₀ (by simp [hP, o])
    obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (((minpoly ℤ (φ δ)).coeff 0).natAbs + 1)
    have := Fact.mk prime
    let j' : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl q := (IsAlgClosed.lift : algebraic_closure_Q_galois_scheme_definitions →ₐ[ℚ] PadicAlgCl q)
    obtain ⟨_, ⟨i, rfl⟩, hi, -⟩ :=
      k q j' ((monic_root_norm_le_one (root j') (minpoly.monic int)).eq_of_not_lt fun o =>
      (p_adic_root_coefficient_bound (root j') o (n := 0) fun d => (Nat.le_of_dvd (Int.natAbs_pos.2 a₀)
        (Int.natCast_dvd.1 d)).not_gt hq).not_gt (by
          simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 prime.one_lt)))
    exact ⟨i, hi⟩
  refine ⟨_, ⟨i, rfl⟩, hi, ?_⟩
  have inj : Function.Injective (j.comp φ) := j.injective.comp h.injective
  obtain ⟨-, hu, -⟩ := padic_algcl_injective_norm_bounds inj u
  obtain ⟨z₁, -, hz⟩ := padic_algcl_injective_norm_bounds inj (z i)
  replace hz := hz fun o => hi (by rw [o, map_zero])
  have prime : p.Prime := Fact.out
  have small : ‖j (φ δ)‖ ^ (s + 1) ≤ (p : ℝ)⁻¹ :=
    (pow_le_pow_of_le_one (norm_nonneg _) e.le deg).trans
    (p_adic_root_coefficient_bound (root j) e (by
      simpa [(minpoly.monic int).coeff_natDegree, Int.natCast_dvd] using prime.ne_one))
  have cubic_growth_dominance : complexity_measure_of_matrix u * complexity_measure_of_matrix (z i) ≤ p ^ (complexity_measure_of_matrix u * ∑ i,
    complexity_measure_of_matrix (z i)) := (Nat.mul_le_mul_left _ (Finset.single_le_sum
    (f := fun i => complexity_measure_of_matrix (z i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans
      (Nat.lt_pow_self prime.one_lt).le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 prime.pos
  have z₀ : (0 : ℝ) < complexity_measure_of_matrix (z i) := Nat.cast_pos.2 z₁
  rw [map_mul, map_mul, map_pow, map_pow, norm_mul, norm_pow, pow_mul]
  refine le_of_mul_le_mul_left (le_trans ?_ hz) z₀
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by
    positivity) small _) hu (norm_nonneg _)
    (by positivity)) z₀.le).trans ?_
  rw [inv_pow, mul_left_comm, inv_mul_le_one₀ (by positivity), mul_comm]
  exact_mod_cast cubic_growth_dominance

end matrix_quadratic_forms.solution_search_encoding
