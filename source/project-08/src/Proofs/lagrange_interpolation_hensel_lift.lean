module

public import Proofs.power_series_hom_ext
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Algebra.Polynomial.Identities

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.heights_valuations_kahler

open Polynomial

private theorem constant_coefficient_eval_commutes {E : Type*} [Field E] (P : (PowerSeries E)[X])
    (a : PowerSeries E) :
    PowerSeries.constantCoeff (P.eval a) =
      (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff a) := by
  rw [eval_map, eval₂_hom]

private theorem divisibility_of_polynomial_evaluation {A : Type*} [CommRing A] (P : A[X]) (d a : A)
    (h : ∀ i, d ∣ P.coeff i) : d ∣ P.eval a := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _

private theorem lagrange_basis_orthogonality {E A : Type*} [Field E] [CharZero E] [CommRing A] (φ : E →+* A)
    (n e e' : ℕ) (he : e ∈ Finset.range (n + 1)) (coroot_commutes_with_other_e : e' ∈ Finset.range (n + 1)) :
    ((Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ).eval (φ (e' : E)) =
      if e = e' then 1 else 0 := by
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [eval_map, eval₂_hom]
  split_ifs with h
  · subst h
    rw [Lagrange.eval_basis_self hinj he, map_one]
  · rw [Lagrange.eval_basis_of_ne h coroot_commutes_with_other_e, map_zero]

private theorem lagrange_interpolation_via_ring_hom {E A : Type*} [Field E] [CharZero E] [CommRing A] [IsDomain A]
    (φ : E →+* A) (n : ℕ) (Q : A[X]) (hQ : Q.natDegree ≤ n) :
    Q = ∑ e ∈ Finset.range (n + 1), C (Q.eval (φ (e : E))) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map φ := by
  classical
  have hinj : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    ((Finset.range (n + 1)).image fun e : ℕ => φ (e : E)) ?_ ?_
  · intro x hx
    obtain ⟨e', coroot_commutes_with_other_e, rfl⟩ := Finset.mem_image.mp hx
    rw [eval_sub, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, lagrange_basis_orthogonality φ n e' e' coroot_commutes_with_other_e coroot_commutes_with_other_e]
      simp
    · intro e he kernel_nonzero
      rw [eval_mul, lagrange_basis_orthogonality φ n e e' he coroot_commutes_with_other_e]
      simp [kernel_nonzero]
    · intro h
      exact absurd coroot_commutes_with_other_e h
  · have hi : Function.Injective fun e : ℕ => φ (e : E) := φ.injective.comp Nat.cast_injective
    rw [Finset.card_image_of_injective _ hi, Finset.card_range]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (Nat.lt_succ_of_le (max_le hQ ?_))
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_map, Lagrange.natDegree_basis hinj he, Finset.card_range, Nat.add_sub_cancel]

private theorem hensel_lift_power_series_root_heights_valuations_kahler {E : Type*} [Field E] (P : (PowerSeries E)[X]) (a : PowerSeries E)
    (L N : ℕ) (hL : 0 < L) (hN : P.natDegree ≤ N) (hlead : IsUnit (P.coeff N))
    (ha : PowerSeries.X ^ L ∣ P.eval a) (hd : IsUnit (P.derivative.eval a)) :
    ∃ σ, P.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - a := by
  obtain ⟨w, hw⟩ := hlead
  have h_nat_degree_bound : (C (↑w⁻¹ : PowerSeries E) * P).Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one N ((natDegree_C_mul_le _ _).trans hN) ?_
    rw [coeff_C_mul, ← hw, Units.inv_mul]
  have deriv_integrable : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  obtain ⟨σ, hσ, sigma_a_def⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (C (↑w⁻¹ : PowerSeries E) * P) h_nat_degree_bound a
    (by
      rw [Ideal.mem_span_singleton, eval_mul, eval_C]
      exact dvd_mul_of_dvd_right (deriv_integrable.trans ha) _)
    (by rw [derivative_C_mul, eval_mul, eval_C]; exact ((Units.isUnit _).mul hd).map _)
  have h_stabilizer_comap : P.eval σ = 0 := by
    have h0 := hσ.eq_zero
    rw [eval_mul, eval_C] at h0
    exact (Units.mul_right_eq_zero _).mp h0
  refine ⟨σ, h_stabilizer_comap, ?_⟩
  obtain ⟨k, hk⟩ := binomExpansion P σ (a - σ)
  rw [add_sub_cancel, h_stabilizer_comap, zero_add] at hk
  have hc : PowerSeries.constantCoeff σ = PowerSeries.constantCoeff a := by
    have h1 := Ideal.mem_span_singleton.mp sigma_a_def
    rwa [PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at h1
  have hunit : IsUnit (P.derivative.eval σ + k * (a - σ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff] at hd ⊢
    rwa [map_add, map_mul, map_sub, hc, sub_self, mul_zero, add_zero, constant_coefficient_eval_commutes, hc,
      ← constant_coefficient_eval_commutes]
  have hfac : P.eval a = (a - σ) * (P.derivative.eval σ + k * (a - σ)) := by
    rw [hk]
    ring
  rw [hfac] at ha
  rw [← neg_sub, dvd_neg]
  exact hunit.dvd_mul_right.mp ha


private theorem simultaneous_approximation_common_annihilator (E : Type) [Field E] (ι : Type) [Fintype ι]
    (u : ι → PowerSeries E) (D₀ : ℕ) :
    ∃ σ : ι → PowerSeries E, ∀ j, PowerSeries.X ^ 0 ∣ σ j - u j ∧
      PowerSeries.constantCoeff (σ j) = PowerSeries.constantCoeff (u j) ∧
      ∃ W : E[X][X], W ≠ 0 ∧ bounded_bivariate_polynomial W ((Fintype.card ι + 1) * (D₀ + 1)) ∧
        W.eval₂ Polynomial.coeToPowerSeries.ringHom (σ j) = 0 := by
  refine ⟨fun j => PowerSeries.C (PowerSeries.constantCoeff (u j)), fun j => ?_⟩
  refine ⟨by rw [pow_zero]; exact one_dvd _, by simp,
    (X - C (PowerSeries.constantCoeff (u j))).map C, ?_, ⟨?_, fun i => ?_⟩, ?_⟩
  · intro h
    have h1 := congrArg (fun P : E[X][X] => P.coeff 1) h
    simp [coeff_X_one] at h1
  · refine natDegree_map_le.trans ?_
    rw [natDegree_X_sub_C]
    nlinarith
  · rw [coeff_map, natDegree_C]
    exact Nat.zero_le _
  · rw [eval₂_map]
    simp [coeToPowerSeries.ringHom_apply, coe_C]

theorem approximate_root_common_annihilator_exists : approximate_root_common_annihilator := by
  intro E _ _ ι _ u D₀ L p r hinj kernel_nonzero h_kernel_nonzero
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact simultaneous_approximation_common_annihilator E ι u D₀
  set n := Fintype.card ι
  have hsn : ∀ e ∈ Finset.range (n + 1), e ≤ n := fun e he =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have int_algebra_map_injective : Set.InjOn (fun e : ℕ => (e : E)) (Finset.range (n + 1)) :=
    fun a _ b _ h => Nat.cast_injective h
  have hb_mem : ∀ e ∈ Finset.range (n + 1),
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).natDegree = n := by
    intro e he
    rw [Lagrange.natDegree_basis int_algebra_map_injective he, Finset.card_range, Nat.add_sub_cancel]
  obtain ⟨auxiliary_structure_analytic_functions_and_graded_rings, h_integrally_closed⟩ : ∃ auxiliary_structure_analytic_functions_and_graded_rings : ℕ → E[X], auxiliary_structure_analytic_functions_and_graded_rings = fun e => ∏ e' ∈ (Finset.range (n + 1)).erase e, r e' :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E[X], R = ∏ e ∈ Finset.range (n + 1), r e := ⟨_, rfl⟩
  have h_range_eq : ∀ e ∈ Finset.range (n + 1), r e * auxiliary_structure_analytic_functions_and_graded_rings e = R := fun e he => by
    rw [h_integrally_closed, hR, Finset.mul_prod_erase _ _ he]
  have h_sign_order_bounds : ∀ e ∈ Finset.range (n + 1), (auxiliary_structure_analytic_functions_and_graded_rings e).natDegree ≤ n * D₀ := by
    intro e he
    rw [h_integrally_closed]
    refine le_trans (natDegree_prod_le _ _) (le_trans (Finset.sum_le_card_nsmul _ _ D₀ fun e' coroot_commutes_with_other_e =>
      (h_kernel_nonzero e' (hsn e' (Finset.mem_of_mem_erase coroot_commutes_with_other_e))).2.2.1) ?_)
    rw [Finset.card_erase_of_mem he, Finset.card_range, smul_eq_mul, Nat.add_sub_cancel]
  obtain ⟨W, hW⟩ : ∃ W : E[X][X], W = ∑ e ∈ Finset.range (n + 1), C (p e * auxiliary_structure_analytic_functions_and_graded_rings e) *
      (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map C := ⟨_, rfl⟩
  obtain ⟨nnreal_weighted_index, h_tendsto_3⟩ : ∃ nnreal_weighted_index : (PowerSeries E)[X], nnreal_weighted_index = ∑ e ∈ Finset.range (n + 1),
      C ((p e : PowerSeries E) * (auxiliary_structure_analytic_functions_and_graded_rings e : PowerSeries E)) *
        (Lagrange.basis (Finset.range (n + 1)) (fun e : ℕ => (e : E)) e).map PowerSeries.C :=
    ⟨_, rfl⟩
  have hcomp : coeToPowerSeries.ringHom.comp (C : E →+* E[X]) =
      (PowerSeries.C : E →+* PowerSeries E) := by
    ext c
    simp [coeToPowerSeries.ringHom_apply, coe_C]
  have weight_map_eq : W.map coeToPowerSeries.ringHom = nnreal_weighted_index := by
    simp only [hW, h_tendsto_3, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_map, hcomp,
      map_mul, coeToPowerSeries.ringHom_apply]
  have nat_degree_bound_4 : nnreal_weighted_index.natDegree ≤ n := by
    rw [h_tendsto_3]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_map_le.trans (hb_mem e he).le
  have h_eval : ∀ e' ∈ Finset.range (n + 1), nnreal_weighted_index.eval (PowerSeries.C (e' : E)) =
      (p e' : PowerSeries E) * (auxiliary_structure_analytic_functions_and_graded_rings e' : PowerSeries E) := by
    intro e' coroot_commutes_with_other_e
    rw [h_tendsto_3, eval_finsetSum, Finset.sum_eq_single e']
    · rw [eval_mul, eval_C, lagrange_basis_orthogonality (PowerSeries.C : E →+* PowerSeries E) n e' e' coroot_commutes_with_other_e coroot_commutes_with_other_e]
      simp
    · intro e he kernel_nonzero
      rw [eval_mul, lagrange_basis_orthogonality (PowerSeries.C : E →+* PowerSeries E) n e e' he coroot_commutes_with_other_e]
      simp [kernel_nonzero]
    · intro h
      exact absurd coroot_commutes_with_other_e h
  obtain ⟨f, hf⟩ : ∃ f : (PowerSeries E)[X], f = Lagrange.nodal Finset.univ u := ⟨_, rfl⟩
  have h_eq_aeval : f.natDegree = n := by rw [hf, Lagrange.natDegree_nodal, Finset.card_univ]
  have bilinear_form_neg_left : f.coeff n = 1 := by
    rw [← h_eq_aeval]
    exact hf ▸ Lagrange.nodal_monic
  obtain ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩ : ∃ pair_zero_eq_encode_decode_state : PowerSeries E, pair_zero_eq_encode_decode_state = ∏ j, -u j := ⟨_, rfl⟩
  have h_eval_zero_5 : f.eval 0 = pair_zero_eq_encode_decode_state := by
    rw [hf, Lagrange.eval_nodal, rational_in_zmultiples_implies_zero]
    simp only [zero_sub]
  have h_const_coeff_ne_zero : PowerSeries.constantCoeff pair_zero_eq_encode_decode_state ≠ 0 := by
    rw [rational_in_zmultiples_implies_zero, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [map_neg]
    exact neg_ne_zero.mpr (by simpa using kernel_nonzero j 0 (Nat.zero_le _))
  have h_pair_zero_is_unit : IsUnit pair_zero_eq_encode_decode_state := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr h_const_coeff_ne_zero
  have h_transform_set : PowerSeries.constantCoeff (R : PowerSeries E) = 1 := by
    rw [constantCoeff_coe, hR, coeff_zero_prod]
    exact Finset.prod_eq_one fun e he => (h_kernel_nonzero e (hsn e he)).1
  obtain ⟨D, hD⟩ : ∃ D : (PowerSeries E)[X], D = C pair_zero_eq_encode_decode_state * nnreal_weighted_index - C (R : PowerSeries E) * f :=
    ⟨_, rfl⟩
  have total_deg_le_d : D.natDegree ≤ n := by
    rw [hD]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans nat_degree_bound_4) ?_)
    exact (natDegree_C_mul_le _ _).trans h_eq_aeval.le
  have h_sigma_eval_sub : ∀ e ∈ Finset.range (n + 1),
      PowerSeries.X ^ L ∣ D.eval (PowerSeries.C (e : E)) := by
    intro e he
    have h1 := (h_kernel_nonzero e (hsn e he)).2.2.2
    have h2 : D.eval (PowerSeries.C (e : E)) = -(auxiliary_structure_analytic_functions_and_graded_rings e : PowerSeries E) *
        ((r e : PowerSeries E) * ∏ j, ((e : PowerSeries E) - u j) -
          (p e : PowerSeries E) * ∏ j, -u j) := by
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, h_eval e he, hf, Lagrange.eval_nodal,
        map_natCast, ← h_range_eq e he, Polynomial.coe_mul, ← rational_in_zmultiples_implies_zero]
      ring
    rw [h2]
    exact dvd_mul_of_dvd_right h1 _
  have hdc_2 : ∀ i, PowerSeries.X ^ L ∣ D.coeff i := by
    intro i
    rw [lagrange_interpolation_via_ring_hom (PowerSeries.C : E →+* PowerSeries E) n D total_deg_le_d, finsetSum_coeff]
    exact Finset.dvd_sum fun e he => by
      rw [coeff_C_mul]
      exact dvd_mul_of_dvd_left (h_sigma_eval_sub e he) _
  have deriv_integrable : (PowerSeries.X : PowerSeries E) ∣ PowerSeries.X ^ L := dvd_pow_self _ hL.ne'
  have hlead : IsUnit (nnreal_weighted_index.coeff n) := by
    have h1 := PowerSeries.X_dvd_iff.mp (deriv_integrable.trans (hdc_2 n))
    rw [hD, coeff_sub, coeff_C_mul, coeff_C_mul, bilinear_form_neg_left, mul_one, map_sub, map_mul, h_transform_set] at h1
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  have hex : ∀ j, ∃ σ, nnreal_weighted_index.eval σ = 0 ∧ PowerSeries.X ^ L ∣ σ - u j := by
    intro j
    refine hensel_lift_power_series_root_heights_valuations_kahler nnreal_weighted_index (u j) L n hL nat_degree_bound_4 hlead ?_ ?_
    · have h1 := divisibility_of_polynomial_evaluation D _ (u j) hdc_2
      rw [hD, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hf,
        Lagrange.eval_nodal_at_node (Finset.mem_univ j), mul_zero, sub_zero] at h1
      exact h_pair_zero_is_unit.dvd_mul_left.mp h1
    · have h1 := divisibility_of_polynomial_evaluation (derivative D) _ (u j) fun i => by
        rw [coeff_derivative]
        exact dvd_mul_of_dvd_left (hdc_2 (i + 1)) _
      have h2 := PowerSeries.X_dvd_iff.mp (deriv_integrable.trans h1)
      have hfd : PowerSeries.constantCoeff ((derivative f).eval (u j)) ≠ 0 := by
        rw [hf, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
          Lagrange.eval_nodal, map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        rw [map_sub, sub_ne_zero]
        exact fun h => (Finset.mem_erase.mp hk).1 (hinj h).symm
      rw [hD, derivative_sub, derivative_C_mul, derivative_C_mul, eval_sub, eval_mul, eval_C,
        eval_mul, eval_C, map_sub, map_mul, map_mul, h_transform_set, one_mul, sub_eq_zero] at h2
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h0
      rw [h0, mul_zero] at h2
      exact hfd h2.symm
  choose σ hσ using hex
  refine ⟨σ, fun j => ⟨(hσ j).2, ?_, W, ?_, ⟨?_, fun i => ?_⟩, ?_⟩⟩
  · have h1 := PowerSeries.X_dvd_iff.mp (deriv_integrable.trans (hσ j).2)
    rwa [map_sub, sub_eq_zero] at h1
  · intro h
    have h1 : nnreal_weighted_index = 0 := by rw [← weight_map_eq, h, Polynomial.map_zero]
    rw [h1, coeff_zero] at hlead
    exact not_isUnit_zero hlead
  · rw [hW]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_map_le.trans ((hb_mem e he).le.trans ?_)
    nlinarith
  · rw [hW, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    rw [coeff_C_mul, coeff_map]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    refine natDegree_mul_le.trans ?_
    have h1 := (h_kernel_nonzero e (hsn e he)).2.1
    have h2 := h_sign_order_bounds e he
    nlinarith
  · rw [← eval_map, weight_map_eq]
    exact (hσ j).1

end valuation_height_bounds_4.heights_valuations_kahler
