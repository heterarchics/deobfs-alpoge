module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open Polynomial

theorem weight_of_wt_eq_linear (α β : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt α β) d = d 0 * α + d 1 * β := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt]

theorem weight_of_constant_is_linear (β : ℤ) (d : Fin 1 →₀ ℕ) : Finsupp.weight (fun _ => β) d = ((d 0 : ℕ) : ℤ) * β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

theorem det_weighted_homogeneous {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w : σ → ℤ) (c : Fin n → ℤ) (e : ℤ)
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (c j - e * ((i : ℕ) : ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
  have hmem : ∀ τ : Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - e * ((τ i : ℕ) : ℤ)) (fun i _ => h (τ i) i)
    have hs : ∑ i : Fin n, (c i - e * ((τ i : ℕ) : ℤ)) = ∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      exact Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum : (∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum

theorem univariate_homogeneous_has_single_coeff {R : Type*} [CommRing R] (q : MvPolynomial (Fin 1) R) (β D : ℤ)
    (hβ : β ≠ 0) (hq : q.IsWeightedHomogeneous (fun _ => β) D) :
    ∃ d, MvPolynomial.eval (fun _ => (1 : R)) q = q.coeff d ∧ ∀ d', q.coeff d' ≠ 0 → d' = d := by
  have huniq : ∀ d d', q.coeff d ≠ 0 → q.coeff d' ≠ 0 → d' = d := by
    intro d d' h h'
    have hw : ∀ d : Fin 1 →₀ ℕ, Finsupp.weight (fun _ => β) d = ((d 0 : ℕ) : ℤ) * β :=
      fun d => weight_of_constant_is_linear β d
    have e1 := hq h
    have e2 := hq h'
    rw [hw] at e1 e2
    have eval_rename_sum_inr_eq_aeval_map : ((d' 0 : ℕ) : ℤ) = ((d 0 : ℕ) : ℤ) := mul_right_cancel₀ hβ (e2.trans e1.symm)
    exact Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact_mod_cast eval_rename_sum_inr_eq_aeval_map
  by_cases zero_character_bounded_denominator : q = 0
  · exact ⟨0, by simp [zero_character_bounded_denominator], fun d' h => by simp [zero_character_bounded_denominator] at h⟩
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp zero_character_bounded_denominator
  refine ⟨d, ?_, fun d' h' => huniq d d' hd h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single d (fun d' hd' kernel_nonzero => ?_) (fun hd' => ?_)
  · exact absurd (huniq d d' hd (MvPolynomial.mem_support_iff.mp hd')) kernel_nonzero
  · exact absurd (MvPolynomial.mem_support_iff.mpr hd) hd'

theorem fin_succ_equiv_commutes_with_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem ring_equiv_preserves_squarefree {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem x_pow_divides_if_min_degree_at_least_k {R : Type*} [CommRing R] (i : Fin 2) (k : ℕ) (f : MvPolynomial (Fin 2) R)
    (h : ∀ d ∈ f.support, k ≤ d i) : MvPolynomial.X i ^ k ∣ f := by
  rw [f.as_sum]
  refine Finset.dvd_sum fun d hd => ⟨MvPolynomial.monomial (d - Finsupp.single i k) (f.coeff d), ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (h d hd))]

theorem derivative_nat_degree_eq_sub_one {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X]) :
    (derivative f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le f) ?_
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hf : f ≠ 0 := by rintro rfl; simp at hpos
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hpos]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf) ?_
  exact Nat.cast_add_one_ne_zero _


theorem resultant_weighted_homogeneous {R : Type*} [CommRing R] (f g : Polynomial (MvPolynomial (Fin 1) R))
    (β a relation_monotone_zero_level dg : ℤ) (m n : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).IsWeightedHomogeneous (fun _ => β) (relation_monotone_zero_level - a * k))
    (hg : ∀ k : ℕ, (g.coeff k).IsWeightedHomogeneous (fun _ => β) (dg - a * k)) :
    ∃ D, (resultant f g m n).IsWeightedHomogeneous (fun _ => β) D := by
  refine ⟨∑ j, (Fin.addCases (fun j : Fin m => dg + a * ((j : ℕ) : ℤ))
      (fun j : Fin n => relation_monotone_zero_level + a * ((j : ℕ) : ℤ)) j : ℤ) - a * ∑ i : Fin (m + n), ((i : ℕ) : ℤ), ?_⟩
  rw [resultant]
  refine det_weighted_homogeneous (sylvester f g m n) (fun _ => β)
    (Fin.addCases (fun j : Fin m => dg + a * ((j : ℕ) : ℤ)) (fun j : Fin n => relation_monotone_zero_level + a * ((j : ℕ) : ℤ))) a ?_
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have hk := hg ((i : ℕ) - (j : ℕ)); rw [Nat.cast_sub h.1] at hk; convert hk using 1; ring
    · exact fun d hd => (hd (by simp)).elim
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have hk := hf ((i : ℕ) - (j : ℕ)); rw [Nat.cast_sub h.1] at hk; convert hk using 1; ring
    · exact fun d hd => (hd (by simp)).elim


theorem coprime_degree_bound_resultant_coefficient_bounds {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    (f : B[X]) : ∀ g A C' : B[X], g * A = f * C' → A ≠ 0 → f ≠ 0 →
      (∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) → f.natDegree ≤ A.natDegree := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro g A C' _ _ hf; exact absurd rfl hf
  | h₂ u hu => intro g A C' _ _ _ _; rw [natDegree_eq_zero_of_isUnit hu]; exact Nat.zero_le _
  | h₃ a q ha hq ih =>
    intro g A C' hgA hA hf hpr
    have zero_character_bounded_denominator : q ≠ 0 := hq.ne_zero
    have hdvd : q ∣ g * A := ⟨a * C', by rw [hgA]; ring⟩
    rcases hq.dvd_or_dvd hdvd with ⟨g1, rfl⟩ | ⟨A1, rfl⟩
    · rcases Nat.eq_zero_or_pos q.natDegree with integral_valued_implies_bounded_denominator | integral_valued_implies_bounded_denominator
      · have e : g1 * A = a * C' := mul_left_cancel₀ zero_character_bounded_denominator (by linear_combination hgA)
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q)
          (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul zero_character_bounded_denominator ha, integral_valued_implies_bounded_denominator, zero_add]
        exact this
      · exact (hpr q hq integral_valued_implies_bounded_denominator (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1 : A1 ≠ 0 := by rintro rfl; simp at hA
      have e : g * A1 = a * C' := mul_left_cancel₀ zero_character_bounded_denominator (by linear_combination hgA)
      have := ih g A1 C' e hA1 ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q) hg)
      rw [natDegree_mul zero_character_bounded_denominator ha, natDegree_mul zero_character_bounded_denominator hA1]
      omega

theorem squarefree_no_common_prime_factor_with_derivative {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X])
    (hf : Squarefree f) (h : B[X]) (hh : Prime h) (h1 : 0 < h.natDegree) (bilinear_form_action_on_basis : h ∣ f)
    (h_diff_at_4 : h ∣ derivative f) : False := by
  obtain ⟨q, rfl⟩ := bilinear_form_action_on_basis
  rw [derivative_mul] at h_diff_at_4
  have h2 : h ∣ derivative h * q := (dvd_add_left (dvd_mul_right h (derivative q))).mp h_diff_at_4
  rcases hh.dvd_or_dvd h2 with h3 | h3
  · have moller_character_formula : derivative h ≠ 0 := by
      intro h0
      have := derivative_nat_degree_eq_sub_one h
      rw [h0, natDegree_zero] at this
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 moller_character_formula
    rw [derivative_nat_degree_eq_sub_one] at this
    omega
  · obtain ⟨s, rfl⟩ := h3; exact hh.not_unit (hf h ⟨s, by ring⟩)

theorem coprime_resultant_nonzero_resultant_coefficient_bounds {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g : B[X]} (hf : f ≠ 0) (hfg : ∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) :
    resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj : Function.Injective ι := IsFractionRing.injective B K
  have e1 : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2 : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1 : resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have moller_character_formula : d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have total_coeff_degree : 0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply moller_character_formula
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0), hc0, map_zero]
  have nat_degree_bound : a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul moller_character_formula ha0]; omega
  have hrel : g.map ι * a' = f.map ι * b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, idempotent_commutes_with_a⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, norm_inv_two_complex_le_one, matrix_dim⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set index_three := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have h_geom_decay_ne_zero : c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have h_c_sq_bound_2 : c2 ≠ 0 := nonZeroDivisors.ne_zero norm_inv_two_complex_le_one
  have ea' : map ι a0 = C (ι c1) * a' := by
    rw [idempotent_commutes_with_a]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have eb' : map ι index_three = C (ι c2) * b' := by
    rw [matrix_dim]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have key : g * (C c2 * a0) = f * (C c1 * index_three) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1) * C (ι c2)) * hrel
  have h_analyticity_param : ι c1 ≠ 0 := fun h => h_geom_decay_ne_zero (inj (h.trans (map_zero ι).symm))
  have h_a_zero : a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr h_analyticity_param) ha0 ea'.symm
  have hα : C c2 * a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr h_c_sq_bound_2) h_a_zero
  have hle := coprime_degree_bound_resultant_coefficient_bounds f g (C c2 * a0) (C c1 * index_three) key hα hf hfg
  rw [natDegree_C_mul h_c_sq_bound_2, ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul h_analyticity_param] at hle
  omega


theorem squarefree_integer_polynomial_reduction_bound (α β δ : ℕ) (H : ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (hα : 0 < α) (hβ : 0 < β)
    (hδ : β < δ) (hiso : Ψ.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt α β) δ)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Ψ)) (hH : ∀ d, |Ψ.coeff d| ≤ H) :
    ∃ c : ℤ, c ≠ 0 ∧ |c| ≤ (2 * (δ : ℤ) ^ 2 * H) ^ (2 * δ) ∧
      ∀ (K : Type) [Field K] (φ : ℤ →+* K), φ c ≠ 0 →
        MvPolynomial.map φ Ψ ≠ 0 ∧
          ∀ x : MvPolynomial (Fin 2) K, x * x ∣ MvPolynomial.map φ Ψ → x.degreeOf 0 = 0 := by
  classical
  have has_fderiv_at : Ψ ≠ 0 := by rintro rfl; exact hsq.ne_zero (map_zero _)
  have one_le_h : 1 ≤ H := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp has_fderiv_at; exact le_trans (Int.one_le_abs hd) (hH d)
  set P := MvPolynomial.finSuccEquiv ℤ 1 Ψ with h_p_def_4
  have h_degree_bound_18 : P.natDegree = Ψ.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Ψ
  have hwt : ∀ d, Ψ.coeff d ≠ 0 → d 0 * α + d 1 * β = δ := by
    intro d hd; have := hiso hd; rwa [weight_of_wt_eq_linear] at this
  have h_m_le_delta : P.natDegree ≤ δ := by
    rw [h_degree_bound_18, MvPolynomial.degreeOf_le_iff]
    intro d hd
    have := hwt d (MvPolynomial.mem_support_iff.mp hd)
    nlinarith
  have hm1 : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : Ψ.degreeOf 0 ≤ 0 := by omega
    rw [MvPolynomial.degreeOf_le_iff] at h0
    have h2 : MvPolynomial.X (1 : Fin 2) ^ 2 ∣ Ψ := by
      refine x_pow_divides_if_min_degree_at_least_k 1 2 Ψ fun d hd => ?_
      have e := hwt d (MvPolynomial.mem_support_iff.mp hd)
      have e0 : d 0 = 0 := by have := h0 d hd; omega
      rw [e0, zero_mul, zero_add] at e
      by_contra hc
      have h3 : d 1 ≤ 1 := by omega
      have h4 : d 1 * β ≤ β := by nlinarith
      omega
    have h3 := map_dvd (MvPolynomial.map (Int.castRingHom ℚ)) h2; rw [map_pow, MvPolynomial.map_X, pow_two] at h3
    have hu := (hsq _ h3).map (MvPolynomial.eval fun _ : Fin 2 => (0 : ℚ))
    rw [MvPolynomial.eval_X] at hu; exact not_isUnit_zero hu
  have hPc : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (β : ℤ)) ((δ : ℤ) - α * k) := by
    intro k d hd
    rw [h_p_def_4, MvPolynomial.finSuccEquiv_coeff_coeff] at hd
    have e := hwt _ hd
    have c0 : (Finsupp.cons k d : Fin 2 →₀ ℕ) 0 = k := Finsupp.cons_zero k d
    have c1 : (Finsupp.cons k d : Fin 2 →₀ ℕ) 1 = d 0 := Finsupp.cons_succ 0 k d
    rw [c0, c1] at e
    rw [weight_of_constant_is_linear]
    have e' : ((k * α + d 0 * β : ℕ) : ℤ) = δ := by exact_mod_cast e
    push_cast at e'
    linarith
  have h_coeff_inv : ∀ k : ℕ, ((derivative P).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (β : ℤ))
      (((δ : ℤ) - α) - α * k) := by
    intro k d hd
    rw [coeff_derivative] at hd
    have hd' : (P.coeff (k + 1)).coeff d ≠ 0 := by
      intro h0; apply hd
      rw [show ((k : MvPolynomial (Fin 1) ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        mul_comm, MvPolynomial.coeff_C_mul, h0, mul_zero]
    rw [hPc (k + 1) hd']
    push_cast; ring
  have hm' : (derivative P).natDegree = P.natDegree - 1 := derivative_nat_degree_eq_sub_one P
  set m := P.natDegree with h_m_def
  set r := resultant P (derivative P) m (m - 1) with h_def_3
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant (m := m) (n := m - 1) P (derivative P)
    le_rfl hm'.le (Or.inl (by omega))
  obtain ⟨polynomial_approximation_and_separation, resultant_weighted⟩ := resultant_weighted_homogeneous P (derivative P) β α δ (δ - α) m (m - 1) hPc h_coeff_inv
  have beta_ne_zero : (β : ℤ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hr0 : r ≠ 0 := by
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin 1) (Int.castRingHom ℚ)) :=
      MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    set Q := MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) Ψ)
    have hQP : Q = P.map (MvPolynomial.map (Int.castRingHom ℚ)) := fin_succ_equiv_commutes_with_map _ _
    have h_squarefree_2 : Squarefree Q := ring_equiv_preserves_squarefree (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
    have h_aeval_bound_2 : Q.natDegree = m := by rw [hQP]; exact natDegree_map_eq_of_injective hinj P
    have deriv_nat_deg_le : (derivative Q).natDegree = m - 1 := by rw [derivative_nat_degree_eq_sub_one, h_aeval_bound_2]
    have kernel_nonzero := coprime_resultant_nonzero_resultant_coefficient_bounds h_squarefree_2.ne_zero
      (fun h hh h1 hf hg => squarefree_no_common_prime_factor_with_derivative Q h_squarefree_2 h hh h1 hf hg)
    intro hr; apply kernel_nonzero
    have e : resultant Q (derivative Q) = MvPolynomial.map (Int.castRingHom ℚ) r := by
      rw [h_def_3, ← resultant_map_map, ← Polynomial.derivative_map, ← hQP, h_aeval_bound_2, deriv_nat_deg_le]
    rw [e, hr, map_zero]
  obtain ⟨d0, moller_character_formula, h_moller_formula⟩ := univariate_homogeneous_has_single_coeff r β polynomial_approximation_and_separation beta_ne_zero resultant_weighted
  have hc0 : r.coeff d0 ≠ 0 := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rwa [← h_moller_formula d hd]
  refine ⟨MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ)) r, by rw [moller_character_formula]; exact hc0, ?_, ?_⟩
  · have hres : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ)) r =
        resultant (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)))
          ((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))) m (m - 1) := by
      rw [h_def_3, resultant_map_map]
    have hδ1 : (1 : ℤ) ≤ δ := by exact_mod_cast (hm1.trans h_m_le_delta)
    have h_coeff_bound_29 : ∀ k, |(P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).coeff k| ≤ H := by
      intro k
      rw [coeff_map]
      obtain ⟨d, hd, -⟩ := univariate_homogeneous_has_single_coeff (P.coeff k) β _ beta_ne_zero (hPc k)
      rw [hd, h_p_def_4, MvPolynomial.finSuccEquiv_coeff_coeff]
      exact hH _
    have h_coeff_bound_34 : ∀ k, |((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).coeff k| ≤ δ * H := by
      intro k
      rw [← Polynomial.derivative_map, coeff_derivative]
      by_cases hk : k + 1 ≤ m
      · rw [abs_mul]
        have h1 := h_coeff_bound_29 (k + 1)
        have h2 : |((k : ℤ) + 1)| ≤ δ := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (hk.trans h_m_le_delta)
        calc _ ≤ H * δ := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
          _ = δ * H := mul_comm _ _
      · rw [coeff_eq_zero_of_natDegree_lt, zero_mul, abs_zero]
        · positivity
        · calc (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).natDegree ≤ m := natDegree_map_le
            _ < k + 1 := by omega
    have nhds_radius_prop : H ≤ δ * H := by nlinarith
    have h_p_divides : ∀ i j, AbsoluteValue.abs (sylvester (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)))
        ((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))) m (m - 1) i j) ≤ δ * H := by
      intro i j
      rw [AbsoluteValue.abs_apply]
      induction j using Fin.addCases with
      | left j =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
        exacts [h_coeff_bound_34 _, by rw [abs_zero]; positivity]
      | right j =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
        exacts [(h_coeff_bound_29 _).trans nhds_radius_prop, by rw [abs_zero]; positivity]
    have det_bound_divisibility := Matrix.det_le h_p_divides
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at det_bound_divisibility
    rw [hres, resultant]
    have hN : m + (m - 1) ≤ 2 * δ := by omega
    have hfac : (((m + (m - 1)).factorial : ℕ) : ℤ) ≤ (2 * (δ : ℤ)) ^ (m + (m - 1)) := by
      have h1 := Nat.factorial_le_pow (m + (m - 1))
      have h2 : (m + (m - 1)) ^ (m + (m - 1)) ≤ (2 * δ) ^ (m + (m - 1)) := Nat.pow_le_pow_left hN _
      exact_mod_cast h1.trans h2
    calc _ ≤ (((m + (m - 1)).factorial : ℕ) : ℤ) * ((δ : ℤ) * H) ^ (m + (m - 1)) := det_bound_divisibility
      _ ≤ (2 * (δ : ℤ)) ^ (m + (m - 1)) * ((δ : ℤ) * H) ^ (m + (m - 1)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (2 * (δ : ℤ) ^ 2 * H) ^ (m + (m - 1)) := by rw [← mul_pow]; ring
      _ ≤ (2 * (δ : ℤ) ^ 2 * H) ^ (2 * δ) := pow_le_pow_right₀ (by nlinarith) hN
  · intro K _ φ hφ
    have h_all_in_k1 : MvPolynomial.map φ r ≠ 0 := by
      intro h0
      apply hφ
      have := congrArg (fun t : MvPolynomial (Fin 1) K => t.coeff d0) h0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      rw [moller_character_formula]; exact this
    have hPK : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) = P.map (MvPolynomial.map φ) :=
      fin_succ_equiv_commutes_with_map _ _
    have h_mapped_eq := congrArg (Polynomial.map (MvPolynomial.map (σ := Fin 1) φ)) hAB
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← hPK] at h_mapped_eq
    refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · rw [h0, map_zero, derivative_zero, zero_mul, zero_mul, add_zero] at h_mapped_eq; exact h_all_in_k1 (Polynomial.C_eq_zero.mp h_mapped_eq.symm)
    · have hx' : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣
          MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) := by
        have := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
        rwa [map_mul] at this
      obtain ⟨q, hq⟩ := hx'
      have moller_column_decomposition : MvPolynomial.finSuccEquiv K 1 x ∣ MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) :=
        ⟨MvPolynomial.finSuccEquiv K 1 x * q, by rw [hq]; ring⟩
      have modular_difference_expression_derivative : MvPolynomial.finSuccEquiv K 1 x ∣
          derivative (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ)) := by
        rw [hq, mul_assoc, derivative_mul]
        exact dvd_add ((dvd_mul_right _ q).mul_left _) (dvd_mul_right _ _)
      have h_bound_40 : MvPolynomial.finSuccEquiv K 1 x ∣ C (MvPolynomial.map φ r) := by
        rw [← h_mapped_eq]
        exact dvd_add (moller_column_decomposition.mul_right _) (modular_difference_expression_derivative.mul_right _)
      have := natDegree_le_of_dvd h_bound_40 (C_ne_zero.mpr h_all_in_k1)
      rw [natDegree_C, MvPolynomial.natDegree_finSuccEquiv] at this
      omega


theorem prime_ring_hom_zero_implies_dvd (p : ℕ) [Fact p.Prime] (z : ℤ) (h : Int.castRingHom (base_ring_p p) z = 0) :
    (p : ℤ) ∣ z := by
  have h2 : algebraMap (ZMod p) (base_ring_p p) (z : ZMod p) = 0 := by rw [map_intCast]; simpa using h
  rw [map_eq_zero_iff _ (algebraMap (ZMod p) (base_ring_p p)).injective] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h2

theorem product_divides_delta_implies_discriminant_bound (h_frobenius_approx_2 : product_divides_delta_weighted_homogeneity_frobenius_approximation_3) : discriminant_bound_for_good_primes := by
  intro a b δ Φ hD
  classical
  have phi_zero : Φ ≠ 0 := by rintro rfl; exact hD.nonsingular_derivative_elliptic.ne_zero (map_zero _)
  set Lint : ℤ := ∑ d ∈ Φ.support, |Φ.coeff d| with integral_product_lift
  have hH : ∀ d, |Φ.coeff d| ≤ Lint := by
    intro d
    by_cases hd : d ∈ Φ.support
    · exact Finset.single_le_sum (f := fun d => |Φ.coeff d|) (fun _ _ => abs_nonneg _) hd
    · rw [show Φ.coeff d = 0 by by_contra h; exact hd (MvPolynomial.mem_support_iff.mpr h), abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_lint_ge_one : 1 ≤ Lint := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp phi_zero; exact le_trans (Int.one_le_abs hd) (hH d)
  have hLc : continuity_law_structure Φ = (Lint : ℝ) := by simp [bounded_height_framework.diophantine_approximation_bounds_2.continuity_law_structure, integral_product_lift, Int.cast_sum, Int.cast_abs]
  have corollary_Q : 0 < b := lt_of_lt_of_le hD.pos hD.le
  set swap_flag : Fin 2 ≃ Fin 2 := Equiv.swap 0 1 with theta_series_eq
  set Ψ := MvPolynomial.rename swap_flag Φ with hΨ
  have swap_flag_involutive_2 : ∀ d : Fin 2 →₀ ℕ, Finsupp.mapDomain swap_flag (Finsupp.mapDomain swap_flag d) = d := by
    intro d
    rw [← Finsupp.mapDomain_comp]
    have fiber_product_construction : (swap_flag ∘ swap_flag : Fin 2 → Fin 2) = id := by funext i; simp [theta_series_eq]
    rw [fiber_product_construction, Finsupp.mapDomain_id]
  have h_coeff_swap : ∀ d, Ψ.coeff d = Φ.coeff (Finsupp.mapDomain swap_flag d) := by
    intro d
    conv_lhs => rw [← swap_flag_involutive_2 d]
    exact MvPolynomial.coeff_rename_mapDomain _ swap_flag.injective _ _
  have swap_flag_zero : swap_flag 1 = 0 := by simp [theta_series_eq]
  have swap_zero_eq_one : swap_flag 0 = 1 := by simp [theta_series_eq]
  have map_domain_swap_flag : ∀ (d : Fin 2 →₀ ℕ) (i : Fin 2), (Finsupp.mapDomain swap_flag d) (swap_flag i) = d i := by
    intro d i
    first
      | exact Finsupp.mapDomain_apply (f := ⇑swap_flag) swap_flag.injective d i
      | exact Finsupp.mapDomain_apply swap_flag.injective d i
      | (rw [Finsupp.mapDomain_equiv_apply]; simp)
  have finsupp_swap_zero : ∀ d : Fin 2 →₀ ℕ, (Finsupp.mapDomain swap_flag d) 0 = d 1 := fun d => by rw [← swap_flag_zero]; exact map_domain_swap_flag d 1
  have h_map_domain_swap : ∀ d : Fin 2 →₀ ℕ, (Finsupp.mapDomain swap_flag d) 1 = d 0 := fun d => by rw [← swap_zero_eq_one]; exact map_domain_swap_flag d 0
  have h_weighted_homogeneous : Ψ.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt b a) δ := by
    intro d hd
    rw [h_coeff_swap] at hd
    have h1 := hD.iso hd
    rw [weight_of_wt_eq_linear, finsupp_swap_zero, h_map_domain_swap] at h1
    rw [weight_of_wt_eq_linear]
    linarith
  have h_coeff_bound_24 : ∀ d, |Ψ.coeff d| ≤ Lint := fun d => by rw [h_coeff_swap]; exact hH _
  have h_squarefree : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [hΨ, MvPolynomial.map_rename]
    exact ring_equiv_preserves_squarefree (MvPolynomial.renameEquiv ℚ swap_flag).toRingEquiv hD.nonsingular_derivative_elliptic
  obtain ⟨c1, hc1, h_coeff_4, h_alg_map_ne_zero_2⟩ := squarefree_integer_polynomial_reduction_bound a b δ Lint Φ hD.pos corollary_Q (by have := hD.sigma_tendsto_at_top; omega)
    hD.iso hD.nonsingular_derivative_elliptic hH
  obtain ⟨c2, norm_inv_two_complex_le_one, h_c2_nonvanishing, h_sqfree_bound⟩ := squarefree_integer_polynomial_reduction_bound b a δ Lint Ψ corollary_Q hD.pos (by have := hD.sigma_tendsto_at_top; omega)
    h_weighted_homogeneous h_squarefree h_coeff_bound_24
  obtain ⟨e, he0, h_remainder_18, h_all_e_in_k2⟩ : ∃ e : ℤ, e ≠ 0 ∧ |e| ≤ Lint ^ 2 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ e →
      ((a = 1 ∧ b = 1) ∨ (¬ (MvPolynomial.X 0 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ∣ reduce_phi_mod_p p Φ ∧ ¬ (MvPolynomial.X 1 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ∣ reduce_phi_mod_p p Φ)) := by
    by_cases hab : a = 1 ∧ b = 1
    · exact ⟨1, one_ne_zero, by rw [abs_one]; nlinarith, fun p _ _ => Or.inl hab⟩
    · obtain ⟨h_log_height_nonneg_4, hX1⟩ := hD.p_prime_in_ring.resolve_left hab
      have hex : ∀ i : Fin 2, ¬ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ∣ Φ →
          ∃ d, Φ.coeff d ≠ 0 ∧ d i = 0 := by
        intro i hi
        by_contra hc
        push_neg at hc
        apply hi
        have := x_pow_divides_if_min_degree_at_least_k i 1 Φ fun d hd =>
          Nat.one_le_iff_ne_zero.mpr (hc d (MvPolynomial.mem_support_iff.mp hd))
        rwa [pow_one] at this
      have hnd : ∀ (p : ℕ) [Fact p.Prime] (i : Fin 2) (d : Fin 2 →₀ ℕ), d i = 0 → ¬ (p : ℤ) ∣ Φ.coeff d →
          ¬ (MvPolynomial.X i : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ∣ reduce_phi_mod_p p Φ := by
        intro p _ i d hdi hp log_height_division_bound
        obtain ⟨q, hq⟩ := log_height_division_bound
        have h1 := congrArg (fun t : mv_poly_ring_weighted_homogeneity_frobenius_approximation p => t.coeff d) hq
        simp only [MvPolynomial.coeff_X_mul'] at h1
        rw [if_neg (by simpa [Finsupp.mem_support_iff] using hdi)] at h1
        rw [reduce_phi_mod_p, MvPolynomial.coeff_map] at h1
        exact hp (prime_ring_hom_zero_implies_dvd p _ h1)
      obtain ⟨d0, moller_character_formula, h_eigen_prop⟩ := hex 0 h_log_height_nonneg_4
      obtain ⟨d1, moller_column_decomposition, h_moller_col⟩ := hex 1 hX1
      refine ⟨Φ.coeff d0 * Φ.coeff d1, mul_ne_zero moller_character_formula moller_column_decomposition, ?_, fun p _ hp => Or.inr ⟨?_, ?_⟩⟩
      · rw [abs_mul, pow_two]
        exact mul_le_mul (hH d0) (hH d1) (abs_nonneg _) (by linarith)
      · exact hnd p 0 d0 h_eigen_prop fun h => hp (dvd_mul_of_dvd_left h _)
      · exact hnd p 1 d1 h_moller_col fun h => hp (dvd_mul_of_dvd_right h _)
  refine ⟨c1 * c2 * e, mul_ne_zero (mul_ne_zero hc1 norm_inv_two_complex_le_one) he0, ?_, ?_⟩
  · have delta_cubed_bound : 3 ≤ δ := by have := hD.pos; have := hD.le; have := hD.sigma_tendsto_at_top; omega
    have h_d_nonempty : c1 * c2 * e  ≠ 0 := mul_ne_zero (mul_ne_zero hc1 norm_inv_two_complex_le_one) he0
    have hB0 : (0 : ℤ) ≤ 2 *    (δ : ℤ) ^ 2 * Lint := mul_nonneg (by positivity) (by linarith)
    have h_one_le_abs_discr : |c1 * c2 *   e| ≤ (2 * (δ : ℤ) ^ 2 * Lint) ^ (2 * δ) * (2 * (δ : ℤ) ^ 2 * Lint) ^ (2 * δ) *
        Lint ^ 2 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h_coeff_4 h_c2_nonvanishing (abs_nonneg _) (pow_nonneg hB0 _)) h_remainder_18 (abs_nonneg _)
        (mul_nonneg (pow_nonneg hB0 _) (pow_nonneg hB0 _))
    have hD1 : (1 : ℝ) ≤ |((c1  * c2 * e : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h_d_nonempty
    have hLr : (1 : ℝ) ≤ Lint   := by exact_mod_cast h_lint_ge_one
    have hδr : (3 : ℝ) ≤ δ :=   by exact_mod_cast delta_cubed_bound
    have h_delta_2 : (0 : ℝ) < δ  := by linarith
    have h_pow_pos_5 : (0 : ℝ) < Lint := by linarith
    have b_pos_x : (0 : ℝ) < 2  * (δ : ℝ) ^ 2 * Lint := mul_pos (mul_pos two_pos (pow_pos h_delta_2 2)) h_pow_pos_5
    have hcast : |((c1 * c2     * e : ℤ) : ℝ)| ≤ (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) *
        (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) * (Lint : ℝ) ^ 2 := by
      rw [← Int.cast_abs]; exact_mod_cast h_one_le_abs_discr
    have log_b_nonneg : Real.log (2  * (δ : ℝ) ^ 2 * Lint) = Real.log 2 + 2 * Real.log δ + Real.log Lint := by
      rw [Real.log_mul (mul_pos two_pos (pow_pos h_delta_2 2)).ne' h_pow_pos_5.ne',
        Real.log_mul two_ne_zero (pow_pos h_delta_2 2).ne', Real.log_pow]
      push_cast; ring
    have h_log_x_ge_one : Real.log ((2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) * (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) *
        (Lint : ℝ) ^ 2) = 4     * δ * (Real.log 2 + 2 * Real.log δ + Real.log Lint) + 2 * Real.log Lint := by
      rw [Real.log_mul (mul_pos (pow_pos b_pos_x _) (pow_pos b_pos_x _)).ne' (pow_pos h_pow_pos_5 2).ne',
        Real.log_mul (pow_pos   b_pos_x _).ne' (pow_pos b_pos_x _).ne', Real.log_pow, Real.log_pow,
        log_b_nonneg]
      push_cast; ring
    have hmax : max 1 (continuity_law_structure Φ) = (Lint : ℝ) := by rw [hLc]; exact max_eq_right hLr
    have h_stalk_ideal : max 1 |((c1  * c2 * e : ℤ) : ℝ)| = |((c1 * c2 * e : ℤ) : ℝ)| := max_eq_right hD1
    rw [negation_vector, h_stalk_ideal, hmax]
    have nonvanishing_log_representation := Real.log_le_log (by linarith) hcast
    rw [h_log_x_ge_one] at nonvanishing_log_representation
    have linear_le_tower : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
    have log_le_sub_one : Real.log δ ≤ δ - 1 := Real.log_le_sub_one_of_pos h_delta_2
    have h_lift_mem_span : 0 ≤ Real.log Lint := Real.log_nonneg hLr
    nlinarith [mul_le_mul_of_nonneg_left linear_le_tower.le h_delta_2.le, mul_le_mul_of_nonneg_left log_le_sub_one h_delta_2.le,
      mul_nonneg (by linarith   : (0 : ℝ) ≤ δ - 1) h_lift_mem_span]
  · intro p uniformizer_prop h_dvd_discr _; haveI := uniformizer_prop
    have hp1 : ¬ (p : ℤ) ∣ c1 := fun h => h_dvd_discr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have hp2 : ¬ (p : ℤ) ∣ c2 := fun h => h_dvd_discr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have hpe : ¬ (p : ℤ) ∣ e := fun h => h_dvd_discr (dvd_mul_of_dvd_right h _)
    obtain ⟨kernel_nonzero, term_ahykza⟩ := h_alg_map_ne_zero_2 (base_ring_p p) (Int.castRingHom (base_ring_p p)) fun h => hp1 (prime_ring_hom_zero_implies_dvd p _ h)
    obtain ⟨-, h_norm_sq_bound_2⟩ := h_sqfree_bound (base_ring_p p) (Int.castRingHom (base_ring_p p)) fun h => hp2 (prime_ring_hom_zero_implies_dvd p _ h)
    refine ⟨?_, h_all_e_in_k2 p hpe⟩
    intro x hx
    have hx0 : x * x ∣ MvPolynomial.map (Int.castRingHom (base_ring_p p)) Φ := hx
    have h0 : x.degreeOf 0 = 0 := term_ahykza x hx0
    have h1 : x.degreeOf 1 = 0 := by
      have hx' : MvPolynomial.rename swap_flag x * MvPolynomial.rename swap_flag x ∣
          MvPolynomial.map (Int.castRingHom (base_ring_p p)) Ψ := by
        rw [hΨ, MvPolynomial.map_rename, ← map_mul]
        exact map_dvd (MvPolynomial.rename swap_flag) hx0
      have h2 := h_norm_sq_bound_2 _ hx'
      have h3 := MvPolynomial.degreeOf_rename_of_injective (p := x) swap_flag.injective 1
      rw [swap_flag_zero] at h3; rw [← h3]; exact h2
    have total_coeff_degree : ∀ i : Fin 2, x.degreeOf i = 0 := by intro i; fin_cases i; exacts [h0, h1]
    have hxC : x = MvPolynomial.C (x.coeff 0) := by
      ext d
      rw [MvPolynomial.coeff_C]
      split_ifs with hd
      · rw [hd]
      · by_contra hne'
        have hmem : d ∈ x.support := MvPolynomial.mem_support_iff.mpr hne'
        apply hd
        refine Finsupp.ext fun i => ?_
        have := MvPolynomial.monomial_le_degreeOf i hmem
        rw [total_coeff_degree i] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    have hc : x.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hxC
      rw [hxC, zero_mul, zero_dvd_iff] at hx0
      exact kernel_nonzero hx0
    rw [hxC]; exact (Ne.isUnit hc).map MvPolynomial.C

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
