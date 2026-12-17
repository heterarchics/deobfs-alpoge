module
public import Proofs.valuation_specialization_derivations
public import Proofs.valuation_subring_derivation
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations.main_derivation_theorem

open IsDedekindDomain NumberField
open scoped WithZero

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

def unit_ball_subring_unit_ball_integral_closure (w : HeightOneSpectrum (𝓞 L)) (g : ℕ) :
    Subring (MvPolynomial (Fin g) L) where
  carrier := {P | ∀ d, w.valuation L (P.coeff d) ≤ 1}
  mul_mem' {a b} ha hb d := by
    rw [MvPolynomial.coeff_mul]
    refine Valuation.map_sum_le _ fun x _ => ?_
    rw [map_mul]; exact mul_le_one' (ha _) (hb _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {a b} ha hb d := by
    rw [MvPolynomial.coeff_add]; exact (Valuation.map_add _ _ _).trans (max_le (ha d) (hb d))
  zero_mem' d := by simp
  neg_mem' {a} ha d := by rw [MvPolynomial.coeff_neg, Valuation.map_neg]; exact ha d

theorem unit_ball_subring_mem_iff (w : HeightOneSpectrum (𝓞 L)) {P : MvPolynomial (Fin g) L} :
    P ∈ unit_ball_subring_unit_ball_integral_closure w g ↔ ∀ d, w.valuation L (P.coeff d) ≤ 1 := Iff.rfl

section Spread

variable (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) {m : ℕ} (s : K) (b : Fin m → K)

theorem algebra_map_in_integral_closure_unit_ball_integral_closure {c : L} (hc : w.valuation L c ≤ 1) :
    algebraMap L K c ∈ generated_subring_valuation_specialization_derivations w u s b :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))

theorem generator_u_in_integral_closure (i : Fin g) : u i ∈ generated_subring_valuation_specialization_derivations w u s b :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem inverse_s_in_integral_closure : s⁻¹ ∈ generated_subring_valuation_specialization_derivations w u s b :=
  Subring.subset_closure (Or.inl (Or.inr rfl))

theorem generator_b_in_integral_closure (k : Fin m) : b k ∈ generated_subring_valuation_specialization_derivations w u s b :=
  Subring.subset_closure (Or.inr ⟨k, rfl⟩)

theorem aeval_in_integral_closure_unit_ball_integral_closure {P : MvPolynomial (Fin g) L} (hP : P ∈ unit_ball_subring_unit_ball_integral_closure w g) :
    MvPolynomial.aeval u P ∈ generated_subring_valuation_specialization_derivations w u s b :=
  aeval_in_subring_unit_ball_integral_closure w u _ (fun _ hc => algebra_map_in_integral_closure_unit_ball_integral_closure w u s b hc)
    (generator_u_in_integral_closure w u s b) P hP

theorem inverse_aeval_in_integral_closure (S T : MvPolynomial (Fin g) L) (hT : T ∈ unit_ball_subring_unit_ball_integral_closure w g)
    (valuation_subring_integral : MvPolynomial.aeval u T ≠ 0) :
    (MvPolynomial.aeval u S)⁻¹ ∈ generated_subring_valuation_specialization_derivations w u (MvPolynomial.aeval u (S * T)) b := by
  have e : (MvPolynomial.aeval u S)⁻¹ =
      (MvPolynomial.aeval u (S * T))⁻¹ * MvPolynomial.aeval u T := by
    rw [map_mul, mul_inv, mul_assoc, inv_mul_cancel₀ valuation_subring_integral, mul_one]
  rw [e]
  exact mul_mem (inverse_s_in_integral_closure w u _ b) (aeval_in_integral_closure_unit_ball_integral_closure w u _ b hT)

end Spread

section Fraction

def is_integral_element_unit_ball_integral_closure (A : Subring K) (x : K) : Prop := ∃ r ∈ A, ∃ s ∈ A, s ≠ 0 ∧ x * s = r

variable {A : Subring K}

theorem is_integral_element_unit_ball_integral_closure.is_unit_of_finite_step_cover {x : K} (hx : x ∈ A) : is_integral_element_unit_ball_integral_closure A x :=
  ⟨x, hx, 1, one_mem _, one_ne_zero, mul_one x⟩

theorem is_integral_element_unit_ball_integral_closure.add {x y : K} (hx : is_integral_element_unit_ball_integral_closure A x) (hy : is_integral_element_unit_ball_integral_closure A y) :
    is_integral_element_unit_ball_integral_closure A (x + y) := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_derivation_6, unique_derivation_implies_homogeneous_irreducibility⟩ := hy
  refine ⟨r * s' + r' * s, add_mem (mul_mem hr hs') (mul_mem hr' hs), s * s', mul_mem hs hs',
    mul_ne_zero hs0 h_derivation_6, ?_⟩
  rw [← hxs, ← unique_derivation_implies_homogeneous_irreducibility]; ring

theorem is_integral_element_unit_ball_integral_closure.mul {x y : K} (hx : is_integral_element_unit_ball_integral_closure A x) (hy : is_integral_element_unit_ball_integral_closure A y) :
    is_integral_element_unit_ball_integral_closure A (x * y) := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', h_derivation_6, unique_derivation_implies_homogeneous_irreducibility⟩ := hy
  refine ⟨r * r', mul_mem hr hr', s * s', mul_mem hs hs', mul_ne_zero hs0 h_derivation_6, ?_⟩
  rw [← hxs, ← unique_derivation_implies_homogeneous_irreducibility]; ring

theorem is_integral_element_unit_ball_integral_closure.inv_2 {x : K} (hx : is_integral_element_unit_ball_integral_closure A x) : is_integral_element_unit_ball_integral_closure A x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [inv_zero]; exact is_integral_element_unit_ball_integral_closure.is_unit_of_finite_step_cover (zero_mem _)
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  have hr0 : r ≠ 0 := by rw [← hxs]; exact mul_ne_zero hx0 hs0
  refine ⟨s, hs, r, hr, hr0, ?_⟩
  rw [← hxs]; field_simp

theorem is_integral_element_unit_ball_integral_closure.G_sum {ι : Type} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, is_integral_element_unit_ball_integral_closure A (f i)) :
    is_integral_element_unit_ball_integral_closure A (∑ i ∈ t, f i) :=
  Finset.sum_induction f (is_integral_element_unit_ball_integral_closure A) (fun _ _ => is_integral_element_unit_ball_integral_closure.add)
    (is_integral_element_unit_ball_integral_closure.is_unit_of_finite_step_cover (zero_mem _)) hf

end Fraction

section Primitive

variable (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (O : ValuationSubring K)

theorem aeval_nonzero_from_unit_coefficient (hu : AlgebraicIndependent L u) {P : MvPolynomial (Fin g) L}
    (hP1 : ∃ d, w.valuation L (P.coeff d) = 1) : MvPolynomial.aeval u P ≠ 0 := by
  intro h
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.mp hu (by rw [h, map_zero])
  obtain ⟨d, hd⟩ := hP1
  simp [hP0] at hd

theorem unit_coefficient_from_invertible_aeval (hO : height_one_spectrum_integral_condition w u O)
    (h_extension_5 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ)) {P : MvPolynomial (Fin g) L}
    (hP : P ∈ unit_ball_subring_unit_ball_integral_closure w g) (hP0 : MvPolynomial.aeval u P ≠ 0)
    (hinv : (MvPolynomial.aeval u P)⁻¹ ∈ O) : ∃ d, w.valuation L (P.coeff d) = 1 := by
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  have hQ : MvPolynomial.aeval u (MvPolynomial.C π⁻¹ * P) ∈ O := by
    rw [hO]; intro d
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, hπ]
    have hle := with_zero_exp_neg_one_bound (lt_of_le_of_ne (hP d) (kernel_nonzero d))
    calc (WithZero.exp (-1 : ℤ))⁻¹ * w.valuation L (P.coeff d)
        ≤ (WithZero.exp (-1 : ℤ))⁻¹ * WithZero.exp (-1 : ℤ) := mul_le_mul_right hle _
      _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
  have hmem : (algebraMap L K π)⁻¹ ∈ O := by
    have e : (algebraMap L K π)⁻¹ = MvPolynomial.aeval u (MvPolynomial.C π⁻¹ * P) *
        (MvPolynomial.aeval u P)⁻¹ := by
      rw [map_mul, MvPolynomial.aeval_C, map_inv₀, mul_assoc, mul_inv_cancel₀ hP0, mul_one]
    rw [e]; exact mul_mem hQ hinv
  rw [← map_inv₀, h_extension_5, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem unit_coefficient_product_of_polys (hO : height_one_spectrum_integral_condition w u O)
    (h_extension_5 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) {P Q : MvPolynomial (Fin g) L}
    (hP : P ∈ unit_ball_subring_unit_ball_integral_closure w g) (hP1 : ∃ d, w.valuation L (P.coeff d) = 1)
    (hQ : Q ∈ unit_ball_subring_unit_ball_integral_closure w g) (h_q_plus_one_bound : ∃ d, w.valuation L (Q.coeff d) = 1) :
    ∃ d, w.valuation L ((P * Q).coeff d) = 1 := by
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have h_val_lt_one_14 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine unit_coefficient_from_invertible_aeval w u O hO h_extension_5 hπ (mul_mem hP hQ) ?_ ?_
  · rw [map_mul]
    exact mul_ne_zero (aeval_nonzero_from_unit_coefficient w u hu hP1) (aeval_nonzero_from_unit_coefficient w u hu h_q_plus_one_bound)
  · rw [map_mul, mul_inv]
    exact mul_mem (inverse_of_aeval_in_valuation_subring u w π O hO pi_ne_zero_2 h_val_lt_one_14 hrank P hP hP1)
      (inverse_of_aeval_in_valuation_subring u w π O hO pi_ne_zero_2 h_val_lt_one_14 hrank Q hQ h_q_plus_one_bound)

theorem unit_coefficient_finite_product (hO : height_one_spectrum_integral_condition w u O)
    (h_extension_5 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin g) L)
    (hf : ∀ i ∈ t, f i ∈ unit_ball_subring_unit_ball_integral_closure w g ∧ ∃ d, w.valuation L ((f i).coeff d) = 1) :
    (∏ i ∈ t, f i) ∈ unit_ball_subring_unit_ball_integral_closure w g ∧
      ∃ d, w.valuation L ((∏ i ∈ t, f i).coeff d) = 1 :=
  Finset.prod_induction f
    (fun P => P ∈ unit_ball_subring_unit_ball_integral_closure w g ∧ ∃ d, w.valuation L (P.coeff d) = 1)
    (fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      unit_coefficient_product_of_polys w u O hO h_extension_5 hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩)
    ⟨one_mem _, ⟨0, by simp⟩⟩ hf

theorem integral_element_clears_denominator_unit_ball_integral_closure (hO : height_one_spectrum_integral_condition w u O) (hu : AlgebraicIndependent L u)
    {y : K} (hy : y ∈ IntermediateField.adjoin L (Set.range u)) (h_key_input : y ∈ O) :
    ∃ S p : MvPolynomial (Fin g) L, S ∈ unit_ball_subring_unit_ball_integral_closure w g ∧
      (∃ d, w.valuation L (S.coeff d) = 1) ∧ p ∈ unit_ball_subring_unit_ball_integral_closure w g ∧
      y * MvPolynomial.aeval u S = MvPolynomial.aeval u p := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  obtain ⟨a, ha⟩ := hu.aevalEquivField.surjective ⟨y, hy⟩
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin g) L) a
  have hy' : y = MvPolynomial.aeval u p / MvPolynomial.aeval u s := by
    have h := congrArg Subtype.val ha
    rw [map_div₀, IntermediateField.coe_div, hu.aevalEquivField_algebraMap_apply_coe,
      hu.aevalEquivField_algebraMap_apply_coe] at h
    exact h.symm
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have transcendence_basis_implies_intermediate_field_generation : MvPolynomial.aeval u s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  obtain ⟨c, s₀, hc, rfl, hs₀, hs₁⟩ := factor_out_valuation_unit w s hs0
  have h_alg_map_in_e : algebraMap L K c ≠ 0 := (map_ne_zero _).mpr hc
  rw [map_mul, MvPolynomial.aeval_C] at transcendence_basis_implies_intermediate_field_generation hy'
  have h_aeval_ne_zero_6 : MvPolynomial.aeval u s₀ ≠ 0 := right_ne_zero_of_mul transcendence_basis_implies_intermediate_field_generation
  have he : y * MvPolynomial.aeval u s₀ = MvPolynomial.aeval u (MvPolynomial.C c⁻¹ * p) := by
    rw [hy', map_mul, MvPolynomial.aeval_C, map_inv₀]; field_simp
  refine ⟨s₀, _, hs₀, hs₁, ?_, he⟩
  have hmem : MvPolynomial.aeval u (MvPolynomial.C c⁻¹ * p) ∈ O := by
    rw [← he]; exact mul_mem h_key_input ((hO s₀).2 hs₀)
  exact (hO _).1 hmem

theorem lift_monic_root_to_multivariate (hO : height_one_spectrum_integral_condition w u O)
    (h_extension_5 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) {π : L}
    (hπ : w.valuation L π = WithZero.exp (-1 : ℤ))
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K π)⁻¹ ∈ O)
    (hu : AlgebraicIndependent L u) (f : Polynomial K) (hf : f.Monic)
    (hfc : ∀ i, f.coeff i ∈ IntermediateField.adjoin L (Set.range u) ∧ f.coeff i ∈ O) {x : K}
    (hx : f.eval x = 0) :
    ∃ (S : MvPolynomial (Fin g) L) (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ unit_ball_subring_unit_ball_integral_closure w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧
      P.Monic ∧ (∀ i, P.coeff i ∈ unit_ball_subring_unit_ball_integral_closure w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * x) = 0 := by
  classical
  set n := f.natDegree
  choose s p hs hs1 hp he using fun i : Fin n =>
    integral_element_clears_denominator_unit_ball_integral_closure w u O hO hu (hfc i).1 (hfc i).2
  obtain ⟨hS, hS1⟩ := unit_coefficient_finite_product w u O hO h_extension_5 hπ hrank hu Finset.univ s
    (fun i _ => ⟨hs i, hs1 i⟩)
  let Q : Fin n → MvPolynomial (Fin g) L :=
    fun i => p i * (∏ j ∈ Finset.univ.erase i, s j) * (∏ j, s j) ^ (n - i - 1)
  have hQ : ∀ i, Q i ∈ unit_ball_subring_unit_ball_integral_closure w g := fun i =>
    mul_mem (mul_mem (hp i) (prod_mem fun j _ => hs j)) (pow_mem hS _)
  have hQe : ∀ i : Fin n,
      MvPolynomial.aeval u (Q i) = f.coeff i * MvPolynomial.aeval u (∏ j, s j) ^ (n - i) := by
    intro i
    have hi := i.2
    have hni : n - (i : ℕ) = (n - i - 1) + 1 := by omega
    have bounded_dependence_5 : MvPolynomial.aeval u (∏ j, s j) =
        MvPolynomial.aeval u (s i) * ∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j) := by
      rw [map_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun j => MvPolynomial.aeval u (s j))
        (Finset.mem_univ i)).symm
    calc MvPolynomial.aeval u (Q i)
        = MvPolynomial.aeval u (p i) * (∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j)) *
            MvPolynomial.aeval u (∏ j, s j) ^ (n - i - 1) := by
          simp only [Q, map_mul, map_pow, map_prod]
      _ = f.coeff i * (MvPolynomial.aeval u (s i) *
            ∏ j ∈ Finset.univ.erase i, MvPolynomial.aeval u (s j)) *
            MvPolynomial.aeval u (∏ j, s j) ^ (n - i - 1) := by rw [← he i]; ring
      _ = f.coeff i * MvPolynomial.aeval u (∏ j, s j) ^ (n - i) := by
          rw [← bounded_dependence_5]; conv_rhs => rw [hni, pow_succ]
          ring
  let T := unit_ball_subring_unit_ball_integral_closure w g
  let P₁ : Polynomial T :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (⟨Q i, hQ i⟩ : T) * Polynomial.X ^ (i : ℕ)
  have hP₁ : P₁.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  refine ⟨∏ j, s j, P₁.map T.subtype, hS, hS1, hP₁.map _, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (P₁.coeff i).2
  have hfx : f.eval x = x ^ n + ∑ i : Fin n, f.coeff i * x ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul, add_comm,
      Fin.sum_univ_eq_sum_range (fun i => f.coeff i * x ^ i)]
  rw [Polynomial.map_map, Polynomial.eval_map]
  simp only [P₁, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hc : ∀ i : Fin n, ((MvPolynomial.aeval u).toRingHom.comp T.subtype) ⟨Q i, hQ i⟩ =
      MvPolynomial.aeval u (Q i) := fun i => rfl
  simp only [hc, hQe]
  generalize MvPolynomial.aeval u (∏ j, s j) = σ
  calc (σ * x) ^ n + ∑ i : Fin n, f.coeff i * σ ^ (n - i) * (σ * x) ^ (i : ℕ)
      = σ ^ n * (x ^ n + ∑ i : Fin n, f.coeff i * x ^ (i : ℕ)) := by
        rw [mul_add, Finset.mul_sum, mul_pow]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : σ ^ n = σ ^ (n - i) * σ ^ (i : ℕ) := by
          rw [← pow_add, Nat.sub_add_cancel i.2.le]
        rw [h, mul_pow]; ring
    _ = 0 := by rw [← hfx, hx, mul_zero]

end Primitive

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations.main_derivation_theorem
