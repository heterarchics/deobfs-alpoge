module
public import Proofs.bounded_integral_presentation
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype Matrix
open scoped Nat

namespace localization_and_integral_closure

theorem monotone_in_degree_ball_containment_algebraic_dependence {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) {σ : Type} : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := by
  simp [bounded_height_number_field_conditions]

theorem fin_sum_extend {M : Type} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n) (F : Fin m → M) :
    ∑ i : Fin n, (if h : (i : ℕ) < m then F ⟨i, h⟩ else 0) = ∑ i : Fin m, F i := by
  have h1 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then F ⟨k, h⟩ else 0) n
  have h2 := Fin.sum_univ_eq_sum_range (fun k => if h : k < m then F ⟨k, h⟩ else 0) m
  simp only [Fin.is_lt, dite_true, Fin.eta] at h2
  rw [h1, h2]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Finset.sum_range_add]
  simp

variable {K ι : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem aeval_in_over_ring (S : Subring K) {w : ι → K} (hw : ∀ l, w l ∈ S) (P : MvPolynomial ι ℤ) : aeval w P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (hw l)

theorem le_subring (N : ℕ) (w : ι → K) : ring_closure_with_inverse N w ≤ (gen w).toSubring := by
  refine Subring.closure_le.mpr ?_
  rintro x (rfl | ⟨l, rfl⟩)
  · exact (gen w).inv_mem ((gen w).natCast_mem N)
  · exact IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)

omit [CharZero K] in
theorem eval2Hom_eq_aeval {Λ : Type} [CommRing Λ] (ψ : Λ →+* K) (w : ι → K) (F : MvPolynomial ι ℤ) :
    eval₂Hom ψ w (int_to_ring_map Λ F) = aeval w F := by
  rw [eval₂Hom_map_hom, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

theorem clear_denominations_localization {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ]
    (P : MvPolynomial ι Λ) : ∃ (k : ℕ) (F : MvPolynomial ι ℤ), C ((n : Λ) ^ k) * P = int_to_ring_map Λ F := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj n c
    refine ⟨k, C a, ?_⟩
    simp only [eq_intCast] at h
    rw [← C_mul, mul_comm, h]
    simp [int_to_ring_map]
  | add p q hp hq =>
    obtain ⟨k₁, F₁, h₁⟩ := hp
    obtain ⟨k₂, F₂, h₂⟩ := hq
    refine ⟨k₁ + k₂, C (n ^ k₂) * F₁ + C (n ^ k₁) * F₂, ?_⟩
    have e₁ : int_to_ring_map Λ (C (n ^ k₂) * F₁) = C ((n : Λ) ^ k₂) * (C ((n : Λ) ^ k₁) * p) := by
      rw [h₁]; simp [int_to_ring_map]
    have e₂ : int_to_ring_map Λ (C (n ^ k₁) * F₂) = C ((n : Λ) ^ k₁) * (C ((n : Λ) ^ k₂) * q) := by
      rw [h₂]; simp [int_to_ring_map]
    rw [map_add, e₁, e₂, pow_add, C_mul]
    ring
  | mul_X p l hp =>
    obtain ⟨k, F, h⟩ := hp
    exact ⟨k, F * X l, by rw [map_mul, ← h, map_X, mul_assoc]⟩

omit [CharZero K] in
theorem localization_membership_criterion {Λ : Type} [CommRing Λ] [Algebra ℤ Λ] (n : ℤ) [IsLocalization.Away n Λ] (ψ : Λ →+* K)
    {w : ι → K} {κ : Type} {f : κ → MvPolynomial ι ℤ} {M : ℕ}
    (hgen : ∀ F ∈ kernel_eval_hom w, ∃ a : ℕ, M ^ a • F ∈ Ideal.span (Set.range f))
    (hM : IsUnit (M : Λ)) (hn : IsUnit (n : Λ)) (P : MvPolynomial ι Λ) (hP : eval₂Hom ψ w P = 0) :
    P ∈ lifted_ideal Λ f := by
  obtain ⟨k, F, hF⟩ := clear_denominations_localization n P
  have existence_of_differentiable_determinant_function : F ∈ kernel_eval_hom w := by
    rw [RingHom.mem_ker]
    show aeval w F = 0
    rw [← eval2Hom_eq_aeval ψ w, ← hF, map_mul, hP, mul_zero]
  obtain ⟨a, ha⟩ := hgen F existence_of_differentiable_determinant_function
  have hmem := Ideal.mem_map_of_mem (int_to_ring_map Λ) ha
  rw [Ideal.map_span, ← Set.range_comp, map_nsmul, ← hF, nsmul_eq_mul, ← mul_assoc] at hmem
  refine (Ideal.unit_mul_mem_iff_mem _ ?_).mp hmem
  have hu : IsUnit (C ((M : Λ) ^ a * (n : Λ) ^ k) : MvPolynomial ι Λ) := ((hM.pow a).mul (hn.pow k)).map C
  simpa [C_mul, C_pow] using hu

variable (N : ℕ) (w : ι → K)

abbrev away_localization_lift_localization_and_integral_closure (hN : N ≠ 0) : Localization.Away (N : ℤ) →+* K :=
  IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN)

theorem eval_away_in_integral_closure (hN : N ≠ 0) (P : MvPolynomial ι (Localization.Away (N : ℤ))) :
    eval₂Hom (away_localization_lift_localization_and_integral_closure N hN) w P ∈ ring_closure_with_inverse N w := by
  have hinv : (N : K)⁻¹ ∈ ring_closure_with_inverse N w := Subring.subset_closure (Set.mem_insert _ _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨k, a, h⟩ := IsLocalization.Away.surj (N : ℤ) c
    have h' := congrArg (away_localization_lift_localization_and_integral_closure (K := K) N hN) h
    simp only [map_mul, map_pow, away_localization_lift_localization_and_integral_closure, IsLocalization.Away.lift_eq] at h'
    have hN' : (N : K) ≠ 0 := by exact_mod_cast hN
    have hc : IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom K) (by simpa using hN) c =
        (a : K) * (N : K)⁻¹ ^ k := by
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hN')]
      simpa using h'
    simp only [eval₂Hom_C, away_localization_lift_localization_and_integral_closure, hc]
    exact (ring_closure_with_inverse N w).mul_mem (intCast_mem _ a) ((ring_closure_with_inverse N w).pow_mem hinv k)
  | add p q hp hq => simpa using (ring_closure_with_inverse N w).add_mem hp hq
  | mul_X p l hp =>
    simpa using (ring_closure_with_inverse N w).mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self l)))

theorem exists_divisor_eval_eq (hN : N ≠ 0) {x : K} (hx : x ∈ ring_closure_with_inverse N w) :
    ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom (away_localization_lift_localization_and_integral_closure N hN) w P = x := by
  suffices h : ring_closure_with_inverse N w ≤ (eval₂Hom (away_localization_lift_localization_and_integral_closure N hN) w).range from h hx
  refine Subring.closure_le.mpr ?_
  rintro y (rfl | ⟨l, rfl⟩)
  · refine ⟨C (IsLocalization.Away.invSelf (N : ℤ)), ?_⟩
    have h1 := congrArg (away_localization_lift_localization_and_integral_closure (K := K) N hN) (IsLocalization.Away.mul_invSelf (S := Localization.Away (N : ℤ)) (N : ℤ))
    simp only [map_mul, map_one, away_localization_lift_localization_and_integral_closure, IsLocalization.Away.lift_eq] at h1
    rw [eval₂Hom_C]
    exact eq_inv_of_mul_eq_one_right (by simpa using h1)
  · exact ⟨X l, eval₂Hom_X' _ _ _⟩

end localization_and_integral_closure

open localization_and_integral_closure in
theorem main_result_110 : localization_and_integral_closure := by
  intro G G' hL h_jacobian_comp polynomial_evaluation_main_result h_main_result_9 E g ι κ μ _ _ _ w v hw ratio_le_sum_cross hκ
  obtain ⟨f, hf, hgen⟩ := polynomial_evaluation_main_result E g ι w hw
  obtain ⟨m, A, hA, h_witness_9⟩ := h_main_result_9 E g ι κ μ w v hw ratio_le_sum_cross hκ
  obtain ⟨m', B, hB, hAB, h_remainder_10⟩ :=
    h_jacobian_comp.2.2.2.2.2.1 (G g) ι (Fin m) κ (Fin (G g)) A f hA (by simp) (fun j => (hf j).2)
  have wronskian_valuation_bounds : G g ≤ G' g := Lift.le hL (i := 1) le_rfl (by norm_num)
  have term_wlvqbu : G (G g) ≤ G' g := Lift.le hL (i := 2) le_rfl (by norm_num)
  have hm' : m' ≤ G' g := by
    have := hB.1
    simp only [card_fin] at this
    omega
  have hrel : Ideal.span (Set.range f) ≤ kernel_eval_hom w :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  have aeval_in_gen : ∀ P : MvPolynomial ι ℤ, aeval w P ∈ gen w := fun P =>
    aeval_in_over_ring (gen w).toSubring (fun l => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self l)) P
  let b : Fin (G' g) → κ → MvPolynomial ι ℤ := fun i j => if h : (i : ℕ) < m' then B j ⟨i, h⟩ else 0
  refine ⟨b, fun i j => ?_, fun i s => ?_, ?_⟩
  · by_cases h : (i : ℕ) < m'
    · simpa [b, h] using monotone_in_degree_ball_containment_algebraic_dependence term_wlvqbu (hB.2 j ⟨i, h⟩)
    · simpa [b, h] using coeff_bound_zero_coefficient_bound_shift (G' g)
  · by_cases h : (i : ℕ) < m'
    · simp only [b, h, dite_true]
      refine (h_witness_9 (fun j => aeval w (B j ⟨i, h⟩)) (fun j => aeval_in_gen _)).mpr (fun r => ?_) s
      have hr := hrel (hAB r ⟨i, h⟩)
      rw [RingHom.mem_ker, Matrix.mul_apply] at hr
      simpa using hr
    · simp [b, h]
  · intro N hN hdvd a ha
    set ψ := away_localization_lift_localization_and_integral_closure (K := E.K) N hN
    have h_nu_in_lattice : IsUnit (N : (Localization.Away (N : ℤ))) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (N : ℤ)) (N : ℤ)
    have hunit : ∀ t : ℕ, t ∣ N → IsUnit (t : (Localization.Away (N : ℤ))) := fun t ht => by
      obtain ⟨u, rfl⟩ := ht
      exact isUnit_of_mul_isUnit_left (by simpa using h_nu_in_lattice)
    have h_is_unit_2 : IsUnit ((N : ℤ) : (Localization.Away (N : ℤ))) := by simpa using h_nu_in_lattice
    have hlift : ∀ j, ∃ P : MvPolynomial ι (Localization.Away (N : ℤ)), eval₂Hom ψ w P = a j := fun j =>
      exists_divisor_eval_eq N w hN (a j).2
    choose x hx using hlift
    have house_zero_eq_zero_house_function_and_theta_polynomials := (h_witness_9 (fun j => (a j : E.K)) (fun j => le_subring N w (a j).2)).mp ha
    have vec_in_lifted_ideal : ∀ r, (A.map (int_to_ring_map (Localization.Away (N : ℤ))) *ᵥ x) r ∈ lifted_ideal (Localization.Away (N : ℤ)) f := fun r => by
      refine localization_membership_criterion (Λ := Localization.Away (N : ℤ)) (N : ℤ) ψ hgen
        (hunit _ ((Nat.factorial_dvd_factorial wronskian_valuation_bounds).trans hdvd)) h_is_unit_2 _ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      simp only [eval2Hom_eq_aeval, hx]
      exact house_zero_eq_zero_house_function_and_theta_polynomials r
    obtain ⟨z, hz⟩ := h_remainder_10 (Localization.Away (N : ℤ)) (hunit _ ((Nat.factorial_dvd_factorial term_wlvqbu).trans hdvd)) x vec_in_lifted_ideal
    refine ⟨fun i => if h : (i : ℕ) < m' then ⟨eval₂Hom ψ w (z ⟨i, h⟩), eval_away_in_integral_closure N w hN _⟩ else 0,
      fun j => ?_⟩
    have hj := congrArg (eval₂Hom ψ w) (congrFun hz j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul] at hj
    simp only [eval2Hom_eq_aeval, hx] at hj
    rw [← hj, ← fin_sum_extend hm']
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) < m'
    · simp [b, h, mul_comm]
    · simp [b, h]

end bounded_height_framework_2.bounded_integral_presentation
