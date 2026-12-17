module
public import Proofs.norm_height_bound_steps
public import Proofs.poly_coefficient_norms

public section
noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.witt_vector_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

theorem valuation_power_subadditive (hH : bounded_height_framework.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_2) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F) : ∀ n : ℕ, log_house (x ^ n) ≤ n * log_house x
  | 0 => by
    have h := ((hH F).2 1 1).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one, negation_vector, abs_one, max_self, Real.log_one] at h
    simp [h]
  | n + 1 => by
    rw [pow_succ]
    have h := ((hH F).2 (x ^ n) x).1
    have ih := valuation_power_subadditive hH x n
    push_cast
    linarith

theorem witt_vector_unit_of_coprime_witt_vector_height_bounds_2 {p : ℕ} [Fact p.Prime] {m : ℤ} (hp : ¬ (p : ℤ) ∣ m) :
    IsUnit ((m : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  change WittVector.constantCoeff _ ≠ 0
  rw [map_intCast]
  exact (CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p _).not.mpr hp

theorem witt_vector_norm_unit {F : Type} [Field F] [NumberField F] {d p : ℕ}
    [Fact p.Prime] (s : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (hs : ∀ y, ∏ i, s i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (y : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ y) (i : Fin d) : IsUnit (s i y) := by
  have hu := witt_vector_unit_of_coprime_witt_vector_height_bounds_2 hp
  rw [← hs] at hu
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => s j y) (Finset.mem_univ i)) hu

theorem witt_vector_unit_zero_coeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {w : WittVector p K} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

theorem aeval_commutes_ring_hom {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ι → R) (P : MvPolynomial ι ℤ) : aeval (fun l => f (x l)) P = f (aeval x P) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem ev_witt_vector_coefficient {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} (x : tree_truncation_data p ι K)
    (v : ι) : ev K (fun _ : ι => 2) x (map_stab p _ K (X v)) = (x v).coeff 0 ^ p := by
  simp only [map_stab, ev, teichm_ller_lift, aeval_X, map_pow, WittVector.coeff_mk]
  erw [eval_X]
  simp

theorem extended_eval_vanishing {ι κ F : Type} [Field F] [NumberField F] (ρ : κ → MvPolynomial ι ℤ)
    (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) (x : ι → 𝓞 F) (main_bounded_result M : 𝓞 F)
    (hρ : ∀ i, aeval x (ρ i) = 0) (hM : M = aeval x E * main_bounded_result) (q : κ ⊕ Fin 2) :
    eval (Sum.elim x ![main_bounded_result, M, x u ^ a * M ^ e]) (map (Int.castRingHom (𝓞 F)) (witt_vector_system_def ρ E u a e q))
      = 0 := by
  rw [eval_map]
  rcases q with i | j
  · simpa [witt_vector_system_def, eval₂_rename, aeval_def, algebraMap_int_eq] using hρ i
  · fin_cases j
    · simp [witt_vector_system_def, eval₂_rename, aeval_def, algebraMap_int_eq, hM, mul_comm]
    · simp [witt_vector_system_def]

theorem constructed_poly_degree_bound_witt_vector_height_bounds_2 {ι κ : Type} {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ}
    {c g : ℕ} (hρ : ∀ i, bounded_height_number_field_structure c (ρ i)) (hE : bounded_height_number_field_structure g E) (u : ι) (a e : ℕ) (q : κ ⊕ Fin 2) :
    bounded_height_number_field_structure (c + g + a + e + 2) (witt_vector_system_def ρ E u a e q) := by
  have L := bounded_poly_closure_properties_holds (ι ⊕ Fin 3) (ι ⊕ Fin 3)
  have hX : ∀ v : ι ⊕ Fin 3, bounded_height_number_field_structure 1 (X v : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    (L 0 0 0 0).2.2.1
  have mono : ∀ {b b' : ℕ} {P : MvPolynomial (ι ⊕ Fin 3) ℤ}, b ≤ b' → bounded_height_number_field_structure b P → bounded_height_number_field_structure b' P :=
    fun h hP => (L _ _ _ 0).1 h hP
  have sub : ∀ {b : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, bounded_height_number_field_structure b P → bounded_height_number_field_structure b Q →
      bounded_height_number_field_structure (b + 1) (P - Q) := fun hP hQ => by
    rw [sub_eq_add_neg]
    exact (L _ 0 _ _).2.2.2.2.2.1 hP ((L _ 0 _ 0).2.2.2.2.1 hQ)
  have mul : ∀ {b b' : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, bounded_height_number_field_structure b P → bounded_height_number_field_structure b' Q →
      bounded_height_number_field_structure (b + b') (P * Q) := fun hP hQ => (L _ _ _ _).2.2.2.2.2.2.1 hP hQ
  have h_aeval_eq_20 : ∀ {b : ℕ} {P : MvPolynomial ι ℤ}, bounded_height_number_field_structure b P →
      bounded_height_number_field_structure b (rename Sum.inl P : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun hP => (bounded_poly_closure_properties_holds ι (ι ⊕ Fin 3) _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 hP Sum.inl
  have house_pow_le_pow_house : ∀ (v : ι ⊕ Fin 3) (n : ℕ), bounded_height_number_field_structure n (X v ^ n : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun v n => by simpa using (L 1 0 (X v) 0).2.2.2.2.2.2.2.1 (hX v) n
  rcases q with i | j
  · exact mono (by omega) (h_aeval_eq_20 (hρ i))
  · fin_cases j
    · exact mono (by omega) (sub (mono (by omega) (hX (.inr 1))) (mul (hX (.inr 0)) (h_aeval_eq_20 hE)))
    · exact mono (by omega) (sub (b := a + e + 1) (mono (by omega) (hX (.inr 2)))
        (mono (by omega) (mul (house_pow_le_pow_house (.inl u) a) (house_pow_le_pow_house (.inr 1) e))))

theorem norm_factor_height_bound (hH : bounded_height_framework.V.number_field_p_adic_transfer.height_function_axioms_number_field_p_adic_transfer_2) {F : Type} [Field F] [NumberField F]
    {y : 𝓞 F} (hy : y ≠ 0) {L : ℝ} (hL : log_house y ≤ L) :
    ∃ main_bounded_result : 𝓞 F, ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = y * main_bounded_result ∧ Algebra.norm ℤ y ≠ 0 ∧
      log_house ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = negation_vector (Algebra.norm ℤ y) ∧
      negation_vector (Algebra.norm ℤ y) ≤ finrank ℚ F * L ∧ log_house main_bounded_result ≤ 2 * finrank ℚ F * L := by
  obtain ⟨main_bounded_result, h_pos_im⟩ : y ∣ ((Algebra.norm ℤ y : ℤ) : 𝓞 F) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) y
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hlh : log_house ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = negation_vector (Algebra.norm ℤ y) :=
    ((hH F).2 0 0).2.2.2.2.2.2.2.2.2 _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hy0 : 0 ≤ log_house y := ((hH F).2 y y).2.2.2.1
  have hN : negation_vector (Algebra.norm ℤ y) ≤ finrank ℚ F * L :=
    ((hH F).2 y 0).2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hL hd)
  have bounded_result_hy := ((hH F).2 main_bounded_result y).2.2.2.2.1 hy
  rw [mul_comm, ← h_pos_im, hlh] at bounded_result_hy
  refine ⟨main_bounded_result, h_pos_im, Algebra.norm_ne_zero_iff.mpr hy, hlh, hN, ?_⟩
  have h1 : ((finrank ℚ F : ℝ) - 1) * log_house y ≤ finrank ℚ F * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  linarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.witt_vector_height_bounds
