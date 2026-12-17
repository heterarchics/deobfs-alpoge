module
public import Proofs.iterated_eval_valuation_ring

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds
open valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
lemma adj_sylvester_first_component_heights_valuations_kahler {R : Type*} [CommRing R] (f g : R[X]) {m n : ℕ}
    (h1 : (1 : R[X]) ∈ degreeLT R (m + n)) (hmn : 0 < m + n) :
    ((adjSylvester f g ⟨1, h1⟩).1 : R[X]) =
      ∑ i : Fin m, C ((sylvester f g m n).adjugate (Fin.castAdd n i) ⟨0, hmn⟩) * X ^ (i : ℕ) := by
  have boolean_component_weight : (⟨1, h1⟩ : degreeLT R (m + n)) = degreeLT.basis R (m + n) ⟨0, hmn⟩ :=
    Subtype.ext (by simp)
  rw [boolean_component_weight, adjSylvester, Matrix.toLin_self]
  change ((∑ j, _ • degreeLT.basisProd R m n j).1 : R[X]) = _
  rw [Fin.sum_univ_add]
  simp [Prod.fst_sum, Polynomial.smul_eq_C_mul]

lemma product_degree_height_bound {p q : F[X]} {a b : ℕ} {E₁ E₂ : ℝ} (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) (hp' : ∀ k, ht (p.coeff k) ≤ E₁) (hq' : ∀ k, ht (q.coeff k) ≤ E₂)
    (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) :
    (p * q).natDegree ≤ a + b ∧ ∀ k, ht ((p * q).coeff k) ≤ (a + b + 1) * (1 + E₁ + E₂) := by
  have total_coeff_degree : (p * q).natDegree ≤ a + b := natDegree_mul_le.trans (Nat.add_le_add hp hq)
  refine ⟨total_coeff_degree, fun k => ?_⟩
  have hpos : 0 ≤ ((a : ℝ) + b + 1) * (1 + E₁ + E₂) := by positivity
  have height_of_finite_family_nonneg : ht (0 : F) ≤ 0 := by simpa using ht_natCast_le (F := F) 0
  by_cases hk : a + b < k
  · rw [coeff_eq_zero_of_natDegree_lt (total_coeff_degree.trans_lt hk)]
    linarith
  · replace hk := not_lt.mp hk
    rw [coeff_mul]
    refine (height_sum_bound_nat_index _ _).trans ?_
    have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ht (p.coeff x.1 * q.coeff x.2) ≤
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (E₁ + E₂) :=
      Finset.sum_le_sum fun x _ => (ht_mul_le_add_integral_point_heights _ _).trans (add_le_add (hp' _) (hq' _))
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul] at hsum
    rw [Finset.Nat.card_antidiagonal]
    have nonvanishing_log_representation : Real.log ((k + 1 : ℕ) : ℝ) ≤ k + 1 := by
      have := Real.log_le_self (x := ((k + 1 : ℕ) : ℝ)) (by positivity); push_cast at this ⊢
      linarith
    have hk' : (k : ℝ) ≤ a + b := by exact_mod_cast hk
    push_cast at hsum nonvanishing_log_representation ⊢
    nlinarith

lemma finset_product_degree_height_bound {ι : Type*} (s : Finset ι) (f : ι → F[X]) {d D : ℕ} {E : ℝ}
    (hd : ∀ i, (f i).natDegree ≤ d) (hE : ∀ i k, ht ((f i).coeff k) ≤ E) (h0 : 0 ≤ E)
    (hD : s.card * d ≤ D) :
    (∏ i ∈ s, f i).natDegree ≤ s.card * d ∧
      ∀ k, ht ((∏ i ∈ s, f i).coeff k) ≤ (3 * ((D : ℝ) + 1)) ^ s.card * (1 + E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k => ?_⟩
    rw [Finset.prod_empty, coeff_one]
    have h1 : ht (1 : F) ≤ 0 := by simpa using ht_natCast_le (F := F) 1
    have k_nonneg : ht (0 : F) ≤ 0 := by simpa using ht_natCast_le (F := F) 0
    split_ifs <;> simp <;> linarith
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hD ⊢
    have hD' : s.card * d ≤ D := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hD
    obtain ⟨ih1, ih2⟩ := ih hD'
    rw [Finset.prod_insert ha]
    have hx : (1 : ℝ) ≤ (3 * ((D : ℝ) + 1)) ^ s.card :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
    have hm := product_degree_height_bound (hd a) ih1 (hE a) ih2 h0 (by positivity)
    refine ⟨hm.1.trans (by rw [Nat.succ_mul]; omega), fun k => (hm.2 k).trans ?_⟩
    have hdc_2 : ((d : ℝ) + ((s.card * d : ℕ) : ℝ) + 1) ≤ D + 1 := by
      have : d + s.card * d ≤ D := by rw [Nat.succ_mul] at hD; omega
      exact_mod_cast Nat.add_le_add_right this 1
    rw [pow_succ]
    set x := (3 * ((D : ℝ) + 1)) ^ s.card
    have fourier_parity : 0 ≤ 1 + E := by linarith
    have h2 : 1 + E + x * (1 + E) ≤ 3 * x * (1 + E) := by nlinarith
    calc ((d : ℝ) + ((s.card * d : ℕ) : ℝ) + 1) * (1 + E + x * (1 + E))
        ≤ (D + 1) * (3 * x * (1 + E)) := by
          apply mul_le_mul hdc_2 h2 (by positivity) (by positivity)
      _ = x * (3 * ((D : ℝ) + 1)) * (1 + E) := by ring

lemma matrix_det_degree_height_bound {N : ℕ} (M : Matrix (Fin N) (Fin N) F[X]) {d : ℕ} {E : ℝ}
    (hd : ∀ i j, (M i j).natDegree ≤ d) (hE : ∀ i j k, ht ((M i j).coeff k) ≤ E) (h0 : 0 ≤ E) :
    M.det.natDegree ≤ N * d ∧ ∀ k, ht (M.det.coeff k) ≤
      2 * N.factorial * (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N * (1 + E) := by
  classical
  have log_height_bound_2 : ∀ σ : Equiv.Perm (Fin N), (∏ i, M (σ i) i).natDegree ≤ N * d ∧
      ∀ k, ht ((∏ i, M (σ i) i).coeff k) ≤ (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N * (1 + E) :=
    fun σ => by
      simpa using finset_product_degree_height_bound Finset.univ (fun i => M (σ i) i) (D := N * d)
        (fun i => hd _ _) (fun i k => hE _ _ k) h0 (by simp)
  have bounded_dep_constant : ∀ σ : Equiv.Perm (Fin N), ∀ p : F[X],
      Equiv.Perm.sign σ • p = p ∨ Equiv.Perm.sign σ • p = -p := by
    intro σ p; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_, fun k => ?_⟩
  · rcases bounded_dep_constant σ (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact (log_height_bound_2 σ).1
    · rw [natDegree_neg]; exact (log_height_bound_2 σ).1
  · rw [finsetSum_coeff]
    refine (height_sum_bound_nat_index _ _).trans ?_
    set x := (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N
    have hx : (1 : ℝ) ≤ x :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg (N * d) : (0 : ℝ) ≤ ((N * d : ℕ) : ℝ))])
    have h_upper_bound_3 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
        ht ((Equiv.Perm.sign σ • ∏ i, M (σ i) i).coeff k) ≤ x * (1 + E) := by
      intro σ _
      rcases bounded_dep_constant σ (∏ i, M (σ i) i) with h | h <;> rw [h]
      · exact (log_height_bound_2 σ).2 k
      · rw [coeff_neg, height_neg_eq_height_growth_bounds_4]; exact (log_height_bound_2 σ).2 k
    have hsum := Finset.sum_le_sum h_upper_bound_3
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have nonvanishing_log_representation : Real.log (N.factorial : ℝ) ≤ N.factorial := Real.log_le_self (by positivity)
    have hf : (1 : ℝ) ≤ N.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
    have fourier_parity : 0 ≤ 1 + E := by linarith
    nlinarith [mul_le_mul hf hx zero_le_one (by positivity : (0:ℝ) ≤ N.factorial)]

omit [NumberField F] [Field K] [Algebra F K] in
lemma iterate_growth_bound_valuation_ring_transcendental_bounds_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {N d : ℕ} (hN : N ≤ 2 * d) :
    3 * N * N.factorial * (3 * (N * d + 1)) ^ N ≤ G^[3] d ∧ N * d ≤ G^[3] d ∧ d ≤ G^[3] d := by
  have hb : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  have hsq : ∀ b, (b + 2) * (b + 2) ≤ G b := fun b => by
    rw [← pow_two]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  have h3 : G^[3] d = G (G (G d)) := rfl
  set u := G d with hu
  set w := G u with hw
  have hu1 := hsq d
  have hw1 := hsq u
  have hdu : d * d + 4 * d + 4 ≤ u := by nlinarith
  have huw : u * u ≤ w := by nlinarith
  have h_norm_sq_bound_2 : (d * d + 4 * d + 4) * (d * d + 4 * d + 4) ≤ u * u := Nat.mul_le_mul hdu hdu
  have h_det_nonzero : N * d ≤ 2 * d * d := by nlinarith
  have h_decomp_5 : 3 * (N * d + 1) ≤ w := by nlinarith
  have h_eval_eq_one : 3 * N ≤ w := by nlinarith
  have h_linear_bound_2 : 2 * N + 1 ≤ w + 2 := by nlinarith
  have hE : 3 * N * N.factorial * (3 * (N * d + 1)) ^ N ≤ w ^ (2 * N + 1) := by
    have h1 : N.factorial ≤ w ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (by omega) N)
    have h2 : (3 * (N * d + 1)) ^ N ≤ w ^ N := Nat.pow_le_pow_left h_decomp_5 N
    calc 3 * N * N.factorial * (3 * (N * d + 1)) ^ N ≤ w * w ^ N * w ^ N :=
          Nat.mul_le_mul (Nat.mul_le_mul h_eval_eq_one h1) h2
      _ = w ^ (2 * N + 1) := by ring
  have hwG : w ^ (2 * N + 1) ≤ G w :=
    ((Nat.pow_le_pow_left (Nat.le_add_right w 2) _).trans
      (Nat.pow_le_pow_right (by omega) h_linear_bound_2)).trans (hG.2 w)
  rw [h3]
  refine ⟨hE.trans hwG, ?_, ?_⟩
  · exact (by nlinarith : N * d ≤ w).trans (hb w)
  · exact ((by nlinarith : d ≤ w)).trans (hb w)

lemma cramer_derivation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {P A : F[X][X]} {t y : K} {d : ℕ} {h : ℝ}
    (hM : entropy_axioms_full P t y) (hP : poly_height_bound_heights_valuations_kahler_2 P d h) (hA : poly_height_bound_heights_valuations_kahler_2 A d h) (h0 : 0 ≤ h) (h_poly_coeff_nonneg : eval_poly_in_poly t y A ≠ 0) :
    ∃ (V : F[X][X]) (R : F[X]), R ≠ 0 ∧ poly_height_bound_heights_valuations_kahler_2 V (G^[3] d) (G^[3] d * (1 + h)) ∧
      poly_height_bound_heights_valuations_kahler_2 (C R) (G^[3] d) (G^[3] d * (1 + h)) ∧
      eval_poly_in_poly t y V * eval_poly_in_poly t y A = aeval t R := by
  classical
  have r_nonneg := resultant_nonzero_from_nonvanishing_heights_valuations_kahler hM h_poly_coeff_nonneg
  obtain ⟨⟨h_divides, hPc⟩, h_nonvanishing_3⟩ := hP
  obtain ⟨⟨normalized_cross_term, h_chart_def⟩, h_remaining_5⟩ := hA
  have floor_log_pos : 0 < P.natDegree := hM.natDegree_pos
  have hmn : 0 < P.natDegree + A.natDegree := by omega
  have h1 : (1 : F[X][X]) ∈ degreeLT F[X] (P.natDegree + A.natDegree) := by
    rw [mem_degreeLT, degree_one]; exact_mod_cast hmn
  have fiber_product_construction : P * ((adjSylvester P A ⟨1, h1⟩).2 : F[X][X]) +
      A * ((adjSylvester P A ⟨1, h1⟩).1 : F[X][X]) = C (P.resultant A) := by
    have := congr(($(sylveserMap_comp_adjSylvester P A (le_refl P.natDegree)
      (le_refl A.natDegree)) ⟨1, h1⟩).1)
    simpa [Algebra.smul_def] using this
  have hV := adj_sylvester_first_component_heights_valuations_kahler P A h1 hmn
  set V : F[X][X] := ((adjSylvester P A ⟨1, h1⟩).1 : F[X][X]) with h_eval_3
  have homogeneous_form_eval_diophantine_approximation_main_2 : eval_poly_in_poly t y V * eval_poly_in_poly t y A = aeval t (P.resultant A) := by
    have := congrArg (fun Q => Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) fiber_product_construction
    simp only [eval₂_add, eval₂_mul, eval₂_C] at this
    have bounded_integral_power_and_root : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0 := hM.root
    rw [bounded_integral_power_and_root, zero_mul, zero_add] at this
    simp only [eval_poly_in_poly]; rw [mul_comm]; simpa using this
  set N := P.natDegree + A.natDegree with card_def_2
  have hN : N ≤ 2 * d := by omega
  obtain ⟨h_sum_elim_comp, growth_bound_result, hdb⟩ := iterate_growth_bound_valuation_ring_transcendental_bounds_3 hG hN
  set S := sylvester P A P.natDegree A.natDegree with hS
  have height_of_finite_family_nonneg : ht (0 : F) ≤ 0 := by simpa using ht_natCast_le (F := F) 0
  have height_eq_one_when_in_ring : ht (1 : F) ≤ 0 := by simpa using ht_natCast_le (F := F) 1
  have h_j_bound_2 : ∀ p : F[X], (p = 0 ∨ p = 1) → p.natDegree ≤ d ∧ ∀ k, ht (p.coeff k) ≤ h := by
    rintro p (rfl | rfl)
    · exact ⟨by simp, fun k => by simp only [coeff_zero]; linarith⟩
    · refine ⟨by simp, fun k => ?_⟩
      rw [coeff_one]; split_ifs <;> linarith
  have h_degree_house : ∀ i j, (S i j).natDegree ≤ d ∧ ∀ k, ht ((S i j).coeff k) ≤ h := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact ⟨h_chart_def _, fun k => h_remaining_5 _ _⟩
      · exact h_j_bound_2 0 (Or.inl rfl)
    | right j₁ =>
      simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact ⟨hPc _, fun k => h_nonvanishing_3 _ _⟩
      · exact h_j_bound_2 0 (Or.inl rfl)
  have hadj : ∀ i j, (S.adjugate i j).natDegree ≤ N * d ∧ ∀ k, ht ((S.adjugate i j).coeff k) ≤
      2 * N.factorial * (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N * (1 + h) := by
    intro i j
    rw [Matrix.adjugate_apply]
    have h_p_divides : ∀ a b, ((S.updateRow j (Pi.single i 1)) a b).natDegree ≤ d ∧
        ∀ k, ht (((S.updateRow j (Pi.single i 1)) a b).coeff k) ≤ h := by
      intro a b
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact h_j_bound_2 1 (Or.inr rfl)
        · exact h_j_bound_2 0 (Or.inl rfl)
      · exact h_degree_house a b
    exact matrix_det_degree_height_bound _ (fun a b => (h_p_divides a b).1) (fun a b k => (h_p_divides a b).2 k) h0
  have det_bound_divisibility := matrix_det_degree_height_bound S (fun a b => (h_degree_house a b).1) (fun a b k => (h_degree_house a b).2 k) h0
  have hRS : P.resultant A = S.det := rfl
  set x : ℝ := (3 * (((N * d : ℕ) : ℝ) + 1)) ^ N with hx
  have hQ : (3 * N * N.factorial : ℝ) * x ≤ G^[3] d := by
    rw [hx]; exact_mod_cast h_sum_elim_comp
  have hx1 : (1 : ℝ) ≤ x :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (N * d) : (0 : ℝ) ≤ ((N * d : ℕ) : ℝ))])
  have hf : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hmn
  have norm_le_one_2 : (0 : ℝ) ≤ 1 + h := by linarith
  have hfx : (1 : ℝ) ≤ N.factorial * x := by nlinarith
  have log_bound : 2 * N.factorial * x * (1 + h) ≤ G^[3] d * (1 + h) := by
    apply mul_le_mul_of_nonneg_right _ norm_le_one_2
    nlinarith
  have hVc : ∀ k, V.coeff k = ∑ i : Fin P.natDegree,
      if k = (i : ℕ) then S.adjugate (Fin.castAdd A.natDegree i) ⟨0, hmn⟩ else 0 := by
    intro k; rw [hV, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
  refine ⟨V, P.resultant A, r_nonneg, ⟨⟨?_, fun k => ?_⟩, fun k l => ?_⟩,
    ⟨⟨?_, fun k => ?_⟩, fun k l => ?_⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩
  · rw [hV]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (i.is_lt.le.trans (h_divides.trans hdb))
  · rw [hVc]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    split_ifs
    · exact (hadj _ _).1.trans growth_bound_result
    · simp
  · rw [hVc, finsetSum_coeff]
    refine (height_sum_bound_nat_index _ _).trans ?_
    have log_height_bound_2 : ∀ i ∈ (Finset.univ : Finset (Fin P.natDegree)),
        ht ((if k = (i : ℕ) then S.adjugate (Fin.castAdd A.natDegree i) ⟨0, hmn⟩ else 0).coeff l)
          ≤ 2 * N.factorial * x * (1 + h) := by
      intro i _
      split_ifs
      · exact (hadj _ _).2 l
      · simp only [coeff_zero]; nlinarith
    have hsum := Finset.sum_le_sum log_height_bound_2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [Finset.card_univ, Fintype.card_fin]
    have hm : (P.natDegree : ℝ) ≤ N := by exact_mod_cast Nat.le_add_right _ _
    have nonvanishing_log_representation : Real.log (P.natDegree : ℝ) ≤ P.natDegree := Real.log_le_self (by positivity)
    have h_aux_2 : (N : ℝ) + N * (2 * N.factorial * x * (1 + h)) ≤ G^[3] d * (1 + h) := by
      have e1 : 1 ≤ (N.factorial : ℝ) * x * (1 + h) := by nlinarith
      have e2 : (N : ℝ) ≤ N * (N.factorial * x * (1 + h)) :=
        le_mul_of_one_le_right (by positivity) e1
      have : (N : ℝ) + N * (2 * N.factorial * x * (1 + h)) ≤
          (3 * N * N.factorial : ℝ) * x * (1 + h) := by nlinarith
      exact this.trans (mul_le_mul_of_nonneg_right hQ norm_le_one_2)
    have h2 : (P.natDegree : ℝ) * (2 * N.factorial * x * (1 + h)) ≤
        N * (2 * N.factorial * x * (1 + h)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    linarith
  · simp
  · rw [coeff_C]; split_ifs
    · exact det_bound_divisibility.1.trans growth_bound_result
    · simp
  · rw [coeff_C]; split_ifs
    · exact (det_bound_divisibility.2 l).trans log_bound
    · simp only [coeff_zero]; nlinarith

end valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds
