import Proofs.transcendence_valuation_bounds

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D

variable {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

private lemma valuation_ring_algebra_map_le_one (v : valuation_subring_data_reduced_basis_valuation Ω) (a : algebraic_closure_Q_galois_stabilizer_arithmetic) : v.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (v.2.2 a ha).le

private lemma valuation_integer_le_one_height_bound_transcendence (v : valuation_subring_data_reduced_basis_valuation Ω) (z : ℤ) : v.1 (z : Ω) ≤ 1 := by
  simpa using valuation_ring_algebra_map_le_one v (z : algebraic_closure_Q_galois_stabilizer_arithmetic)

private lemma val_int (v : valuation_subring_data_reduced_basis_valuation Ω) {z : ℤ} (hz : z ≠ 0) : v.1 (z : Ω) = 1 := by
  simpa using v.2.2 (z : algebraic_closure_Q_galois_stabilizer_arithmetic) (by exact_mod_cast hz)

private lemma valuation_aeval_bound_integrality_adjoin_valuation (v : valuation_subring_data_reduced_basis_valuation Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : algebraic_closure_Q_galois_stabilizer_arithmetic[X]) : v.1 (aeval x P) ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.1.map_add_le hp hq
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    calc v.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a) * v.1 x ^ n ≤ 1 * 1 ^ n := by gcongr; exact valuation_ring_algebra_map_le_one v a
      _ = 1 := by simp

private lemma valuation_exp_neg_log_identity (v : valuation_subring_data_reduced_basis_valuation Ω) {u : Ω} (hu : u ≠ 0) : v.1 u = exp (-(-log (v.1 u))) := by
  rw [neg_neg, exp_log (by simpa using hu)]

private lemma small_exponent_mul_decreases {a x : ℤᵐ⁰} {e : ℕ} (he : 0 < e) (ha : a ≤ exp (-e : ℤ)) (hx : x ≠ 0) : a * x < x := by
  calc a * x ≤ exp (-e : ℤ) * x := by gcongr
    _ = exp (-e + log x) := by rw [exp_add, exp_log hx]
    _ < exp (log x) := by rw [exp_lt_exp]; omega
    _ = x := exp_log hx

private lemma valuation_strict_bound_step {x : ℤᵐ⁰} {n : ℤ} (h : x < exp n) : x ≤ exp (n - 1) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← exp_log hx] at h ⊢
    rw [exp_lt_exp] at h
    rw [exp_le_exp]; omega

private lemma valuation_nat_mul_invariant (v : valuation_subring_data_reduced_basis_valuation Ω) {e : ℕ} (he : 0 < e) (x : Ω) : v.1 ((e : Ω) * x) = v.1 x := by
  have h : v.1 (e : Ω) = 1 := by simpa using val_int v (z := e) (by exact_mod_cast he.ne')
  rw [map_mul, h, one_mul]

private lemma index_type_constructor (hL : derivation_ratio_height_bound_derivation_height_main) (C : step_function_structure_matrix_step_filtration_foundations Ω) (v : valuation_subring_data_reduced_basis_valuation Ω) {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ} (frame_derivative_formula : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (j : ℤ) {u : Ω} (hu : v.1 u = exp (-j)) :
    ∃ err : Ω, v.1 err < v.1 u ∧
      (e : Ω) * (E * ρ * C.d u + I * C.d ρ * u) = ((E * j + e * I : ℤ) : Ω) * r * u + err := by
  have hu0 : v.1 u ≠ 0 := by rw [hu]; exact exp_ne_zero
  have nonvanishing_log_representation := hL Ω C v b e j u frame_derivative_formula hu
  set τ := C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b with hτ
  have h_gen_diff_eq_one : C.d τ = 1 := by simp [hτ, C.d_t_eq_one]
  have h_norm_bound_15 : C.d ρ = τ * C.d r + r := by
    rw [hρ, Derivation.leibniz, h_gen_diff_eq_one, smul_eq_mul, smul_eq_mul, mul_one]
  refine ⟨r * ((E : ℤ) * ((e : Ω) * τ * C.d u - j * u)) + ((e * I : ℤ) : Ω) * τ * C.d r * u, ?_, ?_⟩
  · apply v.1.map_add_lt
    · rw [map_mul, map_mul, hr, one_mul]
      calc v.1 ((E : ℤ) : Ω) * v.1 ((e : Ω) * τ * C.d u - j * u) ≤ 1 * v.1 ((e : Ω) * τ * C.d u - j * u) := by
            gcongr; exact valuation_integer_le_one_height_bound_transcendence v _
        _ < v.1 u := by rw [one_mul]; exact nonvanishing_log_representation
    · rw [map_mul, map_mul, map_mul]
      apply small_exponent_mul_decreases frame_derivative_formula.1 _ hu0
      calc v.1 ((e * I : ℤ) : Ω) * v.1 τ * v.1 (C.d r) ≤ 1 * exp (-e : ℤ) * 1 := by
            gcongr
            · exact valuation_integer_le_one_height_bound_transcendence v _
            · exact frame_derivative_formula.2.le
        _ = exp (-e : ℤ) := by simp
  · rw [h_norm_bound_15, hρ]
    push_cast
    ring

private lemma chain_antitone (hL : derivation_ratio_height_bound_derivation_height_main) (C : step_function_structure_matrix_step_filtration_foundations Ω) (v : valuation_subring_data_reduced_basis_valuation Ω) {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ} (frame_derivative_formula : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (u : Ω) : v.1 (E * ρ * C.d u + I * C.d ρ * u) ≤ v.1 u := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨err, h_sum_bound_4, heq⟩ := index_type_constructor hL C v frame_derivative_formula hρ hr hdr E I _ (valuation_exp_neg_log_identity v hu)
  rw [← valuation_nat_mul_invariant v frame_derivative_formula.1, heq]
  apply v.1.map_add_le _ h_sum_bound_4.le
  rw [map_mul, map_mul, hr, mul_one]
  calc v.1 _ * v.1 u ≤ 1 * v.1 u := by gcongr; simpa using valuation_integer_le_one_height_bound_transcendence v (E * -log (v.1 u) + e * I)
    _ = v.1 u := one_mul _

private lemma derivative_valuation_strict_decrease (hL : derivation_ratio_height_bound_derivation_height_main) (C : step_function_structure_matrix_step_filtration_foundations Ω) (v : valuation_subring_data_reduced_basis_valuation Ω) {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ} (frame_derivative_formula : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (I : ℕ) (u : Ω) (hu : v.1 u = exp (I : ℤ)) : v.1 (e * ρ * C.d u + I * C.d ρ * u) < v.1 u := by
  obtain ⟨err, h_sum_bound_4, heq⟩ := index_type_constructor hL C v frame_derivative_formula hρ hr hdr e I (-I) (by rw [neg_neg]; exact hu)
  have h0 : ((e : ℤ) * -(I : ℤ) + e * I : ℤ) = 0 := by ring
  rw [h0, Int.cast_zero, zero_mul, zero_mul, zero_add] at heq
  rw [← valuation_nat_mul_invariant v frame_derivative_formula.1, heq]
  exact h_sum_bound_4

private lemma step_function_discretization_2 (hL : derivation_ratio_height_bound_derivation_height_main) (C : step_function_structure_matrix_step_filtration_foundations Ω) (v : valuation_subring_data_reduced_basis_valuation Ω) {b : algebraic_closure_Q_galois_stabilizer_arithmetic} {e : ℕ} (frame_derivative_formula : C.Over v b e)
    {ρ r : Ω} (hρ : ρ = (C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) * r) (hr : v.1 r = 1) (hdr : v.1 (C.d r) ≤ 1)
    (E I : ℕ) (hI : 0 < I) (u : Ω) (hu1 : v.1 u ≤ 1) : v.1 (E * ρ * C.d u + I * C.d ρ * u) = v.1 u := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨err, h_sum_bound_4, heq⟩ := index_type_constructor hL C v frame_derivative_formula hρ hr hdr E I _ (valuation_exp_neg_log_identity v hu)
  have hj : 0 ≤ -log (v.1 u) := by
    have h : exp (log (v.1 u)) ≤ exp 0 := by
      rw [exp_log (show v.1 u ≠ 0 by simpa using hu), exp_zero]; exact hu1
    rw [exp_le_exp] at h; omega
  have hc : (E * -log (v.1 u) + e * I : ℤ) ≠ 0 := by
    have : (0 : ℤ) < e * I := by have := frame_derivative_formula.1; positivity
    have : (0 : ℤ) ≤ E * -log (v.1 u) := by positivity
    omega
  have log_bound_2 : v.1 (((E * -log (v.1 u) + e * I : ℤ) : Ω) * r * u) = v.1 u := by
    rw [map_mul, map_mul, hr, val_int v hc, one_mul, one_mul]
  rw [← valuation_nat_mul_invariant v frame_derivative_formula.1, heq, v.1.map_add_eq_of_lt_left (by rw [log_bound_2]; exact h_sum_bound_4), log_bound_2]

private lemma foldl_valuation_nonincreasing {α : Type} (v : valuation_subring_data_reduced_basis_valuation Ω) (f : Ω → α → Ω) (L : List α)
    (hf : ∀ p ∈ L, ∀ u, v.1 (f u p) ≤ v.1 u) (w : Ω) : v.1 (L.foldl f w) ≤ v.1 w := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    rw [List.foldl_cons]
    exact (ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) _).trans (hf p (by simp) _)

private lemma foldl_valuation_preserved_at_one {α : Type} (v : valuation_subring_data_reduced_basis_valuation Ω) (f : Ω → α → Ω) (L : List α)
    (hf : ∀ p ∈ L, ∀ u, v.1 u ≤ 1 → v.1 (f u p) = v.1 u) (w : Ω) (hw : v.1 w ≤ 1) :
    v.1 (L.foldl f w) = v.1 w := by
  induction L generalizing w with
  | nil => simp
  | cons p L ih =>
    have h := hf p (by simp) w hw
    rw [List.foldl_cons, ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) _ (h ▸ hw), h]

private lemma iterative_valuation_descent (v : valuation_subring_data_reduced_basis_valuation Ω) (f : Ω → ℕ × ℕ → Ω) (E : ℕ)
    (hf : ∀ (I : ℕ) u, 0 < I → v.1 u ≤ exp (I : ℤ) → v.1 (f u (E, I)) ≤ exp ((I : ℤ) - 1))
    (M : ℕ) (u : Ω) (h : v.1 u ≤ exp (M : ℤ)) :
    v.1 (((List.range M).map fun i => (E, M - i)).foldl f u) ≤ 1 := by
  induction M generalizing u with
  | zero => simpa using h
  | succ M ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons]
    have hc : ((fun i => (E, M + 1 - i)) ∘ Nat.succ) = fun i => (E, M - i) := by
      funext i; simp [Function.comp, Nat.add_sub_add_right]
    rw [hc]
    apply ih
    simpa using hf (M + 1) u (by omega) (by exact_mod_cast h)

theorem main_theorem_height_bound_transcendence : inequality_implies_bound := by
  intro hL Ω _ _ C v b e N M R w frame_derivative_formula heN hR hR'
  obtain ⟨R₁, rfl⟩ : ∃ R₁, R = (X - Polynomial.C b) * R₁ :=
    ⟨_, (mul_divByMonic_eq_iff_isRoot.2 hR).symm⟩
  have hR₁ : R₁.eval b ≠ 0 := by simpa [derivative_mul] using hR'
  set τ := C.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b with hτ
  have h_val_eq_shift : v.1 τ < 1 := by
    rw [frame_derivative_formula.2, ← exp_zero, exp_lt_exp]; have := frame_derivative_formula.1; omega
  have ht : v.1 C.t ≤ 1 := by
    have : C.t = τ + algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b := by simp [hτ]
    rw [this]; exact v.1.map_add_le h_val_eq_shift.le (valuation_ring_algebra_map_le_one v b)
  have hρ : aeval C.t ((X - Polynomial.C b) * R₁) = τ * aeval C.t R₁ := by simp [hτ]
  have hr : v.1 (aeval C.t R₁) = 1 := by
    obtain ⟨Q, hQ⟩ : ∃ Q, R₁ - Polynomial.C (R₁.eval b) = (X - Polynomial.C b) * Q :=
      ⟨_, (mul_divByMonic_eq_iff_isRoot.2 (by simp)).symm⟩
    have h1 : aeval C.t R₁ = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (R₁.eval b) + τ * aeval C.t Q := by
      have := congrArg (aeval C.t) hQ
      simp only [map_sub, map_mul, aeval_C, aeval_X] at this
      rw [← hτ] at this
      rw [← this]; ring
    rw [h1, v.1.map_add_eq_of_lt_left, v.2.2 _ hR₁]
    rw [v.2.2 _ hR₁, map_mul]
    calc v.1 τ * v.1 (aeval C.t Q) ≤ v.1 τ * 1 := by gcongr; exact valuation_aeval_bound_integrality_adjoin_valuation v ht Q
      _ < 1 := by rw [mul_one]; exact h_val_eq_shift
  have hdr : v.1 (C.d (aeval C.t R₁)) ≤ 1 := by
    rw [Derivation.map_aeval, C.d_t_eq_one, smul_eq_mul, mul_one]
    exact valuation_aeval_bound_integrality_adjoin_valuation v ht _
  unfold step_function_structure_matrix_step_filtration_foundations.map_complement_finset
  rw [hρ]
  constructor
  · intro hw
    obtain ⟨A, B, hAB⟩ := List.mem_iff_append.1 (List.mem_range.2 (show e - 1 < N by have := frame_derivative_formula.1; omega))
    rw [hAB, List.flatMap_append, List.flatMap_cons, List.foldl_append, List.foldl_append]
    refine (foldl_valuation_nonincreasing v _ _ (fun (p : ℕ × ℕ) _ u => chain_antitone hL C v frame_derivative_formula rfl hr hdr p.1 p.2 u) _).trans ?_
    apply iterative_valuation_descent v _ _ _ M _ ((foldl_valuation_nonincreasing v _ _ (fun (p : ℕ × ℕ) _ u => chain_antitone hL C v frame_derivative_formula rfl hr hdr p.1 p.2 u) _).trans hw)
    intro I u hI hu
    rw [show e - 1 + 1 = e by have := frame_derivative_formula.1; omega]
    rcases hu.lt_or_eq with hlt | heq
    · exact (chain_antitone hL C v frame_derivative_formula rfl hr hdr e I u).trans (valuation_strict_bound_step hlt)
    · exact valuation_strict_bound_step ((derivative_valuation_strict_decrease hL C v frame_derivative_formula rfl hr hdr I u heq).trans_eq heq)
  · intro hw
    apply foldl_valuation_preserved_at_one v _ _ _ w hw
    intro p hp u hu
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨a, -, i, hi, rfl⟩ := hp
    exact step_function_discretization_2 hL C v frame_derivative_formula rfl hr hdr _ _ (by simp; omega) u hu

end bounded_height_framework.height_bound_transcendence
