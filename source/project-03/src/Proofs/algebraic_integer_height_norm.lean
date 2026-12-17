module
public import Proofs.number_field_p_adic
public import Proofs.place_valuation_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.algebraic_integer_height_norm_bounds
open NumberField Module diophantine_approximation_height_bounds Height
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open bounded_height_framework.V.number_field_p_adic_transfer.place_valuation_height_bounds

variable {F : Type} [Field F] [NumberField F]

theorem place_bounded_by_exp_height (hH : height_function_axioms_number_field_p_adic_transfer_2) (v : InfinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ Real.exp (log_house x) := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, h0, -, -, -, -, z_sub_x_ne_zero, -⟩ := h x x
  exact (z_sub_x_ne_zero (log_house x) h0).mp le_rfl v

theorem height_nonneg_algebraic_integer_height_norm_bounds_2 (hH : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) : 0 ≤ log_house x := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, h0, -⟩ := h x x
  exact h0

theorem height_upper_bound_algebraic_integer_height_norm_bounds (hH : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L) : log_house x ≤ L := by
  obtain ⟨-, h'⟩ := hH F
  obtain ⟨-, -, -, -, -, -, -, -, z_sub_x_ne_zero, -⟩ := h' x x
  exact (z_sub_x_ne_zero L hL).mpr h

theorem log_norm_as_sum_of_places (hH : height_function_axioms_number_field_p_adic_transfer_2) {x : 𝓞 F} (hx : x ≠ 0) :
    negation_vector (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := h x x
  exact h7 hx

theorem norm_bounded_by_height_number_field_approximation_and_witt_vectors (hH : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) : negation_vector (Algebra.norm ℤ x) ≤ finrank ℚ F * log_house x := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, -, -, -, reduction_coordinate_height_dichotomy, -⟩ := h x x
  exact reduction_coordinate_height_dichotomy

theorem height_int_eq_abs (hH : height_function_axioms_number_field_p_adic_transfer_2) (n : ℤ) : log_house (n : 𝓞 F) = negation_vector n := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, -, -, -, -, -, -, h_sub_ne_zero⟩ := h 0 0
  exact h_sub_ne_zero n

theorem exp_log_approximation {v : InfinitePlace F} {u : F} (hu : u ≠ 0) {t δ : ℝ}
    (h : |Real.log (v u) - t| ≤ δ) : Real.exp (t - δ) ≤ v u ∧ v u ≤ Real.exp (t + δ) := by
  have hp : 0 < v u := InfinitePlace.pos_iff.mpr hu
  have h' := abs_le.mp h
  constructor
  · calc Real.exp (t - δ) ≤ Real.exp (Real.log (v u)) := Real.exp_le_exp.mpr (by linarith)
      _ = v u := Real.exp_log hp
  · calc v u = Real.exp (Real.log (v u)) := (Real.exp_log hp).symm
      _ ≤ Real.exp (t + δ) := Real.exp_le_exp.mpr (by linarith)

theorem log_ideal_norm_equals_log_algebraic_norm {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) = negation_vector (Algebra.norm ℤ x) := by
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hN : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [Ideal.absNorm_span_singleton] at hN ⊢
  have h0 : Algebra.norm ℤ x ≠ 0 := fun h => hN (by rw [h]; rfl)
  have hc : (((Algebra.norm ℤ x).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  unfold negation_vector
  rw [hc, max_eq_right h1]

theorem exists_small_ideal_with_multiplication (hH : height_function_axioms_number_field_p_adic_transfer_2) (hCD : denominator_clearing_for_generating_tuple) {ζ : Type} [Fintype ζ]
    (z : ζ → F) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
      ∀ n ∈ I, ∃ m : Option ζ → 𝓞 F, m none = n ∧ (∀ i, (m (some i) : F) = n * z i) ∧
        Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I = Ideal.absNorm (Ideal.span {n}) := by
  classical
  obtain ⟨D, y, hD0, h_d_bound, hy⟩ := hCD F ζ z
  set Do : 𝓞 F := ((D : ℤ) : 𝓞 F) with d_def_x
  have hDF : ((Do : 𝓞 F) : F) = (D : F) := by simp [d_def_x]
  have h_d_ne_zero_2 : (D : F) ≠ 0 := by exact_mod_cast hD0.ne'
  have do_nonzero : Do ≠ 0 := fun h => h_d_ne_zero_2 (by rw [← hDF, h]; simp)
  let c : Option ζ → 𝓞 F := fun o => Option.elim o Do y
  set 𝔠 := Ideal.span (Set.range c) with h_span_def
  have hle : Ideal.span {Do} ≤ 𝔠 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {Do} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI0 : I ≠ ⊥ := by rintro rfl; exact hs0 (by rw [hI, Ideal.mul_bot])
  have h_abs_norm_ne_zero : Ideal.absNorm 𝔠 ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; intro h; exact hs0 (by rw [hI, h, Ideal.bot_mul])
  have h_jacobian_nonneg : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h_jacobian_bound : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {Do}) := by
    rw [hI, map_mul]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h_abs_norm_ne_zero)
  refine ⟨I, hI0, ?_, ?_⟩
  · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
    have ring_equiv_mul_div_identity : negation_vector (D : ℤ) = Real.log D := by
      unfold negation_vector; rw [max_eq_right (by rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact hD1)]
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have h1 : Real.log (Ideal.absNorm I) ≤ Real.log (Ideal.absNorm (Ideal.span {Do})) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h_jacobian_nonneg) (by exact_mod_cast h_jacobian_bound)
    rw [log_ideal_norm_equals_log_algebraic_norm                   do_nonzero] at h1
    have h2 := norm_bounded_by_height_number_field_approximation_and_witt_vectors hH Do
    rw [d_def_x, height_int_eq_abs hH, ring_equiv_mul_div_identity] at h2
    have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc Real.log (Ideal.absNorm I) ≤ finrank ℚ F * Real.log D := h1.trans h2
      _ ≤ finrank ℚ F * (finrank ℚ F * ∑ i, ht (z i)) := mul_le_mul_of_nonneg_left h_d_bound moller_character_formula
      _ = (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := by ring
  · intro n hn
    have hmem : ∀ i, Do ∣ n * y i := fun i => by
      have : n * y i ∈ Ideal.span {Do} := by
        rw [hI, mul_comm]; exact Ideal.mul_mem_mul hn (Ideal.subset_span ⟨some i, rfl⟩)
      exact Ideal.mem_span_singleton.mp this
    choose e he using hmem
    let m : Option ζ → 𝓞 F := fun o => Option.elim o n e
    refine ⟨m, rfl, fun i => ?_, ?_⟩
    · have h1 : (n : F) * (y i : F) = (Do : F) * (e i : F) := by exact_mod_cast he i
      rw [(hy i).1, hDF] at h1
      apply mul_left_cancel₀ h_d_ne_zero_2
      change (D : F) * (e i : F) = (D : F) * ((n : F) * z i)
      rw [← h1]; ring
    · have h_deformation := ideal_span_product_equality Do n m c (fun o => by
        cases o with
        | none => exact mul_comm _ _
        | some i => exact (he i).symm)
      have h2 := congrArg Ideal.absNorm h_deformation
      rw [map_mul, map_mul, hI, map_mul] at h2
      rw [← h_span_def] at h2
      have h3 : Ideal.absNorm 𝔠 * (Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I) =
          Ideal.absNorm 𝔠 * Ideal.absNorm (Ideal.span {n}) := by
        rw [mul_comm (Ideal.absNorm 𝔠) (Ideal.absNorm (Ideal.span {n})), ← h2]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h_abs_norm_ne_zero) h3

theorem ideal_factorization_with_span_product {φ : Type} [Fintype φ] (L₀ : 𝓞 F) (L : φ → 𝓞 F) (h₀ : L₀ ≠ 0) :
    ∃ psi_alpha : Ideal (𝓞 F), psi_alpha ≠ ⊥ ∧
      Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) * Ideal.absNorm psi_alpha
        = Ideal.absNorm (Ideal.span {L₀}) ∧
      ∀ U ∈ psi_alpha, U ≠ 0 → ∃ (M : ℕ) (g : φ → 𝓞 F) (μ : 𝓞 F), 0 < M ∧
        M * Ideal.absNorm psi_alpha = Ideal.absNorm (Ideal.span {U}) ∧
        (M : 𝓞 F) * L₀ = U * (∑ f, g f * L f + μ * L₀) := by
  classical
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  set gg := Ideal.span (Set.range x) with hgg
  have hle : Ideal.span {L₀} ≤ gg :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨psi_alpha, h_u_le_pow13⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨psi_alpha, fun h => hs0 (by rw [h_u_le_pow13, h, Ideal.mul_bot]), by rw [h_u_le_pow13, map_mul], fun U hU h_bound_42 => ?_⟩
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hU)
  have span_ne_bot : Ideal.span {U} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_mm_ne_bot : mm ≠ ⊥ := fun h => span_ne_bot (by rw [hmm, h, Ideal.mul_bot])
  have h_lc_bound : ((Ideal.absNorm mm : ℕ) : 𝓞 F) ∈ mm := Ideal.absNorm_mem mm
  have hmem : ((Ideal.absNorm mm : ℕ) : 𝓞 F) * L₀ ∈ Ideal.span {U} * gg := by
    have : Ideal.span {U} * gg = mm * Ideal.span {L₀} := by rw [hmm, h_u_le_pow13]; ring
    rw [this]; exact Ideal.mul_mem_mul h_lc_bound (Ideal.mem_span_singleton_self L₀)
  obtain ⟨off_diagonal_block, z_decomposition, h_mem_span_witness⟩ := Ideal.mem_span_singleton_mul.mp hmem
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 F)).mp z_decomposition
  refine ⟨Ideal.absNorm mm, fun f => cc (some f), cc none,
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]), by rw [hmm, map_mul, mul_comm], ?_⟩
  rw [← h_mem_span_witness, ← hcc, Fintype.sum_option]
  simp only [hx, Option.elim, smul_eq_mul]
  ring

end bounded_height_framework.V.number_field_p_adic_transfer.algebraic_integer_height_norm_bounds
