module
public import Proofs.theta_deformation_limit

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.theta_deformation_limit

open Matrix Complex MvPolynomial Filter Topology

def twisted_lattice_sum {g : ℕ} (L : ℕ) (a : (upper_triangle_indices g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : upper_triangle_indices g → ℤ) : ℂ :=
  a T * exp (2 * Real.pi * I * (∑ p : upper_triangle_indices g, (T p : ℂ) * τ p.1.1 p.1.2) / L)

theorem diagonal_entries_nonneg {g : ℕ} {T : upper_triangle_indices g → ℤ}
    (hT : psd_quadratic_form T) (i : Fin g) : 0 ≤ T ⟨(i, i), le_rfl⟩ := by
  have h := hT (Pi.single i 1)
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩] at h
  · simpa using h
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem diagonal_sum_extraction {g : ℕ} (T : upper_triangle_indices g → ℤ) (i : Fin g) :
    ∑ q : upper_triangle_indices g, (T q : ℝ) * ((Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.2) = T ⟨(i, i), le_rfl⟩ := by
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
  · simp
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem offdiag_symmetric_sum {g : ℕ} (T : upper_triangle_indices g → ℤ) (p : upper_triangle_indices g)
    (hp : p.1.1 ≠ p.1.2) :
    ∑ q : upper_triangle_indices g, (T q : ℝ) * ((Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.2 + (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.2) = T p := by
  rw [Finset.sum_eq_single p]
  · simp [Ne.symm hp]
  · intro q _ hq
    have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hq (Subtype.ext (Prod.ext a b))
    have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun ⟨a, b⟩ =>
      hp (le_antisymm p.2 (by rw [← a, ← b]; exact q.2))
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  · simp

theorem linear_nonneg_implies_zero_slope {b : ℤ} {d : ℝ} (h : ∀ s : ℝ, 0 ≤ s * b + d) :
    b = 0 := by
  by_contra hb
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    exact_mod_cast this
  nlinarith [h 0, h (-(d + 1) * b)]

theorem zero_diagonal_propagation {g : ℕ} {T : upper_triangle_indices g → ℤ} (hT : psd_quadratic_form T)
    {j : Fin g} (hj : T ⟨(j, j), le_rfl⟩ = 0) (p : upper_triangle_indices g) (hp : p.1.1 = j ∨ p.1.2 = j) :
    T p = 0 := by
  rcases eq_or_ne p.1.1 p.1.2 with hpp | hpp
  · have : p = ⟨(j, j), le_rfl⟩ := by
      apply Subtype.ext
      rcases hp with h | h
      · exact Prod.ext h (hpp ▸ h)
      · exact Prod.ext (hpp.trans h) h
    rw [this]; exact hj
  · set u : Fin g → ℝ := Pi.single p.1.1 1
    set v : Fin g → ℝ := Pi.single p.1.2 1
    have exp_nilpotent_intertiner : ∀ α β : ℝ, ∑ q : upper_triangle_indices g, (T q : ℝ) * (α • u + β • v) q.1.1 *
        (α • u + β • v) q.1.2 = α ^ 2 * T ⟨(p.1.1, p.1.1), le_rfl⟩ + α * β * T p +
          β ^ 2 * T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
      intro α β
      rw [← diagonal_sum_extraction T p.1.1, ← offdiag_symmetric_sum T p hpp, ← diagonal_sum_extraction T p.1.2,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
      ring
    rcases hp with h | h
    · have h0 : (⟨(p.1.1, p.1.1), le_rfl⟩ : upper_triangle_indices g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine linear_nonneg_implies_zero_slope (d := T ⟨(p.1.2, p.1.2), le_rfl⟩) fun s => ?_
      have := hT (s • u + (1 : ℝ) • v)
      rw [exp_nilpotent_intertiner, h0, hj] at this
      simpa using this
    · have h0 : (⟨(p.1.2, p.1.2), le_rfl⟩ : upper_triangle_indices g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine linear_nonneg_implies_zero_slope (d := T ⟨(p.1.1, p.1.1), le_rfl⟩) fun s => ?_
      have := hT ((1 : ℝ) • u + s • v)
      rw [exp_nilpotent_intertiner, h0, hj] at this
      simp at this
      linarith

theorem twisted_sum_shift_formula {g : ℕ} (L : ℕ) (a : (upper_triangle_indices g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : upper_triangle_indices g → ℤ) (j : Fin g) (y : ℝ) :
    twisted_lattice_sum L a (matrix_add_imaginary_diagonal τ j y) T =
      (Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ) *
        twisted_lattice_sum L a τ T := by
  have hsum : ∑ p : upper_triangle_indices g, (T p : ℂ) * matrix_add_imaginary_diagonal τ j y p.1.1 p.1.2 =
      ∑ p : upper_triangle_indices g, (T p : ℂ) * τ p.1.1 p.1.2 +
        (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I) := by
    simp only [matrix_add_imaginary_diagonal, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨(j, j), le_rfl⟩]
    · simp
    · intro q _ hq
      have hq' : ¬ (j = q.1.1 ∧ j = q.1.2) := fun ⟨h1, h2⟩ =>
        hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hq']
    · simp
  unfold twisted_lattice_sum
  rw [hsum]
  have he : 2 * Real.pi * I * (∑ p : upper_triangle_indices g, (T p : ℂ) * τ p.1.1 p.1.2 +
      (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I)) / L =
      2 * Real.pi * I * (∑ p : upper_triangle_indices g, (T p : ℂ) * τ p.1.1 p.1.2) / L +
        ((-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem twisted_sum_limit_diagonal_vanishing {g L : ℕ} (hL : 0 < L) {a : (upper_triangle_indices g → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → psd_quadratic_form T) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ τ, symmetric_positive_definite_complex_matrix τ → HasSum (twisted_lattice_sum L a τ) (F τ)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (j : Fin g) :
    Tendsto (fun y : ℝ => F (matrix_add_imaginary_diagonal τ j y)) atTop
      (𝓝 (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then twisted_lattice_sum L a τ T else 0)) := by
  have h_summable_norm : Summable fun T => ‖twisted_lattice_sum L a τ T‖ :=
    summable_norm_iff.mpr (hF τ hτ).summable
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun y T => twisted_lattice_sum L a (matrix_add_imaginary_diagonal τ j y) T)
    (g := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then twisted_lattice_sum L a τ T else 0) h_summable_norm ?_ ?_
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact (hF _ (preserves_property_under_deformation hτ j hy)).tsum_eq
  · intro T
    by_cases ha0 : a T = 0
    · simp [twisted_lattice_sum, ha0]
    · have hd := diagonal_entries_nonneg (ha T ha0) j
      simp only [twisted_sum_shift_formula]
      split_ifs with h0
      · simp [h0]
      · have hpos : (0 : ℝ) < T ⟨(j, j), le_rfl⟩ := by exact_mod_cast lt_of_le_of_ne hd (Ne.symm h0)
        have hk : 0 < 2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) / L := by positivity
        have h_linear_map : Tendsto (fun y : ℝ => -(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L)
            atTop atBot := by
          refine (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop hk)).congr
            fun y => ?_
          simp only [Function.comp_apply, id]
          ring
        have exp_nilpotent_intertiner := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp h_linear_map)
        simpa using exp_nilpotent_intertiner.mul_const (twisted_lattice_sum L a τ T)
  · filter_upwards [eventually_ge_atTop 0] with y hy T
    rw [twisted_sum_shift_formula, norm_mul]
    by_cases ha0 : a T = 0
    · simp [twisted_lattice_sum, ha0]
    · have hd : (0 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by
        exact_mod_cast diagonal_entries_nonneg (ha T ha0) j
      have h1 : ‖(Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hd) hy)) hL'.le
      exact mul_le_of_le_one_left (norm_nonneg _) h1



def embed_matrix_with_imag_row {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun a b => (finSuccEquiv' j a).elim ((finSuccEquiv' j b).elim I fun _ => 0)
    fun i => (finSuccEquiv' j b).elim 0 fun k => τ' i k

theorem embed_preserves_condition {g : ℕ} (j : Fin (g + 1)) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : symmetric_positive_definite_complex_matrix τ') : symmetric_positive_definite_complex_matrix (embed_matrix_with_imag_row j τ') := by
  classical
  have j_eq_j_prime : embed_matrix_with_imag_row j τ' j j = I := by simp [embed_matrix_with_imag_row, finSuccEquiv'_at]
  have hjk : ∀ k, embed_matrix_with_imag_row j τ' j (j.succAbove k) = 0 := by
    intro k; simp [embed_matrix_with_imag_row, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hkj : ∀ k, embed_matrix_with_imag_row j τ' (j.succAbove k) j = 0 := by
    intro k; simp [embed_matrix_with_imag_row, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hik : ∀ i k, embed_matrix_with_imag_row j τ' (j.succAbove i) (j.succAbove k) = τ' i k := by
    intro i k; simp [embed_matrix_with_imag_row, finSuccEquiv'_succAbove]
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    induction a using Fin.succAboveCases j with
    | x =>
      induction b using Fin.succAboveCases j with
      | x => rfl
      | p k => rw [hjk, hkj]
    | p i =>
      induction b using Fin.succAboveCases j with
      | x => rw [hjk, hkj]
      | p k => rw [hik, hik, hτ'.1.apply]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun a b => ?_
      simp only [Matrix.map_apply, star_trivial]
      induction a using Fin.succAboveCases j with
      | x =>
        induction b using Fin.succAboveCases j with
        | x => rfl
        | p k => rw [hjk, hkj]
      | p i =>
        induction b using Fin.succAboveCases j with
        | x => rw [hjk, hkj]
        | p k => rw [hik, hik, hτ'.1.apply]
    · have hq : star x ⬝ᵥ ((embed_matrix_with_imag_row j τ').map Complex.im *ᵥ x) =
          x j * x j + star (x ∘ j.succAbove) ⬝ᵥ
            ((τ'.map Complex.im) *ᵥ (x ∘ j.succAbove)) := by
        simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Function.comp_apply,
          Fin.sum_univ_succAbove _ j, j_eq_j_prime, hjk, hkj, hik]
        simp
      rw [hq]
      by_cases hx' : x ∘ j.succAbove = 0
      · have hxj : x j ≠ 0 := by
          intro h0
          apply hx
          funext a
          induction a using Fin.succAboveCases j with
          | x => exact h0
          | p i => exact congrFun hx' i
        rw [hx']
        simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
        exact mul_self_pos.mpr hxj
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hτ'.2.dotProduct_mulVec_pos hx')

theorem extract_recovers_embedded {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    submatrix_deletion j (embed_matrix_with_imag_row j τ') = τ' := by
  ext i k
  simp [submatrix_deletion, embed_matrix_with_imag_row, finSuccEquiv'_succAbove]

def lift_index_map {g : ℕ} (j : Fin (g + 1)) (T : upper_triangle_indices g → ℤ) :
    upper_triangle_indices (g + 1) → ℤ :=
  fun p => (finSuccEquiv' j p.1.1).elim 0 fun i => (finSuccEquiv' j p.1.2).elim 0 fun k =>
    if h : i ≤ k then T ⟨(i, k), h⟩ else 0

def insert_pair_at_index {g : ℕ} (j : Fin (g + 1)) (q : upper_triangle_indices g) : upper_triangle_indices (g + 1) :=
  ⟨(j.succAbove q.1.1, j.succAbove q.1.2), Fin.succAbove_le_succAbove_iff.2 q.2⟩

theorem insert_pair_at_index_injective {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (insert_pair_at_index (g := g) j) := by
  intro q q' h
  have h1 := congrArg (fun p : upper_triangle_indices (g + 1) => p.1.1) h
  have h2 := congrArg (fun p : upper_triangle_indices (g + 1) => p.1.2) h
  simp only [insert_pair_at_index] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective h1)
    (Fin.succAbove_right_injective h2))

theorem not_in_range_implies_component_eq_j {g : ℕ} (j : Fin (g + 1))
    {p : upper_triangle_indices (g + 1)} (hp : p ∉ Set.range (insert_pair_at_index j)) : p.1.1 = j ∨ p.1.2 = j := by
  by_cases h1 : p.1.1 = j
  · exact Or.inl h1
  by_cases h2 : p.1.2 = j
  · exact Or.inr h2
  exfalso
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2
  have hik : i ≤ k := Fin.succAbove_le_succAbove_iff.1 (by rw [hi, hk]; exact p.2)
  exact hp ⟨⟨(i, k), hik⟩, Subtype.ext (Prod.ext hi hk)⟩

theorem extend_T_on_inserted_pair {g : ℕ} (j : Fin (g + 1)) (T : upper_triangle_indices g → ℤ)
    (q : upper_triangle_indices g) : lift_index_map j T (insert_pair_at_index j q) = T q := by
  simp only [lift_index_map, insert_pair_at_index, finSuccEquiv'_succAbove, Option.elim_some]
  split_ifs with h
  · rfl
  · exact absurd q.2 h

theorem extend_T_vanishes_outside_range {g : ℕ} (j : Fin (g + 1))
    (T : upper_triangle_indices g → ℤ) {p : upper_triangle_indices (g + 1)} (hp : p ∉ Set.range (insert_pair_at_index j)) :
    lift_index_map j T p = 0 := by
  rcases not_in_range_implies_component_eq_j j hp with h | h
  · simp only [lift_index_map, h, finSuccEquiv'_at, Option.elim_none]
  · simp only [lift_index_map, h, finSuccEquiv'_at, Option.elim_none]
    cases finSuccEquiv' j p.1.1 <;> rfl

theorem sum_reduction_via_extension {g : ℕ} {R : Type*} [CommRing R] (j : Fin (g + 1))
    (T : upper_triangle_indices g → ℤ) (φ : Fin (g + 1) → Fin (g + 1) → R) :
    ∑ p : upper_triangle_indices (g + 1), (lift_index_map j T p : R) * φ p.1.1 p.1.2 =
      ∑ q : upper_triangle_indices g, (T q : R) * φ (j.succAbove q.1.1) (j.succAbove q.1.2) := by
  symm
  refine Fintype.sum_of_injective (insert_pair_at_index j) (insert_pair_at_index_injective j) _ _ ?_ ?_
  · intro p hp
    simp [extend_T_vanishes_outside_range j T hp]
  · intro q
    rw [extend_T_on_inserted_pair]
    rfl

theorem extend_T_injective {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (lift_index_map (g := g) j) := by
  intro T T' h
  funext q
  rw [← extend_T_on_inserted_pair j T q, ← extend_T_on_inserted_pair j T' q, h]

theorem dimension_reduction_has_sum {g L : ℕ} {t : ℝ} {a : (upper_triangle_indices (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → psd_quadratic_form T ∧ t ≤ diagonal_sum_gaussian_theta_transformations_2 T)
    {F : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ}
    (hF : ∀ τ, symmetric_positive_definite_complex_matrix τ → HasSum (twisted_lattice_sum L a τ) (F τ)) (j : Fin (g + 1))
    {F' : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF' : ∀ τ, symmetric_positive_definite_complex_matrix τ →
      (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then twisted_lattice_sum L a τ T else 0) = F' (submatrix_deletion j τ)) :
    fourier_expansion_property g L t F' := by
  have j_eq_j_prime : ∀ T' : upper_triangle_indices g → ℤ, lift_index_map j T' ⟨(j, j), le_rfl⟩ = 0 := by
    intro T'
    simp only [lift_index_map, finSuccEquiv'_at, Option.elim_none]
  refine ⟨fun T' => a (lift_index_map j T'), fun T' hT' => ?_, fun τ' hτ' => ?_⟩
  · obtain ⟨quadratic_form_nonneg_2, pred_trace⟩ := ha _ hT'
    refine ⟨fun x' => ?_, ?_⟩
    · have key := sum_reduction_via_extension (R := ℝ) j T'
        (fun a b => (finSuccEquiv' j a).elim 0 x' * (finSuccEquiv' j b).elim 0 x')
      have h0 := quadratic_form_nonneg_2 (fun b => (finSuccEquiv' j b).elim 0 x')
      simp only [finSuccEquiv'_succAbove, Option.elim_some] at key
      simp only [mul_assoc] at h0 ⊢
      rw [key] at h0
      exact h0
    · have htrace : diagonal_sum_gaussian_theta_transformations_2 (lift_index_map j T') = diagonal_sum_gaussian_theta_transformations_2 T' := by
        unfold diagonal_sum_gaussian_theta_transformations_2
        rw [Fin.sum_univ_succAbove _ j, j_eq_j_prime, zero_add]
        exact Finset.sum_congr rfl fun i _ => extend_T_on_inserted_pair j T' ⟨(i, i), le_rfl⟩
      rw [← htrace]
      exact pred_trace
  · set τ := embed_matrix_with_imag_row j τ' with tau_def_proof
    have hτ : symmetric_positive_definite_complex_matrix τ := embed_preserves_condition j hτ'
    have hm : ∀ i k, τ (j.succAbove i) (j.succAbove k) = τ' i k := fun i k =>
      congrFun (congrFun (extract_recovers_embedded j τ') i) k
    have e := hF' τ hτ
    rw [tau_def_proof, extract_recovers_embedded] at e
    have hs : Summable (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then twisted_lattice_sum L a τ T else 0) := by
      have := (hF τ hτ).summable.indicator {T | T ⟨(j, j), le_rfl⟩ = 0}
      convert this using 1
      funext T
      simp [Set.indicator_apply]
    have hsum : HasSum (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then twisted_lattice_sum L a τ T else 0)
        (F' τ') := by
      rw [← e]
      exact hs.hasSum
    have hoff : ∀ T ∉ Set.range (lift_index_map j),
        (if T ⟨(j, j), le_rfl⟩ = 0 then twisted_lattice_sum L a τ T else 0) = 0 := by
      intro T hT
      split_ifs with h
      · by_cases ha0 : a T = 0
        · simp [twisted_lattice_sum, ha0]
        · exfalso
          apply hT
          refine ⟨T ∘ insert_pair_at_index j, ?_⟩
          funext p
          by_cases hp : p ∈ Set.range (insert_pair_at_index j)
          · obtain ⟨q, rfl⟩ := hp
            rw [extend_T_on_inserted_pair]
            rfl
          · rw [extend_T_vanishes_outside_range j _ hp]
            exact (zero_diagonal_propagation (ha T ha0).1 h p
              (not_in_range_implies_component_eq_j j hp)).symm
      · rfl
    have := ((extend_T_injective j).hasSum_iff hoff).2 hsum
    convert this using 1
    funext T'
    simp only [Function.comp_apply, j_eq_j_prime, ↓reduceIte, twisted_lattice_sum]
    congr 4
    rw [sum_reduction_via_extension (R := ℂ) j T' (fun a b => τ a b)]
    simp only [hm]

def specialize_polynomial_at_index {g M : ℕ} (j : Fin (g + 1))
    (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M) (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    MvPolynomial (derivation_rank_kernel_structure g M) ℂ :=
  aeval (Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (restrict_tuple_by_succ_above j (σ c))
    else 0) fun _ => 0) G

def split_pair_equiv {g M : ℕ} (j : Fin (g + 1)) :
    derivation_rank_kernel_structure (g + 1) M ≃ (Fin M × Fin M) × derivation_rank_kernel_structure g M where
  toFun d := ((d.1 j, d.2 j), restrict_tuple_by_succ_above j d)
  invFun q := (Fin.insertNth j q.1.1 q.2.1, Fin.insertNth j q.1.2 q.2.2)
  left_inv d := by
    obtain ⟨a, b⟩ := d
    ext i <;> induction i using Fin.succAboveCases j <;> simp [restrict_tuple_by_succ_above]
  right_inv q := by
    obtain ⟨⟨x, y⟩, a, b⟩ := q
    simp [restrict_tuple_by_succ_above, Function.comp_def]

def lift_equiv_via_split {g M : ℕ} (j : Fin (g + 1)) (σ' : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) :
    derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M :=
  ((split_pair_equiv j).trans (Equiv.prodShear (Equiv.refl _)
    fun p => if (p.1 : ℕ) = 0 then σ' else Equiv.refl _)).trans (split_pair_equiv j).symm

theorem lift_equiv_fixes_index {g M : ℕ} (j : Fin (g + 1))
    (σ' : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (d : derivation_rank_kernel_structure (g + 1) M) :
    (lift_equiv_via_split j σ' d).1 j = d.1 j ∧
      ((d.1 j : ℕ) = 0 → restrict_tuple_by_succ_above j (lift_equiv_via_split j σ' d) = σ' (restrict_tuple_by_succ_above j d)) := by
  have h : split_pair_equiv j (lift_equiv_via_split j σ' d) =
      ((d.1 j, d.2 j), if (d.1 j : ℕ) = 0 then σ' (restrict_tuple_by_succ_above j d) else restrict_tuple_by_succ_above j d) := by
    simp only [lift_equiv_via_split, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [split_pair_equiv, Equiv.coe_fn_mk, Equiv.prodShear_apply, Equiv.coe_refl, id]
    split_ifs <;> rfl
  refine ⟨congrArg (fun q => q.1.1) h, fun hd => ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [hd, split_pair_equiv] using h2

theorem specialized_polynomial_homogeneous {g M k : ℕ} (j : Fin (g + 1))
    (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M) (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ)
    {G : MvPolynomial (derivation_rank_kernel_structure (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (multiplicity_on_sum_type (g + 1) M) k) :
    (specialize_polynomial_at_index j σ ζ G).IsHomogeneous k := by
  classical
  set s : derivation_rank_kernel_structure (g + 1) M ⊕ Frame (g + 1) M → MvPolynomial (derivation_rank_kernel_structure g M) ℂ :=
    Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (restrict_tuple_by_succ_above j (σ c)) else 0)
      fun _ => 0 with hs
  have integrality_under_hasse_derivative_property : ∀ v, (s v).IsHomogeneous (multiplicity_on_sum_type (g + 1) M v) := by
    rintro (c | f)
    · simp only [hs, Sum.elim_inl, multiplicity_on_sum_type]
      split_ifs
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
  unfold specialize_polynomial_at_index
  rw [← hs, G.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw := hG (mem_support_iff.mp hd)
  have H_product_rule : (d.prod fun v e => s v ^ e).IsHomogeneous
      (d.sum fun v e => e * multiplicity_on_sum_type (g + 1) M v) := by
    unfold Finsupp.prod Finsupp.sum
    refine IsHomogeneous.prod _ _ _ fun v _ => ?_
    simpa [mul_comm] using (integrality_under_hasse_derivative_property v).pow (d v)
  have hk : (d.sum fun v e => e * multiplicity_on_sum_type (g + 1) M v) = k := by
    rw [← hw, Finsupp.weight_apply]
    simp [smul_eq_mul]
  rw [hk] at H_product_rule
  simpa [algebraMap_eq] using H_product_rule.C_mul (G.coeff d)

theorem eval_specialized_polynomial {g M : ℕ} (j : Fin (g + 1))
    (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M) (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ)
    (G : MvPolynomial (derivation_rank_kernel_structure (g + 1) M ⊕ Frame (g + 1) M) ℂ)
    (x : derivation_rank_kernel_structure g M → ℂ) :
    eval x (specialize_polynomial_at_index j σ ζ G) = aeval (Sum.elim (fun c => ζ c *
      if ((σ c).1 j : ℕ) = 0 then x (restrict_tuple_by_succ_above j (σ c)) else 0) fun _ => 0) G := by
  unfold specialize_polynomial_at_index
  change aeval x (aeval _ G) = _
  rw [comp_aeval_apply]
  refine congrArg (fun s => aeval s G) (funext fun v => ?_)
  rcases v with c | f
  · simp only [Sum.elim_inl]
    split_ifs <;> simp
  · simp

theorem reparametrize_specialized_polynomial {g M : ℕ} (j : Fin (g + 1))
    (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M) (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) (σ' : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ζ' : derivation_rank_kernel_structure g M → ℂ) (hζ' : ∀ c, ζ' c ^ (8 * M ^ 2) = 1)
    (G : MvPolynomial (derivation_rank_kernel_structure (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    ∃ (σ₁ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M)
      (ζ₁ : derivation_rank_kernel_structure (g + 1) M → ℂ), (∀ c, ζ₁ c ^ (8 * M ^ 2) = 1) ∧
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, aeval (evaluation_map_reduced j σ₁ ζ₁ τ') G =
        eval (fun c => ζ' c * theta_series_zero_linear_term M τ' (σ' c)) (specialize_polynomial_at_index j σ ζ G) := by
  refine ⟨σ.trans (lift_equiv_via_split j σ'), fun c => ζ c *
    if ((σ c).1 j : ℕ) = 0 then ζ' (restrict_tuple_by_succ_above j (σ c)) else 1, fun c => ?_, fun τ' => ?_⟩
  · rw [mul_pow, hζ]
    split_ifs
    · rw [hζ', one_mul]
    · rw [one_pow, one_mul]
  · rw [eval_specialized_polynomial]
    refine congrArg (fun s => aeval s G) (funext fun v => ?_)
    rcases v with c | f
    · obtain ⟨h1, h2⟩ := lift_equiv_fixes_index j σ' (σ c)
      simp only [evaluation_map_reduced, Sum.elim_inl, Equiv.trans_apply, h1]
      split_ifs with hc
      · rw [h2 hc]
        ring
      · ring
    · simp [evaluation_map_reduced]

end bounded_height_framework_2.gaussian_theta_transformations.theta_deformation_limit
