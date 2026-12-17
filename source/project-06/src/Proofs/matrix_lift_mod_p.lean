module

public import Proofs.matrix_congruence_condition
public import Proofs.pigeonhole_determinant_count
public import Proofs.commuting_matrix_combination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped UpperHalfPlane

namespace sl2z_matrix_congruence

private theorem matrix_not_scalar_mod_p {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (hdisc : A.trace ^ 2 < 4 * l) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro h
  have e : ∀ i j, ((A i j : ℤ) : ZMod p) = (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) i j :=
    fun i j => by rw [← h, Matrix.map_apply]
  have block_matrix_product_first_entry := e 0 0
  have h_upper_unipotent_apply := e 0 1
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := e 1 0
  have h_block_one := e 1 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero] at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h_upper_unipotent_apply
  obtain ⟨u', hu'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).mp
    (by push_cast; rw [block_matrix_product_first_entry, h_block_one, sub_self])
  rw [Matrix.det_fin_two] at hA
  rw [Matrix.trace_fin_two] at hdisc
  have v_le_bound_expr : 4 * (l : ℤ) - (A 0 0 + A 1 1) ^ 2 = (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by
    rw [← hA]
    linear_combination (-(A 0 0 - A 1 1) - p * w) * hw - 4 * A 1 0 * hu - 4 * p * u * hu'
  have hl' : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hl
  have hpos : 0 < (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by rw [← v_le_bound_expr]; linarith
  have hp2 : 0 < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  have hm : 1 ≤ -(w ^ 2) - 4 * u * u' := by
    have := pos_of_mul_pos_right hpos hp2.le
    omega
  nlinarith [sq_nonneg (A 0 0 + A 1 1)]

theorem lift_mod_p_intertwiner {p : ℕ} (hp : p.Prime) {l : ℕ}
    (ring_equiv_mul_div_identity : 16 * l ^ 2 < 3 * p) {A₁ A₂ Y : Matrix (Fin 2) (Fin 2) ℤ} (hA₁ : A₁.det = l)
    (hdisc : A₁.trace ^ 2 < 4 * l) {τ₁ τ₂ : ℍ} (hτ : perm_preserves_agreement_sets A₁ τ₁ τ₁) (hY : perm_preserves_agreement_sets Y τ₁ τ₂)
    (det_is_unit : 3 * Y.det ≤ 4 * l)
    (y_in_z_set : Y * A₁ = A₂ * Y) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_psi_eq_phi : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, perm_preserves_agreement_sets X₀ τ₁ τ₂ ∧
      (∃ c : ZMod p, c ≠ 0 ∧ X₀.map ((↑) : ℤ → ZMod p) = c • ψ) ∧
      3 * X₀.det ≤ 16 * l ^ 2 * p := by
  classical
  have := Fact.mk hp
  have hl : (1 : ℤ) ≤ l := by
    have : (0 : ℤ) < 4 * l := lt_of_le_of_lt (sq_nonneg _) hdisc
    omega
  have h_four_l_lt_p_sq : (16 * (l : ℤ) ^ 2) < 3 * p := by exact_mod_cast ring_equiv_mul_div_identity
  have h_dot_product_pos : 0 < Y.det := hY.1
  have h_height_lower : Y.det < p := by nlinarith
  have hmul : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ,
      (M * N).map ((↑) : ℤ → ZMod p) = M.map (↑) * N.map (↑) := fun M N => by
    simpa using Matrix.map_mul (L := M) (M := N) (f := Int.castRingHom (ZMod p))
  have det_bound_divisibility : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      (M.map ((↑) : ℤ → ZMod p)).det = ((M.det : ℤ) : ZMod p) := fun M => by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have log_4_le_3 : 4 * l < p ^ 2 := by
    have h1 : 1 ≤ l := by exact_mod_cast hl
    have reduction_coordinate_height_dichotomy : 6 ≤ p := by nlinarith
    nlinarith
  have hs : ∀ s : ZMod p, A₁.map ((↑) : ℤ → ZMod p) ≠ s • 1 :=
    matrix_not_scalar_mod_p hp log_4_le_3 hA₁ hdisc
  set field_bound_b_exponential := Y.map ((↑) : ℤ → ZMod p) with h_kappa_prop
  set linear_map_preserves_structures := A₁.map ((↑) : ℤ → ZMod p) with h_map_def
  set lattice_summable_cubes := A₂.map ((↑) : ℤ → ZMod p) with h_lattice_summable
  have h_det_is_unit : IsUnit field_bound_b_exponential.det := by
    rw [isUnit_iff_ne_zero, h_kappa_prop, det_bound_divisibility]
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    have := Int.le_of_dvd h_dot_product_pos hd
    omega
  have h_field_bound_eq : field_bound_b_exponential * linear_map_preserves_structures = lattice_summable_cubes * field_bound_b_exponential := by rw [h_kappa_prop, h_map_def, h_lattice_summable, ← hmul, ← hmul, y_in_z_set]
  obtain ⟨N, hN⟩ : ∃ N, N = field_bound_b_exponential⁻¹ * ψ := ⟨_, rfl⟩
  have trace_zero_2 : field_bound_b_exponential * N = ψ := by
    rw [hN, ← mul_assoc, Matrix.mul_nonsing_inv _ h_det_is_unit, one_mul]
  have hcomm : Commute N linear_map_preserves_structures := by
    have e : field_bound_b_exponential * (N * linear_map_preserves_structures) = field_bound_b_exponential * (linear_map_preserves_structures * N) := by
      calc field_bound_b_exponential * (N * linear_map_preserves_structures) = (field_bound_b_exponential * N) * linear_map_preserves_structures := (mul_assoc _ _ _).symm
        _ = lattice_summable_cubes * (field_bound_b_exponential * N) := by rw [trace_zero_2, h_psi_eq_phi]
        _ = (lattice_summable_cubes * field_bound_b_exponential) * N := (mul_assoc _ _ _).symm
        _ = (field_bound_b_exponential * linear_map_preserves_structures) * N := by rw [h_field_bound_eq]
        _ = field_bound_b_exponential * (linear_map_preserves_structures * N) := mul_assoc _ _ _
    have e' := congrArg (field_bound_b_exponential⁻¹ * ·) e
    simp only [← mul_assoc, Matrix.nonsing_inv_mul _ h_det_is_unit, one_mul] at e'
    exact e'
  obtain ⟨a₀, b₀, hab⟩ := Matrix.commuting_2x2_matrix_linear_combination hs hcomm
  have kernel_nonzero : ¬(a₀ = 0 ∧ b₀ = 0) := by
    rintro ⟨h0, h1⟩
    apply hψ
    rw [← trace_zero_2, hab, h0, h1]
    simp
  set v : Fin 2 → ℤ := ![(a₀.val : ℤ), (b₀.val : ℤ)] with h_composed_bound
  have hcast : ∀ c : ZMod p, (((c.val : ℤ)) : ZMod p) = c := fun c => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have boolean_component_weight : ¬((p : ℤ) ∣ v 0 ∧ (p : ℤ) ∣ v 1) := by
    rintro ⟨h0, h1⟩
    apply kernel_nonzero
    have e0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0
    have e1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
    simp only [h_composed_bound, Matrix.cons_val_zero, Matrix.cons_val_one, hcast] at e0 e1
    exact ⟨e0, e1⟩
  set s := Nat.sqrt p with h_s_def
  have homogeneous_submodule_as_span : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have pfaffian_as_determinant_of_submatrix : s * s ≤ p := Nat.sqrt_le p
  have hslt : s < p := Nat.sqrt_lt_self hp.one_lt
  have h_factorization_9 := Int.pigeonhole_count_nonzero hp v (fun _ => s)
  obtain ⟨x, hx⟩ : (Finset.filter (fun x : Fin 2 → ℤ => x ≠ 0 ∧ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0)
      (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(s : ℤ)) s)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    simp only [h0, zero_add, mul_one] at h_factorization_9
    omega
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  obtain ⟨height_product_bound_height_invariance_and_dependence, hx0, hxv⟩ := hx
  obtain ⟨k, hk⟩ := (Int.int_mod_linear_equiv_determinant hp boolean_component_weight x).mpr hxv
  have h_k_lt_z : ∀ i, (x i : ZMod p) = (k : ZMod p) * ((v i : ℤ) : ZMod p) := fun i => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hk i)
    push_cast at this
    exact sub_eq_zero.mp this
  have transition_matrix_existence : (x 0 : ZMod p) = (k : ZMod p) * a₀ := by
    rw [h_k_lt_z 0]; simp [h_composed_bound]
  have from_membership : (x 1 : ZMod p) = (k : ZMod p) * b₀ := by
    rw [h_k_lt_z 1]; simp [h_composed_bound]
  have habs : ∀ i, |x i| ≤ s := fun i => abs_le.mpr (Finset.mem_Icc.mp (height_product_bound_height_invariance_and_dependence i))
  have k_ne_m : (k : ZMod p) ≠ 0 := by
    intro h0
    apply hx0
    ext i
    have hi : (x i : ZMod p) = 0 := by rw [h_k_lt_z i, h0, zero_mul]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
    exact Int.eq_zero_of_abs_lt_dvd hd (lt_of_le_of_lt (habs i) (by exact_mod_cast hslt))
  set a := x 0 with a_norm_sq
  set b := x 1 with b_def_2
  have hsq : ∀ i, x i ^ 2 ≤ p := fun i => by
    have h1 := abs_le.mp (habs i)
    have h2 : ((s * s : ℕ) : ℤ) ≤ p := by exact_mod_cast pfaffian_as_determinant_of_submatrix
    push_cast at h2
    nlinarith [h1.1, h1.2]
  have main_implication_one_holds_number_theoretic_transfer : a ^ 2 ≤ p := hsq 0
  have hb2 : b ^ 2 ≤ p := hsq 1
  have h_mul_eq_one : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  set M : Matrix (Fin 2) (Fin 2) ℤ := a • 1 + b • A₁ with hM
  set t := A₁.trace with ht
  have norm_sum_eq_m : ∀ i j, M i j = (if i = j then a else 0) + b * A₁ i j := fun i j => by
    rw [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      smul_eq_mul]
    split_ifs <;> ring
  have h_m_zero_one : M 0 0 = a + b * A₁ 0 0 := by rw [norm_sum_eq_m]; simp
  have m_01_eq_ba : M 0 1 = b * A₁ 0 1 := by rw [norm_sum_eq_m]; simp
  have m_ge_ten_2 : M 1 0 = b * A₁ 1 0 := by rw [norm_sum_eq_m]; simp
  have hm_unit : M 1 1 = a + b * A₁ 1 1 := by rw [norm_sum_eq_m]; simp
  have det_diag_product : M.det = a ^ 2 + a * b * t + b ^ 2 * l := by
    rw [← hA₁, ht, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, h_m_zero_one, m_01_eq_ba,
      m_ge_ten_2, hm_unit]
    ring
  have fiber_product_construction : 4 * (a ^ 2 + a * b * t + b ^ 2 * l) =
      (2 * a + b * t) ^ 2 + b ^ 2 * (4 * l - t ^ 2) := by
    ring
  have q_pos_2 : 0 < M.det := by
    rw [det_diag_product]
    by_cases corollary_Q : b = 0
    · have ha0 : a ≠ 0 := h_mul_eq_one.resolve_right (not_not.mpr corollary_Q)
      rw [corollary_Q]
      have : 0 < a ^ 2 := by positivity
      linarith
    · have h1 : 0 < b ^ 2 * (4 * l - t ^ 2) := mul_pos (by positivity) (sub_pos.mpr hdisc)
      have h2 : 0 ≤ (2 * a + b * t) ^ 2 := sq_nonneg _
      linarith
  have prime_le_pb : M.det ≤ 4 * l * p := by
    rw [det_diag_product]
    have h0 : 4 * (a * b * t) ≤ 4 * a ^ 2 + b ^ 2 * t ^ 2 := by
      have e : (2 * a - b * t) ^ 2 = 4 * a ^ 2 - 4 * (a * b * t) + b ^ 2 * t ^ 2 := by ring
      linarith [sq_nonneg (2 * a - b * t)]
    have h1 : b ^ 2 * t ^ 2 ≤ b ^ 2 * (4 * l) := mul_le_mul_of_nonneg_left hdisc.le (sq_nonneg b)
    have h2 : b ^ 2 * (l : ℤ) ≤ p * l := mul_le_mul_of_nonneg_right hb2 (by positivity)
    have h3 : (p : ℤ) ≤ p * l := le_mul_of_one_le_right (by positivity) hl
    linarith
  refine ⟨Y * M, ⟨?_, ?_⟩, ⟨(k : ZMod p), k_ne_m, ?_⟩, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_pos h_dot_product_pos q_pos_2
  · obtain ⟨-, h_bound_plus_kappa⟩ := hY
    obtain ⟨-, hτ2⟩ := hτ
    have hX : ∀ i j, (Y * M) i j = Y i 0 * M 0 j + Y i 1 * M 1 j := fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hX, hX, hX, hX, h_m_zero_one, m_01_eq_ba, m_ge_ten_2, hm_unit]
    push_cast
    linear_combination ((b : ℂ) * A₁ 1 0 * τ₁ + (a + b * A₁ 1 1)) * h_bound_plus_kappa +
      (b : ℂ) * (Y 0 0 - Y 1 0 * τ₂) * hτ2
  · have hMb : M.map ((↑) : ℤ → ZMod p) = (k : ZMod p) • N := by
      rw [hab]
      ext i j
      rw [Matrix.map_apply, norm_sum_eq_m, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.one_apply, h_map_def, Matrix.map_apply]
      push_cast
      rw [transition_matrix_existence, from_membership]
      split_ifs <;> simp only [smul_eq_mul] <;> ring
    rw [hmul, hMb, Matrix.mul_smul, trace_zero_2]
  · rw [Matrix.det_mul]
    calc 3 * (Y.det * M.det) = 3 * Y.det * M.det := by ring
      _ ≤ 4 * l * M.det := mul_le_mul_of_nonneg_right det_is_unit q_pos_2.le
      _ ≤ 4 * l * (4 * l * p) := mul_le_mul_of_nonneg_left prime_le_pb (by positivity)
      _ = 16 * l ^ 2 * p := by ring

end sl2z_matrix_congruence
