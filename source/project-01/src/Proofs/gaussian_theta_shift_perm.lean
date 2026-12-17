module
public import Proofs.automorphism_uniform_density
public import Proofs.schur_complement_transform
public import Proofs.gaussian_theta_transforms_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private def int_mod_to_fin_gaussian_theta_transformations_4 {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private lemma int_mod_to_fin_coe_gaussian_theta_transformations_3 {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ((int_mod_to_fin_gaussian_theta_transformations_4 hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private lemma mod_cast_add_int {N : ℕ} (hN : 0 < N) (x t : ℤ) :
    int_mod_to_fin_gaussian_theta_transformations_4 hN (((int_mod_to_fin_gaussian_theta_transformations_4 hN x : ℕ) : ℤ) + t) = int_mod_to_fin_gaussian_theta_transformations_4 hN (x + t) := by
  refine Fin.ext (Nat.cast_injective (R := ℤ) ?_)
  rw [int_mod_to_fin_coe_gaussian_theta_transformations_3, int_mod_to_fin_coe_gaussian_theta_transformations_3, int_mod_to_fin_coe_gaussian_theta_transformations_3, Int.emod_add_emod]

private lemma mod_cast_sub_int {N : ℕ} (hN : 0 < N) (x t : ℤ) :
    int_mod_to_fin_gaussian_theta_transformations_4 hN (((int_mod_to_fin_gaussian_theta_transformations_4 hN x : ℕ) : ℤ) - t) = int_mod_to_fin_gaussian_theta_transformations_4 hN (x - t) := by
  rw [sub_eq_add_neg, mod_cast_add_int, ← sub_eq_add_neg]

private lemma mod_cast_fin_coe {N : ℕ} (hN : 0 < N) (x : Fin N) :
    int_mod_to_fin_gaussian_theta_transformations_4 hN ((x : ℕ) : ℤ) = x := by
  refine Fin.ext (Nat.cast_injective (R := ℤ) ?_)
  rw [int_mod_to_fin_coe_gaussian_theta_transformations_3]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.isLt)

private def shift_perm {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) : Equiv.Perm (derivation_rank_kernel_structure (g + 1) N) where
  toFun c := (c.1, Function.update c.2 0 (int_mod_to_fin_gaussian_theta_transformations_4 hN (((c.2 0 : ℕ) : ℤ) - σ (c.1 0))))
  invFun c := (c.1, Function.update c.2 0 (int_mod_to_fin_gaussian_theta_transformations_4 hN (((c.2 0 : ℕ) : ℤ) + σ (c.1 0))))
  left_inv c := by
    simp only [Function.update_self, Function.update_idem]
    rw [mod_cast_add_int, sub_add_cancel, mod_cast_fin_coe, Function.update_eq_self]
  right_inv c := by
    simp only [Function.update_self, Function.update_idem]
    rw [mod_cast_sub_int, add_sub_cancel_right, mod_cast_fin_coe, Function.update_eq_self]

private lemma shift_perm_fst {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) (c : derivation_rank_kernel_structure (g + 1) N) :
    (shift_perm hN σ c).1 = c.1 := rfl

private lemma shift_perm_snd {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) (c : derivation_rank_kernel_structure (g + 1) N) :
    (shift_perm hN σ c).2 =
      Function.update c.2 0 (int_mod_to_fin_gaussian_theta_transformations_4 hN (((c.2 0 : ℕ) : ℤ) - σ (c.1 0))) := rfl

private lemma dot_single_mul_vec (v : Fin (g + 1) → ℂ) (c : ℂ) :
    v ⬝ᵥ (Matrix.single 0 0 c *ᵥ v) = c * v 0 ^ 2 := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  ring

private lemma theta_shift_single_entry (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) (k : ℤ)
    (α : Fin (g + 1) → ℝ) (n : Fin (g + 1) → ℤ) :
    theta_function_kernel (τ + Matrix.single 0 0 (k : ℂ)) z (fun j => n j + α j) =
      exp (-(Real.pi * I * k * α 0 * (1 + α 0))) *
        theta_function_kernel τ (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) (fun j => n j + α j) := by
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self (n 0)
  have ht' : ((n 0 : ℤ) : ℂ) * ((n 0 : ℂ) - 1) = t + t := by exact_mod_cast ht
  unfold theta_function_kernel
  rw [← Complex.exp_add, add_mulVec, dotProduct_add, dot_single_mul_vec]
  have hz : (fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) =
      (fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ z + ((n 0 : ℂ) + α 0) * ((k : ℂ) / 2 + k * α 0) := by
    have h : (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) = z + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) :=
      rfl
    rw [h, dotProduct_add, dotProduct_single]
    push_cast
    rfl
  rw [hz]
  have key : Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) +
      Real.pi * I * ((k : ℂ) * (((n 0 : ℝ) + α 0 : ℝ) : ℂ) ^ 2) +
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ z) =
      (-(Real.pi * I * k * α 0 * (1 + α 0)) +
        (Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) +
          2 * Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ z +
            ((n 0 : ℂ) + α 0) * ((k : ℂ) / 2 + k * α 0)))) + ((k * t : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    linear_combination (Real.pi * I * k) * ht'
  rw [mul_add, key, Complex.exp_add _ (((k * t : ℤ) : ℂ) * _), Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma theta_sum_shift_single_entry (s : Multiset (Fin (g + 1))) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (k : ℤ) (α : Fin (g + 1) → ℝ) (z : Fin (g + 1) → ℂ) :
    shifted_lattice_sum s (τ + Matrix.single 0 0 (k : ℂ)) α z =
      exp (-(Real.pi * I * k * α 0 * (1 + α 0))) *
        shifted_lattice_sum s τ α (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) := by
  unfold shifted_lattice_sum
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [theta_shift_single_entry]
  ring

private lemma root_of_unity_power_mod_gaussian_theta_transformations_2 {M : ℕ} (hM : 0 < M) (E : ℤ) :
    root_of_unity_exponential M ^ (E % (8 * M ^ 2 : ℕ)).toNat = exp (2 * Real.pi * I / (8 * M ^ 2) * E) := by
  have hD : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((E % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = E % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hD)
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  generalize hn : (E % (8 * M ^ 2 : ℕ)).toNat = n at hk ⊢
  have hE : (E : ℂ) = (n : ℂ) + ((8 * M ^ 2 : ℕ) : ℂ) * ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv E (8 * M ^ 2 : ℕ)
    rw [← hk] at h
    exact_mod_cast h.symm
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul, hE]
  have h : 2 * (Real.pi : ℂ) * I / (8 * M ^ 2) * ((n : ℂ) + ((8 * M ^ 2 : ℕ) : ℂ) * ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ)) =
      n * (2 * Real.pi * I / (8 * M ^ 2)) + ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def exponent_shift_formula (M h : ℕ) (k : ℤ) (c : derivation_rank_kernel_structure (g + 1) M) : ℕ :=
  ((4 * k * ((c.1 0 : ℕ) : ℤ) * (M + ((c.1 0 : ℕ) : ℤ)) +
    8 * M * ((c.1 0 : ℕ) : ℤ) * ((((c.2 0 : ℕ) : ℤ) - (k * ((c.1 0 : ℕ) : ℤ) + k * h)) / M)) %
      (8 * M ^ 2 : ℕ)).toNat

private lemma theta_shift_decomposition_gaussian_theta_transformations {M h : ℕ} (hM : 0 < M) (hh : M = 2 * h) (k : ℤ)
    (s : Multiset (Fin (g + 1))) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (c : derivation_rank_kernel_structure (g + 1) M) :
    rational_point_lattice_term s M τ 0 c = root_of_unity_exponential M ^ exponent_shift_formula M h k c *
      rational_point_lattice_term s M (τ + Matrix.single 0 0 (k : ℂ)) 0
        (shift_perm hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c) := by
  set a₀ : ℤ := ((c.1 0 : ℕ) : ℤ) with ha₀
  set b₀ : ℤ := ((c.2 0 : ℕ) : ℤ) with hb₀
  set q₀ : ℤ := (b₀ - (k * a₀ + k * h)) / M with hq₀
  have combined_geometry_hyp : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_last_16 : (M : ℂ) = 2 * h := by exact_mod_cast hh
  have term_ckstkk : (h : ℂ) ≠ 0 := by
    have : h ≠ 0 := by omega
    exact_mod_cast this
  have c_zero_eq_a0 : ((c.1 0 : ℕ) : ℂ) = (a₀ : ℂ) := by simp [ha₀]
  have c_zero_eq_b0 : ((c.2 0 : ℕ) : ℂ) = (b₀ : ℂ) := by simp [hb₀]
  have hr : ((int_mod_to_fin_gaussian_theta_transformations_4 hM (b₀ - (k * a₀ + k * h)) : ℕ) : ℂ) = b₀ - (k * a₀ + k * h) - M * q₀ := by
    have h1 := int_mod_to_fin_coe_gaussian_theta_transformations_3 hM (b₀ - (k * a₀ + k * h))
    have h2 := Int.emod_add_mul_ediv (b₀ - (k * a₀ + k * h)) M
    have h3 : ((int_mod_to_fin_gaussian_theta_transformations_4 hM (b₀ - (k * a₀ + k * h)) : ℕ) : ℤ) = b₀ - (k * a₀ + k * h) - M * q₀ := by
      rw [h1, hq₀]
      linarith
    exact_mod_cast h3
  have hz : (fun j => ((0 : Fin (g + 1) → ℂ) j +
      (((shift_perm hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c).2 j : ℕ) : ℂ) / M) +
        (Pi.single 0 ((k : ℂ) / 2 + k * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) : Fin (g + 1) → ℂ) j) =
      fun j => ((0 : Fin (g + 1) → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) + ((Pi.single 0 (-q₀) : Fin (g + 1) → ℤ) j : ℂ) := by
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [shift_perm_snd, Function.update_self, hr]
      simp only [Pi.zero_apply, Pi.single_eq_same, zero_add]
      push_cast
      simp only [c_zero_eq_a0, c_zero_eq_b0]
      rw [h_last_16]
      field_simp
      ring
    · rw [shift_perm_snd, Function.update_of_ne hj]
      simp [Pi.single_eq_of_ne hj]
  have log_bound : rational_point_lattice_term s M (τ + Matrix.single 0 0 (k : ℂ)) 0
      (shift_perm hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c) =
      exp (-(Real.pi * I * k * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * (1 + ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))) *
        (exp (2 * Real.pi * I * ∑ j, ((((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) * ((Pi.single 0 (-q₀) : Fin (g + 1) → ℤ) j : ℂ)) *
          rational_point_lattice_term s M τ 0 c) := by
    rw [rational_point_lattice_term, shift_perm_fst, theta_sum_shift_single_entry, hz, integer_shift_second_arg]
    rfl
  rw [log_bound, exponent_shift_formula, root_of_unity_power_mod_gaussian_theta_transformations_2 hM, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  convert (one_mul (rational_point_lattice_term s M τ 0 c)).symm using 2
  convert Complex.exp_zero using 2
  rw [Finset.sum_eq_single (0 : Fin (g + 1)) (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp only [Pi.single_eq_same]
  push_cast
  simp only [c_zero_eq_a0]
  field_simp
  ring

private lemma linear_map_single_add (x : extended_domain_as_option g → ℂ) (t : ℂ) (p : upper_triangle_indices g) :
    matrix_from_extended_function (x + Pi.single (some p) t) = matrix_from_extended_function x + t • symmetric_single_entry_matrix p := by
  simp only [matrix_from_extended_function, matrix_from_symmetric_function, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private def zero_partition : upper_triangle_indices (g + 1) := ⟨(0, 0), le_rfl⟩

private lemma half_scalar_single_eq_matrix (k : ℤ) :
    ((k : ℂ) / 2) • symmetric_single_entry_matrix (zero_partition (g := g)) = Matrix.single 0 0 (k : ℂ) := by
  ext i j
  simp only [symmetric_single_entry_matrix, zero_partition, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul]
  split_ifs <;> ring

private lemma add_single_preserves_condition {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (k : ℤ) :
    symmetric_positive_definite_complex_matrix (τ + Matrix.single 0 0 (k : ℂ)) := by
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.add_apply, hτ.1.apply i j, Matrix.single_apply, Matrix.single_apply]
    exact congrArg _ (if_congr and_comm rfl rfl)
  · have h : (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.single_apply, Complex.add_im]
      split_ifs <;> simp
    rw [h]
    exact hτ.2

theorem exists_group_action_shift_by_integer {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : automorphism_data_structure (g + 1) M, ∀ τ, Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨q, hq⟩ := h4
  have hh : M = 2 * (2 * q) := by omega
  have zero_character_bounded_denominator : 0 < q := by omega
  have hM2 : M / 2 = 2 * q := by omega
  have h_matroid_closure_2 : M / 4 = q := by omega
  refine ⟨{
    map := fun x => x + Pi.single (some zero_partition) ((k : ℂ) / 2)
    contDiffOn := (contDiff_id.add contDiff_const).contDiffOn
    mapsTo := fun x hx => by
      change symmetric_positive_definite_complex_matrix (matrix_from_extended_function x) at hx
      change symmetric_positive_definite_complex_matrix (matrix_from_extended_function (x + Pi.single (some zero_partition) ((k : ℂ) / 2)))
      rw [linear_map_single_add, half_scalar_single_eq_matrix]
      exact add_single_preserves_condition hx k
    surjOn := fun y hy => by
      change symmetric_positive_definite_complex_matrix (matrix_from_extended_function y) at hy
      refine ⟨y + Pi.single (some zero_partition) (((-k : ℤ) : ℂ) / 2), ?_, ?_⟩
      · change symmetric_positive_definite_complex_matrix (matrix_from_extended_function (y + Pi.single (some zero_partition) (((-k : ℤ) : ℂ) / 2)))
        rw [linear_map_single_add, half_scalar_single_eq_matrix]
        exact add_single_preserves_condition hy (-k)
      · change y + Pi.single (some zero_partition) (((-k : ℤ) : ℂ) / 2) +
          Pi.single (some zero_partition) ((k : ℂ) / 2) = y
        rw [add_assoc, ← Pi.single_add]
        push_cast
        rw [neg_div, neg_add_cancel, Pi.single_zero, add_zero]
    act := fun τ => τ + Matrix.single 0 0 (k : ℂ)
    factor := fun _ => 1
    matrix_commutes := fun x => by
      rw [linear_map_single_add, half_scalar_single_eq_matrix]
    map_none := fun x => by simp
    scalar_nonzero_from_nonzero_component := fun _ _ => one_ne_zero
    perm := shift_perm hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ))
    rank_kernel_perm := shift_perm two_pos (fun s => k * ((s : ℕ) : ℤ))
    exponent := exponent_shift_formula M (2 * q) k
    n_degree := 0
    degree_3 := 0
    perm_preserves_quadrant := fun a s ha j => by
      refine ⟨(ha j).1, ?_⟩
      rw [shift_perm_snd, shift_perm_snd]
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, Function.update_self, hM2, h_matroid_closure_2]
        have ha0 := (ha 0).1
        have corollary_Q := (ha 0).2
        rw [hM2, h_matroid_closure_2] at ha0 corollary_Q
        have a_ne_zero_2 : ((a.1 0 : ℕ) : ℤ) % (2 * q) = ((s.1 0 : ℕ) : ℤ) * q := by exact_mod_cast ha0
        have b_zero_eq : ((a.2 0 : ℕ) : ℤ) % (2 * q) = ((s.2 0 : ℕ) : ℤ) * q := by exact_mod_cast corollary_Q
        apply Nat.cast_injective (R := ℤ)
        push_cast
        rw [int_mod_to_fin_coe_gaussian_theta_transformations_3, int_mod_to_fin_coe_gaussian_theta_transformations_3]
        have hdvd : (2 * (q : ℤ)) ∣ (M : ℤ) := ⟨2, by rw [hq]; push_cast; ring⟩
        rw [Int.emod_emod_of_dvd _ hdvd]
        have hA := Int.emod_add_mul_ediv ((a.1 0 : ℕ) : ℤ) (2 * q)
        have hB := Int.emod_add_mul_ediv ((a.2 0 : ℕ) : ℤ) (2 * q)
        rw [a_ne_zero_2] at hA
        rw [b_zero_eq] at hB
        have e : ((a.2 0 : ℕ) : ℤ) - (k * ((a.1 0 : ℕ) : ℤ) + k * (2 * q)) =
            q * (((s.2 0 : ℕ) : ℤ) - k * ((s.1 0 : ℕ) : ℤ)) +
              2 * q * (((a.2 0 : ℕ) : ℤ) / (2 * q) - k * (((a.1 0 : ℕ) : ℤ) / (2 * q)) - k) := by
          linear_combination -hB + k * hA
        rw [e, Int.add_mul_emod_self_left, show (2 * (q : ℤ)) = q * 2 by ring,
          Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast zero_character_bounded_denominator), mul_comm]
        norm_num
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (ha j).2
    perm_preserves_parity := fun a b hab j => by
      refine ⟨(hab j).1, ?_⟩
      rw [shift_perm_snd, shift_perm_snd]
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, Function.update_self]
        have h1 : ((a.1 0 : ℕ) : ℤ) ≡ ((b.1 0 : ℕ) : ℤ) [ZMOD 2] := by
          unfold Int.ModEq
          exact_mod_cast (hab 0).1
        have h2 : ((a.2 0 : ℕ) : ℤ) ≡ ((b.2 0 : ℕ) : ℤ) [ZMOD 2] := by
          unfold Int.ModEq
          exact_mod_cast (hab 0).2
        have h3 := h2.sub ((h1.mul_left k).add_right (k * ((2 * q : ℕ) : ℤ)))
        unfold Int.ModEq at h3
        have hdvd : (2 : ℤ) ∣ (M : ℤ) := ⟨2 * q, by rw [hq]; push_cast; ring⟩
        apply Nat.cast_injective (R := ℤ)
        push_cast at h3 ⊢
        rw [int_mod_to_fin_coe_gaussian_theta_transformations_3, int_mod_to_fin_coe_gaussian_theta_transformations_3, Int.emod_emod_of_dvd _ hdvd,
          Int.emod_emod_of_dvd _ hdvd]
        exact h3
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (hab j).2
    gaussian_sum_scaling := fun τ _ a => by
      rw [theta_series_zero_linear_term, theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, eq_zero_gaussian_theta_transformations,
        theta_shift_decomposition_gaussian_theta_transformations hM hh k 0 τ a, mul_one]
    determinant_factorization_via_embedding := fun τ _ E => by
      have hA : (Matrix.of fun i j => rational_point_lattice_term {j} M τ 0 (E i)) = Matrix.of fun i j =>
          root_of_unity_exponential M ^ exponent_shift_formula M (2 * q) k (E i) *
            rational_point_lattice_term {j} M (τ + Matrix.single 0 0 (k : ℂ)) 0
              (shift_perm hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ)) (E i)) := by
        ext i j
        exact theta_shift_decomposition_gaussian_theta_transformations hM hh k {j} τ (E i)
      simp only [determinant_of_column_matrix]
      rw [hA]
      refine (Matrix.det_mul_column (fun i => root_of_unity_exponential M ^ exponent_shift_formula M (2 * q) k (E i))
        (Matrix.of fun i j => rational_point_lattice_term {j} M (τ + Matrix.single 0 0 (k : ℂ)) 0
          (shift_perm hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ)) (E i)))).trans ?_
      rw [Finset.prod_pow_eq_pow_sum, zero_add, one_pow, mul_one]
      rfl
    det_fderiv_eq := fun x => by
      rw [fderiv_add_const, fderiv_fun_id]
      simp }, fun _ => rfl⟩

end bounded_height_framework_2.gaussian_theta_transformations
