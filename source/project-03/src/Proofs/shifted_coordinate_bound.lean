module
public import Proofs.frame_vanishing_bounds
public import Proofs.shifted_lattice_config
public import Proofs.gauss_sum_norm_inequality
public import Proofs.multi_level_vanishing_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.additive_pair_structure

open Matrix Complex

variable {g M : ℕ}

private def shifted_coordinate (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def pair_product_shifted (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (p : upper_triangle_indices g) : ℤ :=
  shifted_coordinate M c n p.1.1 * shifted_coordinate M c n p.1.2

private def weighted_sum_exponential (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℂ :=
  multiset_product_of_reals s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    root_of_unity_exponential M ^ (8 * ∑ j, shifted_coordinate M c n j * ((c.2 j : ℕ) : ℤ))

private theorem upper_triangle_cardinality_formula (g : ℕ) : Fintype.card (upper_triangle_indices g) = triangular_number_frame_existence_vanishing_bounds g := by
  rw [triangular_number_frame_existence_vanishing_bounds, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem eval_as_complex_linear (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) :
    (shifted_coordinate M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [shifted_coordinate]
  push_cast
  field_simp

private theorem transformed_config_satisfies_property (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    subadditivity_condition_gaussian_theta_transformations (pair_product_shifted M c n) := by
  intro p
  simp only [pair_product_shifted, diagonal_index_gaussian_theta_transformations, abs_mul]
  have h := two_mul_le_add_sq |shifted_coordinate M c n p.1.1| |shifted_coordinate M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem squared_eval_identity (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) :
    pair_product_shifted M c n (diagonal_index_gaussian_theta_transformations j) = shifted_coordinate M c n j * shifted_coordinate M c n j :=
  rfl

private theorem eval_sq_le_norm_bound (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) :
    shifted_coordinate M c n j * shifted_coordinate M c n j ≤ diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n) :=
  Finset.single_le_sum (f := fun i => shifted_coordinate M c n i * shifted_coordinate M c n i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

private theorem bounded_transformed_configs_finite (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (B : ℕ) :
    {n : Fin g → ℤ | diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n) ≤ B := hn
  have hj : ∀ j, shifted_coordinate M c n j * shifted_coordinate M c n j ≤ B := fun j =>
    (eval_sq_le_norm_bound M c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (shifted_coordinate M c n j)
    have h2 := Int.le_self_sq (-shifted_coordinate M c n j)
    simp only [shifted_coordinate] at h h1 h2
    rcases le_or_gt 0 (n j) with quadratic_form_real_part_nonnegativity | quadratic_form_real_part_nonnegativity
    · nlinarith [mul_le_mul_of_nonneg_right hM1 quadratic_form_real_part_nonnegativity]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 quadratic_form_real_part_nonnegativity.le]

private theorem shifted_config_product_identity (hM : 0 < M) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) (x : extended_domain_as_option g → ℂ) :
    weighted_sum_exponential s M c n * theta_exponential_factor M 0 (pair_product_shifted M c n) x =
      multiset_product_of_reals s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        theta_function_kernel (matrix_from_extended_function x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := eval_as_complex_linear hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (pair_product_shifted M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pair_product_shifted, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, shifted_coordinate M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [weighted_sum_exponential, theta_exponential_factor, theta_function_kernel, matrix_from_extended_function, quadratic_form_symmetric_matrix, pow_zero, one_mul,
    Complex.exp_add, root_of_unity_exponential, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem theta_has_sum (hM : 0 < M) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M)
    (x : invertible_matrix_opens g) :
    HasSum (fun n => weighted_sum_exponential s M c n * theta_exponential_factor M 0 (pair_product_shifted M c n) x.1) ((matrix_function_in_ring s M c).1 x) ∧
      Summable fun n => ‖weighted_sum_exponential s M c n * theta_exponential_factor M 0 (pair_product_shifted M c n) x.1‖ := by
  have hs := summable_product_norm_unit_shift s (τ := matrix_from_extended_function x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [shifted_config_product_identity hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem power_periodicity_mod (hM : 0 < M) (e : ℤ) :
    root_of_unity_exponential M ^ e = root_of_unity_exponential M ^ (e % (8 * M ^ 2 : ℕ)).toNat := by
  have h1 : root_of_unity_exponential M ^ (8 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
    have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [h, Complex.exp_two_pi_mul_I]
  have h0 : root_of_unity_exponential M ≠ 0 := Complex.exp_ne_zero _
  have hN : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((e % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = e % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN)
  conv_lhs => rw [← Int.emod_add_mul_ediv e (8 * M ^ 2 : ℕ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, h1, _root_.one_zpow, mul_one]
  conv_lhs => rw [← hk, zpow_natCast]

private theorem sign_determined_by_square {s s' : ℤ} (h : s * s = s' * s') (hs : 0 ≤ s ↔ 0 ≤ s') : s = s' := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · rcases le_or_gt 0 s with h0 | h0
    · have := hs.1 h0
      omega
    · have h1 : s' < 0 := by
        by_contra h1
        exact absurd (hs.2 (not_lt.1 h1)) (not_le.2 h0)
      omega

private theorem fiber_card_bound_frame_existence_vanishing_bounds (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (S : Finset (Fin g → ℤ))
    (m : upper_triangle_indices g → ℤ) : (S.filter fun n => pair_product_shifted M c n = m).card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ shifted_coordinate M c n j))
    (s := S.filter fun n => pair_product_shifted M c n = m) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro n hn n' hn' hsg
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn')).2
    funext j
    have hsq : shifted_coordinate M c n j * shifted_coordinate M c n j = shifted_coordinate M c n' j * shifted_coordinate M c n' j := by
      rw [← squared_eval_identity, ← squared_eval_identity, h1, h2]
    have hs := congrFun hsg j
    simp only [decide_eq_decide] at hs
    have hs' := sign_determined_by_square hsq hs
    simp only [shifted_coordinate] at hs'
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem coefficient_growth_bound_frame_existence_vanishing_bounds (hM : 0 < M) (c : derivation_rank_kernel_structure g M) {d K E : ℕ} {F : mv_polynomial_over_mv g}
    (a : (Fin g → ℤ) → ℂ) (w e : (Fin g → ℤ) → ℤ) (ha : ∀ n, a n = (w n : ℂ) * root_of_unity_exponential M ^ e n)
    (hw : ∀ n, |w n| ≤ K * ((diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n)).toNat + 1) ^ E)
    (hF : ∀ x : invertible_matrix_opens g, HasSum (fun n => a n * theta_exponential_factor M d (pair_product_shifted M c n) x.1) (F.1 x) ∧
      Summable fun n => ‖a n * theta_exponential_factor M d (pair_product_shifted M c n) x.1‖)
    (hd : is_polynomial_of_degree d F) : bounded_coefficient_representation_frame_existence_vanishing_bounds M d (2 ^ g * K) E F := by
  classical
  have hm := transformed_config_satisfies_property M c
  have hfin : ∀ D B : ℕ, {n | (fun _ => d) n ≤ D ∧ diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n) ≤ B}.Finite :=
    fun D B => (bounded_transformed_configs_finite hM c B).subset fun n hn => hn.2
  refine ⟨⟨Fin g → ℤ, fun _ => d, pair_product_shifted M c, a, fun _ => trivial, hm, hfin, hF⟩, hd, fun m => ?_⟩
  rw [fourier_coefficient_extraction (d := fun _ => d) hM hm hfin hF]
  set S := (bounded_transformed_configs_finite hM c (diagonal_sum_gaussian_theta_transformations_3 m).toNat).toFinset.filter
    (fun n => pair_product_shifted M c n = m) with hS
  have hsum : (∑' n, if d = d ∧ pair_product_shifted M c n = m then a n else 0) = ∑ n ∈ S, a n := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_left_iff]
      exact fun h => absurd ⟨rfl, (Finset.mem_filter.1 hn).2⟩ h
    · intro n hn
      rw [ite_eq_right_iff]
      rintro ⟨-, h⟩
      refine absurd ?_ hn
      refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, h⟩
      show diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n) ≤ _
      rw [h]
      exact Int.self_le_toNat _
  have hr : ∀ n, (e n % (8 * M ^ 2 : ℕ)).toNat < 8 * M ^ 2 := by
    intro n
    have hpos : 0 < 8 * M ^ 2 := by positivity
    generalize 8 * M ^ 2 = N at hpos ⊢
    have h0 : (0 : ℤ) < N := by exact_mod_cast hpos
    have := Int.emod_lt_of_pos (e n) h0
    have := Int.emod_nonneg (e n) h0.ne'
    omega
  let r : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n => ⟨(e n % (8 * M ^ 2 : ℕ)).toNat, hr n⟩
  refine ⟨fun j => ∑ n ∈ S with r n = j, w n, ?_, ?_⟩
  · rw [hsum]
    have hj : ∀ j : Fin (8 * M ^ 2), ((∑ n ∈ S with r n = j, w n : ℤ) : ℂ) * root_of_unity_exponential M ^ (j : ℕ) =
        ∑ n ∈ S with r n = j, (w n : ℂ) * root_of_unity_exponential M ^ (r n : ℕ) := by
      intro j
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.1 hn).2]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_fiberwise]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha, power_periodicity_mod hM]
  · have hcard := fiber_card_bound_frame_existence_vanishing_bounds hM c
      (bounded_transformed_configs_finite hM c (diagonal_sum_gaussian_theta_transformations_3 m).toNat).toFinset m
    rw [← hS] at hcard
    calc ∑ j, |∑ n ∈ S with r n = j, w n| ≤ ∑ j, ∑ n ∈ S with r n = j, |w n| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |w n| := Finset.sum_fiberwise S r _
      _ ≤ ∑ n ∈ S, (K * ((diagonal_sum_gaussian_theta_transformations_3 m).toNat + 1) ^ E : ℤ) := Finset.sum_le_sum fun n hn => by
          have h := hw n
          rwa [(Finset.mem_filter.1 hn).2] at h
      _ = S.card * (K * ((diagonal_sum_gaussian_theta_transformations_3 m).toNat + 1) ^ E : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ g * (K * ((diagonal_sum_gaussian_theta_transformations_3 m).toNat + 1) ^ E : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = _ := by push_cast; ring

private theorem abs_eval_bound (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) :
    |shifted_coordinate M c n j| ≤ ((diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n)).toNat : ℤ) + 1 := by
  have h1 := eval_sq_le_norm_bound M c n j
  have h2 := Int.self_le_toNat (diagonal_sum_gaussian_theta_transformations_3 (pair_product_shifted M c n))
  have h3 : |shifted_coordinate M c n j| ≤ shifted_coordinate M c n j * shifted_coordinate M c n j := by
    rw [← abs_mul_abs_self]
    rcases (abs_nonneg (shifted_coordinate M c n j)).eq_or_lt with h | h
    · rw [← h]
      simp
    · nlinarith
  linarith

private theorem singleton_bound (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (j : Fin g) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M 0 (2 ^ g * 1) 1 ((M : ℂ) • matrix_function_in_ring {j} M c) := by
  refine coefficient_growth_bound_frame_existence_vanishing_bounds hM c (fun n => (M : ℂ) * weighted_sum_exponential {j} M c n) (fun n => shifted_coordinate M c n j)
    (fun n => 8 * ∑ i, shifted_coordinate M c n i * ((c.2 i : ℕ) : ℤ)) (fun n => ?_) (fun n => ?_) (fun x => ?_) ?_
  · simp only [weighted_sum_exponential, multiset_product_of_reals, Multiset.map_singleton, Multiset.prod_singleton]
    rw [eval_as_complex_linear hM]
    ring
  · simpa using abs_eval_bound c n j
  · obtain ⟨h1, h2⟩ := theta_has_sum hM {j} c x
    have boolean_component_weight : ((M : ℂ) • matrix_function_in_ring {j} M c).1 x = M * (matrix_function_in_ring {j} M c).1 x := rfl
    refine ⟨?_, ?_⟩
    · rw [boolean_component_weight]
      simpa only [mul_assoc] using h1.mul_left (M : ℂ)
    · simpa only [mul_assoc, norm_mul] using h2.mul_left ‖(M : ℂ)‖
  · refine ⟨fun τ => (M : ℂ) * rational_point_lattice_term {j} M τ 0 c, fun x => ?_⟩
    rw [pow_zero, one_mul]
    rfl

theorem main_bound_d1 (hM : 0 < M) (c : derivation_rank_kernel_structure g M) : bounded_coefficient_representation_frame_existence_vanishing_bounds M 1 (2 ^ g) 0 (scaled_matrix_function M c) := by
  have h := coefficient_growth_bound_frame_existence_vanishing_bounds (d := 1) (K := 1) (E := 0) (F := scaled_matrix_function M c) hM c (weighted_sum_exponential 0 M c)
    (fun _ => 1) (fun n => 8 * ∑ j, shifted_coordinate M c n j * ((c.2 j : ℕ) : ℤ))
    (fun n => by simp [weighted_sum_exponential, multiset_product_of_reals]) (fun n => by simp) (fun x => ?_)
    (degree_of_generator M c)
  · simpa using h
  · obtain ⟨h1, h2⟩ := theta_has_sum hM 0 c x
    have boolean_component_weight : (scaled_matrix_function M c).1 x = x.1 none * (matrix_function_in_ring 0 M c).1 x := rfl
    have ht : ∀ n, weighted_sum_exponential 0 M c n * theta_exponential_factor M 1 (pair_product_shifted M c n) x.1 =
        x.1 none * (weighted_sum_exponential 0 M c n * theta_exponential_factor M 0 (pair_product_shifted M c n) x.1) := fun n => by
      simp only [theta_exponential_factor, pow_one, pow_zero]
      ring
    refine ⟨?_, (h2.mul_left ‖x.1 none‖).congr fun n => by rw [ht]; exact (norm_mul _ _).symm⟩
    rw [boolean_component_weight]
    convert h1.mul_left (x.1 none) using 1
    funext n
    exact ht n

theorem general_bound_g_plus_2 (hM : 0 < M) (E : Fin g → derivation_rank_kernel_structure g M) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M (g + 2) (factorial_power_bound_frame_existence_vanishing_bounds_3 g) (exponent_factor_a g) (((M : ℂ) ^ g) • frame_determinant_element M E) := by
  classical
  set A : Matrix (Fin g) (Fin g) (mv_polynomial_over_mv g) := Matrix.of fun i j => matrix_function_in_ring {j} M (E i) with hA
  have heq : ((M : ℂ) ^ g) • frame_determinant_element M E = scalar_at_none g ^ (g + 2) * ((M : ℂ) • A).det := by
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, mul_smul_comm]
    rfl
  have det_bound_divisibility : bounded_coefficient_representation_frame_existence_vanishing_bounds M 0 (g.factorial * (2 ^ triangular_number_frame_existence_vanishing_bounds g * (2 ^ g * 1)) ^ g) (g * (1 + triangular_number_frame_existence_vanishing_bounds g))
      ((M : ℂ) • A).det := by
    rw [Matrix.det_apply]
    have h := bound_predicate_finset_sum (M := M) (s := (Finset.univ : Finset (Equiv.Perm (Fin g)))) (d := 0)
      (E := g * (1 + triangular_number_frame_existence_vanishing_bounds g)) (H := fun _ => (2 ^ triangular_number_frame_existence_vanishing_bounds g * (2 ^ g * 1)) ^ g)
      (F := fun σ => Equiv.Perm.sign σ • ∏ i, ((M : ℂ) • A) (σ i) i) (hF := fun σ _ => ?_)
    · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
    · have hp := bound_predicate_finset_prod hM (Finset.univ : Finset (Fin g)) (fun _ => 0) (fun _ => 2 ^ g * 1) (fun _ => 1)
        (fun i => ((M : ℂ) • A) (σ i) i) fun i _ => singleton_bound hM (E (σ i)) i
      simp only [Finset.sum_const_zero, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, upper_triangle_cardinality_formula] at hp
      have hz := hp.bound_predicate_smul (Equiv.Perm.sign σ : ℤ)
      rw [Int.units_natAbs, one_mul, Int.cast_smul_eq_zsmul, ← Units.smul_def] at hz
      exact hz
  have H_product_rule := ((bound_predicate_generator (g := g) hM).pow hM (g + 2)).mul hM det_bound_divisibility
  rw [upper_triangle_cardinality_formula] at H_product_rule
  have hd : 1 * (g + 2) + 0 = g + 2 := by ring
  rw [hd] at H_product_rule
  rw [heq]
  refine H_product_rule.mono ?_ ?_
  · rw [factorial_power_bound_frame_existence_vanishing_bounds_3]
    have h1 : 2 ^ triangular_number_frame_existence_vanishing_bounds g * (2 ^ triangular_number_frame_existence_vanishing_bounds g * 1) ^ (g + 2) * (g.factorial * (2 ^ triangular_number_frame_existence_vanishing_bounds g * (2 ^ g * 1)) ^ g) =
        g.factorial * 2 ^ (triangular_number_frame_existence_vanishing_bounds g + triangular_number_frame_existence_vanishing_bounds g * (g + 2) + (triangular_number_frame_existence_vanishing_bounds g + g) * g) := by
      ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (g * g)]))
  · rw [exponent_factor_a]
    nlinarith [Nat.zero_le (g * triangular_number_frame_existence_vanishing_bounds g)]

end bounded_height_framework.gaussian_theta_transformations.additive_pair_structure
