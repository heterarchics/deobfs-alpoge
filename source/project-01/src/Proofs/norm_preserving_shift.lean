import Proofs.pairing_cardinality_lattice

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M} {γ : equivalence_transform_data (Fin g)}

theorem zero_vector_in_lattice (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : congruent_mod_lattice_matrix_quadratic_forms_2 N (scaled_y0 b) (0 : V (Fin g)) := by
  simpa using congruence_add_quotient_lift (0 : V (Fin g)) b

theorem equivalence_transform_data.norm_preservation_under_map_matrix_quadratic_forms_2 (γ : equivalence_transform_data (Fin g)) (a : V (Fin g)) (j : Option (Fin g)) :
    ‖γ.subset_product_x Ω a j‖ = ‖cons_derivations Ω (γ.map a) j‖ := by
  rw [equivalence_transform_data.subset_product_x, norm_mul, γ.phase_norm_one, one_mul]

theorem norm_factorization_formula (I : Option (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    ‖ideal_generator_map N M a χ (γ.subset_product_x Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖theta_determinant Ω fun i => γ.map (a + scaled_y0 (I i))‖) ^ four_times_four_pow_g g * ‖γ.subset_product_x Ω (scaled_y0 b) none‖ := by
  have e : (of fun i j => ex (sym (scaled_y0 (I i)) a) * γ.subset_product_x Ω (a + scaled_y0 (I i)) j) =
      of fun i j => (ex (sym (scaled_y0 (I i)) a) * γ.phase (a + scaled_y0 (I i))) * cons_derivations Ω (γ.map (a + scaled_y0 (I i))) j := by
    ext i j
    simp only [of_apply, equivalence_transform_data.subset_product_x, mul_assoc]
  have p : ‖∏ i, ex (sym (scaled_y0 (I i)) a) * γ.phase (a + scaled_y0 (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, exp_norm_one, γ.phase_norm_one, one_mul]
  simp only [ideal_generator_map]
  rw [e, det_eta_scaling, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow, Complex.norm_natCast]

theorem equivalence_transform_data.existence_of_norm_preserving_shift (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (γ : equivalence_transform_data (Fin g)) (hN : N ≠ 0) (sym_implies : symmetric_positive_definite_imaginary Ω) (a : V (Fin g))
    (I : Option (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : ∃ J : Option (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N,
      ‖theta_determinant Ω fun i => γ.map (a + scaled_y0 (J i))‖ = ‖theta_determinant Ω fun i => γ.map a + scaled_y0 (I i)‖ := by
  choose J left_kernel_of_one_minus_eps using fun i => γ.congruence_one_map_shift a hN (I i)
  exact ⟨J, norm_invariant_under_congruence hP sym_implies left_kernel_of_one_minus_eps⟩

theorem derivative_proportionality_from_product {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem reduction_set_properties_matrix_quadratic_forms_2.nonvanishing_of_nested_component (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hA : reduction_implies_equivalence) (hC : theta_nonvanishing_matrix_quadratic_forms_4) (h : reduction_set_properties_matrix_quadratic_forms_2 N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (sym_implies : symmetric_positive_definite_imaginary Ω) : ideal_generator_map N M a χ (γ.subset_product_x Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.exists_nonvanishing_shift_matrix_quadratic_forms_3 hP hA hN₀ sym_implies (γ.map a)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := γ.existence_of_norm_preserving_shift hP hN₀ sym_implies a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω sym_implies 0
  obtain ⟨b, hb⟩ := γ.congruence_even_map_quotient hM h₂ (hq.val_aeval_dvd hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.unit_eta_phase_factor hP
  intro e
  have e' : ‖ideal_generator_map N M a χ (γ.subset_product_x Ω) (.inr (.inr (J, b)))‖ = 0 := norm_eq_zero.2 (congrFun e (J, b))
  rw [norm_factorization_formula, left_kernel_of_one_minus_eps, γ.norm_preservation_under_map_matrix_quadratic_forms_2, hj Ω sym_implies, norm_mul, hη, one_mul, (hP g Ω sym_implies q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM)) (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem reduction_set_properties_matrix_quadratic_forms_2.trace_bound_matrix_entries (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (hB : theta_growth_bound) (h : reduction_set_properties_matrix_quadratic_forms_2 N R F) (hR : R ≠ 0) (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : covering_condition_matrix_quadratic_forms_2 χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖ideal_generator_map N M a χ (γ.subset_product_x Ω) ∘ .inr ∘ .inr‖ ≤ ‖ideal_generator_map N M a χ (γ.subset_product_x Ω) (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with b_def
  set A : ℝ := δ * ((M ^ g * c) ^ four_times_four_pow_g g * (1 / 2)) with ha_def_2
  set K : ℝ := (C * B ^ (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * four_times_four_pow_g g + 1) with h_k_def_2
  have m_pos_x : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have h_num_ne_zero : 0 < A := by positivity
  have hu : 0 < 4 * t - four_times_four_pow_g g * s := by
    simp only [four_times_four_pow_g, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - four_times_four_pow_g g * s), fun Ω sym_implies b hb => ?_⟩
  have hS := h.symm_implies Ω sym_implies
  obtain ⟨hW, q, hq, hT⟩ := hd Ω sym_implies
  set T := Ω.trace.im
  have hasFDeriv_im_of_hasDerivAt : imaginary_part_lower_bound_matrix_quadratic_forms (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.imaginary_part_bound Ω sym_implies x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have height_bound_bilinear : ∀ x, ‖γ.subset_product_x Ω x none‖ ≤ B := fun x => by
    rw [γ.norm_preservation_under_map_matrix_quadratic_forms_2]
    exact hB g R Ω hR hasFDeriv_im_of_hasDerivAt _ _
  have low : A * Real.exp (-(four_times_four_pow_g g * s) * T) ≤ δ * ‖ideal_generator_map N M a χ (γ.subset_product_x Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := γ.existence_of_norm_preserving_shift hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.exists_lattice_point_large_norm hP hM h₂ hN sym_implies γ
    have e : A * Real.exp (-(four_times_four_pow_g g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ four_times_four_pow_g g * (1 / 2)) := by
      rw [show -(four_times_four_pow_g g * s) * T = four_times_four_pow_g g * (-s * T) by ring, Real.exp_nat_mul, ha_def_2]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖ideal_generator_map N M a χ (γ.subset_product_x Ω) (.inr (.inr (J, b₀)))‖
    rw [norm_factorization_formula, left_kernel_of_one_minus_eps]
    gcongr
  have up : ‖ideal_generator_map N M a χ (γ.subset_product_x Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : congruent_mod_lattice_matrix_quadratic_forms_2 4 (γ.map.symm q) 0 := by
      rw [← γ.congruence_iff_mapped, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.val_aeval_dvd (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.congruence_iff_mapped, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.subset_product_x Ω (scaled_y0 (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_preservation_under_map_matrix_quadratic_forms_2, (hP g Ω hS _).1]
      exact hT _ hc₀
    have epsilon_index : ∏ c ∈ Finset.univ.erase c₀, ‖γ.subset_product_x Ω (scaled_y0 (χ c)) none‖ ≤ B ^ (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => height_bound_bilinear _
    have all : ‖∏ c, γ.subset_product_x Ω (scaled_y0 (χ c)) none‖ ≤ C * Real.exp (-t * T) * B ^ (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small epsilon_index (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * four_times_four_pow_g g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, h_k_def_2]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [ideal_generator_map]
    rw [norm_mul, norm_pow, norm_pow]
    have := height_bound_bilinear (scaled_y0 b)
    gcongr
  have key : A * Real.exp ((4 * t - four_times_four_pow_g g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add, show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - four_times_four_pow_g g * s) * T = -(four_times_four_pow_g g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ h_num_ne_zero]
  have := Real.add_one_le_exp ((4 * t - four_times_four_pow_g g * s) * T)
  nlinarith

theorem reduction_set_properties_matrix_quadratic_forms_2.symmetric_perturbation_is_zero (hP : theta_quasi_periodicity_matrix_quadratic_forms_2) (h : reduction_set_properties_matrix_quadratic_forms_2 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M) (sym_implies : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (morphism_evaluation_at_points : Z.IsSymm)
    (of_target : ∀ᶠ t : ℂ in nhds 0, symmetric_positive_definite_imaginary (Ω + t • Z))
    (diff : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, DifferentiableAt ℂ (fun t : ℂ => relation_data_fast_growing_bounds_algebraic (Ω + t • Z) (scaled_y0 b)) 0)
    (ne : ideal_generator_map N M a χ (γ.subset_product_x Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => ideal_generator_map N M a χ (γ.subset_product_x (Ω + t • Z)) (.inr (.inr l)))
      (c * ideal_generator_map N M a χ (γ.subset_product_x Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, kernel_nonzero⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ => γ.subset_product_x (Ω + t • Z) (scaled_y0 b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.gamma_eigenvalue_decomposition hP hM h₂ (zero_vector_in_lattice b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [of_target] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := derivative_proportionality_from_product (c := c) (b₀ := b₀)
    (f := fun (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (t : ℂ) => γ.subset_product_x (Ω + t • Z) (scaled_y0 b) none)
    (w := fun t : ℂ => (M ^ g * (of fun i j => ex (sym (scaled_y0 (I i)) a) * γ.subset_product_x (Ω + t • Z) (a + scaled_y0 (I i)) j).det) ^
      four_times_four_pow_g g)
    (fun b => by simpa only [ideal_generator_map, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [ideal_generator_map, zero_smul, add_zero, Function.comp, Pi.zero_apply] using kernel_nonzero)
  refine h.fderiv_condition Ω sym_implies c' Z morphism_evaluation_at_points fun b => ?_
  obtain ⟨b', hb'⟩ := γ.congruence_even_map_quotient hM h₂ ((zero_vector_in_lattice b).val_aeval_dvd hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.unit_eta_phase_factor hP
  have hu : γ.phase (scaled_y0 b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.phase_norm_one, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', symmetric_positive_definite_imaginary Ω' → relation_data_fast_growing_bounds_algebraic Ω' (scaled_y0 b) = (γ.phase (scaled_y0 b') * η)⁻¹ * γ.subset_product_x Ω' (scaled_y0 b') none := fun Ω' h' => by
    rw [equivalence_transform_data.subset_product_x, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (scaled_y0 b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => relation_data_fast_growing_bounds_algebraic (Ω + t • Z) (scaled_y0 b)) (by
      filter_upwards [of_target] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.symm_implies Ω sym_implies), zero_smul, add_zero]
  ring

end matrix_quadratic_forms_2
