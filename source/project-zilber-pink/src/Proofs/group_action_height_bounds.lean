import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section

namespace matrix_quadratic_form_bounds.group_action_height_bounds

open Matrix Complex MvPolynomial

variable {g : ℕ}

private def even_exponent_computation (g M : ℕ) : ℕ := 8 * M ^ 2 * (Fintype.card (separating_model_data g M)).factorial

private theorem even_exponent_pos {M : ℕ} (hM : 0 < M) : 0 < even_exponent_computation g M := by
  unfold even_exponent_computation; have := Nat.factorial_pos (Fintype.card (separating_model_data g M)); positivity

private theorem even_exponent_is_even (g M : ℕ) : Even (even_exponent_computation g M) :=
  ⟨4 * M ^ 2 * (Fintype.card (separating_model_data g M)).factorial, by unfold even_exponent_computation; ring⟩

private theorem action_composition_group_action_height_bounds_2 (hL2 : symplectic_action_axiom) (γ δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (γ * δ).1 τ = multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 τ) := by
  obtain ⟨hact, exists_integer_valued_element_sharing_kernel, -, hQ⟩ := hL2 g
  have hmul : omega_is_good (γ * δ).1 = omega_is_good γ.1 * omega_is_good δ.1 := by
    ext i j; simp [omega_is_good, Matrix.mul_apply]
  rw [hact, hact, hact, hmul, ((hQ _ (exists_integer_valued_element_sharing_kernel δ).1).2 τ hτ).2.2 _ (exists_integer_valued_element_sharing_kernel γ).1]

private theorem group_action_preserves_subset (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  obtain ⟨hact, exists_integer_valued_element_sharing_kernel, -, hQ⟩ := hL2 g
  rw [hact]; exact ((hQ _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).1

private theorem action_neg_invariant (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : multiplicative_action_instance (-γ.1) τ = multiplicative_action_instance γ.1 τ := by
  obtain ⟨hact, exists_integer_valued_element_sharing_kernel, h1, hQ⟩ := hL2 g
  have hneg : omega_is_good (-γ.1) = -1 * omega_is_good γ.1 := by ext i j; simp [omega_is_good]
  have hm1 : (-1 : matrix_over g ℚ) ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.neg_mem (one_mem _)
  rw [hact, hact, hneg, ((hQ _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).2.2 _ hm1, (h1 _).2]

private theorem den_neg_antisymmetric (γ : matrix_over g ℤ) (τ : triplet_structure g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

private theorem scalar_det_power_identity {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hB : Base g M c 𝒯) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (kernel_nonzero : rational_theta_series M τ ≠ 0) {s : ℂ}
    (hs : rational_theta_series M (multiplicative_action_instance γ.1 τ) = s • rational_theta_series M τ) :
    s ^ (2 * even_exponent_computation g M) = (den γ.1 τ).det ^ even_exponent_computation g M := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  obtain ⟨t, ht, hπ⟩ := h τ hτ
  have hrel : ∀ i, s * rational_theta_series M τ (π i) = t * ζ i * rational_theta_series M τ i := fun i => by
    rw [← hπ i, hs, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, rational_theta_series M τ i ≠ 0 := by
    by_contra! h0; exact kernel_nonzero (funext h0)
  have tower_growth_result : ∀ m : ℕ, s ^ m * rational_theta_series M τ ((π ^ m) i) =
      t ^ m * (∏ j ∈ Finset.range m, ζ ((π ^ j) i)) * rational_theta_series M τ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' π, Equiv.Perm.mul_apply, Finset.prod_range_succ]
      linear_combination s ^ m * hrel ((π ^ m) i) + t * ζ ((π ^ m) i) * ih
  have hper : (π ^ (Fintype.card (separating_model_data g M)).factorial) i = i := by
    rw [← Fintype.card_perm, pow_card_eq_one, Equiv.Perm.one_apply]
  have one_point_weighted_sum_probabilistic_independence_bounds : (∏ j ∈ Finset.range (Fintype.card (separating_model_data g M)).factorial, ζ ((π ^ j) i)) ^ (8 * M ^ 2) = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => hζ _
  have hsn := tower_growth_result (Fintype.card (separating_model_data g M)).factorial
  rw [hper] at hsn
  have hsn' := mul_right_cancel₀ hi hsn
  rw [show even_exponent_computation g M = 8 * M ^ 2 * (Fintype.card (separating_model_data g M)).factorial from rfl]
  generalize (Fintype.card (separating_model_data g M)).factorial = n at hsn' one_point_weighted_sum_probabilistic_independence_bounds ⊢
  generalize (∏ j ∈ Finset.range n, ζ ((π ^ j) i)) = Z at hsn' one_point_weighted_sum_probabilistic_independence_bounds
  calc s ^ (2 * (8 * M ^ 2 * n)) = (s ^ n) ^ (16 * M ^ 2) := by ring
    _ = (t ^ (16 * M ^ 2)) ^ n * (Z ^ (8 * M ^ 2)) ^ 2 := by rw [hsn']; ring
    _ = _ := by rw [ht, one_point_weighted_sum_probabilistic_independence_bounds]; ring

private theorem modular_form_transform_sign (hL2 : symplectic_action_axiom) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hB : Base g M c 𝒯)
    {Γ : Subgroup (multiplicative_submultiplicative g)} {k : ℕ} {f : triplet_structure g → ℂ} (hΓ : Over Γ M) (hf : modular_form_structure Γ k f)
    {γ : multiplicative_submultiplicative g} (hγ : γ ∈ lift_matrix_invariance g M) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    f (multiplicative_action_instance γ.1 τ) = (den γ.1 τ).det ^ k * f τ ∨ f (multiplicative_action_instance γ.1 τ) = -((den γ.1 τ).det ^ k * f τ) := by
  have hM : ((M : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.intro_left 2 rfl)
  rcases hB.gamma_component_divisibility γ hγ with h | h
  · exact .inl (hf.inv γ (hΓ γ fun i j => hM.trans (h i j)) τ hτ)
  · let γ' : multiplicative_submultiplicative g := ⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩
    have hγ' : γ' ∈ Γ := hΓ γ' fun i j => by
      have hij : (γ'.1 - 1) i j = -((γ.1 - -1) i j) := by simp [γ']; ring
      rw [hij, dvd_neg]; exact hM.trans (h i j)
    have hinv := hf.inv γ' hγ' τ hτ
    simp only [γ', action_neg_invariant hL2 γ hτ, den_neg_antisymmetric, det_neg, mul_pow, ← pow_mul] at hinv
    rcases neg_one_pow_eq_or ℂ (Fintype.card (Fin g) * k) with h1 | h1 <;> rw [h1] at hinv
    · exact .inl (by rw [hinv]; ring)
    · exact .inr (by rw [hinv]; ring)

private theorem imag_part_pos_semidef {c : ℝ} (hc : 0 < c) {τ : triplet_structure g} (hτ : hermite_reduction_conditions c τ) :
    (τ.map im - (c ^ 2) • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun m => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [Matrix.one_apply, hτ.1.1.apply i j, eq_comm]
  · have h4 := hτ.2.2.2.1 m
    have hle : c ^ 2 * (m ⬝ᵥ m) ≤ c * ∑ i, (τ i i).im * m i ^ 2 := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hτ.2.1 i)) (sq_nonneg (m i))) hc.le]
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith

private theorem modular_form_growth_bound_group_action_height_bounds_3 (hL2 : symplectic_action_axiom) (h_pair_data : integral_closure_valuation_2) (hA2 : differential_order) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hl : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} {k : ℕ} {f : triplet_structure g → ℂ} (hΓ : Over Γ M) (hf : modular_form_structure Γ k f) :
    ∃ C : ℝ, ∀ τ ∈ symm_implies g, ‖f τ‖ ≤ C * ‖rational_theta_series M τ‖ ^ (2 * k) := by
  obtain ⟨-, -, hfin, -, -, -, hnorm, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, hc', hcc, -, h_main_bound_2, -, hB⟩ := hl
  obtain ⟨_C, δ, hδ, h_frobenius_defect_eq⟩ := hB.decay
  have hc : 0 < c := hc'.trans_le hcc
  have : Fintype (multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M) := Fintype.ofFinite _
  choose C hC using fun q : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M => hf.bdd (q.out)⁻¹ (c ^ 2) (by positivity)
  refine ⟨(∑ q, |C q|) / δ ^ (2 * k), fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := h_main_bound_2 τ hτ
  have hh : ((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹ * γ ∈ lift_matrix_invariance g M :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hρ : multiplicative_action_instance γ.1 τ ∈ symm_implies g := hγ.1
  have hX := action_composition_group_action_height_bounds_2 hL2 ((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹ γ hτ
  have h1 : ‖f (multiplicative_action_instance (((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹ * γ).1 τ)‖ =
      ‖(den (((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹ * γ).1 τ).det‖ ^ k * ‖f τ‖ := by
    rcases modular_form_transform_sign hL2 hB hΓ hf hh hτ with h | h <;> rw [h] <;> simp [norm_pow]
  have h2 := hC (QuotientGroup.mk γ) _ hρ (imag_part_pos_semidef hc hγ)
  have h3 := hnorm (((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹ * γ) τ hτ
  have h4 := hnorm ((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹ _ hρ
  rw [hX] at h1 h3
  obtain ⟨i, hi⟩ := (h_frobenius_defect_eq _ ((h_pair_data g).2.1 c c' _ hc' hcc hγ)).1
  have h5 : δ ≤ ‖rational_theta_series M (multiplicative_action_instance γ.1 τ)‖ := hi.trans (norm_le_pi_norm _ i)
  have hD : 0 < ‖(den (((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹ * γ).1 τ).det‖ :=
    norm_pos_iff.2 ((((hL2 g).2.1 _).2 τ hτ).1)
  have quotient_group_bound : C (QuotientGroup.mk γ) ≤ ∑ q, |C q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ _))
  generalize ‖(den (((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹ * γ).1 τ).det‖ = D at h1 h3 hD
  have h_e_eq_zero := norm_nonneg (den ((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹.1 (multiplicative_action_instance γ.1 τ)).det
  generalize ‖(den ((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹.1 (multiplicative_action_instance γ.1 τ)).det‖ = E at h2 h4 h_e_eq_zero
  have hE : E * δ ^ 2 ≤ D * ‖rational_theta_series M τ‖ ^ 2 := by
    rw [← h3, h4]; gcongr
  have key : D ^ k * (‖f τ‖ * δ ^ (2 * k)) ≤ D ^ k * ((∑ q, |C q|) * ‖rational_theta_series M τ‖ ^ (2 * k)) := by
    calc D ^ k * (‖f τ‖ * δ ^ (2 * k)) = ‖f (multiplicative_action_instance ((QuotientGroup.mk γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M).out)⁻¹.1
          (multiplicative_action_instance γ.1 τ))‖ * δ ^ (2 * k) := by rw [h1]; ring
      _ ≤ (∑ q, |C q|) * E ^ k * δ ^ (2 * k) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (∑ q, |C q|) * (E * δ ^ 2) ^ k := by ring
      _ ≤ (∑ q, |C q|) * (D * ‖rational_theta_series M τ‖ ^ 2) ^ k := by
          gcongr
      _ = D ^ k * ((∑ q, |C q|) * ‖rational_theta_series M τ‖ ^ (2 * k)) := by ring
  have strict_fderiv_matrix_exp := le_of_mul_le_mul_left key (pow_pos hD k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
  exact strict_fderiv_matrix_exp

private theorem norm_bounded_on_pos_semidef_region (h_matrix : quadratic_form_norm_bound_matrix_quadratic_form_bounds) (M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ τ ∈ symm_implies g, (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖rational_theta_series M τ‖ ≤ B := by
  choose C hC using fun i : separating_model_data g M => h_matrix g (fun j => ((i j : ℕ) : ℚ) / M) c hc
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun τ hτ hpos =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_⟩
  exact (hC i τ hτ hpos).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))

private theorem modular_form_power_lift (hL2 : symplectic_action_axiom) (h_pair_data : integral_closure_valuation_2) (hA2 : differential_order) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hl : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} {k : ℕ} {f : triplet_structure g → ℂ} (hΓ : Over Γ M) (hf : modular_form_structure Γ k f) :
    bounded_homogeneous_function_structure M (2 * even_exponent_computation g M * k) fun τ => f τ ^ even_exponent_computation g M := by
  obtain ⟨C, hC⟩ := modular_form_growth_bound_group_action_height_bounds_3 hL2 h_pair_data hA2 hl hΓ hf
  obtain ⟨-, -, -, theta_diff_on, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hf.holo.pow _, fun τ hτ τ' hτ' s hs => ?_, ⟨|C| ^ even_exponent_computation g M, fun τ hτ => ?_⟩⟩
  · have hs0 : s ≠ 0 := by
      rintro rfl; exact theta_diff_on τ' hτ' (by rw [hs, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, hs0, hs⟩
    have v_le_bound_expr := scalar_det_power_identity hB γ hτ (theta_diff_on τ hτ) hs
    show f (multiplicative_action_instance γ.1 τ) ^ even_exponent_computation g M = s ^ (2 * even_exponent_computation g M * k) * f τ ^ even_exponent_computation g M
    rw [pow_mul s (2 * _) k, v_le_bound_expr]
    rcases modular_form_transform_sign hL2 hB hΓ hf hγ hτ with h | h <;> rw [h]
    · ring
    · rw [(even_exponent_is_even g M).neg_pow]; ring
  · calc ‖f τ ^ even_exponent_computation g M‖ = ‖f τ‖ ^ even_exponent_computation g M := norm_pow _ _
      _ ≤ (|C| * ‖rational_theta_series M τ‖ ^ (2 * k)) ^ even_exponent_computation g M :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC τ hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _
      _ = |C| ^ even_exponent_computation g M * ‖rational_theta_series M τ‖ ^ (2 * even_exponent_computation g M * k) := by ring

private theorem homogeneous_poly_eval_power_lift (hL2 : symplectic_action_axiom) (hA2 : differential_order) (h_matrix : quadratic_form_norm_bound_matrix_quadratic_form_bounds) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hl : filtration_pair g M 𝒯) (k : ℕ) (P : MvPolynomial (separating_model_data g M) ℂ) (hP : P.IsHomogeneous k) :
    modular_form_structure (lift_matrix_invariance g M) (even_exponent_computation g M * k) fun τ => eval (rational_theta_series M τ) P ^ (2 * even_exponent_computation g M) := by
  obtain ⟨hstab, -, -, theta_diff_on, -, -, hnorm, group_convolution_form⟩ := hA2 g M 𝒯 hl
  have hu := group_convolution_form k P hP
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hu.jet_implies.pow _, fun γ hγ τ hτ => ?_, fun γ c hc => ?_⟩
  · obtain ⟨s, -, hs⟩ := (hstab γ).1 hγ τ hτ
    have v_le_bound_expr := scalar_det_power_identity hB γ hτ (theta_diff_on τ hτ) hs
    have hinv := hu.inv τ hτ (multiplicative_action_instance γ.1 τ) (group_action_preserves_subset hL2 γ hτ) s hs
    show eval (rational_theta_series M (multiplicative_action_instance γ.1 τ)) P ^ (2 * even_exponent_computation g M) =
      (den γ.1 τ).det ^ (even_exponent_computation g M * k) * eval (rational_theta_series M τ) P ^ (2 * even_exponent_computation g M)
    rw [hinv, mul_pow, ← pow_mul, mul_comm k, pow_mul, v_le_bound_expr]; ring
  · obtain ⟨C₀, hC₀⟩ := hu.bdd
    obtain ⟨B, hB0, h_l1_norm_height⟩ := norm_bounded_on_pos_semidef_region h_matrix M hc
    refine ⟨|C₀| ^ (2 * even_exponent_computation g M) * B ^ (2 * even_exponent_computation g M * k), fun τ hτ hpos => ?_⟩
    have hX := group_action_preserves_subset hL2 γ hτ
    calc ‖eval (rational_theta_series M (multiplicative_action_instance γ.1 τ)) P ^ (2 * even_exponent_computation g M)‖
        = ‖eval (rational_theta_series M (multiplicative_action_instance γ.1 τ)) P‖ ^ (2 * even_exponent_computation g M) := norm_pow _ _
      _ ≤ (|C₀| * ‖rational_theta_series M (multiplicative_action_instance γ.1 τ)‖ ^ k) ^ (2 * even_exponent_computation g M) :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC₀ _ hX).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) _
      _ = |C₀| ^ (2 * even_exponent_computation g M) * (‖rational_theta_series M (multiplicative_action_instance γ.1 τ)‖ ^ 2) ^ (even_exponent_computation g M * k) := by ring
      _ = |C₀| ^ (2 * even_exponent_computation g M) * (‖(den γ.1 τ).det‖ * ‖rational_theta_series M τ‖ ^ 2) ^ (even_exponent_computation g M * k) := by
          rw [hnorm γ τ hτ]
      _ ≤ |C₀| ^ (2 * even_exponent_computation g M) * (‖(den γ.1 τ).det‖ * B ^ 2) ^ (even_exponent_computation g M * k) := by
          gcongr; exact h_l1_norm_height τ hτ hpos
      _ = |C₀| ^ (2 * even_exponent_computation g M) * B ^ (2 * even_exponent_computation g M * k) * ‖(den γ.1 τ).det‖ ^ (even_exponent_computation g M * k) := by
          ring

end matrix_quadratic_form_bounds.group_action_height_bounds

open matrix_quadratic_form_bounds.group_action_height_bounds in
theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_theorem_15 : matrix_quadratic_form_bounds.symplectic_action_axiom → matrix_quadratic_form_bounds.integral_closure_valuation_2 → matrix_quadratic_form_bounds.differential_order → matrix_quadratic_form_bounds.quadratic_form_norm_bound_matrix_quadratic_form_bounds → matrix_quadratic_form_bounds.power_existence_for_subgroups := by
  intro hL2 h_pair_data hA2 h_matrix g M 𝒯 hl
  exact ⟨even_exponent_computation g M, even_exponent_pos hl.1, fun Γ k f hΓ hf => modular_form_power_lift hL2 h_pair_data hA2 hl hΓ hf,
    fun k P hP => homogeneous_poly_eval_power_lift hL2 hA2 h_matrix hl k P hP⟩
