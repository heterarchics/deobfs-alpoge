module
public import Proofs.integral_span_reduced_basis
public import Proofs.finite_place_height_bound_3

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain diophantine_approximation_height_bounds

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure good_basis_structure_linear_recurrence_and_polynomial_bounds {m : ℕ} (E : Submodule F K) (Λ : Submodule (𝓞 F) K) (N : InfinitePlace F → K → ℝ) (M : ℕ)
    (b : Fin m → K) : Prop where
  pos : 0 < M
  linearIndependent : LinearIndependent F b
  span_eq : Submodule.span F (Set.range b) = E
  subset : ∀ s ∈ Λ, s ∈ E
  smul_mem : ∀ a, (M : F) • b a ∈ Λ
  integral : ∀ x : Fin m → F, ∑ a, x a • b a ∈ Λ → ∀ a, ∃ z : 𝓞 F, (z : F) = M * x a
  norm_le : ∀ v a, N v (b a) ≤ M
  coordinate_norm_upper_bound : ∀ (v : InfinitePlace F) (x : Fin m → F) a, v (x a) ≤ M * N v (∑ i, x i • b i)

variable {m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q : ℝ}
  {b f : Fin m → K} {lam : Fin m → ℝ}

omit [NumberField F] in
private theorem nonzero_fibonacci_coefficient {u : Fin m → K} (hu : Submodule.span F (Set.range u) = E) {s : K} (hs : s ∈ E) :
    ∃ x : Fin m → F, s = ∑ i, x i • u i := by
  rw [← hu, Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, hx.symm⟩

omit [NumberField F] in
private theorem of_s_eq_c {u : Fin m → K} (hu : LinearIndependent F u) {x y : Fin m → F}
    (h : ∑ i, x i • u i = ∑ i, y i • u i) (i : Fin m) : x i = y i :=
  Fintype.linearIndependent_iffₛ.mp hu x y h i

omit [NumberField F] in
private theorem scaled_coefficient_divisibility (hf : LinearIndependent F f) {s : K} {x : Fin m → F} (hs : s = ∑ c, x c • f c)
    {N₀ : ℕ} {d : Fin m → 𝓞 F} (hd : (N₀ : F) • (M : F) • s = ∑ c, (d c : F) • f c) (c : Fin m) :
    (d c : F) = ((N₀ * M : ℕ) : F) * x c := by
  refine of_s_eq_c hf (x := fun c => (d c : F)) (y := fun c => ((N₀ * M : ℕ) : F) * x c) (hd.symm.trans ?_) c
  rw [hs, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul, Nat.cast_mul, mul_assoc]

private theorem height_bound_from_integral_multiple {x : F} (z : 𝓞 F) {D : ℕ} (hD : 0 < D) (hz : (z : F) = D * x) {C : ℝ}
    (hC : 1 ≤ C) (boolean_component_weight : ∀ v : InfinitePlace F, v (z : F) ≤ C) : ht x ≤ Real.log C + Real.log D := by
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD.ne'
  have hx : x = (z : F) / D := by rw [hz]; field_simp
  rw [hx]
  exact (ht_div_le _ _).trans (add_le_add (height_bound_by_infinite_places_linear_recurrence_and_polynomial_bounds z hC boolean_component_weight) (ht_le_log_bound D))

omit [NumberField F] in
private theorem good_basis_structure_linear_recurrence_and_polynomial_bounds.exists_represents_zero_val (h : good_basis_structure_linear_recurrence_and_polynomial_bounds E Λ N M b) (hf : reduced_basis_structure E Λ N Q f lam) :
    ∃ P P' : Matrix (Fin m) (Fin m) F, (∀ a, f a = ∑ i, P a i • b i) ∧ (∀ i, b i = ∑ c, P' i c • f c) ∧
      P * P' = 1 := by
  have hfE : ∀ a, ∃ x : Fin m → F, f a = ∑ i, x i • b i := fun a =>
    nonzero_fibonacci_coefficient h.span_eq (h.subset _ (hf.mem a))
  have h_b_le_e : ∀ i, ∃ x : Fin m → F, b i = ∑ c, x c • f c := fun i =>
    nonzero_fibonacci_coefficient hf.span_eq (h.span_eq ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose P hP using hfE
  choose P' hP' using h_b_le_e
  refine ⟨Matrix.of P, Matrix.of P', hP, hP', Matrix.ext fun a c => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply]
  refine of_s_eq_c hf.linearIndependent (u := f) (x := fun c => ∑ i, P a i * P' i c) (y := fun c => (1 : Matrix (Fin m) (Fin m) F) a c) ?_ c
  calc ∑ c, (∑ i, P a i * P' i c) • f c = f a := by
        rw [hP a]
        simp_rw [hP', Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = _ := by simp [Matrix.one_apply]

private theorem good_basis_structure_linear_recurrence_and_polynomial_bounds.lam_lower_bound_by_M_squared (h : good_basis_structure_linear_recurrence_and_polynomial_bounds E Λ N M b) (hf : reduced_basis_structure E Λ N Q f lam) (a : Fin m) :
    1 ≤ (M : ℝ) ^ 2 * lam a := by
  obtain ⟨x, hx⟩ := nonzero_fibonacci_coefficient h.span_eq (h.subset _ (hf.mem a))
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! H
    exact hf.linearIndependent.ne_zero a (by simp [hx, H])
  obtain ⟨z, hz⟩ := h.integral x (by rw [← hx]; exact hf.mem a) i
  have hM : (M : F) ≠ 0 := by exact_mod_cast h.pos.ne'
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hM hi (by simpa using hz.symm)
  obtain ⟨v, boolean_component_weight⟩ := nonzero_integral_element_has_infinite_place norm_nonneg_z
  have h1 := h.coordinate_norm_upper_bound v x i
  rw [← hx] at h1
  rw [hz, map_mul, InfinitePlace.map_natCast] at boolean_component_weight
  calc (1 : ℝ) ≤ M * v (x i) := boolean_component_weight
    _ ≤ M * (M * lam a) := by gcongr; exact h1.trans (by gcongr; exact hf.norm_le v a)
    _ = _ := by ring

theorem good_basis_structure_linear_recurrence_and_polynomial_bounds.lam_lower_bound_by_inverse_M_squared (h : good_basis_structure_linear_recurrence_and_polynomial_bounds E Λ N M b) (hf : reduced_basis_structure E Λ N Q f lam) (a : Fin m) :
    ((M : ℝ) ^ 2)⁻¹ ≤ lam a := by
  have hM : (0 : ℝ) < M := by exact_mod_cast h.pos
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  exact h.lam_lower_bound_by_M_squared hf a

theorem good_basis_structure_linear_recurrence_and_polynomial_bounds.cost_and_regularization_bounds (h : good_basis_structure_linear_recurrence_and_polynomial_bounds E Λ N M b) (hf : reduced_basis_structure E Λ N Q f lam) (a : Fin m) :
    lam a ≤ Q ^ 2 * (M : ℝ) ^ 2 := by
  obtain ⟨P, P', -, hP', hPP'⟩ := h.exists_represents_zero_val hf
  obtain ⟨N₀, hN₀, h_n0, hΛ⟩ := hf.index
  obtain ⟨i, hi⟩ : ∃ i, P' i a ≠ 0 := by
    by_contra! H
    have := congrFun (congrFun hPP' a) a
    simp [Matrix.mul_apply, H] at this
  obtain ⟨d, hd⟩ := hΛ _ (h.smul_mem i)
  have hda := scaled_coefficient_divisibility hf.linearIndependent (hP' i) hd a
  have hNM : ((N₀ * M : ℕ) : F) ≠ 0 := by exact_mod_cast (Nat.mul_pos hN₀ h.pos).ne'
  have moller_character_formula : d a ≠ 0 := by
    intro h0
    rw [h0] at hda
    exact mul_ne_zero hNM hi (by simpa using hda.symm)
  obtain ⟨v, boolean_component_weight⟩ := nonzero_integral_element_has_infinite_place moller_character_formula
  rw [hda, map_mul, InfinitePlace.map_natCast] at boolean_component_weight
  have h1 := hf.coordinate_norm_upper_bound v (P' i) a
  rw [← hP' i] at h1
  have hM : (0 : ℝ) ≤ M := by positivity
  have hQ : (0 : ℝ) ≤ Q := le_trans (by positivity) h_n0
  have is_homogeneous_3 : 0 ≤ lam a := le_trans (by positivity) (h.lam_lower_bound_by_inverse_M_squared hf a)
  push_cast at boolean_component_weight
  calc lam a ≤ (N₀ * M * v (P' i a)) * lam a := le_mul_of_one_le_left is_homogeneous_3 boolean_component_weight
    _ = N₀ * M * (v (P' i a) * lam a) := by ring
    _ ≤ Q * M * (Q * M) :=
      mul_le_mul (by gcongr) (h1.trans (by gcongr; exact h.norm_le v i)) (by positivity) (by positivity)
    _ = _ := by ring

theorem good_basis_structure_linear_recurrence_and_polynomial_bounds.good_basis_change_of_basis_with_height_bound (h : good_basis_structure_linear_recurrence_and_polynomial_bounds E Λ N M b) (hf : reduced_basis_structure E Λ N Q f lam) :
    ∃ P P' : Matrix (Fin m) (Fin m) F, (∀ a, f a = ∑ i, P a i • b i) ∧ P' * P = 1 ∧
      (∀ a i, ht (P a i) ≤ 5 * Real.log M + 3 * Real.log Q) ∧
      ∀ a i, ht (P' a i) ≤ 5 * Real.log M + 3 * Real.log Q := by
  obtain ⟨P, P', hP, hP', hPP'⟩ := h.exists_represents_zero_val hf
  obtain ⟨N₀, hN₀, h_n0, hΛ⟩ := hf.index
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast h.pos
  have hN : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hQ : (1 : ℝ) ≤ Q := hN.trans h_n0
  have h_log_nonneg_3 := Real.log_nonneg hM
  have h_log_eq := Real.log_nonneg hQ
  have log_bound_2 := Real.log_le_log (by positivity) h_n0
  have hC : Real.log ((M : ℝ) ^ 4 * Q ^ 2) = 4 * Real.log M + 2 * Real.log Q := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have spectrum_map_comp : (1 : ℝ) ≤ (M : ℝ) ^ 4 * Q ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (one_le_pow₀ hQ)
  refine ⟨P, P', hP, mul_eq_one_comm.mp hPP', fun a i => ?_, fun i c => ?_⟩
  · obtain ⟨z, hz⟩ := h.integral (P a) (by rw [← hP a]; exact hf.mem a) i
    refine (height_bound_from_integral_multiple z h.pos hz spectrum_map_comp fun v => ?_).trans (by linarith)
    have h1 := h.coordinate_norm_upper_bound v (P a) i
    rw [← hP a] at h1
    have h2 := (hf.norm_le v a).trans (h.cost_and_regularization_bounds hf a)
    rw [hz, map_mul, InfinitePlace.map_natCast]
    calc (M : ℝ) * v (P a i) ≤ M * (M * (Q ^ 2 * M ^ 2)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  · obtain ⟨d, hd⟩ := hΛ _ (h.smul_mem i)
    have hdc := scaled_coefficient_divisibility hf.linearIndependent (hP' i) hd c
    refine (height_bound_from_integral_multiple (d c) (Nat.mul_pos hN₀ h.pos) hdc spectrum_map_comp fun v => ?_).trans ?_
    · have h1 := hf.coordinate_norm_upper_bound v (P' i) c
      rw [← hP' i] at h1
      have h4 := h.lam_lower_bound_by_M_squared hf c
      have h5 : v (P' i c) ≤ M ^ 2 * (Q * M) := calc
        v (P' i c) ≤ v (P' i c) * (M ^ 2 * lam c) := le_mul_of_one_le_right (by positivity) h4
        _ = M ^ 2 * (v (P' i c) * lam c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans (by gcongr; exact h.norm_le v i)) (by positivity)
      rw [hdc, map_mul, InfinitePlace.map_natCast]
      push_cast
      calc (N₀ * M : ℝ) * v (P' i c) ≤ (Q * M) * (M ^ 2 * (Q * M)) := by gcongr
        _ = _ := by ring
    · push_cast
      rw [hC, Real.log_mul (by positivity) (by positivity)]
      linarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
