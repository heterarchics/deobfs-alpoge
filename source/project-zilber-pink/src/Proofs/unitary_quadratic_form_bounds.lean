import Proofs.gaussian_kernel_bounds

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem hermite_reduction_conditions.gen_set_at_j (h : hermite_reduction_conditions Ω) : weighted_homogeneous_support_condition (2 * (g + 1).factorial) Ω := by
  intro x
  have h1 := h.hermite.form x
  have h2 : ∑ i, x i ^ 2 ≤ 2 * ∑ i, (Ω.map im) i i * x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := h.specific_sequence_norm_bound i
    rw [map_apply]
    nlinarith [sq_nonneg (x i)]
  rw [imaginary_quadratic_form_matrix_quadratic_forms]
  push_cast
  linarith

theorem hermite_reduction_conditions.symm_implies (h : hermite_reduction_conditions Ω) : pure_shimura_bounds_composite_structure Ω := h.gen_set_at_j.symm_implies h.symm

theorem hermite_reduction_conditions.quadratic_form_upper_bound_matrix_quadratic_forms (h : hermite_reduction_conditions Ω) {v : Fin g → ℝ} {r : ℝ} (boolean_component_weight : ∀ i, |v i| ≤ r) :
    imaginary_quadratic_form_matrix_quadratic_forms Ω v ≤ g ^ 2 * r ^ 2 * trace_imaginary Ω := by
  have h1 : ∀ i j, v i * ((Ω i j).im * v j) ≤ g * r ^ 2 * (Ω j j).im := fun i j => by
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    have hr : 0 ≤ r := (abs_nonneg _).trans (boolean_component_weight i)
    calc v i * ((Ω i j).im * v j) ≤ |v i| * (|(Ω i j).im| * |v j|) := by
          rw [← abs_mul, ← abs_mul]; exact le_abs_self _
      _ ≤ r * (g * (Ω j j).im * r) := by
          have := (abs_nonneg _).trans hs
          gcongr
          exacts [boolean_component_weight i, boolean_component_weight j]
      _ = _ := by ring
  calc imaginary_quadratic_form_matrix_quadratic_forms Ω v = ∑ i, ∑ j, v i * ((Ω i j).im * v j) := by
        simp [imaginary_quadratic_form_matrix_quadratic_forms, dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ _i : Fin g, ∑ j, g * r ^ 2 * (Ω j j).im :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, trace_imaginary]
        ring

theorem hermite_reduction_conditions.quadratic_form_lower_bound_matrix_quadratic_forms (h : hermite_reduction_conditions Ω) {v : Fin g → ℝ} (boolean_component_weight : ∀ i, 1 / 4 ≤ |v i|) :
    trace_imaginary Ω / (16 * (g + 1).factorial) ≤ imaginary_quadratic_form_matrix_quadratic_forms Ω v := by
  have h1 := h.hermite.form v
  have h2 : trace_imaginary Ω ≤ 16 * ∑ i, (Ω.map im) i i * v i ^ 2 := by
    rw [Finset.mul_sum, trace_imaginary]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := h.specific_sequence_norm_bound i
    have h4 : (1 / 4 : ℝ) ^ 2 ≤ v i ^ 2 := by
      rw [← sq_abs (v i)]
      exact pow_le_pow_left₀ (by norm_num) (boolean_component_weight i) 2
    rw [map_apply]
    nlinarith
  rw [div_le_iff₀ (by positivity), imaginary_quadratic_form_matrix_quadratic_forms]
  linarith

theorem unitary_set_is_closed (g : ℕ) : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | hermite_reduction_conditions Ω} := by
  have e : {Ω : Matrix (Fin g) (Fin g) ℂ | hermite_reduction_conditions Ω} = {Ω | Ωᵀ = Ω} ∩ (⋂ i, ⋂ j, {Ω | |(Ω i j).re| ≤ 1 / 2}) ∩
      (⋂ i, {Ω | 1 / 2 ≤ (Ω i i).im}) ∩ (⋂ i, ⋂ j, {Ω | |(Ω i j).im| ≤ (g : ℝ) * (Ω j j).im}) ∩
      ⋂ x : Fin g → ℝ, {Ω | ∑ i, (Ω i i).im * x i ^ 2 ≤
        (g + 1).factorial * ∑ i, x i * ∑ j, (Ω i j).im * x j} := by
    ext Ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨h.symm, h.re_bound⟩, h.specific_sequence_norm_bound⟩, h.hermite.size⟩, h.hermite.form⟩,
      fun h => ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  refine ((((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop)

theorem symm_matrix_set_isCompact (g : ℕ) (T : ℝ) :
    IsCompact {Ω : Matrix (Fin g) (Fin g) ℂ | hermite_reduction_conditions Ω ∧ trace_imaginary Ω ≤ T} := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
      Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (s := Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
    Metric.closedBall (0 : ℂ) (1 / 2 + g * T)) hK ?_ ?_
  · have hc : IsClosed {Ω : Matrix (Fin g) (Fin g) ℂ | trace_imaginary Ω ≤ T} :=
      isClosed_le (by unfold trace_imaginary; fun_prop) continuous_const
    exact (unitary_set_is_closed g).inter hc
  · rintro Ω ⟨h, hT⟩ i - j -
    have h1 : (Ω j j).im ≤ T := (Finset.single_le_sum (f := fun i => (Ω i i).im)
      (fun i _ => le_trans (by norm_num) (h.specific_sequence_norm_bound i)) (Finset.mem_univ j)).trans hT
    have hs : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.re_bound i j) (hs.trans ?_))
    gcongr

end matrix_quadratic_forms
