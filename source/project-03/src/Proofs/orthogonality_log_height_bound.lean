module
public import Proofs.siegel_lemma_height_bounds
public import Proofs.number_field_embedding_bound
public import Proofs.place_max_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Height

theorem cons_does_not_increase_height_with_unity {F : Type} [Field F] [NumberField F] {n : ℕ} (α : Fin n → F) :
    height_with_unity_prepended (Fin.cons 1 α : Fin (n + 1) → F) ≤ height_with_unity_prepended α := by
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set a : Fin (n + 1 + 1) → F := Fin.cons 1 u with ha
  have hcomp : a = u ∘ (Fin.cons 0 id : Fin (n + 1 + 1) → Fin (n + 1)) := by
    funext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [ha, hu]
    · simp [ha]
  have hne1 : a ≠ 0 := fun h ↦ by simpa [ha] using congrFun h 0
  have hne2 : u ≠ 0 := fun h ↦ by simpa [hu] using congrFun h 0
  have e1 : height_product_height_and_lattice_definitions a = mulHeight a := by
    rw [NumberField.mulHeight_eq hne1]
    rfl
  have e2 : height_product_height_and_lattice_definitions u = mulHeight u := by
    rw [NumberField.mulHeight_eq hne2]
    rfl
  have hle : mulHeight a ≤ mulHeight u := by
    rw [hcomp]
    exact mulHeight_comp_le _ u
  show Real.log (height_product_height_and_lattice_definitions a) / (Module.finrank ℚ F : ℝ) ≤ Real.log (height_product_height_and_lattice_definitions u) / (Module.finrank ℚ F : ℝ)
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (Real.log_le_log (mulHeight_pos a) hle) (Nat.cast_nonneg _)

theorem orthogonality_log_bound_main : orthogonality_log_bound := by
  intro F _ _ n α σ hα q hq y hy hyx
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set γ : F := ∑ j, u j * (y j : F) with hγ
  have h_diag_bound : γ ≠ 0 := by
    intro h
    apply hy
    funext j
    have h0 := Fintype.linearIndependent_iff.mp hα (fun j ↦ (y j : ℚ)) ?_ j
    · simpa using h0
    · calc ∑ j, (y j : ℚ) • u j = γ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Rat.smul_def, Rat.cast_intCast, mul_comm]
        _ = 0 := h
  have e0 : round_scaled_embeddings σ α q 0 = q := rfl
  have e_image_finset : ∀ i : Fin n, round_scaled_embeddings σ α q i.succ = round ((q : ℝ) * σ (α i)) := fun i ↦ rfl
  have hyx' : (y 0 : ℝ) * q + ∑ i : Fin n, (y i.succ : ℝ) * (round ((q : ℝ) * σ (α i)) : ℝ) = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) hyx
    rw [dotProduct, Fin.sum_univ_succ, e0] at h
    simp only [e_image_finset] at h
    push_cast at h
    exact h
  have hs : σ γ = (y 0 : ℝ) + ∑ i : Fin n, σ (α i) * (y i.succ : ℝ) := by
    rw [hγ, map_sum, Fin.sum_univ_succ]
    simp [hu]
  have mul_le_mul_2 : (q : ℝ) * σ γ =
      ∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i))) := by
    have h1 : ∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i))) =
        ∑ i : Fin n, (q : ℝ) * (σ (α i) * (y i.succ : ℝ)) -
          ∑ i : Fin n, (y i.succ : ℝ) * (round ((q : ℝ) * σ (α i)) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, mul_add, Finset.mul_sum, h1]
    linear_combination hyx'
  have h_choose_5 : ∀ j, |(y j : ℝ)| ≤ sup_norm_integer_vector y := fun j ↦ Finite.le_ciSup_of_le j le_rfl
  have hS1 : 1 ≤ sup_norm_integer_vector y := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have h1 : (1 : ℝ) ≤ |(y j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    exact h1.trans (h_choose_5 j)
  have hbound : |(q : ℝ)| * |σ γ| ≤ ((n : ℝ) + 1) * sup_norm_integer_vector y := by
    rw [← abs_mul, mul_le_mul_2]
    calc |∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)))|
        ≤ ∑ i : Fin n, |(y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, sup_norm_integer_vector y * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (h_choose_5 _) ((abs_sub_round _).trans (by norm_num)) (abs_nonneg _)
            (by linarith)
      _ = (n : ℝ) * sup_norm_integer_vector y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ((n : ℝ) + 1) * sup_norm_integer_vector y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hL := number_field_embedding_lower_bound_instance F (Complex.ofRealHom.comp σ) γ h_diag_bound
  have hnorm : ‖(Complex.ofRealHom.comp σ) γ‖ = |σ γ| := by
    rw [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hL
  have hH : height_with_unity_prepended ![γ] ≤ height_with_unity_prepended α + Real.log (((n : ℝ) + 1) * sup_norm_integer_vector y) := by
    have h1 := height_sum_upper_bound_conclusion F (n + 1) u y hy
    have h2 := cons_does_not_increase_height_with_unity α
    rw [← hγ] at h1
    rw [← hu] at h2
    push_cast at h1
    linarith
  have hd : (0 : ℝ) ≤ Module.finrank ℚ F := Nat.cast_nonneg _
  have integral_valued_implies_bounded_denominator : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
  have h_sigma_gamma_pos : 0 < |σ γ| := lt_of_lt_of_le (Real.exp_pos _) hL
  have h_log_discr : -((Module.finrank ℚ F : ℝ) * height_with_unity_prepended ![γ]) ≤ Real.log |σ γ| := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at h
  have log_b_nonneg : Real.log |(q : ℝ)| + Real.log |σ γ| ≤ Real.log ((n : ℝ) + 1) + Real.log (sup_norm_integer_vector y) := by
    rw [← Real.log_mul integral_valued_implies_bounded_denominator.ne' h_sigma_gamma_pos.ne', ← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (mul_pos integral_valued_implies_bounded_denominator h_sigma_gamma_pos) hbound
  have h := mul_le_mul_of_nonneg_left hH hd
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
