import Proofs.main_approximation_theorem

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures MvPolynomial

namespace adelic_implies_main

variable {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q]

omit [NumberField E] in
lemma aeval_commutes_with_up {ι : Type} (x : ι → E) (p : MvPolynomial ι ℤ) :
    aeval (fun i => up (x i)) p = up (aeval x p) :=
  MvPolynomial.aeval_algebraMap_apply dual_algebraic_closure_Q x p

lemma commutes_with_up {s : ℕ} (b w : Fin s → E) (π : Fin s × Fin s) :
    conditional_on_K_parameters (fun i => up (b i)) (fun i => up (w i)) π = up (conditional_on_K_parameters b w π) := by
  simp [conditional_on_K_parameters]

lemma swap_sum_components {v : AbsoluteValue dual_algebraic_closure_Q ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (frame_derivative_formula : ∀ a : E, v (up a) = l a ^ t) (x y : E) :
    (v (up x) ≤ v (up y) ↔ l x ≤ l y) ∧ (v (up x) < v (up y) ↔ l x < l y) := by
  rw [frame_derivative_formula, frame_derivative_formula]
  exact ⟨Real.rpow_le_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht,
    Real.rpow_lt_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht⟩

lemma lift_preservation {v : AbsoluteValue dual_algebraic_closure_Q ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (frame_derivative_formula : ∀ a : E, v (up a) = l a ^ t) {s r : ℕ} (b : Fin s → E) (u : Fin r → Fin s → E) (p : ℕ)
    (h : hyperbolic_graph_data l b u p) : hyperbolic_graph_data v (fun i => up (b i)) (fun a i => up (u a i)) p := by
  have le := fun x y => (swap_sum_components ht frame_derivative_formula x y).1
  have lt := fun x y => (swap_sum_components ht frame_derivative_formula x y).2
  have eq : ∀ x y : E, v (up x) = v (up y) → l x = l y := fun x y h =>
    le_antisymm ((le x y).1 h.le) ((le y x).1 h.ge)
  have e1 : v (up (1 : E)) = 1 := by simp
  have l1 : l (1 : E) = 1 := map_one l
  obtain ⟨⟨ρ, c0, h1, h2, h3⟩, hc, hu, hr⟩ := h
  refine ⟨⟨fun a => up (ρ a), fun π => up (c0 π), fun a => ?_, fun π => ?_, fun a π => ?_⟩,
    fun a i => ?_, fun a i hi => ?_, fun a i j l' hj hl heq => ?_⟩
  · have hx : (p : dual_algebraic_closure_Q) * up (ρ a) = up ((p : E) * ρ a) := by simp
    show v ((p : dual_algebraic_closure_Q) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h1 a).trans_eq l1.symm)).trans_eq e1
  · exact ((le _ 1).2 ((h2 π).trans_eq l1.symm)).trans_eq e1
  · have hx : conditional_on_K_parameters (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a) =
        up (conditional_on_K_parameters b (u a) π - c0 π * ρ a) := by simp [conditional_on_K_parameters]
    show v (conditional_on_K_parameters (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h3 a π).trans_eq l1.symm)).trans_eq e1
  · have hx : (p : dual_algebraic_closure_Q) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : dual_algebraic_closure_Q) * up (u a i)) ≤ v (up (b i))
    rw [hx]; exact (le _ _).2 (hc a i)
  · have h_coeff_eq_15 : l (b i) = 1 := (eq (b i) 1 (hi.trans e1.symm)).trans l1
    have hx : (p : dual_algebraic_closure_Q) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : dual_algebraic_closure_Q) * up (u a i)) < 1
    rw [hx]; exact ((lt _ 1).2 ((hu a i h_coeff_eq_15).trans_eq l1.symm)).trans_eq e1
  · have hb1 : up (b i) - up (b j) = up (b i - b j) := by simp
    have hb2 : up (b i) - up (b l') = up (b i - b l') := by simp
    have heq' : l (b i - b j) = l (b i - b l') := eq _ _ (by rw [← hb1, ← hb2]; exact heq)
    have hx : (p : dual_algebraic_closure_Q) * (conditional_on_K_parameters (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        conditional_on_K_parameters (fun i => up (b i)) (fun i => up (u a i)) (i, l')) =
        up ((p : E) * (conditional_on_K_parameters b (u a) (i, j) - conditional_on_K_parameters b (u a) (i, l'))) := by simp [conditional_on_K_parameters]
    show v ((p : dual_algebraic_closure_Q) * (conditional_on_K_parameters (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        conditional_on_K_parameters (fun i => up (b i)) (fun i => up (u a i)) (i, l'))) < 1
    rw [hx]; exact ((lt _ 1).2 ((hr a i j l' hj hl heq').trans_eq l1.symm)).trans_eq e1

end adelic_implies_main

open adelic_implies_main in
theorem main_result_holds_2 : adelic_implies_main := by
  intro bounded_complexity_polynomial_closure h_intro_var hE d s A ε hε
  obtain ⟨D, hD⟩ := h_intro_var d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, h_z_nonneg, morphism_evaluation_at_points⟩ := hE D s A (ε / (s * D + 1)) hε'
  refine ⟨Z, h_z_nonneg, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, h_one_le_pow_5, hFE, h_b_le_e, hγ⟩ := hD F hF b hb
  choose b' hb' using h_b_le_e
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have kernel_nonzero : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨implies_sum_bounds, inv_decomp_hypotheses⟩, q_exists, quad_bound, bounding_constant_existence_2⟩ := morphism_evaluation_at_points E b' h_one_le_pow_5 hinj kernel_nonzero
  have h_alg_indep_apply : 0 ≤ ht (fun i => up (b' i)) :=
    (bounded_complexity_polynomial_closure.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (bounded_complexity_polynomial_closure.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_one_le_pow_5) h_alg_indep_apply
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v frame_derivative_formula p hp hvp => ?_⟩⟩
  · have k_nonneg : aeval b' p = 0 := (algebraMap E dual_algebraic_closure_Q).injective (by rw [map_zero, ← h0]; exact (aeval_commutes_with_up b' p).symm)
    have := implies_sum_bounds a p hp k_nonneg
    have hg : ∀ i, braid_vector (fun i => up (b' i)) p i = up (braid_vector b' p i) := fun i => aeval_commutes_with_up b' (pderiv i p)
    calc ∑ i, up (u a i) * braid_vector (fun i => up (b' i)) p i = ∑ i, up (u a i * braid_vector b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * braid_vector b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E dual_algebraic_closure_Q)
  · rcases inv_decomp_hypotheses n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := aeval_commutes_with_up (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E dual_algebraic_closure_Q))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := dual_algebraic_closure_Q)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E dual_algebraic_closure_Q).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← q_exists φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := quad_bound (InfinitePlace.mk (σ.comp (algebraMap E dual_algebraic_closure_Q))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E dual_algebraic_closure_Q)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (conditional_on_K_parameters (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E dual_algebraic_closure_Q)) (conditional_on_K_parameters b' (u a) π)‖ := by rw [commutes_with_up]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := bounded_complexity_polynomial_closure.restrict E v frame_derivative_formula ⟨p, hp.ne_zero, hvp⟩
    have ring_equiv_mul_div_identity : l (p : E) < 1 := by
      have := (swap_sum_components ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact lift_preservation ht htv b' u p (bounding_constant_existence_2 l p hp ring_equiv_mul_div_identity)

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
