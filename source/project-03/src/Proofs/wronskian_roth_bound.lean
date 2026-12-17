import Proofs.germ_height_bound
import Proofs.finsum_log_bound_split
import Proofs.size_tower_growth_bounds

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility)

namespace valuation_derivation_wronskian

private theorem valuation_inv_eq_inv_val {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {x : K}
    (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hi
  rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem derivative_of_aeval_degree_and_log_height_estimates {K ι : Type} [Field K] [CharZero K] [Fintype ι] (d : Derivation ℚ K K)
    (g : ι → K) (P : MvPolynomial ι ℤ) : d (aeval g P) = ∑ i, aeval g (pderiv i P) * d (g i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n =>
    have h : aeval g (C n : MvPolynomial ι ℤ) = algebraMap ℚ K (n : ℚ) := by simp
    rw [h, d.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have h1 : ∀ j, aeval g (pderiv j (p * X i)) =
        aeval g (pderiv j p) * g i + if i = j then aeval g p else 0 := by
      intro j
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem binomial_coefficient_bounds_3 (a : ℕ) : 1 ≤ threshold_power a 2 ∧ threshold_power a 2 + threshold_power a 2 + 1 ≤ threshold_power a 3 := by
  unfold threshold_power
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  set c := 1000 * (a + 1)
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  have h2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : c ^ 3 = c * c ^ 2 := by ring
  nlinarith

private theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem germ_monotonicity_germ_valuation_monotonicity {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k) (hL : L ≤ L') (hc : L' + threshold_power a k' ≤ L + threshold_power a k) :
    𝒢.valuation_compatibility_state_machine_expansion a X L' k' := by
  obtain ⟨hs, ha, hX, hH⟩ := h
  refine ⟨hs, ha.trans hL, hX, fun H kernel_nonzero hS => hH H kernel_nonzero ⟨hS.1.trans (size_monotone_inductive_step_arithmetic hc), ?_⟩⟩
  exact hS.2.trans (Nat.pow_le_pow_right (by omega) (size_monotone_inductive_step_arithmetic hc))

private theorem wronskian_product_formula {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (u : Fin s → K) : wronskian_determinant_diophantine_approximation_framework_2_2 D u = (Matrix.of fun a i => D a (u i)).det * ∏ i, (u i)⁻¹ := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext a i
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

end valuation_derivation_wronskian

open valuation_derivation_wronskian in
theorem main_theorem_assembly_height_bound_roth_theorem : valuation_derivation_wronskian := by
  intro hPL hr_applied h_reg_cond h_intro_ctx e err hDF F _ _ 𝒢 n a L β Φ hsn hR hβ hΦ hreg
  classical
  obtain ⟨norm_inv_two_complex_le_one, hc3⟩ := binomial_coefficient_bounds_3 a
  have hsa : 𝒢.s ≤ a := hR.1
  have valuation_compat : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 2 :=
    germ_monotonicity_germ_valuation_monotonicity hR le_rfl (by have := function_monotone_in_k a (show 2 ≤ 3 by norm_num); omega)
  have r_nonneg : 𝒢.valuation_compatibility_state_machine_expansion a 2 L 0 := germ_monotonicity_germ_valuation_monotonicity hR le_rfl (by simp only [tower_base_zero]; omega)
  have h_valuation_compat_2 : 𝒢.valuation_compatibility_state_machine_expansion a 2 (L + threshold_power a 2) 2 := germ_monotonicity_germ_valuation_monotonicity hR (by omega) (by omega)
  have expansion_zero_level : 𝒢.valuation_compatibility_state_machine_expansion a 2 (L + threshold_power a 2 + threshold_power a 2) 0 :=
    germ_monotonicity_germ_valuation_monotonicity hR (by omega) (by simp only [tower_base_zero]; omega)
  have apply_field := hr_applied F 𝒢 a 2 L
  have valuation_conditions_2 : ∀ i, 𝒢.constrained_simplex 2 L (𝒢.T i) := (apply_field.2.1 le_rfl).2
  have h_d_in_adjoin : ∀ s i, 𝒢.constrained_simplex 2 L (𝒢.D s (𝒢.T i)) := (apply_field.2.1 le_rfl).1.2
  have h_mem_4 : ∀ i, 𝒢.T i ∈ 𝒢.z.A := 𝒢.mem
  have valuation_cond_step : ∀ s (f : 𝒢.K), 𝒢.constrained_simplex 2 L f → 𝒢.constrained_simplex 2 (L + threshold_power a 2) (𝒢.D s f) :=
    fun s f hf => apply_field.2.2.2.2.2.1 f (𝒢.D s) valuation_compat hf (h_d_in_adjoin s)
  have coefficients_realizable_as_mvpolynomials : ∀ u : Φ, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, choice_admissibility 2 (size (L + threshold_power a 2)) P ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (u : 𝒢.K) 𝒢.T) P = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (u : 𝒢.K) 𝒢.T)) (pderiv none P) ≠ 0 := by
    intro u
    refine (h_intro_ctx F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a 2 L u valuation_compat 𝒢.basis.1 valuation_conditions_2 (hreg u u.2) fun d hd => ?_
    rw [apply_field.2.2.1 d]
    simp [hd]
  choose P coeff_realizable_witness h_realizable h_coeff_realizable using coefficients_realizable_as_mvpolynomials
  let x : Fin 𝒢.s ⊕ Φ → F := Sum.elim (fun i => 𝒢.z.val (𝒢.T i)) fun u => 𝒢.z.val (u : 𝒢.K)
  let v : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0) fun u => 𝒢.z.val (𝒢.D s (u : 𝒢.K))
  let f : Φ → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ Φ := fun l o => o.elim (.inr l) .inl
  have hf : ∀ l, Function.Injective (f l) := by
    intro l o₁ o₂ h
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · exact absurd h (by simp [f])
    · exact absurd h (by simp [f])
    · simp only [f, Option.elim_some, Sum.inl.injEq] at h
      rw [h]
  have hxf : ∀ l, x ∘ f l = fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (l : 𝒢.K) 𝒢.T) := by
    intro l
    funext o
    cases o <;> rfl
  have hgA : ∀ (l : Φ) (o : Option (Fin 𝒢.s)), o.elim (l : 𝒢.K) 𝒢.T ∈ 𝒢.z.A := by
    intro l o
    cases o with
    | none => exact (hreg l l.2).1
    | some t => exact h_mem_4 t
  have complex_sign_to_zmod2 : ∀ (l : Φ) (Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ), aeval (x ∘ f l) Q =
      𝒢.z.val (aeval (fun o : Option (Fin 𝒢.s) => o.elim (l : 𝒢.K) 𝒢.T) Q) := by
    intro l Q
    rw [hxf, (aeval_val_commutes 𝒢.z _ (hgA l) Q).2]
    rfl
  have hdiag : ∀ l, rename_option_to_sum P l = rename (f l) (P l) := fun _ => rfl
  have hpd : ∀ l o, pderiv (f l o) (rename_option_to_sum P l) = rename (f l) (pderiv o (P l)) :=
    fun l o => by rw [hdiag, pderiv_rename (hf l)]
  have h_pderiv_zero : ∀ (l j : Φ), j ≠ l → pderiv (.inr j) (rename_option_to_sum P l) = 0 := by
    intro l j hjl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (P l) hm)
    cases o with
    | none => exact hjl (Sum.inr_injective ho).symm
    | some t => cases ho
  have house_zero_eq_zero_house_function_and_theta_polynomials : 𝒢.z.val 0 = 0 := valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations 𝒢.z
  have htan : trivial_square_zero_spec (rename_option_to_sum P) x v := by
    refine ⟨fun l => ?_, ?_, fun _ _ => rfl, fun s l => ?_⟩
    · rw [hdiag, aeval_rename, complex_sign_to_zmod2, h_realizable, house_zero_eq_zero_house_function_and_theta_polynomials]
    · have hM : (Matrix.of fun i j : Φ => aeval x (pderiv (.inr j) (rename_option_to_sum P i))) =
          Matrix.diagonal fun i => aeval (x ∘ f i) (pderiv none (P i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
          rw [show (Sum.inr i : Fin 𝒢.s ⊕ Φ) = f i none from rfl, hpd, aeval_rename]
        · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, h_pderiv_zero i j (Ne.symm hij), map_zero]
      rw [hM, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hxf]
      exact h_coeff_realizable i
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single l (fun j _ hj => by rw [h_pderiv_zero l j hj, map_zero, mul_zero]) (by simp)]
      have hinl : ∀ t, pderiv (Sum.inl t) (rename_option_to_sum P l) = rename (f l) (pderiv (some t) (P l)) :=
        fun t => hpd l (some t)
      have hinr : pderiv (Sum.inr l) (rename_option_to_sum P l) = rename (f l) (pderiv none (P l)) := hpd l none
      simp only [hinl, hinr, aeval_rename, complex_sign_to_zmod2]
      simp only [v, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      set g : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim (l : 𝒢.K) 𝒢.T
      have hchain := derivative_of_aeval_degree_and_log_height_estimates (𝒢.D s) g (P l)
      rw [h_realizable l, map_zero, Fintype.sum_option] at hchain
      have dual_orthogonality : ∀ t, 𝒢.D s (𝒢.T t) = if s = t then 1 else 0 := 𝒢.dual s
      have hg0 : g none = l := rfl
      have hgs : ∀ t, g (some t) = 𝒢.T t := fun _ => rfl
      simp only [hg0, hgs, dual_orthogonality, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hchain
      have hA1 := (aeval_val_commutes 𝒢.z g (hgA l) (pderiv none (P l))).1
      have hA2 := (aeval_val_commutes 𝒢.z g (hgA l) (pderiv (some s) (P l))).1
      have hDA : 𝒢.D s (l : 𝒢.K) ∈ 𝒢.z.A := (valuation_cond_step s _ (hreg l l.2)).1
      have := congrArg 𝒢.z.val hchain
      rw [house_zero_eq_zero_house_function_and_theta_polynomials, add_preserves_val 𝒢.z (mul_mem hA1 hDA) hA2, valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z hA1 hDA] at this
      linear_combination -this
  rcases hDF n β (Fin 𝒢.s) Φ P (by simpa using hsn) (by simpa using hΦ)
    (fun l => ⟨(coeff_realizable_witness l).1.trans (le_trans (by rfl) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this)),
      (coeff_realizable_witness l).2.trans (Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this))⟩) F x v htan with hE | log_bound
  · exact Or.inl hE
  refine Or.inr fun N ℓ hℓ hfr => ?_
  choose U h_fr_witness fractal_witness h_fr_choose using hfr
  have v_le_bound_expr : ∀ (u : Fin 𝒢.s → 𝒢.K) (hu : ∀ i, u i ∈ Φ), wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u ≠ 0 →
      cauchy_determinant x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u) ∧
        cauchy_determinant x v (fun t => .inr ⟨u t, hu t⟩) ≠ 0 := by
    intro u hu left_kernel_of_one_minus_eps
    have h_valuation_conditions_3 : ∀ i, 𝒢.constrained_simplex 2 L (u i) := fun i => hreg _ (hu i)
    have hu0 : ∀ i, u i ≠ 0 := by
      intro i h0
      apply left_kernel_of_one_minus_eps
      unfold wronskian_determinant_diophantine_approximation_framework_2_2
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hinv : ∀ i, 𝒢.constrained_simplex 2 (L + 1) (u i)⁻¹ := fun i => (apply_field.2.2.2.2.1 (u i) r_nonneg (h_valuation_conditions_3 i)).2
    have h_z_nonzero : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => (apply_field.2.2.2.2.1 (u i) r_nonneg (h_valuation_conditions_3 i)).1 (hu0 i)
    have h_dual_deriv_2 : ∀ b i, 𝒢.constrained_simplex 2 (L + threshold_power a 2) (𝒢.D b (u i)) := fun b i => valuation_cond_step b _ (h_valuation_conditions_3 i)
    have h_in_z_a : ∀ b i, (Matrix.of fun b i => 𝒢.D b (u i) / u i) b i ∈ 𝒢.z.A := fun b i => by
      rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (h_dual_deriv_2 b i).1 (hinv i).1
    have heq : cauchy_determinant x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 𝒢.D u) := by
      unfold cauchy_determinant wronskian_determinant_diophantine_approximation_framework_2_2
      rw [(val_determinant 𝒢.z _ h_in_z_a).2]
      congr 1
      ext b i
      simp only [Matrix.of_apply, Matrix.map_apply, v, x, Sum.elim_inr, div_eq_mul_inv]
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (h_dual_deriv_2 b i).1 (hinv i).1, valuation_inv_eq_inv_val 𝒢.z (h_valuation_conditions_3 i).1 (hinv i).1 (hu0 i)]
    refine ⟨heq, ?_⟩
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => 𝒢.D b (u i)
    have det_bound_divisibility := (h_reg_cond F 𝒢 a 2 (L + threshold_power a 2) h_valuation_compat_2).2.1 (Fin 𝒢.s) M (by simpa using hsa)
      fun b i => h_dual_deriv_2 b i
    have hJ' := left_kernel_of_one_minus_eps
    rw [wronskian_product_formula] at hJ'
    have h_scalar_det_zero : 𝒢.z.val M.det ≠ 0 :=
      ((hr_applied F 𝒢 a 2 (L + threshold_power a 2 + threshold_power a 2)).2.2.2.2.1 _ expansion_zero_level det_bound_divisibility.1).1 (left_ne_zero_of_mul hJ')
    have H_product_rule := val_finprod 𝒢.z Finset.univ (fun i => (u i)⁻¹) fun i _ => (hinv i).1
    rw [heq, wronskian_product_formula, valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z det_bound_divisibility.1.1 H_product_rule.1, H_product_rule.2]
    refine mul_ne_zero h_scalar_det_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [valuation_inv_eq_inv_val 𝒢.z (h_valuation_conditions_3 i).1 (hinv i).1 (hu0 i)]
    exact inv_ne_zero (h_z_nonzero i)
  let B := {I : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ // cauchy_determinant x v I ≠ 0}
  let c : theory_with_continuous_lub F → B := fun w => ⟨fun t => .inr ⟨U w t, h_fr_witness w t⟩, (v_le_bound_expr (U w) (h_fr_witness w) (fractal_witness w)).2⟩
  have hxB : ∀ (I : B) t, x (I.1 t) ≠ 0 := by
    intro I t h0
    apply I.2
    unfold cauchy_determinant
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]
  have key := frames_log_sum_bounds.log_sum_bound_number_field hPL (fun I : B => cauchy_determinant x v I.1)
    (fun (I : B) t => x (I.1 t)) (fun I => I.2) hxB c N ℓ hℓ fun w => by
      have h := h_fr_choose w
      rw [← (v_le_bound_expr (U w) (h_fr_witness w) (fractal_witness w)).1] at h
      exact h
  have hF := log_bound (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) (fun w => (c _).2)
    fun w => (c _).2
  change _ ≤ 1 / 2 ^ β * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) + _ at hF
  have bilinear_form_sub_left : height_sum_diophantine_approximation_framework_2_2 (fun I : B => cauchy_determinant x v I.1) (fun (I : B) t => x (I.1 t))
      (fun w => c (.inl w)) (fun w => c (.inr w)) = height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s))
      (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) := rfl
  linarith

end bounded_height_framework.V.height_bound_roth_theorem
