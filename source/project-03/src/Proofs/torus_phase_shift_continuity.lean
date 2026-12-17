module
public import Proofs.root_of_unity_height_approx

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open Complex

private lemma torus_is_compact (n : ℕ) : IsCompact {x : Fin n → ℂ | all_unit_modulus x} := by
  have h : {x : Fin n → ℂ | all_unit_modulus x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [all_unit_modulus, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere _ _

private lemma integer_power_continuous_on_torus {n : ℕ} (k : Fin n) (p : ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => x k ^ p) {x | all_unit_modulus x} :=
  (continuous_apply k).continuousOn.zpow₀ p fun x hx => Or.inl fun h => by
    have h1 : ‖x k‖ = 1 := hx k
    rw [h, norm_zero] at h1
    exact zero_ne_one h1

private lemma monomial_continuous_on_torus {n : ℕ} (b : Fin n → ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => monomial_product_height_and_lattice_definitions x b) {x | all_unit_modulus x} := by
  unfold monomial_product_height_and_lattice_definitions
  exact continuousOn_finsetProd _ fun k _ => integer_power_continuous_on_torus k (b k)

private lemma trig_polynomial_continuous_on_torus {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (D : ℕ)
    (t : ℝ) :
    ContinuousOn (fun x => (linear_combination_monomials_height_and_lattice_definitions c e x).re + t * symmetric_power_sum_real D x) {x | all_unit_modulus x} := by
  unfold linear_combination_monomials_height_and_lattice_definitions symmetric_power_sum_real
  refine ContinuousOn.add (continuous_re.comp_continuousOn ?_) (continuousOn_const.mul ?_)
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (monomial_continuous_on_torus _)
  · exact continuousOn_finsetSum _ fun k _ => continuous_re.comp_continuousOn
      ((integer_power_continuous_on_torus k _).add (integer_power_continuous_on_torus k _))

private def torus_phase_shift {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) : Fin n → ℂ :=
  fun k => x k * cexp (θ * ((δ k : ℂ) * I))

private lemma phase_shift_preserves_torus {n : ℕ} {x : Fin n → ℂ} (hx : all_unit_modulus x) (δ : Fin n → ℤ)
    (θ : ℝ) : all_unit_modulus (torus_phase_shift x δ θ) := by
  intro k
  have h : (θ : ℂ) * ((δ k : ℂ) * I) = ((θ * δ k : ℝ) : ℂ) * I := by push_cast; ring
  change ‖x k * cexp (θ * ((δ k : ℂ) * I))‖ = 1
  rw [norm_mul, hx k, h, norm_exp_ofReal_mul_I, one_mul]

private lemma phase_shift_zero_identity {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) : torus_phase_shift x δ 0 = x := by
  funext k
  simp [torus_phase_shift]

private lemma phase_shift_power_rule {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) (k : Fin n)
    (p : ℤ) : torus_phase_shift x δ θ k ^ p = x k ^ p * cexp (θ * (((p * δ k : ℤ) : ℂ) * I)) := by
  change (x k * cexp (θ * ((δ k : ℂ) * I))) ^ p = _
  rw [mul_zpow, ← exp_int_mul]
  congr 2
  push_cast
  ring

private lemma phase_shift_monomial_rule {n : ℕ} (x : Fin n → ℂ) (δ b : Fin n → ℤ) (θ : ℝ) :
    monomial_product_height_and_lattice_definitions (torus_phase_shift x δ θ) b =
      monomial_product_height_and_lattice_definitions x b * cexp (θ * (((∑ k, b k * δ k : ℤ) : ℂ) * I)) := by
  simp only [monomial_product_height_and_lattice_definitions, phase_shift_power_rule, Finset.prod_mul_distrib, ← exp_sum]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

private lemma exp_sum_derivative_at_zero {ι : Type*} (S : Finset ι) (a r : ι → ℂ) :
    HasDerivAt (fun θ : ℝ => ∑ i ∈ S, a i * cexp (θ * (r i * I)))
      (∑ i ∈ S, a i * (r i * I)) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * (r i * I)) (1 * (r i * I)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const _
  simpa using h1.cexp.const_mul (a i)

private lemma phase_shift_trig_polynomial_rule {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    linear_combination_monomials_height_and_lattice_definitions c e (torus_phase_shift x δ θ) = ∑ i, c i * monomial_product_height_and_lattice_definitions x (e i) *
      cexp (θ * (((∑ k, e i k * δ k : ℤ) : ℂ) * I)) := by
  simp only [linear_combination_monomials_height_and_lattice_definitions, phase_shift_monomial_rule, mul_assoc]

private lemma phase_shift_power_sum_rule {s : ℕ} (D : ℕ) (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    symmetric_power_sum_real D (torus_phase_shift x δ θ) =
      (∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
        ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I))).re := by
  simp only [symmetric_power_sum_real, phase_shift_power_rule, ← Finset.sum_add_distrib, re_sum]

private lemma unit_circle_neg_power_eq_conj {z : ℂ} (hz : ‖z‖ = 1) (D : ℕ) :
    z ^ (-(D : ℤ)) = (starRingEnd ℂ) (z ^ (D : ℤ)) := by
  have h : normSq (z ^ (D : ℤ)) = 1 := by
    rw [normSq_eq_norm_sq, norm_zpow, hz, one_zpow, one_pow]
  rw [zpow_neg, inv_def, h, inv_one, ofReal_one, mul_one]

private lemma imaginary_part_sylvester_identity (S w : ℂ) (D : ℕ) {t : ℝ} (ht : 0 < t) (hD : D ≠ 0)
    (h1 : (I * S).im = 0) (h2 : (I * S + t * (I * D * (w - (starRingEnd ℂ) w))).re = 0) :
    w - (starRingEnd ℂ) w = -(1 / (t * D)) * S := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  simp at h1 h2
  apply Complex.ext
  · simp [h1]
  · simp [h1]
    field_simp
    linarith

theorem optimization_root_of_unity_existence : optimization_root_of_unity_condition := by
  intro s m c e finrank_eq_3 D t ht
  have kernel_nonzero : ({x | all_unit_modulus x} : Set (Fin s → ℂ)).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  obtain ⟨x, h_prod_ne_zero, exists_orthogonal_nilpotent_element⟩ :=
    (torus_is_compact s).exists_isMinOn kernel_nonzero (trig_polynomial_continuous_on_torus c e D t)
  refine ⟨x, h_prod_ne_zero, fun y hy => exists_orthogonal_nilpotent_element hy, fun j => ?_⟩
  set S := ∑ i, (e i j : ℂ) * c i * monomial_product_height_and_lattice_definitions x (e i) with hS
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp
  set δ : Fin s → ℤ := Pi.single j 1 with hδ
  have hsum : ∀ b : Fin s → ℤ, ∑ k, b k * δ k = b j := by
    intro b
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
  set F : ℝ → ℂ := fun θ => linear_combination_monomials_height_and_lattice_definitions c e (torus_phase_shift x δ θ) with hF
  have h_exists_f_3 : HasDerivAt F (I * S) 0 := by
    have h := exp_sum_derivative_at_zero Finset.univ (fun i => c i * monomial_product_height_and_lattice_definitions x (e i))
      (fun i => ((∑ k, e i k * δ k : ℤ) : ℂ))
    simp only [hsum] at h
    convert h using 1
    · funext θ
      simp only [hF, phase_shift_trig_polynomial_rule, hsum]
    · rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  set P : ℝ → ℂ := fun θ =>
    ∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
      ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I)) with hP
  have h_divides_2 : HasDerivAt P (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ)))) 0 := by
    have h := (exp_sum_derivative_at_zero Finset.univ (fun k => x k ^ (D : ℤ))
      (fun k => (((D : ℤ) * δ k : ℤ) : ℂ))).add
      (exp_sum_derivative_at_zero Finset.univ (fun k => x k ^ (-(D : ℤ)))
      (fun k => ((-(D : ℤ) * δ k : ℤ) : ℂ)))
    convert h using 1
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk],
      Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
    ring
  have hG : HasDerivAt (fun θ => (F θ + t * P θ).re)
      ((I * S + t * (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ))))).re) 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h_exists_f_3.add (h_divides_2.const_mul (t : ℂ)))
  have hloc : IsLocalMin (fun θ => (F θ + t * P θ).re) 0 := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have key : ∀ θ' : ℝ, (F θ' + t * P θ').re =
        (linear_combination_monomials_height_and_lattice_definitions c e (torus_phase_shift x δ θ')).re + t * symmetric_power_sum_real D (torus_phase_shift x δ θ') := by
      intro θ'
      simp only [hF, hP, phase_shift_power_sum_rule, add_re, re_ofReal_mul]
    change (F 0 + t * P 0).re ≤ (F θ + t * P θ).re
    rw [key, key, phase_shift_zero_identity]
    exact exists_orthogonal_nilpotent_element (phase_shift_preserves_torus h_prod_ne_zero δ θ)
  have h2 := hloc.hasDerivAt_eq_zero hG
  have h1 : (I * S).im = 0 := by
    have hc : HasDerivAt (fun θ => (F θ).im) (I * S).im 0 :=
      imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h_exists_f_3
    have hz : (fun θ => (F θ).im) = fun _ => (0 : ℝ) := by
      funext θ
      exact finrank_eq_3 _ (phase_shift_preserves_torus h_prod_ne_zero δ θ)
    rw [hz] at hc
    exact hc.unique (hasDerivAt_const _ _)
  rw [unit_circle_neg_power_eq_conj (h_prod_ne_zero j)] at h2 ⊢
  exact imaginary_part_sylvester_identity S _ D ht hD.ne' h1 h2

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
