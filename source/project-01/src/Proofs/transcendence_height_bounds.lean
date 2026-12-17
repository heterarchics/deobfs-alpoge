import Proofs.theta_galois_modular
import Proofs.period_matrix_kernel_2
import Proofs.homog_poly_valuation_bound
import Proofs.nullstellensatz_quadratic_forms
import Proofs.torsion_classification
import Proofs.frames_computable_realization
import Proofs.number_field_torsion_lift

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec ring_automorphism_lifting.K Height Module

def bound_b_k (b k : ℕ) : ℕ := 16 * k * tower_exponent_bound_matrix_quadratic_forms b (16 * k) * k

def tower_function_8 (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ tower_exponent_bound_matrix_quadratic_forms b (16 * k)) ^ 2 *
    (height_bound_formula_matrix_quadratic_forms_4 B (tower_exponent_bound_matrix_quadratic_forms b (16 * k) * height_bound_formula_matrix_quadratic_forms_4 B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + tower_exponent_bound_matrix_quadratic_forms b (16 * k) + height_bound_formula_matrix_quadratic_forms_4 B B * n + n

theorem monotone_in_first_arg_matrix_quadratic_forms {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) : tower_exponent_bound_matrix_quadratic_forms g N ≤ tower_exponent_bound_matrix_quadratic_forms b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : field_structure_def} [NumberField K]

theorem fixed_by_all_embeddings_in_range (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)).range := by
  obtain ⟨w, rfl⟩ := algebraic_element_in_image_matrix_quadratic_forms e hz
  refine ⟨⟨w, axiom_bundle.fixed_point_in_subfield fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := group_action_lifting.T.over_morphism_nonempty e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem height_bound_for_field_element (i : K →+* ℂ) {H : ℕ} (hK : finrank ℚ K ≤ H) {x : K} (hx : logHeight₁ x ≤ H) :
    bounded_height_and_integer_relation (3 ^ H) (bounded_integer_lists_iterated ((3 ^ H * 3 ^ H) ^ 3 ^ H * 2 ^ 3 ^ H * (3 ^ H) ^ 3 ^ H) (3 ^ H + 1)) x := by
  have h3 : H ≤ 3 ^ H := (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨l, hl, l₀, e⟩ := integer_relation_from_height_bound i (x := x) (hK.trans h3) (by
    rw [mulHeight₁_eq_mulHeight]
    exact mul_height_from_log_height (logHeight₁_eq_logHeight x ▸ hx))
  refine ⟨hx.trans (Nat.cast_le.2 h3), l, hl, l₀, i.injective (((map_zero i).trans e.symm).trans ?_).symm⟩
  clear hl l₀ e
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem abelian_variety_multiplicative_structure.covering_structure.main_transcendence_result_matrix_quadratic_forms (frames : motive_exists_character_and_torsion_finiteness) (linear : motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2) {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
    {g k b n B : ℕ} {F : abelian_variety_multiplicative_structure A e g} {X : abelian_variety_data g k _ _} (cover : F.covering_structure X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.bounded_orbit_point (bound_b_k g k) B ω)
    (low : ∀ b, X.algebraic_theta_values (bound_b_k g k) B (c • X.sigma_eval_def b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (bound_b_k g k • x) = 0 → σ (c * X.sigma_eval_def b x) = c * X.sigma_eval_def b x) :
    parametrized_solution_set_condition (tower_function_8 b n k B) (logHeight₁ · ≤ tower_function_8 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : bound_b_k g k ≠ 0 := by
    unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := abelian_variety_data.bounded_family_existence M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.period_matrix_implies_approximation
  obtain ⟨A', ch, iso, origin, points⟩ := exists_tate_curve_reduced frames linear cover s model fun i => (hψ i).instance_construction_discriminant_height_main
  have zero : X.map (bound_b_k g k • 0) = 0 := by simp
  choose o ho using fun i => fixed_by_all_embeddings_in_range (K := K) e ((hψ i).low 0 zero).extension_is_algebraic fun σ => by
    simpa using s.self_conjugation_property σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := monotone_in_first_arg_matrix_quadratic_forms (N := 16 * k) (by omega) hg
  have value (v : (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → K) (y : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic) :
      e (∑ μ, (v μ : algebraic_closure_Q_galois_stabilizer_arithmetic) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) (v μ) * ∏ j, (e ∘ y) (μ j) := by simp
  refine parametrized_solution_set_condition.satisfaction_downward_closed ⟨m, by unfold tower_function_8; omega, tower_exponent_bound_matrix_quadratic_forms g (16 * k),
    by unfold tower_function_8; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ tower_function_8 b n k B}, origin _ (funext ho), fun i => ?_, fun _ ratio_le_sum_cross => ratio_le_sum_cross.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off => ?_⟩)⟩ iso
  · refine (bounded_height_and_action_data.log_height_solution_bound (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (height_bound_formula_matrix_quadratic_forms_4 B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, tower_function_8]
    omega
  · rintro ⟨z, a, hz⟩ v ratio_le_sum_cross
    obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, ratio_le_sum_cross.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.zmodq_module_extension s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, ratio_le_sum_cross⟩ := s.hilbert_nullstellensatz_auxiliary_matrix_quadratic_forms M₀ dvd_rfl h hψ (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
      (fun _ => fixed_by_all_embeddings_in_range e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ => (ratio_le_sum_cross μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, tower_function_8, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold height_bound_formula_matrix_quadratic_forms_4
      gcongr

attribute [local irreducible] Computable in
theorem height_bound_computable_matrix_quadratic_forms {b k B : ℕ → ℕ} (hb : Computable b) (hk : Computable k) (hB : Computable B) :
    Computable fun n => tower_function_8 (b n) n (k n) (B n) := by
  obtain ⟨r, hr, e⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ n, r n = tower_exponent_bound_matrix_quadratic_forms (b n) (16 * k n) :=
    ⟨_, by unfold tower_exponent_bound_matrix_quadratic_forms; fun_prop, fun _ => rfl⟩
  obtain ⟨t, ht, e'⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ n, t n = height_bound_formula_matrix_quadratic_forms_4 (B n) (B n) :=
    ⟨_, by unfold height_bound_formula_matrix_quadratic_forms_4; fun_prop, fun _ => rfl⟩
  simp only [tower_function_8, ← e, ← e']
  unfold height_bound_formula_matrix_quadratic_forms_4
  fun_prop

attribute [local irreducible] Computable in
theorem from_conditions_matrix_quadratic_forms {β : ℕ → ℕ} (hβ : Computable β) (frames : motive_exists_character_and_torsion_finiteness) (linear : motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2)
    (covers : is_quasi_polarizable_by β) (automorphism_invariant_existence : computable_bounded_realization β) : computable_height_bound_property_matrix_quadratic_forms β := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, automorphism_invariant_existence⟩ := automorphism_invariant_existence
  have h₁ : Computable fun n => bound_b_k (β n) (k n).factorial := by
    unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms
    fun_prop
  have h₂ : Computable fun n => B n (bound_b_k (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨H, hH, eq⟩ : ∃ H : ℕ → ℕ, Computable H ∧
      ∀ n, H n = tower_function_8 (β n) n (k n).factorial (B n (bound_b_k (β n) (k n).factorial)) :=
    ⟨_, height_bound_computable_matrix_quadratic_forms hβ (by fun_prop) h₂, fun _ => rfl⟩
  have h₃ : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, h₃, computability_bounded_lists_params.comp h₃, fun n K _ A d₁ d₂ hK good => ?_⟩
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := automorphism_invariant_existence n (bound_b_k (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (bound_b_k (dim A) (k n).factorial) X (by unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (monotone_in_first_arg_matrix_quadratic_forms (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  have h3 : H n ≤ 3 ^ H n := (Nat.lt_pow_self (by norm_num)).le
  have tree_weight_function {x : K} := height_bound_for_field_element (H := H n) (x := x) (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
    (hK.1.trans (eq n ▸ Nat.le_add_left _ _))
  obtain ⟨m, hm, d, hd, ch, o, S, s₁, s₂, s₃, s₄⟩ := eq n ▸ cover.main_transcendence_result_matrix_quadratic_forms frames linear d₂ hK.1 c₀ h low
  exact ⟨m, hm.trans h3, d, hd.trans h3, ch, o, S, s₁, fun i => tree_weight_function (s₂ i), fun Q hQ μ => tree_weight_function (s₃ Q hQ μ), s₄⟩

end matrix_quadratic_forms_2
