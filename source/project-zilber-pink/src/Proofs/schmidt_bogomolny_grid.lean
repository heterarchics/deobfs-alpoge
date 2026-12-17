import Proofs.height_upper_bound
import Proofs.theta_series_fiber
import Proofs.schwarz_lemma_heights

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open MvPolynomial NumberField matrix_quadratic_forms
variable {g : ℕ}

lemma homogeneous_extension_height_bounds_and_theta_series_approximation (P : MvPolynomial (Fin g) ℂ) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q.IsHomogeneous (P.totalDegree + 1) ∧
    (∀ y, y none = 1 → eval y Q = eval (fun l => y (some l)) P) ∧ ∀ y, y none = 0 → eval y Q = 0 := by
  refine ⟨(∑ k ∈ Finset.range (P.totalDegree + 1), X none ^ (P.totalDegree - k) * rename some (homogeneousComponent k P)) * X none,
    (IsHomogeneous.sum _ _ _ fun k hk => ?_).mul (isHomogeneous_X _ _), fun y h => ?_, fun y h => by simp [h]⟩
  · have := (isHomogeneous_X_pow (R := ℂ) (none : Option (Fin g)) (P.totalDegree - k)).mul
      ((homogeneousComponent_isHomogeneous k P).rename_isHomogeneous (f := some))
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_mul, map_sum, map_pow, eval_X, h, one_pow, one_mul, mul_one, eval_rename]
    rfl
lemma simultaneous_nonvanishing_height_bounds_and_theta_series_approximation {N M D : ℕ} {α : Type} [Fintype α] {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : ring_automorphism_lifting.K.pure_shimura_bounds_composite_structure Ω) (hN : Even N) (M0 : M ≠ 0)
    (hM : N * (Fintype.card α * D).factorial ∣ M) (H : α → MvPolynomial (ring_automorphism_lifting.K.separating_model_data (Fin g) N) ℂ)
    (h : ∀ a, (∃ n ≤ D, (H a).IsHomogeneous n) ∧ ∃ p, eval (pointwise_algebraic_independence_and_height_bound N Ω p) (H a) ≠ 0) :
    ∃ l, ∀ a, eval (pointwise_algebraic_independence_and_height_bound N Ω (local_contribution_at_prime M l)) (H a) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3 g N M _ 1 Ω (Finset.univ.image fun a => rename (Prod.mk 0) (H a)) sym_implies hN M0 hM
    ((Finset.sum_le_card_nsmul _ _ D (Finset.forall_mem_image.2 fun a _ => let ⟨_, x, y⟩ := (h a).1
      (totalDegree_rename_le _ _).trans (y.totalDegree_le.trans x))).trans (Nat.mul_le_mul_right _ Finset.card_image_le))
    (Finset.forall_mem_image.2 fun a _ => by
      obtain ⟨⟨n, -, y⟩, p, hp⟩ := h a
      refine ⟨⟨fun _ => n, fun m hm => _root_.funext fun i => ?_⟩, fun _ => p, by rwa [eval_rename]⟩
      rw [← y.rename_isHomogeneous hm]
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.one_apply]
      exact Finset.sum_congr rfl fun v _ => by rw [Subsingleton.elim v.1 i, Pi.single_eq_same])
  exact ⟨l 0, fun a => by
    have := hl _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    rwa [eval_rename] at this⟩

def mono {ι : Type} (f : Option (Fin g) → ι) (d : ℕ) (b : ι) (m : Fin d → Option (Option (Fin g))) : MvPolynomial ι ℤ :=
  ∏ j, X ((m j).elim b f)
lemma mono_pderiv_vanishes {ι : Type} (f : Option (Fin g) → ι) (d : ℕ) (b : ι) : ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (mono f d b m) = 0 :=
  fun b' h1 h2 m => Finset.prod_induction _ (fun p => pderiv b' p = 0) (fun p q x y => by simp [x, y]) (by simp) fun j _ =>
    pderiv_X_of_ne (by
      rcases m j with _ | o
      exacts [h2.symm, fun c => h1 ⟨o, c⟩])
lemma witness_proportional_under_constraints {ι : Type} [Fintype ι] (f : Option (Fin g) → ι) (s : ι → ι → ℂ) (h1 : ∀ b ∉ Set.range f, s b b ≠ 0)
    (h2 : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → s b b' = 0) (W V : Option (Fin g) → ι → ℂ) (x1 : W none (f none) = 1)
    (du : ∀ l o, W (some l) (f o) = if o = some l then 1 else 0) (hW : ∀ o, ∀ b ∉ Set.range f, ∑ b', s b b' * W o b' = 0)
    (hV : ∀ o, ∀ b ∉ Set.range f, ∑ b', s b b' * V o b' = 0) : ∃ κ : ℂ, maximal_minor_det V = κ • maximal_minor_det W := by
  classical
  let G : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := .of fun j o => o.elim (V j (f none)) fun l =>
    V j (f (some l)) - V j (f none) * W none (f (some l))
  have r : ∀ j, ∀ b ∈ Set.range f, V j b - ∑ o, G j o * W o b = 0 := by
    rintro j _ ⟨_ | l, rfl⟩ <;> simp [G, du, x1]
  have a : ∀ j b, V j b - ∑ o, G j o * W o b = 0 := fun j b => by
    by_cases hb : b ∈ Set.range f
    · exact r j b hb
    have : ∑ b', s b b' * (V j b' - ∑ o, G j o * W o b') = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hV j b hb, Finset.mul_sum, mul_left_comm (s b _)]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun o => hW o b hb, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [Finset.sum_eq_single b (fun b' _ n => by
      by_cases c : b' ∈ Set.range f
      · rw [r j b' c, mul_zero]
      · rw [h2 b b' c n, zero_mul]) (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_left (h1 b hb)
  refine ⟨G.det, _root_.funext fun I => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, maximal_minor_det, maximal_minor_det, ← Matrix.det_mul]
  congr 1
  ext j i
  exact sub_eq_zero.1 (a j (I i))

lemma as_height_bounds_and_theta_series_approximation (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a) : transformed_matrix N Ω a = maximal_minor_det fun o b => matrix_quadratic_forms.param_matrix N Ω a b o := by
  ext I
  rw [transformed_matrix, maximal_minor_det, ← Matrix.det_transpose]
  generalize matrix_quadratic_forms.param_matrix N Ω a = A
  rfl
lemma commutes_with_ring_hom_height_bounds_and_theta_series_approximation {k ι : Type} [Field k] (i : k →+* ℂ) (W : Option (Fin g) → ι → k) : (maximal_minor_det fun o b => i (W o b)) = i ∘ maximal_minor_det W :=
  _root_.funext fun I => (i.map_det (Matrix.of fun j l => W j (I l))).symm

theorem height_bound_by_finrank (hg : matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding) (partial_sum_mul_element : bounded_height_property_height_bounds_and_theta_series_approximation) (g : ℕ) : matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : vector_field_and_frame_conditions) [NumberField k]
    (z : theta_data_structure g M k), Height.logHeight z.y / Module.finrank ℚ k ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + Module.finrank ℚ k) := by
  classical
  obtain ⟨N', c', -, -, hN⟩ := computable_good_parameters_exist
  obtain ⟨triangular_action_conditions, span_generation_transfer, hI, hH⟩ := hN g
  obtain ⟨ceil_t_pow, hE⟩ : ∃ ceil_t_pow, spec_map_vanishing ceil_t_pow := ⟨_, final_conclusion_matrix_quadratic_forms_2 symmetric_matrix_vanishing_condition_holds height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3⟩
  generalize N' g = N at triangular_action_conditions span_generation_transfer hI hH
  have ev : Even N := even_iff_two_dvd.2 (dvd_trans (by norm_num) span_generation_transfer)
  choose n hn using fun (f : Option (Fin g) → ring_automorphism_lifting.K.separating_model_data (Fin g) N) d => partial_sum_mul_element _ _ g f (mono f d) (ceil_t_pow g N) (Nat.cast_nonneg _) (mono_pderiv_vanishes f d)
  obtain ⟨n₀, n0⟩ : ∃ n₀, ∀ f, ∀ d ≤ ceil_t_pow g N, n f d ≤ n₀ := ⟨(Finset.univ ×ˢ Finset.range (ceil_t_pow g N + 1)).sup fun p => n p.1 p.2,
    fun f d h => Finset.le_sup (f := fun p : _ × _ => n p.1 p.2) (b := (f, d))
      (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le h)⟩)⟩
  refine ⟨N * (Fintype.card (Option (ring_automorphism_lifting.K.separating_model_data (Fin g) N)) * (n₀ + 1 + ceil_t_pow g N)).factorial,
    Nat.pos_of_ne_zero (mul_ne_zero triangular_action_conditions (Nat.factorial_ne_zero _)), fun M M0 hM =>
      ⟨(n₀ + 2) * (1 + c' g M), by positivity, fun k _ z => ?_⟩⟩
  have m_def : N ∣ M := (dvd_mul_right _ _).trans hM
  obtain ⟨f, d, ρ, seminorm_vanishes_on_j, ind, hρ, hQ⟩ := hE g N M k z ev hI M0.ne' ((mul_dvd_mul_left N (Nat.factorial_dvd_factorial
    ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)))).trans hM)
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have hh : Height.logHeight z.y / Module.finrank ℚ k * Module.finrank ℚ k = Height.logHeight z.y := div_mul_cancel₀ _ (by linarith)
  obtain ⟨t, t0, ht⟩ : ∃ t : k, t ≠ 0 ∧ ∀ b m, Height.logHeight₁ (ρ b m / t) ≤ Height.logHeight fun s : _ × _ => ρ s.1 s.2 := by
    by_cases c : ∀ b m, ρ b m = 0
    · exact ⟨1, one_ne_zero, fun b m => by rw [c, zero_div, Height.logHeight₁_zero]; exact Height.logHeight_nonneg _⟩
    push Not at c
    obtain ⟨b₀, m₀, c⟩ := c
    exact ⟨_, c, fun b m => (hg k k _ fun s : _ × _ => ρ s.1 s.2).2.1 (b, m) (b₀, m₀)⟩
  refine (hn f d k (fun b m => ρ b m / t) _ (c' g M) (Nat.cast_nonneg _) (fun b m => (ht b m).trans (hρ.trans_eq (by
    rw [mul_assoc, add_mul, hh, one_mul]))) fun P P0 weight_condition_commute_frobenius => ?_).trans ?_
  swap
  · have p_adic_prime_nonzero := normalized_log_discriminant_nonneg_height_bounds_and_theta_series_approximation k
    have c0 : (0 : ℝ) ≤ c' g M := Nat.cast_nonneg _
    rw [mul_assoc]
    exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right (n0 f d seminorm_vanishes_on_j) 2) (by nlinarith) (by positivity) (by positivity)
  obtain ⟨Q, modular_e4⟩ : ∃ Q : _ → MvPolynomial (ring_automorphism_lifting.K.separating_model_data (Fin g) N) ℂ, ∀ b, Q b = ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f) :=
    ⟨_, fun _ => rfl⟩
  simp only [← modular_e4] at hQ
  have hom : ∀ b, (Q b).IsHomogeneous d := fun b => modular_e4 b ▸ IsHomogeneous.sum _ _ _ fun m _ => by
    simpa using (IsHomogeneous.prod Finset.univ (fun j => (X ((m j).elim b f) : MvPolynomial _ ℂ)) (fun _ => 1)
      fun j _ => isHomogeneous_X _ _).C_mul _
  have h_sum_coefficients : ∀ b, Q b = ∑ m, C (z.i (ρ b m)) * map (algebraMap ℤ ℂ) (mono f d b m) := fun b => by simp [modular_e4, mono]
  have it : z.i t ≠ 0 := (map_ne_zero _).2 t0
  have exp_decay_factor : ∀ (ν : _ → MvPolynomial (ring_automorphism_lifting.K.separating_model_data (Fin g) N) ℤ) b (x : _ → k), eval (z.i ∘ x) (∑ m, C (z.i (ρ b m)) *
      map (algebraMap ℤ ℂ) (ν m)) = z.i t * z.i (exists_nonindep_polynomial ν (fun m => ρ b m / t) x) := fun ν b x => by
    rw [ring_hom_commutes_with_polynomial_eval, exists_nonindep_polynomial, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, eval_C, eval_map, map_div₀, ← mul_assoc, mul_div_cancel₀ _ it]; rfl
  obtain ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := homogeneous_extension_height_bounds_and_theta_series_approximation (map z.i P)
  obtain ⟨l, hl⟩ := simultaneous_nonvanishing_height_bounds_and_theta_series_approximation z.symm_implies ev M0.ne' hM (fun o => o.elim (rename f R) fun b => if b ∈ Set.range f then 1 else pderiv b (Q b)) (by
    rintro (_ | b)
    · refine ⟨⟨_, (Nat.succ_le_succ ((map_domain_degree_preserved _ _).trans
        (weight_condition_commute_frobenius.trans (n0 f d seminorm_vanishes_on_j)))).trans (Nat.le_add_right _ _), r1.rename_isHomogeneous⟩, ?_⟩
      by_contra! c
      refine P0 (map_injective z.i z.i.injective ((MvPolynomial.funext fun y => ?_).trans (map_zero _).symm))
      have := r2 (fun o => o.elim 1 y) rfl
      rw [ind R _ r1 fun a => (eval_rename _ _ _).symm.trans (c a)] at this
      exact this.symm
    · simp only [Option.elim]
      split_ifs with c
      · exact ⟨⟨0, Nat.zero_le _, isHomogeneous_one _ _⟩, 0, by simp⟩
      · exact ⟨⟨_, by omega, (hom b).pderiv⟩, (hQ b c).2⟩)
  obtain ⟨x', ⟨κ', kappa_injective, e'⟩, hx'⟩ := height_bounded_proportional_point_exists g N M k z M0.ne' m_def l
  have pair_relation_def : eval (pointwise_algebraic_independence_and_height_bound N z.Ω (local_contribution_at_prime M l) ∘ f) R ≠ 0 := by rw [← eval_rename]; exact hl none
  have x0 : x' (f none) ≠ 0 := fun c => pair_relation_def (minimum_exponential_sum_implies_zero_derivative _ (by simp [e', c]))
  obtain ⟨x, κ, x1, kappa_injective, e, hx⟩ : ∃ (x : _ → k) (κ : ℂ), x (f none) = 1 ∧ κ ≠ 0 ∧ pointwise_algebraic_independence_and_height_bound N z.Ω (local_contribution_at_prime M l) = κ • (z.i ∘ x) ∧
      Height.logHeight x ≤ Height.logHeight z.y := ⟨(x' (f none))⁻¹ • x', κ' * z.i (x' (f none)), by simp [x0],
    mul_ne_zero kappa_injective ((map_ne_zero _).2 x0), by rw [e']; ext b; simp [x0, mul_assoc],
    by rwa [Height.logHeight_smul_eq_logHeight _ (inv_ne_zero x0)]⟩
  have pd : ∀ b b', eval (pointwise_algebraic_independence_and_height_bound N z.Ω (local_contribution_at_prime M l)) (pderiv b' (Q b)) =
      κ ^ (d - 1) * z.i t * z.i (exists_nonindep_polynomial (fun m => pderiv b' (mono f d b m)) (fun m => ρ b m / t) x) := fun b b' => by
    rw [e, hom_preserves_smul (hom b).pderiv, mul_assoc, ← exp_decay_factor, h_sum_coefficients]
    simp only [map_sum, pderiv_C_mul, pderiv_map]
  have s0 : ∀ b ∉ Set.range f, exists_nonindep_polynomial (fun m => pderiv b (mono f d b m)) (fun m => ρ b m / t) x ≠ 0 := fun b hb c => by
    have := hl (some b)
    simp only [Option.elim, if_neg hb, pd, c, map_zero, mul_zero] at this
    exact this rfl
  refine ⟨x, ⟨x1, fun b hb => ⟨?_, s0 b hb⟩, hh.symm ▸ hx, fun W w_is_grade_zero w_of_EE_identity w_of_WEx_identity => ?_⟩, fun c => pair_relation_def ?_⟩
  · have := (hQ b hb).1 (local_contribution_at_prime M l)
    rw [e, hom_preserves_smul (hom b), h_sum_coefficients, exp_decay_factor] at this
    simpa [kappa_injective, t0] using this
  · have ker : ∀ o, ∀ b ∉ Set.range f, ∑ b', z.i (exists_nonindep_polynomial (fun m => pderiv b' (mono f d b m)) (fun m => ρ b m / t) x) *
        matrix_quadratic_forms.param_matrix N z.Ω (local_contribution_at_prime M l) b' o = 0 := fun o b hb => by
      have := symmetric_matrix_vanishing_condition_holds g N d z.Ω _ z.symm_implies (hom b) (hQ b hb).1 (local_contribution_at_prime M l) o
      simp only [pd, mul_assoc, ← Finset.mul_sum] at this
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ kappa_injective))).resolve_left it
    obtain ⟨u, hu⟩ := witness_proportional_under_constraints f (fun b b' => z.i (exists_nonindep_polynomial (fun m => pderiv b' (mono f d b m)) (fun m => ρ b m / t) x))
      (fun b hb => (map_ne_zero z.i).2 (s0 b hb)) (fun b b' h1 h2 => by
      simp [exists_nonindep_polynomial, mono_pderiv_vanishes f d b b' h1 h2]) (fun o b => z.i (W o b)) (fun o b => matrix_quadratic_forms.param_matrix N z.Ω (local_contribution_at_prime M l) b o)
      (by simp only [w_is_grade_zero, x1, map_one]) (fun l o => by simp only [w_of_EE_identity]; split_ifs <;> simp) (by
      rintro (_ | l') b hb
      · have := ker none b hb
        simp only [show ∀ b', matrix_quadratic_forms.param_matrix N z.Ω (local_contribution_at_prime M l) b' none = κ * z.i (x b') from congrFun e, mul_left_comm _ κ,
          ← Finset.mul_sum] at this
        simp only [w_is_grade_zero]
        exact (mul_eq_zero.1 this).resolve_left kappa_injective
      · simpa only [map_sum, map_mul, map_zero] using congrArg z.i (w_of_WEx_identity l' b hb)) ker
    have tg : transformed_matrix N z.Ω (local_contribution_at_prime M l) = u • (z.i ∘ maximal_minor_det W) := by
      rw [as_height_bounds_and_theta_series_approximation, hu, commutes_with_ring_hom_height_bounds_and_theta_series_approximation]
    have ne := hI z.Ω z.symm_implies (local_contribution_at_prime M l)
    have := hH M M0.ne' m_def k z l (maximal_minor_det W) ⟨u, fun c => ne (by rw [tg, c, zero_smul]), tg⟩
    refine ⟨fun c => ne (by rw [tg, c]; ext; simp), ?_⟩
    rw [sub_mul, mul_assoc, hh]; linarith
  · rw [e, show (κ • (z.i ∘ x)) ∘ f = κ • fun o => z.i (x (f o)) from rfl, hom_preserves_smul r1, r2 _ (by rw [x1, map_one]), eval_map,
      show eval₂ z.i (fun l => z.i (x (f (some l)))) P = z.i (eval (fun l => x (f (some l))) P) from (eval₂_comp _ _ _).symm,
      c, map_zero, mul_zero]

open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.extended_scheme_height_properties bounded_height_framework.gaussian_theta_transformations Complex in
theorem has_poly_coeff_bound_one (h0 : quotient_ker_one_minus_sigma_mod_range) (hg : matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding) (partial_sum_mul_element : bounded_height_property_height_bounds_and_theta_series_approximation) : ratio_height_bound_height_bounds_and_theta_series_approximation := fun g => chain_threshold_structure.mono (height_bound_by_finrank hg partial_sum_mul_element g) fun M hM ⟨C, C0, h⟩ => by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨Fintype.card (separating_model_data g M) ^ 2 * C, fun τ hτ k _ Y hζ hY => ?_⟩
  have p_adic_prime_nonzero := normalized_log_discriminant_nonneg_height_bounds_and_theta_series_approximation k
  by_cases n0 : rational_theta_series M τ = 0
  · have : Y = 0 := _root_.funext fun c => Subtype.ext (by simp [hY, n0])
    rw [this, ht]
    simp only [Pi.zero_apply, Height.logHeight₁_zero, Finset.sum_const_zero, zero_div]
    positivity
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 n0
  have hc₀ : rational_theta_series M τ c₀ ≠ 0 := hc₀
  let y : separating_model_data g M → k := fun c => Y (c, c₀)
  choose n hn using fun i => symmetric_tau_power_decay (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← exp_mul_int]
    refine Eq.trans ?_ (exp_int_one 1)
    congr 1
    push_cast; field_simp
  have hb := h k ⟨τ, algebraMap k ℂ, fun c => y (prod_pow_units.symm c) / ζ ^ n (prod_pow_units.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ring_automorphism_lifting.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, rational_theta_series M τ c₀, hc₀, _root_.funext fun c => by
      obtain ⟨i, rfl⟩ := prod_pow_units.surjective c
      have h1 : algebraMap k ℂ (y i) = rational_theta_series M τ i / rational_theta_series M τ c₀ := hY (i, c₀)
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := complex_exp_ne_zero_torus_fourier_theta_series (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : shift_pair g M => y (prod_pow_units.symm c) / ζ ^ n (prod_pow_units.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (prod_pow_units (g := g) (M := M)).symm y]
    refine matrix_quadratic_forms.logHeight_eq_of_absVal_eq fun v c => ?_
    have boolean_component_weight : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, boolean_component_weight, one_pow, div_one]
    rfl
  have e : minimal_height_height_bounds_and_theta_series_approximation (rational_theta_series M τ) = Height.logHeight y / Module.finrank ℚ k := ((h0.1 _ _).1 _ ⟨k, inferInstance, y, _, hc₀,
    fun c => by simpa [hc₀] using (hY (c₀, c₀)).symm.trans (congrArg Subtype.val (congrFun c c₀)),
    fun i => by rw [show (y i : ℂ) = _ from hY (i, c₀), mul_div_cancel₀ _ hc₀],
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
  rw [mul_assoc]
  refine ((h0.1 _ _).2.2.2 k Y n0 hY).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, ← he]
  exact hb
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
