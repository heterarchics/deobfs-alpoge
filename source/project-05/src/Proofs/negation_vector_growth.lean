module
public import Proofs.diophantine_approximation_main_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open bounded_height_framework.V (ring_hom_from_pq)

namespace negation_vector_properties

theorem p_adic_zero_eq_zero : negation_vector 0 = 0 := by
  simp [negation_vector]

theorem nonzero_eq_log_abs {x : ℤ} (hx : x ≠ 0) : negation_vector x = Real.log |(x : ℝ)| := by
  unfold negation_vector
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hx

theorem p_adic_val_mul {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : negation_vector (x * y) = negation_vector x + negation_vector y := by
  rw [nonzero_eq_log_abs (mul_ne_zero hx hy), nonzero_eq_log_abs hx, nonzero_eq_log_abs hy, Int.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hx)) (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hy))]

theorem p_adic_val_pow {x : ℤ} (hx : x ≠ 0) (m : ℕ) : negation_vector (x ^ m) = m * negation_vector x := by
  rw [nonzero_eq_log_abs (pow_ne_zero m hx), nonzero_eq_log_abs hx, Int.cast_pow, abs_pow, Real.log_pow]

theorem v_eq_log_nat {w : ℕ} (hw : 0 < w) : negation_vector (w : ℤ) = Real.log w := by
  rw [nonzero_eq_log_abs (by exact_mod_cast hw.ne'), Int.cast_natCast, Nat.abs_cast]

theorem algebra_norm_nat_cast (F : Type) [Field F] [NumberField F] (w : ℕ) :
    Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
  have h := Algebra.norm_algebraMap (S := 𝓞 F) (w : ℤ)
  rw [RingOfIntegers.rank] at h
  simpa using h

theorem exists_injective_finsupp_degree_enumeration (σ : Type) [Fintype σ] (κ : ℕ) : ∃ (μ : Type) (_ : Fintype μ) (_ : DecidableEq μ)
    (mon : μ → σ →₀ ℕ), Function.Injective mon ∧ (∀ b, Finsupp.degree (mon b) = κ) ∧
      ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon := by
  classical
  have hmem : ∀ b : σ →₀ ℕ, b ∈ (Finset.univ.finsuppAntidiag κ : Finset (σ →₀ ℕ)) ↔ Finsupp.degree b = κ := by
    intro b
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  exact ⟨_, inferInstance, inferInstance, Subtype.val, Subtype.val_injective, fun b => (hmem _).1 b.2,
    fun b hb => ⟨⟨b, (hmem b).2 hb⟩, rfl⟩⟩

theorem exists_growth_sequence_bound (A B D q : ℝ) (hq : 0 < q) : ∃ G : ℕ → ℕ, ∀ j : ℕ,
    A + (j + 1) * B + (∑ i ∈ Finset.range j, (G i : ℝ)) * D + 1 ≤ G j * q := by
  let g : ℕ → ℕ → ℕ := fun j S => ⌈(A + (j + 1) * B + (S : ℝ) * D + 1) / q⌉₊
  let S : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + g i s) j
  have hS : ∀ j, (∑ i ∈ Finset.range j, ((g i (S i) : ℕ) : ℝ)) = ((S j : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      show ((S j : ℕ) : ℝ) + ((g j (S j) : ℕ) : ℝ) = ((S j + g j (S j) : ℕ) : ℝ)
      push_cast
      ring
  refine ⟨fun j => g j (S j), fun j => ?_⟩
  rw [hS]
  have h := Nat.le_ceil ((A + (j + 1) * B + (S j : ℝ) * D + 1) / q)
  rwa [div_le_iff₀ hq] at h

theorem auxiliary_inequality_bound_negation_vector_properties {a d E K : ℕ} (hK : 2 ≤ K) {γ' J h_eps filtration_conjugation_approximation H C D : ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (hu : (d * γ' + 1) * J ≤ a * h_eps) (hx : d * H ≤ filtration_conjugation_approximation + C * D) (hD : E * C * D ≤ J / 2) :
    d * (γ' + E * (H / J)) + 1 / K ≤ (a * h_eps + E * filtration_conjugation_approximation) / J := by
  rw [le_div_iff₀ left_kernel_of_one_minus_eps]
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have k_j_eq_j : 1 / (K : ℝ) * J ≤ J / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have e : (d * (γ' + E * (H / J)) + 1 / K) * J = d * γ' * J + E * (d * H) + 1 / (K : ℝ) * J := by
    field_simp
  rw [e]
  have hE := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) E)
  nlinarith

theorem box_product_step {c₀ a' d K : ℕ} (hK : 1 ≤ K) {G : ℕ → ℕ} {t r T W : ℝ} (hr : 0 < r) (h_witness_92 : W ≤ T)
    (hG : ∀ j : ℕ, c₀ * t + (j + 1) * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) + 1 ≤ G j * (r / 4))
    (j : ℕ) : c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * (W - r / 4) + G i * (d - 1) * W) + 1 / K ≤
      G j * (d * W) := by
  have log_height_bound : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W =
      a' * (W - r / 4) + G i * (d * W) - G i * (r / 4) := fun i => by ring
  have ha' : (a' : ℝ) * (W - r / 4) ≤ a' * T := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_linear_inequality : ∀ i, ((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W ≤ a' * T + G i * (d * T) := by
    intro i
    rw [log_height_bound]
    have h1 : (G i : ℝ) * (d * W) ≤ G i * (d * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_witness_92 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (G i : ℝ) * (r / 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  have hsum : ∑ i ∈ Finset.range j, (((a' : ℝ) + G i) * (W - r / 4) + G i * (d - 1) * W) ≤
      j * (a' * T) + (∑ i ∈ Finset.range j, (G i : ℝ)) * (d * T) := by
    calc _ ≤ ∑ i ∈ Finset.range j, ((a' : ℝ) * T + G i * (d * T)) := Finset.sum_le_sum fun i _ => h_linear_inequality i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_mul]
  have hK1 : (1 : ℝ) / K ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hK
  rw [Finset.sum_range_succ, log_height_bound]
  have := hG j
  nlinarith

end negation_vector_properties

open negation_vector_properties in
theorem global_hypotheses_implies_conclusion_instance : global_hypotheses_implies_conclusion := by
  intro f_is_additive wide update_linear_combination bound point form bound_point_form hcoeff hcoeff_2 γ α β σ _ _ _ _ den num e u n k d a a' κ E hn
    r hr
  obtain ⟨μ, _, _, mon, h_injective_finsupp, finsupp_degree_cond, injective_degree_enum⟩ := exists_injective_finsupp_degree_enumeration σ κ
  obtain ⟨N, h_exists_n, -⟩ := bound γ α den
  obtain ⟨c₀, hc₀⟩ := update_linear_combination d N n k a a' κ E hn
  obtain ⟨C, valuation_compat_3, h_point_eq⟩ := point γ α β σ den num e u k d a E μ mon r hr
  have height_of_finite_family_nonneg : 0 ≤ C + k := by positivity
  obtain ⟨G, hG⟩ := exists_growth_sequence_bound (c₀ * (C + k)) (a' * (r + C)) (d * (r + C)) (r / 4) (by linarith)
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  obtain ⟨K, h_k0_le_k, h_field_le, hK2, hKC, h_k_bound, hKG⟩ : ∃ K : ℕ, k₀ ≤ K ∧ k ≤ K ∧ 2 ≤ K ∧ C ≤ K ∧ (k : ℝ) + d * C ≤ K ∧
      ∀ j < d, G j ≤ K := by
    refine ⟨max k₀ (max k (max 2 (max ⌈C⌉₊ (max ⌈(k : ℝ) + d * C⌉₊ (∑ i ∈ Finset.range d, G i))))),
      by simp, by simp, by simp, (Nat.le_ceil C).trans (by exact_mod_cast (by simp)),
      (Nat.le_ceil _).trans (by exact_mod_cast (by simp)), fun j hj => ?_⟩
    have : G j ≤ ∑ i ∈ Finset.range d, G i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    exact this.trans (by simp)
  obtain ⟨h_radius_2, h_teichmuller_mem, snd_3⟩ := wide d (variable_index_type_number_field_p_adic_transfer α β μ) (β ⊕ Bool ⊕ μ × μ) n (d + 1) K hn (by omega)
  have spectrum_map_comp : 0 < C + 1 := by linarith
  have e_le_c : 0 < 2 * (E : ℝ) * C + 2 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) E) valuation_compat_3
    nlinarith
  obtain ⟨ρ, h_delta_bound_4, rho_cont_diff, rho_continuous_on, hρr, jacobian_criterion_eq_ghost⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (C + 1) * ρ ≤ h_radius_2 ∧ 4 * (C + 1) * ρ ≤ r ∧
      (2 * E * C + 2) * ρ ≤ 1 := by
    refine ⟨min 1 (min (h_radius_2 / (C + 1)) (min (r / (4 * (C + 1))) (1 / (2 * E * C + 2)))), ?_, min_le_left _ _, ?_,
      ?_, ?_⟩
    · exact lt_min one_pos (lt_min (div_pos h_teichmuller_mem spectrum_map_comp) (lt_min (div_pos hr (by linarith)) (div_pos one_pos e_le_c)))
    · rw [mul_comm, ← le_div_iff₀ spectrum_map_comp]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [mul_comm, ← le_div_iff₀ (by linarith)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · rw [mul_comm, ← le_div_iff₀ e_le_c]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, h_delta_bound_4, ?_⟩
  intro F _ _ hd J γ' c z τ M hIP hγ' hzu h_forall_b_y
  by_contra group_convolution_form
  obtain ⟨h_log_d_le_e, h_closed_bound⟩ := f_is_additive F
  have h_discr_log_le_j : discr_log_bound_height_bound_monomial_system F ≤ ρ * J := hIP.discr
  have left_kernel_of_one_minus_eps : 0 < J := by
    by_contra h
    push Not at h
    nlinarith
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have h_log_bound_4 : ∀ y : 𝓞 F, 0 ≤ log_house y := fun y => (h_closed_bound y 0).2.2.2.1
  have h_span_ideal : C * discr_log_bound_height_bound_monomial_system F ≤ r * J / 4 := by
    have h4 : C * ρ ≤ r / 4 := by nlinarith
    calc C * discr_log_bound_height_bound_monomial_system F ≤ C * (ρ * J) := mul_le_mul_of_nonneg_left h_discr_log_le_j valuation_compat_3
      _ = (C * ρ) * J := by ring
      _ ≤ r / 4 * J := mul_le_mul_of_nonneg_right h4 left_kernel_of_one_minus_eps.le
      _ = r * J / 4 := by ring
  have discr_bound : E * C * discr_log_bound_height_bound_monomial_system F ≤ J / 2 := by
    have h_e_eq_zero : 0 ≤ (E : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) valuation_compat_3
    have h2 : (E : ℝ) * C * ρ ≤ 1 / 2 := by nlinarith
    calc (E : ℝ) * C * discr_log_bound_height_bound_monomial_system F ≤ E * C * (ρ * J) := mul_le_mul_of_nonneg_left h_discr_log_le_j h_e_eq_zero
      _ = (E * C * ρ) * J := by ring
      _ ≤ 1 / 2 * J := mul_le_mul_of_nonneg_right h2 left_kernel_of_one_minus_eps.le
      _ = J / 2 := by ring
  have h_log_house_bound_28 : ∀ b : μ → 𝓞 F, (∀ i, log_house (b i) ≤ r * J) →
      ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0 := by
    intro b hb hsum
    by_contra corollary_Q
    exact group_convolution_form (form σ μ κ mon h_injective_finsupp finsupp_degree_cond F (fun j => z (.inl (e j))) (r * J) b (mul_pos hr left_kernel_of_one_minus_eps).le hb corollary_Q hsum)
  obtain ⟨x, w, hxz, hrel, hx1, hx2, hx3, hw, hx0, det_bound_divisibility, hxC, h_infinite_place_3, hm, x_bound, hP, total_coeff_degree⟩ :=
    h_point_eq F hd ρ J c z τ M h_delta_bound_4 rho_cont_diff hIP h_log_house_bound_28
  have hden : ring_hom_from_pq c (z ∘ .inl) den ≠ 0 := hIP.positive_det_nonzero_entry
  have inr_inl_ne_zero_2 : x (.inr (.inl 1)) ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero hx0 hden
  have inr_inl_ne_zero : x (.inr (.inl 3)) ≠ 0 := by
    rw [hx3]
    exact Nat.cast_ne_zero.mpr hw.ne'
  set P := x (.inr (.inl 1)) * ring_hom_from_pq c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det with h_p_def_3
  have scalar_point_eq_zero : Algebra.norm ℤ P ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero inr_inl_ne_zero_2 hden) inr_inl_ne_zero) det_bound_divisibility)
  have omega1_relation := hIP.modulus.1
  have h_mul_norm_ne_zero : M * Algebra.norm ℤ P ≠ 0 := mul_ne_zero omega1_relation scalar_point_eq_zero
  have h_neg_vec_bound_5 : negation_vector (M * Algebra.norm ℤ P) ≤ K * J := by
    rw [p_adic_val_mul omega1_relation scalar_point_eq_zero]
    have h1 := hIP.modulus.2
    have h2 : negation_vector (Algebra.norm ℤ P) ≤ d * log_house P := by
      rw [← hd]
      exact (h_closed_bound P 0).2.2.2.2.2.2.1
    have h3 := mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) d)
    have h4 := mul_le_mul_of_nonneg_right h_k_bound left_kernel_of_one_minus_eps.le
    nlinarith
  have h_norm_dvd : Algebra.norm ℤ (ring_hom_from_pq c (z ∘ .inl) den) ∣ M * Algebra.norm ℤ P := by
    refine Dvd.dvd.mul_left ?_ M
    rw [h_p_def_3, map_mul, map_mul, map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  obtain ⟨τ', h_tau_extends, h_extension_property⟩ : ∃ τ' : variable_index_type_number_field_p_adic_transfer α β μ → ℝ, (∀ l, τ' (.inl l) = τ l) ∧
      ∀ l, τ' (.inr l) = log_house (x (.inr l)) / J :=
    ⟨Sum.elim τ fun l => log_house (x (.inr l)) / J, fun _ => rfl, fun _ => rfl⟩
  have tau_inl_eq : τ' ∘ Sum.inl = τ := funext h_tau_extends
  have hsize : ∀ l, log_house (x l) ≤ τ' l * J ∧ τ' l ≤ K ∧ 0 ≤ τ' l ∧ τ' l ≤ C + k := by
    rintro (l | l)
    · rw [h_tau_extends, hxz]
      obtain ⟨h1, h2⟩ := hIP.size l
      have h0 : 0 ≤ τ l := le_of_mul_le_mul_right (by rw [zero_mul]; exact (h_log_bound_4 _).trans h1) left_kernel_of_one_minus_eps
      exact ⟨h1, h2.trans (by exact_mod_cast h_field_le), h0, by linarith⟩
    · rw [h_extension_property]
      have h1 : log_house (x (.inr l)) / J ≤ C := by
        rw [div_le_iff₀ left_kernel_of_one_minus_eps]
        exact hxC _
      exact ⟨(div_mul_cancel₀ _ left_kernel_of_one_minus_eps.ne').ge, h1.trans hKC, div_nonneg (h_log_bound_4 _) left_kernel_of_one_minus_eps.le, by linarith⟩
  have h_kernel_bound_4 : C * ρ * J ≤ h_radius_2 * J := mul_le_mul_of_nonneg_right (by nlinarith) left_kernel_of_one_minus_eps.le
  have h_degree_bound_7 : ∀ q, (constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree ≤ K ∧
      (∀ m, log_house ((constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ h_radius_2 * J) ∧
      eval x (constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0 :=
    fun q => ⟨by exact_mod_cast (total_coeff_degree q).1.trans hKC, fun m => ((total_coeff_degree q).2 m).trans h_kernel_bound_4, hrel q⟩
  have hdisc : discr_log_bound_height_bound_monomial_system F ≤ h_radius_2 * J := h_discr_log_le_j.trans (mul_le_mul_of_nonneg_right (by nlinarith) left_kernel_of_one_minus_eps.le)
  have hN1 : Algebra.norm ℤ (x (.inr (.inl 1))) ≠ 0 := Algebra.norm_ne_zero_iff.mpr inr_inl_ne_zero_2
  have norm_ne_zero_x : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
    intro h0
    rw [h0, p_adic_zero_eq_zero, mul_zero] at hzu
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hγ']
  have h_product_in_set : 0 ≤ d * (γ' + E * τ' (.inr (.inl 1))) ∧ d * (γ' + E * τ' (.inr (.inl 1))) + 1 / (K : ℝ) ≤
      ((1 : ℕ) : ℝ) * (negation_vector (Algebra.norm ℤ (x (.inr (.inl 2)))) / J) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (add_nonneg hγ' (mul_nonneg (Nat.cast_nonneg _)
      (hsize (.inr (.inl 1))).2.2.1)), ?_⟩
    rw [Nat.cast_one, one_mul, h_extension_property, hx2, map_mul, map_pow, map_pow,
      p_adic_val_mul (pow_ne_zero _ norm_ne_zero_x) (pow_ne_zero _ hN1), p_adic_val_pow norm_ne_zero_x, p_adic_val_pow hN1]
    exact auxiliary_inequality_bound_negation_vector_properties hK2 left_kernel_of_one_minus_eps hzu x_bound discr_bound
  have key : ∀ (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))),
      (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) →
      ¬ (p : ℤ) ∣ M * Algebra.norm ℤ P → K < p → ∀ i, submodule_approximation_condition_number_field_p_adic_transfer_2 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (specialize (ϕ i ∘ c) den)
        (fun l => specialize (ϕ i ∘ c) (num l)) e u (τ' ∘ .inl) γ' a a' κ E k := by
    intro p _ ϕ hnorm h_mem_filter_snd h_eta i
    rw [tau_inl_eq]
    refine h_forall_b_y p (by omega) (fun h => h_mem_filter_snd (h.trans (dvd_mul_right _ _))) (ϕ i) ?_
    refine bound_point_form p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n α β _ (ϕ i ∘ (z ∘ .inl)) hn ?_
    rw [hcoeff_2 γ α _ _ (ϕ i) c (z ∘ .inl) den]
    exact hcoeff F d p ϕ _ hnorm (fun h => h_mem_filter_snd (h.trans h_norm_dvd)) i
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨b₀⟩⟩
  · obtain ⟨p, hp, ϕ, h_mem_filter_snd, h_eta, hnorm, -⟩ := snd_3 F hd J x
      (constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon) (fun _ => .inr (.inl 2))
      (fun _ => 1) τ' (fun _ => d * (γ' + E * τ' (.inr (.inl 1)))) (M * Algebra.norm ℤ P) hdisc
      (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) h_degree_bound_7 (fun _ _ => ⟨by show 1 ≤ K; omega, h_product_in_set⟩) h_mul_norm_ne_zero h_neg_vec_bound_5
    obtain ⟨-, -, -, -, h, kernel_nonzero, hhom, -⟩ := key p ϕ hnorm h_mem_filter_snd h_eta ⟨0, moller_column_decomposition⟩
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp kernel_nonzero
    obtain ⟨b, -⟩ := injective_degree_enum m (by_contra fun h' => hm (hhom.coeff_eq_zero h'))
    exact hμ.elim b
  have h_rj_le_log : r * J / 4 ≤ Real.log w := by
    have h1 := hm b₀ b₀
    have h2 := h_log_bound_4 (x (.inr (.inr (.inr (b₀, b₀, true)))))
    linarith
  have log_eq_real : log_house (x (.inr (.inl 3))) = Real.log w := by
    rw [hx3, ← Int.cast_natCast, (h_closed_bound 0 0).2.2.2.2.2.2.2.2.2, v_eq_log_nat hw]
  have h_beta_nat_multiple : negation_vector (Algebra.norm ℤ (x (.inr (.inl 3)))) = d * Real.log w := by
    rw [hx3, algebra_norm_nat_cast, hd, p_adic_val_pow (by exact_mod_cast hw.ne'), v_eq_log_nat hw]
  have cube_leq_square : τ' (.inr (.inl 3)) = Real.log w / J := by rw [h_extension_property, log_eq_real]
  have hs0 : 0 ≤ Real.log w / J - r / 4 := by
    rw [sub_nonneg, le_div_iff₀ left_kernel_of_one_minus_eps]
    linarith
  have h_witness_92 : Real.log w / J ≤ r + C := by
    rw [div_le_iff₀ left_kernel_of_one_minus_eps]
    exact h_infinite_place_3
  have h_tendsto_4 : ∀ b i, τ' (.inr (.inr (.inr (b, i, true)))) ≤ Real.log w / J - r / 4 := by
    intro b i
    rw [h_extension_property, div_le_iff₀ left_kernel_of_one_minus_eps, sub_mul, div_mul_cancel₀ _ left_kernel_of_one_minus_eps.ne']
    have := hm b i
    linarith
  have h_mul_le_mul_16 : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
    linarith
  obtain ⟨witness_x, seq_zero_eq, h_seq⟩ : ∃ witness_x : ℕ → ℝ, witness_x 0 = d * (γ' + E * τ' (.inr (.inl 1))) ∧ ∀ j, witness_x (j + 1) =
      c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))) :=
    ⟨fun j => match j with
      | 0 => d * (γ' + E * τ' (.inr (.inl 1)))
      | j + 1 => c₀ * (C + k) + ∑ i ∈ Finset.range (j + 1),
        ((a' + G i) * (Real.log w / J - r / 4) + G i * (d - 1) * τ' (.inr (.inl 3))), rfl, fun _ => rfl⟩
  have h_gap_ineq : ∀ j < d + 1, (if j = 0 then 1 else G (j - 1)) ≤ K ∧ 0 ≤ witness_x j ∧ witness_x j + 1 / (K : ℝ) ≤
      ((if j = 0 then 1 else G (j - 1) : ℕ) : ℝ) *
        (negation_vector (Algebra.norm ℤ (x (.inr (.inl (if j = 0 then 2 else 3))))) / J) := by
    intro j hj
    rcases j with _ | j
    · rw [← seq_zero_eq] at h_product_in_set
      exact ⟨by show 1 ≤ K; omega, h_product_in_set⟩
    · show G j ≤ K ∧ 0 ≤ witness_x (j + 1) ∧
        witness_x (j + 1) + 1 / (K : ℝ) ≤ (G j : ℝ) * (negation_vector (Algebra.norm ℤ (x (.inr (.inl 3)))) / J)
      refine ⟨hKG j (by omega), ?_, ?_⟩
      · rw [h_seq]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) height_of_finite_family_nonneg) (Finset.sum_nonneg fun i _ =>
          add_nonneg (mul_nonneg (by positivity) hs0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_mul_le_mul_16)
            (hsize _).2.2.1))
      · rw [h_seq, cube_leq_square, h_beta_nat_multiple, mul_div_assoc]
        exact box_product_step (by omega) hr h_witness_92 hG j
  obtain ⟨p, hp, ϕ, h_mem_filter_snd, h_eta, hnorm, h_homogeneous_in_set⟩ := snd_3 F hd J x
    (constraint_polynomial_system_number_field_p_adic_transfer (specialize c den) (fun l => specialize c (num l)) e u a E mon)
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else G (j - 1)) τ' witness_x
    (M * Algebra.norm ℤ P) hdisc (fun l => ⟨(hsize l).1, (hsize l).2.1⟩) h_degree_bound_7 h_gap_ineq h_mul_norm_ne_zero h_neg_vec_bound_5
  have hdvd := hk₀ K h_k0_le_k γ α β σ μ den num e u mon τ' γ' (C + k) (Real.log w / J - r / 4) witness_x F c x p ϕ hnorm
    (fun i => h_exists_n _ _) h_injective_finsupp injective_degree_enum (fun l => ⟨(hsize l).2.2.1, (hsize l).2.2.2⟩) h_tendsto_4
    (key p ϕ hnorm h_mem_filter_snd h_eta) seq_zero_eq.ge (fun j _ => (h_seq j).ge) h_homogeneous_in_set
  have hx' : (fun l => x (.inl (.inl l))) = z ∘ .inl := funext fun l => hxz (.inl l)
  rw [hx'] at hdvd
  exact h_mem_filter_snd (dvd_mul_of_dvd_right hdvd M)

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.composite_hypothesis_structure_bivariate_transcendence_valuation
