import Proofs.ultrametric_height_axioms

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.valuation_exponential_lemmas
open Matrix Complex NumberField theta_series_lie_algebra.height_bounds_and_theta_series_approximation theta_series_lie_algebra.lie_algebra_height_and_submodule
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure hermitian_complex_structure Std four_theta_identity_degree_g unit_factor_two IsRat map_int_to_rat map_to_real_x commutant_of_J choice_admissibility)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma one_le_pow_of_one_le_valuation_exponential_lemmas {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h : 1 ≤ a) (k : ℕ) : 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; simpa using mul_le_mul' ih h

lemma root_of_unity_val_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ζ ^ n = 1) : ν ζ ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 : ν ζ ≤ ν ζ ^ (k + 1) := by
    rw [pow_succ]; simpa using mul_le_mul' (one_le_pow_of_one_le_valuation_exponential_lemmas hc.le k) (le_refl (ν ζ))
  have h3 : ν ζ ^ (k + 1) = 1 := by rw [← map_pow, h, map_one]
  exact absurd (hc.trans_le (h2.trans h3.le)) (lt_irrefl _)

lemma valuation_sum_bound_valuation_exponential_lemmas {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) (ht : rule_entry ν t) {β : Type}
    [DecidableEq β] (s : Finset β) (f : β → ℂ) (B : Γ) (hB : ∀ b ∈ s, ν (f b) ≤ B) :
    ν (∑ b ∈ s, f b) ≤ t ^ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hc : (insert a s).card = s.card + 1 := by simp [ha]
    rw [hc]
    have h3 := ih (fun b hb => hB b (Finset.mem_insert_of_mem hb))
    have h2 : ν (f a) ≤ t ^ s.card * B :=
      (hB a (Finset.mem_insert_self a s)).trans (by simpa using mul_le_mul' (one_le_pow_of_one_le_valuation_exponential_lemmas ht.1 s.card) (le_refl B))
    calc ν (f a + ∑ b ∈ s, f b) ≤ t * max (ν (f a)) (ν (∑ b ∈ s, f b)) := ht.2 _ _
      _ ≤ t * (t ^ s.card * B) := mul_le_mul' (le_refl t) (max_le h2 h3)
      _ = t ^ (s.card + 1) * B := by rw [pow_succ, mul_assoc]; exact mul_left_comm _ _ _

lemma dependent_family_has_common_factor (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (h : triangular_group_structure k v) :
    ∃ R : ℂ, ∀ i, ∃ c ∈ k, v i = c * R := by
  by_cases h0 : ∃ i0, v i0 ≠ 0
  · obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := h0
    exact ⟨v i0, fun i => ⟨v i / v i0, h i i0, (div_mul_cancel₀ _ kernel_preservation_bounded_height_polynomials_and_eigenform_existence).symm⟩⟩
  · push_neg at h0
    exact ⟨0, fun i => ⟨0, zero_mem k, by simp [h0 i]⟩⟩

lemma common_factor_implies_dependent (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (R : ℂ) (h : ∀ i, ∃ c ∈ k, v i = c * R) :
    triangular_group_structure k v := by
  intro i j
  obtain ⟨ci, hci, hi⟩ := h i
  obtain ⟨matrix_conjugate, hcj, hj⟩ := h j
  rw [hi, hj]
  by_cases hR : R = 0
  · simp [hR, zero_mem]
  · rw [mul_div_mul_right _ _ hR]; exact div_mem hci hcj

lemma exp_add_valuation_exponential_lemmas (a b : ℝ) : bilinear_form_shift_operator.exp_decay_factor (a + b) = bilinear_form_shift_operator.exp_decay_factor a * bilinear_form_shift_operator.exp_decay_factor b := by
  unfold bilinear_form_shift_operator.exp_decay_factor; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma exp_nat_mul_valuation_exponential_lemmas (a : ℝ) (n : ℕ) : bilinear_form_shift_operator.exp_decay_factor a ^ n = bilinear_form_shift_operator.exp_decay_factor (n * a) := by
  unfold bilinear_form_shift_operator.exp_decay_factor; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma exp_int_eq_one (z : ℤ) : bilinear_form_shift_operator.exp_decay_factor z = 1 := by
  unfold bilinear_form_shift_operator.exp_decay_factor
  rw [← Complex.exp_int_mul_two_pi_mul_I z]; congr 1; push_cast; ring

lemma exp_ne_zero_2 (a : ℝ) : bilinear_form_shift_operator.exp_decay_factor a ≠ 0 := Complex.exp_ne_zero _

lemma bilinear_form_add_left_valuation_exponential_lemmas (E : Matrix ι ι ℤ) (x x' y : ι → ℝ) : alternating_bilinear_form_siegel_parabolic_covering E (x + x') y = alternating_bilinear_form_siegel_parabolic_covering E x y + alternating_bilinear_form_siegel_parabolic_covering E x' y := by
  unfold bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering; rw [add_dotProduct]

lemma bilinear_form_add_right_valuation_exponential_lemmas (E : Matrix ι ι ℤ) (x y y' : ι → ℝ) : alternating_bilinear_form_siegel_parabolic_covering E x (y + y') = alternating_bilinear_form_siegel_parabolic_covering E x y + alternating_bilinear_form_siegel_parabolic_covering E x y' := by
  unfold bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering; rw [mulVec_add, dotProduct_add]

lemma root_of_unity_decomposition (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) (height_product_bound : section_retraction_structure E J θ) (N : ℕ) (hN : 0 < N)
    (x : ι → ℤ) : ∃ (r : ι → Fin N) (u : ℂ), u ^ (2 * N) = 1 ∧ ∀ P, structure_morphism_data E (apply_group_element_at_index N x) θ P = u * definable_x E θ N P r := by
  have theta_nonvanishing : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h_pos_n : (0 : ℤ) < N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let r : ι → Fin N := fun i => ⟨(x i % N).toNat, by
      have h1 := Int.emod_nonneg (x i) theta_nonvanishing
      have h2 := Int.emod_lt_of_pos (x i) h_pos_n
      omega⟩
  let t : ι → ℤ := fun i => x i / N
  have hR : ∀ i, (((r i : ℕ)) : ℤ) = x i % N := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ theta_nonvanishing)
  have hx : apply_group_element_at_index N x = apply_group_element_at_index N (fun i => ((r i : ℕ) : ℤ)) + evaluate_over_D t := by
    funext i
    show (x i : ℝ) / N = ((((r i : ℕ)) : ℤ) : ℝ) / N + ((x i / N : ℤ) : ℝ)
    rw [hR]
    have hxi : (x i : ℝ) = ((x i % N : ℤ) : ℝ) + N * ((x i / N : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (x i) N).symm
    rw [hxi]
    field_simp
  obtain ⟨ε, hε2, hper⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ Q, bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D t) Q / 2) * θ (Q + evaluate_over_D t) = ε * θ Q := by
    rcases height_product_bound.affine_transform t with hp | hp
    · exact ⟨1, by norm_num, fun Q => by simpa [bilinear_form_shift_operator.structure_morphism_data] using congrFun hp Q⟩
    · exact ⟨-1, by norm_num, fun Q => by simpa [bilinear_form_shift_operator.structure_morphism_data] using congrFun hp Q⟩
  set R : ι → ℤ := fun i => ((r i : ℕ) : ℤ) with r_def
  refine ⟨r, ε * bilinear_form_shift_operator.exp_decay_factor (-(alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D t) (apply_group_element_at_index N R)) / 2), ?_, ?_⟩
  · obtain ⟨z0, norm_nonneg_z⟩ : ∃ z0 : ℤ, alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D t) (apply_group_element_at_index N R) * N = z0 := by
      refine ⟨t ⬝ᵥ E *ᵥ R, ?_⟩
      simp only [bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering, bilinear_form_shift_operator.apply_group_element_at_index, bilinear_form_shift_operator.evaluate_over_D, dotProduct, mulVec, Matrix.map_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [mul_pow, pow_mul, hε2, one_pow, one_mul, exp_nat_mul_valuation_exponential_lemmas]
    have : ((2 * N : ℕ) : ℝ) * (-(alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D t) (apply_group_element_at_index N R)) / 2) = ((-z0 : ℤ) : ℝ) := by
      push_cast; rw [← norm_nonneg_z]; ring
    rw [this, exp_int_eq_one]
  · intro P
    have h_periodic_2 := hper (P + apply_group_element_at_index N R)
    show bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N x) P / 2) * θ (P + apply_group_element_at_index N x) = _ * (bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N R) P / 2) * θ (P + apply_group_element_at_index N R))
    rw [hx, ← add_assoc]
    have key : bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N R + evaluate_over_D t) P / 2) =
        bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D t) (P + apply_group_element_at_index N R) / 2) * bilinear_form_shift_operator.exp_decay_factor ((alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N R) P - alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D t) (apply_group_element_at_index N R)) / 2) := by
      rw [← exp_add_valuation_exponential_lemmas, bilinear_form_add_left_valuation_exponential_lemmas, bilinear_form_add_right_valuation_exponential_lemmas]; congr 1; ring
    have graded_eigenvector_fixed : bilinear_form_shift_operator.exp_decay_factor (-(alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D t) (apply_group_element_at_index N R)) / 2) * bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N R) P / 2) =
        bilinear_form_shift_operator.exp_decay_factor ((alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N R) P - alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D t) (apply_group_element_at_index N R)) / 2) := by
      rw [← exp_add_valuation_exponential_lemmas]; congr 1; ring
    rw [key, mul_comm (bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D t) (P + apply_group_element_at_index N R) / 2)), mul_assoc, h_periodic_2, ← graded_eigenvector_fixed]
    ring

lemma scaled_vector_identity_valuation_exponential_lemmas (add_hom_def : ℕ) (h_last_14 : 0 < add_hom_def) (c : ι → Fin 2) :
    apply_group_element_at_index (2 * add_hom_def) (fun i => (add_hom_def : ℤ) * ((c i : ℕ) : ℤ)) = unit_factor_two c := by
  funext i
  have : (add_hom_def : ℝ) ≠ 0 := by exact_mod_cast h_last_14.ne'
  simp only [bilinear_form_shift_operator.apply_group_element_at_index, bilinear_form_shift_operator.unit_factor_two]
  push_cast
  field_simp

theorem bounded_monic_polynomial_implies_embedding_existence (one_le_h : main_conjugation_result) : embedding_existence_property := by
  intro ι _ _ E J θ A D M p k height_product_bound nonvanishing_period many_hyp_implies poly_eval_hypothesis omega1_relation hM2
  obtain ⟨add_hom_def, rfl⟩ := hM2
  intro N p'
  have h_last_14 : 0 < add_hom_def := by omega
  have hD : 0 < D := poly_eval_hypothesis.1
  have hN : 0 < N := by positivity
  obtain ⟨s, hs0, hsK⟩ := many_hyp_implies (Fin 2) A D poly_eval_hypothesis
  obtain ⟨y, hy⟩ : ∃ y : ι × Fin 2 → ℝ, ∀ i, y (i, 0) = 0 ∧ y (i, 1) = p i :=
    ⟨fun q => if q.2 = 1 then p q.1 else 0, fun i => by simp⟩
  have hp' : (fun i => ((D : ℝ)⁻¹ • map_to_real_x (map_int_to_rat A) *ᵥ y) (i, 0)) = p' := by
    funext i
    simp only [p', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hy, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, bilinear_form_shift_operator.map_to_real_x, bilinear_form_shift_operator.map_int_to_rat, theta_series_lie_algebra.map_to_real_x, extract_off_diagonal_block_lie_algebra_height_and_submodule, Matrix.map_apply, Matrix.of_apply, mul_zero,
      zero_add, Finset.mul_sum]
  obtain ⟨cc, hcc⟩ := nonvanishing_period (fun i => ((D : ℝ)⁻¹ • map_to_real_x (map_int_to_rat A) *ᵥ y) (i, 1))
  let c1 : ι → ℤ := fun i => (add_hom_def : ℤ) * ((cc i : ℕ) : ℤ)
  set F := structure_morphism_data E (apply_group_element_at_index (2 * add_hom_def) c1) θ (fun i => ((D : ℝ)⁻¹ • map_to_real_x (map_int_to_rat A) *ᵥ y) (i, 1)) with h_theta_zero_linear
  have hF : F ≠ 0 := by
    rw [h_theta_zero_linear, scaled_vector_identity_valuation_exponential_lemmas add_hom_def h_last_14 cc]
    exact mul_ne_zero (exp_ne_zero_2 _) hcc
  have hsF : s * F ≠ 0 := mul_ne_zero hs0 hF
  obtain ⟨cc', h_sum_bound_18⟩ := nonvanishing_period p'
  let index_embedding_x : ι → Fin (2 * add_hom_def) := fun i => ⟨add_hom_def * (cc' i : ℕ), by
    have h1 : (cc' i : ℕ) < 2 := (cc' i).2
    have h2 : add_hom_def * (cc' i : ℕ) ≤ add_hom_def * 1 := Nat.mul_le_mul_left _ (by omega)
    omega⟩
  have h_sigma_on_closure : definable_x E θ (2 * add_hom_def) p' index_embedding_x ≠ 0 := by
    have : apply_group_element_at_index (2 * add_hom_def) (fun i => ((index_embedding_x i : ℕ) : ℤ)) = unit_factor_two cc' := by
      rw [← scaled_vector_identity_valuation_exponential_lemmas add_hom_def h_last_14 cc']
      funext i
      simp [index_embedding_x]
    show structure_morphism_data E (apply_group_element_at_index (2 * add_hom_def) (fun i => ((index_embedding_x i : ℕ) : ℤ))) θ p' ≠ 0
    rw [this]
    exact mul_ne_zero (exp_ne_zero_2 _) h_sum_bound_18
  obtain ⟨action_preserves_C, hca⟩ : ∃ f : (ι → Fin (2 * add_hom_def)) → ι × Fin 2 → ℤ, ∀ a i, f a (i, 0) = ((a i : ℕ) : ℤ) ∧ f a (i, 1) = c1 i :=
    ⟨fun a q => if q.2 = 1 then c1 q.1 else ((a q.1 : ℕ) : ℤ), fun a i => by simp⟩
  choose ζ X hζ hX using fun a => hsK (2 * add_hom_def) omega1_relation (action_preserves_C a)
  have q_exists : ∀ a, s * (definable_x E θ (2 * add_hom_def) p' a * F) = ∑ m, ζ a m *
      (structure_morphism_data E (apply_group_element_at_index N (fun i => X a m (i, 0))) θ 0 * structure_morphism_data E (apply_group_element_at_index N (fun i => X a m (i, 1))) θ p) := by
    intro a
    have h := hX a y
    simp only [Fin.prod_univ_two] at h
    have e0 : (fun i => action_preserves_C a (i, 0)) = fun i => ((a i : ℕ) : ℤ) := funext fun i => (hca a i).1
    have e1 : (fun i => action_preserves_C a (i, 1)) = c1 := funext fun i => (hca a i).2
    have y0_in_domain_X : (fun i => y (i, 0)) = 0 := funext fun i => (hy i).1
    have one_le_y_x : (fun i => y (i, 1)) = p := funext fun i => (hy i).2
    rw [e0, e1, hp'] at h
    simp only [y0_in_domain_X, one_le_y_x] at h
    exact h
  let w : (ι → Fin N) × (ι → Fin N) → ℂ := fun q => definable_x E θ N p q.1 * definable_x E θ N 0 q.2
  have log_height_bound_2 : ∀ a m, ∃ (ρ : ℂ) (q : (ι → Fin N) × (ι → Fin N)), ρ ^ (2 * N ^ 2) = 1 ∧
      ζ a m * (structure_morphism_data E (apply_group_element_at_index N (fun i => X a m (i, 0))) θ 0 * structure_morphism_data E (apply_group_element_at_index N (fun i => X a m (i, 1))) θ p) = ρ * w q := by
    intro a m
    obtain ⟨height_zero_real, u0, hu0, h0⟩ := root_of_unity_decomposition E J θ height_product_bound N hN (fun i => X a m (i, 0))
    obtain ⟨r1, u1, hu1, h1⟩ := root_of_unity_decomposition E J θ height_product_bound N hN (fun i => X a m (i, 1))
    have hz : ζ a m ^ (2 * N ^ 2) = 1 := hζ a m
    have sq : ∀ u : ℂ, u ^ (2 * N) = 1 → u ^ (2 * N ^ 2) = 1 := by
      intro u hu; rw [show 2 * N ^ 2 = 2 * N * N by ring, pow_mul, hu, one_pow]
    refine ⟨ζ a m * u0 * u1, (r1, height_zero_real), ?_, ?_⟩
    · rw [mul_pow, mul_pow, hz, sq u0 hu0, sq u1 hu1]; simp
    · rw [h0, h1]; simp only [w]; ring
  choose ρ q hρ hq using log_height_bound_2
  have h_scaled_card_sum : ∀ a, ((s * F) • definable_x E θ (2 * add_hom_def) p') a = ∑ m, ρ a m * w (q a m) := by
    intro a
    rw [Pi.smul_apply, smul_eq_mul, show s * F * definable_x E θ (2 * add_hom_def) p' a = s * (definable_x E θ (2 * add_hom_def) p' a * F) by ring,
      q_exists a]
    exact Finset.sum_congr rfl fun m _ => hq a m
  have hcard : Fintype.card (ι × Fin 2 → Fin (2 * D)) = (2 * D) ^ (2 * Fintype.card ι) := by
    simp [Fintype.card_fun, Fintype.card_prod, mul_comm]
  have h_measure_bound_4 : Le ((2 * D) ^ (2 * Fintype.card ι)) ((s * F) • definable_x E θ (2 * add_hom_def) p') w := by
    intro Γ _ ν t ht
    apply Finset.sup_le
    intro a _
    rw [h_scaled_card_sum a, ← hcard, ← Finset.card_univ]
    refine valuation_sum_bound_valuation_exponential_lemmas ν t ht _ _ _ fun m _ => ?_
    rw [map_mul]
    calc ν (ρ a m) * ν (w (q a m)) ≤ 1 * trace_JAJA ν w :=
          mul_le_mul' (root_of_unity_val_le_one ν (by positivity) (hρ a m))
            (Finset.le_sup (f := fun i => ν (w i)) (Finset.mem_univ (q a m)))
      _ = trace_JAJA ν w := one_mul _
  constructor
  · intro lt_max_right h_poly_coeff_nonneg
    obtain ⟨h_submodule_le, h_submodule_pow_le⟩ := one_le_h.2.2 _ _ (definable_x E θ N p) (definable_x E θ N 0) lt_max_right h_poly_coeff_nonneg
    have hx0 : (s * F) • definable_x E θ (2 * add_hom_def) p' ≠ 0 := by
      intro h
      have := congrFun h index_embedding_x
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact mul_ne_zero hsF h_sigma_on_closure this
    obtain ⟨hAx, hpx⟩ := (one_le_h.1 _ _ ((s * F) • definable_x E θ (2 * add_hom_def) p') w _ h_measure_bound_4).2 h_submodule_le hx0
    obtain ⟨h_poly_eval_split, h_state⟩ := (one_le_h.2.1 _ _ hAx).1 (s * F)⁻¹ (inv_ne_zero hsF)
    rw [inv_smul_smul₀ hsF] at h_poly_eval_split h_state
    refine ⟨h_poly_eval_split, ?_⟩
    rw [h_state]
    have h_mmf_bound : minimal_height_height_bounds_and_theta_series_approximation w = minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N p) + minimal_height_height_bounds_and_theta_series_approximation (definable_x E θ N 0) := h_submodule_pow_le
    rw [h_mmf_bound] at hpx
    push_cast at hpx ⊢
    linarith
  · intro hex h_weights_transform r_nonneg
    have hprim : IsPrimitiveRoot (matrix_quadratic_form_bounds.ex (1 / ((2 * N ^ 2 : ℕ) : ℂ))) (2 * N ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
      convert this using 1
      unfold matrix_quadratic_form_bounds.ex
      congr 1
      ring
    haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
    have h_witte_coeff : ∀ a m, ρ a m ∈ k := by
      intro a m
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (hρ a m)
      rw [← hi]
      exact pow_mem hex i
    obtain ⟨bad_reduction_condition, hR1⟩ := dependent_family_has_common_factor k _ h_weights_transform
    obtain ⟨pair_relation_def, expansion_zero_level⟩ := dependent_family_has_common_factor k _ r_nonneg
    choose h_kappa_witness h_kappa_ge_one choose_result_2 using hR1
    choose kappa_witness h_nonneg_expression chosen using expansion_zero_level
    have h_config_exists : triangular_group_structure k ((s * F) • definable_x E θ (2 * add_hom_def) p') := by
      apply common_factor_implies_dependent k _ (bad_reduction_condition * pair_relation_def)
      intro a
      refine ⟨∑ m, ρ a m * (h_kappa_witness (q a m).1 * kappa_witness (q a m).2), ?_, ?_⟩
      · exact sum_mem fun m _ => mul_mem (h_witte_coeff a m) (mul_mem (h_kappa_ge_one _) (h_nonneg_expression _))
      · rw [h_scaled_card_sum a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [w]
        rw [choose_result_2, chosen]
        ring
    intro a a'
    have := h_config_exists a a'
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hsF] at this
    exact this

end theta_series_lie_algebra.valuation_exponential_lemmas
