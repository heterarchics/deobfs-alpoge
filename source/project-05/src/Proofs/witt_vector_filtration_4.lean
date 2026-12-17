module
public import Proofs.rational_approx_witt_vector
public import Proofs.witt_reindex_weight
public import Proofs.frobenius_witt_vector

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem ghost_norm_monotone {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y := by
  intro Q hQ
  rw [mem_closed_sublevel_iff] at hQ ⊢
  exact fun a ha => (hQ a ha).trans h

theorem ball_submodule_product_additive {M : Submodule K (computable_with_exp_bound K dep)} {x y : computable_with_exp_bound K dep} {s t : ℝ} (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 t)
    (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s) : y * x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (s + t) := by
  refine Submodule.mul_induction_on (C := fun z => y * z ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (s + t)) hx (fun u hu w hw => ?_)
    (fun u w hu hw => ?_)
  · rw [show y * (u * w) = u * (w * y) by ring]
    exact Submodule.mul_mem_mul hu (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hw hy)
  · rw [mul_add]
    exact add_mem hu hw

theorem submodule_product_monotone_witt_vector_filtration_and_weighted_graded {M M' N N' : Submodule K (computable_with_exp_bound K dep)} (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ hu _ boolean_component_weight => Submodule.mul_mem_mul (h₁ hu) (h₂ boolean_component_weight)

theorem filtered_module_rank_monotone {n : ℕ} {κ : Type} (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) {k k' : ℕ} (h : k ≤ k') :
    evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (ghost_norm_monotone (by exact_mod_cast h)))

variable [CharP K p]

theorem monotone_in_b_coefficient_bound {n : ℕ} {κ : Type} (r : tree_truncation_data p κ (witt_mv_polynomial K n ι)) (t : ℝ) {b b' : ℕ} (h : b ≤ b') :
    perturbed_point p K n t b r ≤ perturbed_point p K n t b' r :=
  Submodule.map_mono (inf_le_inf_left _ (ghost_norm_monotone (by exact_mod_cast h)))

theorem constant_poly_total_degree_bound {n : ℕ} (hn : 0 < n) (h : MvPolynomial ι K) :
    map_stab p (fun _ : ι => n) K h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 h.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.frobenius_twist_valuation_bound (p := p) m h 1 1 zero_le_one fun _ _ => le_rfl

theorem exists_K_poly_lift_witt_coeff {α β : Type} (n : ℕ) (den : MvPolynomial α (WittVector p K)) :
    ∃ h : MvPolynomial α K, h.totalDegree ≤ den.totalDegree ∧
      witt_denominator_power p K n (β := β) den = map_stab p _ K (rename Sum.inl h) := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  haveI : CharP (witt_mv_polynomial K n (α ⊕ β)) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (witt_mv_polynomial K n (α ⊕ β)) p := ExpChar.prime (Fact.out : p.Prime)
  let f : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  refine ⟨map f den, ?_, ?_⟩
  · simp only [totalDegree]
    exact Finset.sup_mono (support_map_subset f den)
  · have key : (iterateFrobenius (witt_mv_polynomial K n (α ⊕ β)) p (n - 1)).comp ((WittVector.constantCoeff (p := p)).comp
        (witt_eval_hom_witt_vector_polynomial_idioms p K fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a))) =
        (map_stab p (fun _ : α ⊕ β => n) K).toRingHom.comp ((rename Sum.inl).toRingHom.comp (map f)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a => ?_)
      · simp [witt_eval_hom_witt_vector_polynomial_idioms, f, map_stab, iterateFrobenius_def, WittVector.map_coeff, MvPolynomial.algebraMap_eq]
      · simp only [RingHom.coe_comp, Function.comp_apply, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_X, iterateFrobenius_def,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X, map_stab, aeval_X]
        rfl
    have := RingHom.congr_fun key den
    simp only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    exact this

theorem pull_compose_sum_inl {n : ℕ} {σ α β : Type} (e : σ → α) (Q : witt_mv_polynomial K n σ) :
    pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q = pull p K n Sum.inl (pull p K n e Q) := by
  rw [pull_eq_rename, pull_eq_rename, pull_eq_rename, rename_rename]
  rfl

end

theorem derivative_approximation_lemma_witt_vector_filtration_and_weighted_graded_3 : derivative_approximation_lemma_witt_vector_filtration_and_weighted_graded_2 := by
  intro n k θ a p _ K _ _ α β _ _ den num σ _ e T P Q γ A j _ hT degree_upper_bound hn hθ he hden hnum _ hS hP hj hQ hγ hA hV
    E k₁ k₂ hE hk₁ hk₂ I hI
  obtain ⟨-, -, -, h_intro_var_37, -⟩ := hT p K n
  obtain ⟨h_injective_18, embedding_exists, -, -, -⟩ := h_intro_var_37 (fun s => (Sum.inl (e s) : α ⊕ β)) (Sum.inl_injective.comp he)
  obtain ⟨injectivity_witness, -, -, h_injective_result, -⟩ := h_intro_var_37 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  obtain ⟨I', h_prime_4, hI'⟩ := embedding_exists I
  obtain ⟨h₀, hh₀, hd₀⟩ := exists_K_poly_lift_witt_coeff (p := p) (β := β) n den
  obtain ⟨m, hm⟩ : ∃ m, m = a + θ := ⟨_, rfl⟩
  rw [← hm] at ⊢
  rw [hI', map_pow]
  set d := witt_denominator_power p K n (β := β) den with hd
  set q := pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q with hq
  set a' := pull p K n (Sum.inl : α → α ⊕ β) A with ha'
  set Y := T (P ^ m) with hY
  have hdk : d ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
    rw [hd₀]
    exact ghost_norm_monotone (by exact_mod_cast ((totalDegree_rename_le _ _).trans hh₀).trans hden)
      (constant_poly_total_degree_bound hn _)
  have q_in_weight_submodule : q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := h_injective_18 1 k Q (mem_closed_sublevel_iff.2 fun b hb => (mem_valuation_set_iff_val_eq.1 hQ b hb).le.trans hγ)
  have h_mem_weight_submodule : a' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := injectivity_witness 1 k A hA
  have term_tbyzkj : pull p K n Sum.inl (map_stab p _ K h₀) = d := by rw [h_injective_result, hd₀]
  have h_rat_between : pull p K n Sum.inl (pull p K n e Q) = q := (pull_compose_sum_inl e Q).symm
  obtain ⟨b', hb'⟩ : ∃ b', b' = m * (k * k + 2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨span_2, hbc⟩ : ∃ span_2, span_2 = (2 * n * k + 2) * b' := ⟨_, rfl⟩
  obtain ⟨e_map_i_idempotent, valued_unique_under_divisibility⟩ : ∃ e_map_i_idempotent, e_map_i_idempotent = n * (b' - θ) + j * m + n * θ := ⟨_, rfl⟩
  have theta_eventually_lt : θ ≤ m := by omega
  have max_bounded : m ≤ b' := by rw [hb']; exact Nat.le_mul_of_pos_right m (by positivity)
  have h_theta_le_b : θ ≤ b' := theta_eventually_lt.trans max_bounded
  have hjm : j * m * k ≤ k * k * m := by nlinarith [Nat.mul_le_mul_right (m * k) hj]
  have h_good_hypotheses_3 : witt_vanishing_criterion p K n den num (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow] at h
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, pow_mul, ← mul_pow, h, mul_pow, sub_self]
  have h_total_degree_le_2 : d ^ (j * m) * q ^ m - a' ^ m * P ^ m ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b' := by
    refine Submodule.sub_mem _ (ghost_norm_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hdk _) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 q_in_weight_submodule _)))
      (ghost_norm_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_mem_weight_submodule _) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hP _)))
    · have : j * m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
    · have : m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
  have hT₁ : T (d ^ (j * m) * q ^ m) = d ^ (j * m) * q ^ m * d ^ (n * θ) := by
    have h := hS.pull (map_stab p _ K h₀ ^ (j * m) * pull p K n e Q ^ m) 1
    rw [mul_one, hS.one, map_mul, map_pow, map_pow, term_tbyzkj, h_rat_between] at h
    exact h
  have hT₂ : T (a' ^ m * P ^ m) = a' ^ m * Y := by
    have h := hS.pull (A ^ m) (P ^ m)
    rw [map_pow] at h
    exact h
  have h_eval_le_perturbed := hS.perturbed_point b' _ h_theta_le_b h_total_degree_le_2 h_good_hypotheses_3
  have hsplit : d ^ (n * (b' - θ)) * T (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) =
      d ^ e_map_i_idempotent * q ^ m - (d ^ (n * (b' - θ)) * a' ^ m) * Y := by
    rw [map_sub, hT₁, hT₂, valued_unique_under_divisibility, pow_add, pow_add]
    ring
  rw [hsplit] at h_eval_le_perturbed
  have h_homomorphism_result : d ^ (n * (b' - θ)) * a' ^ m ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 span_2 := by
    refine ghost_norm_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hdk _) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_mem_weight_submodule _))
    have h1 : n * (b' - θ) * k + m * k ≤ span_2 := by
      have : n * (b' - θ) ≤ n * b' := Nat.mul_le_mul_left n (Nat.sub_le _ _)
      rw [hbc]; nlinarith
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at this ⊢
    linarith
  have h_theta_le_bound : θ - 1 + 1 = θ := by omega
  have h_det_norm_lower_bound : perturbed_point p K n θ b' (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b' + n * k * b' : ℕ) ≤
      perturbed_point p K n ((θ - 1 + 1 : ℕ) : ℝ) span_2 (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 span_2 := by
    rw [h_theta_le_bound]
    refine submodule_product_monotone_witt_vector_filtration_and_weighted_graded (monotone_in_b_coefficient_bound _ _ ?_) (ghost_norm_monotone ?_)
    · rw [hbc]
      exact Nat.le_mul_of_pos_left b' (by omega)
    · have : b' + n * k * b' ≤ span_2 := by
        rw [hbc, show (2 * n * k + 2) * b' = (b' + n * k * b') + (b' + n * k * b') by ring]
        exact Nat.le_add_right _ _
      exact_mod_cast this
  have hout := degree_upper_bound hT p K n α β den num k e_map_i_idempotent (θ - 1) span_2 (q ^ m) (d ^ (n * (b' - θ)) * a' ^ m) Y I' hn hden hnum
    h_homomorphism_result (h_det_norm_lower_bound h_eval_le_perturbed) (by rw [h_prime_4]; rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hI)
  rw [h_theta_le_bound, ← hd] at hout
  have idempotent_theta_le_e : e_map_i_idempotent * θ ≤ E := by
    refine le_trans ?_ hE
    have h1 : e_map_i_idempotent = n * b' + j * m := by
      rw [valued_unique_under_divisibility, show n * (b' - θ) + j * m + n * θ = n * (b' - θ + θ) + j * m by ring, Nat.sub_add_cancel h_theta_le_b]
    have h2 : j * m ≤ b' := by
      rw [hb', mul_comm j m]
      exact Nat.mul_le_mul_left m (hj.trans (by linarith only [Nat.zero_le (k * k)]))
    have h3 : (n * b' + j * m) * θ ≤ (n + 1) * b' * θ := by
      refine Nat.mul_le_mul_right θ ?_
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left h2 _
    rw [h1, squared_k_product_formula, ← hm]
    simpa [hb'] using h3
  have h_r_a_bound := ball_submodule_product_additive (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hdk (E - e_map_i_idempotent * θ)) hout
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel idempotent_theta_le_e] at h_r_a_bound
  have hcast : ((θ - 1 : ℕ) : ℝ) = (θ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine submodule_product_monotone_witt_vector_filtration_and_weighted_graded (sup_le_sup ?_ (filtered_module_rank_monotone _ ?_)) (ghost_norm_monotone ?_) h_r_a_bound
  · apply le_of_eq
    rw [span_of_weighted_images, hcast, hY, hm]
  · have h1 : (k + 2) * span_2 = double_k_product_formula n k θ a := by rw [double_k_product_formula, ← hm, hbc, hb']; ring
    calc span_2 ≤ (k + 2) * span_2 := Nat.le_mul_of_pos_left span_2 (by omega)
      _ = double_k_product_formula n k θ a := h1
      _ ≤ double_k_product_formula n k θ a + k * E := Nat.le_add_right    _ _
      _ ≤ k₁ := hk₁
      _ ≤ k₂ := hk₂
  · have h1 : (k + 2) * span_2 = double_k_product_formula n k θ a := by rw [double_k_product_formula, ← hm, hbc, hb']; ring
    have h_bounded_orbit : E = e_map_i_idempotent * θ + (E - e_map_i_idempotent * θ) := (Nat.add_sub_cancel' idempotent_theta_le_e).symm
    have h2 : ((k + 2) * span_2 + k * e_map_i_idempotent * θ : ℕ) + (E - e_map_i_idempotent * θ : ℕ) * k ≤ k₁ := by
      have e : (k + 2) * span_2 + k * e_map_i_idempotent * θ + (E - e_map_i_idempotent * θ) * k = double_k_product_formula n k θ a + k * E := by
        rw [← h1]
        conv_rhs => rw [h_bounded_orbit]
        ring
      rw [e]
      exact hk₁
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at this ⊢
    linarith

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
