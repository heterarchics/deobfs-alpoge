import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.F

variable {κ : Type}

private theorem zero_mem_congruence_set (x : κ → ℂ) : sieve_parameter_conditions x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

private theorem relation_transitive_irreducible_component_dimension_3 {a b y z : κ → ℂ} (hy : sieve_parameter_conditions a y) (hz : sieve_parameter_conditions b z) (hyz : sieve_parameter_conditions y z) :
    sieve_parameter_conditions a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  refine ⟨t⁻¹ * u * s, by simp [hs, ht, hu], funext fun c => ?_⟩
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
  calc b c = t⁻¹ * (t * b c) := by field_simp
    _ = t⁻¹ * u * s * a c := by rw [hc]; ring

private theorem predicate_respects_relation {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : bounded_degree_ultraproduct_valuation_measure E d x) (hp : sieve_parameter_conditions x y) :
    bounded_degree_ultraproduct_valuation_measure E d y := by
  obtain ⟨L, hL, hr, hx⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  refine ⟨L, hL, hr, fun c₀ c => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs]
  exact hx c₀ c

private theorem weight_bounded_monotone {E : Subfield ℂ} {d D : ℕ} {x : κ → ℂ} (h : bounded_degree_ultraproduct_valuation_measure E d x) (h_finrank_pos_5 : d ≤ D) :
    bounded_degree_ultraproduct_valuation_measure E D x := by
  obtain ⟨L, hL, hr, hx⟩ := h
  exact ⟨L, hL, hr.trans h_finrank_pos_5, hx⟩

private theorem bounded_by_growth_condition (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ,
    (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ (1 / (2 * (k : ℝ) + 2)) → d ≤ D := by
  refine ⟨⌈max C 1 ^ (2 * k + 2) * (c + 1)⌉₊, fun d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | moller_character_formula
  · exact Nat.zero_le _
  set T : ℝ := ((c * d ^ k + 1 : ℕ) : ℝ) with ht_def
  set y : ℝ := T ^ (1 / (2 * (k : ℝ) + 2)) with h_y_def_2
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hT _
  have hyT : y ^ (2 * k + 2) = T := by
    rw [h_y_def_2, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have : 1 / (2 * (k : ℝ) + 2) * ((2 * k + 2 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast moller_character_formula
  have hM : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (d : ℝ) ≤ max C 1 * y := hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
  have h2 : (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := by
    rw [← hyT, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ moller_column_decomposition
  have h_t_upper_bound : T ≤ ((c : ℝ) + 1) * (d : ℝ) ^ k := by
    rw [ht_def]
    push_cast
    nlinarith
  have h3 : (d : ℝ) ^ k * (d : ℝ) ^ (k + 2) ≤ (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by
    rw [← pow_add, show k + (k + 2) = 2 * k + 2 by ring]
    calc (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := h2
      _ ≤ max C 1 ^ (2 * k + 2) * (((c : ℝ) + 1) * (d : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h_t_upper_bound (by positivity)
      _ = (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by ring
  have h4 : (d : ℝ) ^ (k + 2) ≤ max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (d : ℝ) ≤ (d : ℝ) ^ (k + 2) := le_self_pow₀ moller_column_decomposition (by omega)
  exact_mod_cast (h5.trans h4).trans (Nat.le_ceil _)

private theorem image_set_decomposition {A : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {V : Set A}
    (hV : ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V) : ring_like_structure_on_relation X (G_composition θ) V ∧ V ⊆ X := by
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨⟨T, fun f hf => ?_, rfl⟩, fun τ hτ => hτ.1⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hT hf
  exact ⟨k, P, hP, fun _ => Set.mem_univ _, rfl⟩

end matrix_quadratic_form_bounds.F

theorem matrix_quadratic_form_bounds.F.main_implication_chain_galois : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.F.matrix_bound_from_data → matrix_quadratic_form_bounds.F.almost_finite_zeros := by
  classical
  intro h_intro h_theta_3 A κ _ X θ 𝒯 is_toric_image_set sp low_rank_decomposition_circuit_complexity_encoding_3 ζ hM hS hO E hE hζ hc_quotient V hV
  obtain ⟨c, k, h_pair_elim⟩ := hc_quotient
  obtain ⟨h_decomp_11, poly_inequality⟩ := matrix_quadratic_form_bounds.F.image_set_decomposition hV
  obtain ⟨C, hC⟩ := hO V h_decomp_11 (1 / (2 * (k : ℝ) + 2)) (by positivity)
  obtain ⟨D, hD⟩ := matrix_quadratic_form_bounds.F.bounded_by_growth_condition C c k
  refine ((Set.finite_le_nat (c * D ^ k)).biUnion fun N _ => hS.fin N).subset ?_
  rintro _ ⟨p, hpV, halg, hnj, rfl⟩
  have hpX := poly_inequality hpV
  obtain ⟨d, σ, d_sigma_property, sigma_threshold, hpd, h_alg_cond⟩ := (h_intro E hE).2.2 κ (θ p) (hM.ne p hpX) halg
  have hconj : ∀ i, ∃ q, matrix_quadratic_form_bounds.F.frobenius_data_unitary_approximation_setup X θ (σ i) p q ∧
      matrix_quadratic_form_bounds.F.dim X (matrix_quadratic_form_bounds.F.G_composition θ) (sp q) = matrix_quadratic_form_bounds.F.dim X (matrix_quadratic_form_bounds.F.G_composition θ) (sp p) :=
    fun i => hS.implies_4 (σ i) (d_sigma_property i ζ hζ) p hpX
  choose q hq conj_property using hconj
  have hqV : ∀ i, q i ∈ V ∧ ¬ matrix_quadratic_form_bounds.F.level_relation X θ sp V (q i) := by
    intro i
    have hσ := ((h_theta_3 A κ X θ 𝒯 is_toric_image_set sp low_rank_decomposition_circuit_complexity_encoding_3 ζ hM hS).2.2 (σ i) (d_sigma_property i ζ hζ)).2 p (q i) (hq i)
    obtain ⟨hmem, h_level_relation⟩ := (hσ.2 (E : Set ℂ) (d_sigma_property i)).2 V hV
    exact ⟨hmem.1 hpV, fun h => hnj (h_level_relation h)⟩
  have low_rank_circuit_bound : ∀ i, ∃ N ≤ c * d ^ k, low_rank_decomposition_circuit_complexity_encoding_3 (sp (q i)) N := fun i =>
    h_pair_elim d (q i) (hq i).2.1 (matrix_quadratic_form_bounds.F.predicate_respects_relation (sigma_threshold i) (hq i).2.2)
  have hinj : ∀ i j, matrix_quadratic_form_bounds.sieve_parameter_conditions (θ (q i)) (θ (q j)) → i = j := fun i j h =>
    h_alg_cond i j (matrix_quadratic_form_bounds.F.relation_transitive_irreducible_component_dimension_3 (hq i).2.2 (hq j).2.2 h)
  have h_q_injective : Function.Injective q := fun i j h => hinj i j (by rw [h]; exact matrix_quadratic_form_bounds.F.zero_mem_congruence_set _)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ h_q_injective, Finset.card_univ, Fintype.card_fin]
  have h_finrank_pos_5 : d ≤ D := by
    apply hD d
    by_contra hlt
    have image_in_v : ∀ p' ∈ Finset.univ.image q, p' ∈ V ∧
        matrix_quadratic_form_bounds.F.dim X (matrix_quadratic_form_bounds.F.G_composition θ) (sp p') = matrix_quadratic_form_bounds.F.dim X (matrix_quadratic_form_bounds.F.G_composition θ) (sp p) ∧
        ∃ N ≤ c * d ^ k + 1, low_rank_decomposition_circuit_complexity_encoding_3 (sp p') N := by
      intro p' hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨N, hN, hcx⟩ := low_rank_circuit_bound i
      exact ⟨(hqV i).1, conj_property i, N, hN.trans (Nat.le_succ _), hcx⟩
    have h_pairwise : ∀ p' ∈ Finset.univ.image q, ∀ p'' ∈ Finset.univ.image q,
        matrix_quadratic_form_bounds.sieve_parameter_conditions (θ p') (θ p'') → p' = p'' := by
      intro p' hp' p'' hp'' embed_extended_into_augmented
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp''
      rw [hinj i j embed_extended_into_augmented]
    obtain ⟨p', hp', hj⟩ := hC (matrix_quadratic_form_bounds.F.dim X (matrix_quadratic_form_bounds.F.G_composition θ) (sp p)) (c * d ^ k + 1) (Finset.univ.image q)
      (Nat.le_add_left 1 _) image_in_v h_pairwise (by rw [hcard]; exact lt_of_not_ge hlt)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact (hqV i).2 hj
  obtain ⟨N, hN, hcx⟩ := h_pair_elim D p hpX (matrix_quadratic_form_bounds.F.weight_bounded_monotone hpd h_finrank_pos_5)
  exact Set.mem_biUnion hN ⟨(hS.least p hpX).1.1, hcx⟩
