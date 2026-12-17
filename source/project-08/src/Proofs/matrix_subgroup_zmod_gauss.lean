import Proofs.mod_p_galois_torsion

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open diophantine_approximation_height_bounds Real Module Matrix
open scoped Classical

namespace main_hypothesis_chain_f

variable {p : ℕ}

lemma matrix_set_submodule_closure {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : is_special_matrix_set A) :
    (∀ a ∈ A, ∀ b ∈ A, ∀ s t : ZMod p, s • a + t • b ∈ A) ∧ ∀ s : ZMod p, s • (1 : Matrix _ _ _) ∈ A := by
  rcases hA with ⟨ν, -, rfl⟩ | ⟨J, -, rfl⟩
  · refine ⟨fun a ⟨x, hx⟩ b ⟨y, hy⟩ s t => ⟨s * x + t * y, ?_⟩, fun s => ⟨s, ?_⟩⟩
    · rw [vecMul_add, vecMul_smul, vecMul_smul, hx, hy, smul_smul, smul_smul, add_smul]
    · rw [vecMul_smul, vecMul_one]
  · refine ⟨fun a ⟨x, y, hx⟩ b ⟨x', y', hy⟩ s t => ⟨s * x + t * x', s * y + t * y', ?_⟩,
      fun s => ⟨s, 0, by simp⟩⟩
    rw [hx, hy]
    module

def add_subgroup_of_closed_set {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : is_special_matrix_set A) :
    AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)) where
  carrier := A
  add_mem' ha hb := by simpa using (matrix_set_submodule_closure hA).1 _ ha _ hb 1 1
  zero_mem' := by simpa using (matrix_set_submodule_closure hA).2 0
  neg_mem' ha := by simpa using (matrix_set_submodule_closure hA).1 _ ha _ ha (-1) 0

lemma mem_add_subgroup_iff {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : is_special_matrix_set A)
    (a : Matrix (Fin 2) (Fin 2) (ZMod p)) : a ∈ add_subgroup_of_closed_set hA ↔ a ∈ A := Iff.rfl

lemma proper_subset_exists [Fact p.Prime] {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : is_special_matrix_set A) :
    ∃ a, a ∉ A := by
  rcases hA with ⟨ν, hν, rfl⟩ | ⟨J, ⟨pred_trace, det_bound_divisibility⟩, rfl⟩
  · by_cases h0 : ν 0 = 0
    · have h1 : ν 1 ≠ 0 := fun h1 => hν (by ext i; fin_cases i <;> simp [h0, h1])
      refine ⟨!![0, 0; 1, 0], fun ⟨t, ht⟩ => h1 ?_⟩
      have := congr_fun ht 0
      simp [vecMul, dotProduct, Fin.sum_univ_two, h0] at this
      exact this
    · refine ⟨!![0, 1; 0, 0], fun ⟨t, ht⟩ => h0 ?_⟩
      have e0 := congr_fun ht 0
      have e1 := congr_fun ht 1
      simp [vecMul, dotProduct, Fin.sum_univ_two] at e0 e1
      rcases e0 with rfl | h
      · simpa using e1
      · exact h
  · refine ⟨!![1, 0; 0, 0], fun ⟨s, t, hst⟩ => ?_⟩
    have block_matrix_product_first_entry := congr_fun (congr_fun hst 0) 0
    have h_upper_unipotent_apply := congr_fun (congr_fun hst 0) 1
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := congr_fun (congr_fun hst 1) 0
    have h_block_one := congr_fun (congr_fun hst 1) 1
    simp at block_matrix_product_first_entry h_upper_unipotent_apply frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_block_one
    rw [trace_fin_two] at pred_trace
    by_cases ht : t = 0
    · subst ht
      simp at block_matrix_product_first_entry h_block_one
      exact one_ne_zero (block_matrix_product_first_entry.trans h_block_one.symm)
    · have height_zero_one_bound : J 0 1 = 0 := by simpa [ht] using h_upper_unipotent_apply
      have eval_sum_result : J 1 0 = 0 := by simpa [ht] using frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant
      apply det_bound_divisibility (J 0 0)
      rw [det_fin_two, height_zero_one_bound, eval_sum_result]
      linear_combination J 0 0 * pred_trace

lemma card_2x2_matrix_zmod_matrix_subgroup_and_linear_independence [Fact p.Prime] : Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
  rw [Fintype.card_eq_nat_card]
  change Nat.card (Fin 2 → Fin 2 → ZMod p) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin]
  ring

lemma ncard_bounds [Fact p.Prime] {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : is_special_matrix_set A) :
    p ≤ A.ncard ∧ A.ncard ≤ p ^ 3 := by
  have hp := (Fact.out : p.Prime)
  constructor
  · have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (ZMod p))) (t := A)
      (fun s => s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) (fun s _ => (matrix_set_submodule_closure hA).2 s)
      (fun s _ s' _ h => by simpa using congr_fun (congr_fun h 0) 0)
    simpa [Set.ncard_univ, Nat.card_zmod] using this
  · have hdvd := (add_subgroup_of_closed_set hA).card_addSubgroup_dvd_card
    have hcard : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
      rw [Nat.card_eq_fintype_card, card_2x2_matrix_zmod_matrix_subgroup_and_linear_independence]
    have hA' : Nat.card (add_subgroup_of_closed_set hA) = A.ncard := Nat.card_coe_set_eq A
    rw [hcard, hA', Nat.dvd_prime_pow hp] at hdvd
    obtain ⟨k, hk, hk'⟩ := hdvd
    rw [hk']
    refine Nat.pow_le_pow_right hp.pos ?_
    by_contra h4
    obtain ⟨a, ha⟩ := proper_subset_exists hA
    have htop : add_subgroup_of_closed_set hA = ⊤ := by
      rw [← AddSubgroup.card_eq_iff_eq_top, hA', hk', hcard]
      congr 1
      omega
    exact ha ((mem_add_subgroup_iff hA a).1 (htop ▸ AddSubgroup.mem_top a))

lemma image_cardinality_dichotomy [Fact p.Prime] {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : is_special_matrix_set A)
    (μ : Fin 2 → ZMod p) (hμ : μ ≠ 0) :
    (A ⊆ eigenspace_of_vector μ ∧ p ≤ {v | ∃ a ∈ A, v = μ ᵥ* a}.ncard) ∨ p ^ 2 ≤ {v | ∃ a ∈ A, v = μ ᵥ* a}.ncard := by
  have hclosed := matrix_set_submodule_closure hA
  by_cases h : A ⊆ eigenspace_of_vector μ
  · refine Or.inl ⟨h, ?_⟩
    have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (ZMod p)))
      (t := {v | ∃ a ∈ A, v = μ ᵥ* a}) (fun s => s • μ)
      (fun s _ => ⟨s • 1, hclosed.2 s, by rw [vecMul_smul, vecMul_one]⟩)
      (fun s _ s' _ hs => smul_left_injective (ZMod p) hμ hs)
    simpa [Set.ncard_univ, Nat.card_zmod] using this
  · refine Or.inr ?_
    obtain ⟨a, ha, hab⟩ := Set.not_subset.1 h
    have hw : ∀ t : ZMod p, μ ᵥ* a ≠ t • μ := fun t ht => hab ⟨t, ht⟩
    have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (ZMod p × ZMod p)))
      (t := {v | ∃ a ∈ A, v = μ ᵥ* a}) (fun st => st.1 • μ + st.2 • (μ ᵥ* a))
      (fun st _ => ⟨st.1 • 1 + st.2 • a, hclosed.1 _ (by simpa using hclosed.2 1) _ ha _ _, by
        rw [vecMul_add, vecMul_smul, vecMul_smul, vecMul_one]⟩)
      (by
        rintro ⟨s, t⟩ - ⟨s', t'⟩ - hst
        simp only at hst
        by_cases h_norm_sq_nonneg : t = t'
        · subst h_norm_sq_nonneg
          simpa using smul_left_injective (ZMod p) hμ (add_right_cancel hst)
        · exfalso
          have h2 : (t - t') • (μ ᵥ* a) = (s' - s) • μ := by
            linear_combination (norm := module) hst
          apply hw ((t - t')⁻¹ * (s' - s))
          rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h_norm_sq_nonneg), one_smul])
    simpa [Set.ncard_univ, Nat.card_zmod, sq] using this

lemma linear_independent_bound_matrix_subgroup_and_linear_independence [Fact p.Prime] {N : ℕ} {f : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hf : LinearIndependent ℂ f) : N ≤ p ^ 4 := by
  have := hf.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card ℂ (η := Matrix (Fin 2) (Fin 2) (ZMod p)), card_2x2_matrix_zmod_matrix_subgroup_and_linear_independence] at this
  simpa using this


lemma period_lower_bound_matrix_subgroup_and_linear_independence {Λ : PeriodPair} (hΛ : good_basis_structure_valuation_transcendence_main Λ) (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ‖Λ.ω₁‖ ≤ 2 * ‖x * Λ.ω₁ + y * Λ.ω₂‖ := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hpos : 0 < ‖Λ.ω₁‖ := norm_pos_iff.2 h1
  set τ := Λ.ω₂ / Λ.ω₁ with tau_def_proof
  have he : (x : ℂ) * Λ.ω₁ + y * Λ.ω₂ = Λ.ω₁ * (x + y * τ) := by
    rw [tau_def_proof]
    field_simp
  suffices h : 1 / 2 ≤ ‖(x : ℂ) + y * τ‖ by
    rw [he, norm_mul]
    nlinarith
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.2 hy)
    subst hy
    simp only [Int.cast_zero, zero_mul, add_zero, Complex.norm_intCast]
    have : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
    linarith
  · have hτ : 1 ≤ ‖τ‖ := by
      rw [tau_def_proof, norm_div, le_div_iff₀ hpos]
      linarith [hΛ.1]
    have hasFDeriv_re_of_hasDerivAt : |τ.re| ≤ 1 / 2 := hΛ.2
    have hasFDeriv_im_of_hasDerivAt : 1 / 2 ≤ |τ.im| := by
      have h2 : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have h3 : τ.re ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg τ.re, sq_abs τ.re]
      nlinarith [abs_nonneg τ.im, sq_abs τ.im]
    have h_one_le_abs_y : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
    calc (1 / 2 : ℝ) ≤ |(y : ℝ)| * |τ.im| := by nlinarith [abs_nonneg τ.im]
      _ = |((x : ℂ) + y * τ).im| := by simp [abs_mul]
      _ ≤ _ := Complex.abs_im_le_norm _

lemma torsion_point_separation [Fact p.Prime] {Λ : PeriodPair} (hΛ : good_basis_structure_valuation_transcendence_main Λ) (a : Fin 2 → ZMod p) (ha : a ≠ 0)
    (ω : ℂ) (hω : ω ∈ Λ.lattice) : ‖Λ.ω₁‖ / (2 * p) ≤ ‖lattice_point_from_zmod_pair Λ a - ω‖ := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hω
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set x : ℤ := (a 0).val - p * m with h_x_def
  set y : ℤ := (a 1).val - p * n with h_y_def_2
  have hx : ((x : ℤ) : ZMod p) = a 0 := by simp [h_x_def]
  have hy : ((y : ℤ) : ZMod p) = a 1 := by simp [h_y_def_2]
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    ext i
    fin_cases i
    · simpa [h.1] using hx.symm
    · simpa [h.2] using hy.symm
  have he : lattice_point_from_zmod_pair Λ a - (m * Λ.ω₁ + n * Λ.ω₂) = (x * Λ.ω₁ + y * Λ.ω₂) / p := by
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [lattice_point_from_zmod_pair, h_x_def, h_y_def_2]
    push_cast
    field_simp
    ring
  rw [he, norm_div, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hp]
  nlinarith [period_lower_bound_matrix_subgroup_and_linear_independence hΛ x y hxy]

lemma weierstrass_p_bound [Fact p.Prime] (hS : lattice_norm_and_truncation_bounds) {Λ : PeriodPair} (hΛ : good_basis_structure_valuation_transcendence_main Λ)
    (a : Fin 2 → ZMod p) (ha : a ≠ 0) :
    ‖Λ.weierstrassP (lattice_point_from_zmod_pair Λ a)‖ ≤ (4 * p ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2) * ‖Λ.ω₁‖⁻¹ ^ 2 := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hpos : 0 < ‖Λ.ω₁‖ := norm_pos_iff.2 h1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ((hS Λ hΛ).1 (lattice_point_from_zmod_pair Λ a) (‖Λ.ω₁‖ / (2 * p)) (by positivity) (torsion_point_separation hΛ a ha)).trans
    (le_of_eq ?_)
  field_simp
  ring

lemma eisenstein_g2_bound (hS : lattice_norm_and_truncation_bounds) {Λ : PeriodPair} (hΛ : good_basis_structure_valuation_transcendence_main Λ) : ‖Λ.g₂‖ ≤ 1800 * ‖Λ.ω₁‖⁻¹ ^ 4 := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, (e v : ℂ) = v 0 * Λ.ω₁ + v 1 * Λ.ω₂ := fun v => Λ.latticeEquiv_symm_apply _
  set f : (Fin 2 → ℤ) → ℂ := fun v => ((v 0 * Λ.ω₁ + v 1 * Λ.ω₂) ^ 4)⁻¹ with hf_def
  have hG : Λ.G 4 = ∑' v, f v := by
    rw [PeriodPair.G, ← e.tsum_eq (fun l : Λ.lattice => ((l : ℂ) ^ 4)⁻¹)]
    simp only [he, hf_def]
  have hf : ∀ v, ‖f v‖ = if 1 ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0 := by
    intro v
    split_ifs with boolean_component_weight
    · simp [hf_def, norm_inv, norm_pow]
    · have h0 : v = 0 := by
        ext i
        have h' := (norm_le_pi_norm v i).trans_lt (not_le.1 boolean_component_weight)
        rw [Int.norm_eq_abs] at h'
        have h'' : |v i| < 1 := by exact_mod_cast h'
        rw [abs_lt] at h''
        simp only [Pi.zero_apply]
        omega
      simp [hf_def, h0]
  have hsum : ‖∑' v, f v‖ ≤ ∑' v, ‖f v‖ := by
    by_cases hs : Summable fun v => ‖f v‖
    · exact norm_tsum_le_tsum_norm hs
    · rw [tsum_eq_zero_of_not_summable (summable_norm_iff.not.1 hs), tsum_eq_zero_of_not_summable hs]
      simp
  have t_pow_bound := (hS Λ hΛ).2 1 le_rfl
  simp only [one_pow, one_mul] at t_pow_bound
  rw [PeriodPair.g₂, norm_mul, hG]
  calc ‖(60 : ℂ)‖ * ‖∑' v, f v‖ ≤ 60 * ∑' v, ‖f v‖ := by
        rw [show ‖(60 : ℂ)‖ = 60 by norm_num]
        gcongr
    _ = 60 * ∑' v : Fin 2 → ℤ, (if 1 ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) := by
        rw [tsum_congr hf]
    _ ≤ 60 * (30 / ‖Λ.ω₁‖ ^ 4) := by gcongr
    _ = _ := by rw [inv_pow]; ring

lemma sum_weierstrass_bound [Fact p.Prime] (hS : lattice_norm_and_truncation_bounds) {Λ : PeriodPair} (hΛ : good_basis_structure_valuation_transcendence_main Λ)
    (s : Finset (Fin 2 → ZMod p)) (hs : (0 : Fin 2 → ZMod p) ∉ s) :
    ‖sum_weierstrass_p_squared Λ s‖ ≤ (p : ℝ) ^ 2 * (6 * ((4 * p ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2) * ‖Λ.ω₁‖⁻¹ ^ 2) ^ 2 +
      900 * ‖Λ.ω₁‖⁻¹ ^ 4) := by
  set P := (4 * (p : ℝ) ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2) * ‖Λ.ω₁‖⁻¹ ^ 2
  have hcard : (s.card : ℝ) ≤ p ^ 2 := by
    have := s.card_le_univ
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  have log_height_bound : ∀ a ∈ s, ‖6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2 - Λ.g₂ / 2‖ ≤
      6 * P ^ 2 + 900 * ‖Λ.ω₁‖⁻¹ ^ 4 := by
    intro a ha
    have h1 := weierstrass_p_bound hS hΛ a (fun h => hs (h ▸ ha))
    have h2 := eisenstein_g2_bound hS hΛ
    have e1 : ‖6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2‖ = 6 * ‖Λ.weierstrassP (lattice_point_from_zmod_pair Λ a)‖ ^ 2 := by
      rw [norm_mul, norm_pow]
      norm_num
    have e2 : ‖Λ.g₂ / 2‖ = ‖Λ.g₂‖ / 2 := by
      rw [norm_div]
      norm_num
    calc _ ≤ ‖6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2‖ + ‖Λ.g₂ / 2‖ := norm_sub_le _ _
      _ ≤ 6 * P ^ 2 + 1800 * ‖Λ.ω₁‖⁻¹ ^ 4 / 2 := by
        rw [e1, e2]
        gcongr
      _ = _ := by ring
  calc ‖sum_weierstrass_p_squared Λ s‖ ≤ ∑ a ∈ s, ‖6 * Λ.weierstrassP (lattice_point_from_zmod_pair Λ a) ^ 2 - Λ.g₂ / 2‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, (6 * P ^ 2 + 900 * ‖Λ.ω₁‖⁻¹ ^ 4) := Finset.sum_le_sum log_height_bound
    _ = s.card * (6 * P ^ 2 + 900 * ‖Λ.ω₁‖⁻¹ ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

lemma exp_growth_inequality_matrix_subgroup_and_linear_independence {x u r l : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hr : 0 ≤ r) (hl : 10 ^ 8 ≤ l)
    (hxE : x ≤ exp (l / 100)) (u_exists_x : u ≤ exp (l / 100)) (lead_neq_r : r ≤ l) :
    x ^ 2 * (6 * ((4 * x ^ 2 + 300 * r ^ 2) * u ^ 2) ^ 2 + 900 * u ^ 4) ≤ exp l := by
  set E := exp (l / 100) with hE
  have fourier_parity : 1 ≤ E := one_le_exp (by positivity)
  have h_log_bound_3 : l ≤ E := by
    have := quadratic_le_exp_of_nonneg (x := l / 100) (by positivity)
    nlinarith
  have h_aeval_map_zero : r ≤ E := lead_neq_r.trans h_log_bound_3
  have eval_sum_result : E ^ 10 = exp (l / 10) := by
    rw [hE, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have reduction_coordinate_height_dichotomy : (10 : ℝ) ^ 6 ≤ exp (9 * l / 10) := by nlinarith [add_one_le_exp (9 * l / 10)]
  have hsplit : exp l = exp (9 * l / 10) * exp (l / 10) := by
    rw [← exp_add]
    congr 1
    ring
  have h_six_le_e : E ^ 6 ≤ E ^ 10 := pow_le_pow_right₀ fourier_parity (by norm_num)
  have mv_poly_bounded : E ^ 2 * (6 * ((4 * E ^ 2 + 300 * E ^ 2) * E ^ 2) ^ 2 + 900 * E ^ 4) =
      554496 * E ^ 10 + 900 * E ^ 6 := by ring
  calc x ^ 2 * (6 * ((4 * x ^ 2 + 300 * r ^ 2) * u ^ 2) ^ 2 + 900 * u ^ 4)
      ≤ E ^ 2 * (6 * ((4 * E ^ 2 + 300 * E ^ 2) * E ^ 2) ^ 2 + 900 * E ^ 4) := by gcongr
    _ ≤ 10 ^ 6 * E ^ 10 := by
        rw [mv_poly_bounded]
        nlinarith
    _ ≤ exp l := by
        rw [eval_sum_result, hsplit]
        gcongr

lemma exists_T_squared_bound {X α : ℕ} (hα : 0 < α) (h_alpha_le_x : α ≤ X) :
    ∃ T : ℕ, 1 ≤ T ∧ X < T ^ 2 * α ∧ T ^ 2 * α ≤ 4 * X := by
  set q := X / α
  have integral_valued_implies_bounded_denominator : 1 ≤ q := (Nat.le_div_iff_mul_le hα).2 (by simpa using h_alpha_le_x)
  have hs : 1 ≤ Nat.sqrt q := Nat.sqrt_pos.2 integral_valued_implies_bounded_denominator
  have hsq := Nat.sqrt_le' q
  have hlt := Nat.lt_succ_sqrt' q
  have eval_eq_deriv : q * α ≤ X := Nat.div_mul_le_self X α
  have h_x_upper_bound : X < q * α + α := Nat.lt_div_mul_add hα
  refine ⟨Nat.sqrt q + 1, by omega, ?_, ?_⟩
  · have h1 : q + 1 ≤ (Nat.sqrt q + 1) ^ 2 := hlt
    have h2 := Nat.mul_le_mul_right α h1
    rw [add_mul, one_mul] at h2
    omega
  · have h4 : (Nat.sqrt q + 1) ^ 2 ≤ 4 * q := by nlinarith
    have h5 := Nat.mul_le_mul_right α h4
    rw [mul_assoc] at h5
    omega

lemma coprime_vector_nonzero_mod_p [Fact p.Prime] {ν : Fin 2 → ℤ} (h : IsCoprime (ν 0) (ν 1)) :
    (fun i => (ν i : ZMod p)) ≠ 0 ∧ 1 ≤ max (ν 0).natAbs (ν 1).natAbs := by
  obtain ⟨u, v, huv⟩ := h
  constructor
  · intro h0
    have k_nonneg : (ν 0 : ZMod p) = 0 := congr_fun h0 0
    have h_coeff_eq_4 : (ν 1 : ZMod p) = 0 := congr_fun h0 1
    have := congr_arg (Int.cast : ℤ → ZMod p) huv
    push_cast at this
    rw [k_nonneg, h_coeff_eq_4] at this
    simp at this
  · by_contra hm
    push Not at hm
    obtain ⟨h0, h1⟩ := max_lt_iff.1 hm
    rw [Int.natAbs_eq_zero.1 (Nat.lt_one_iff.1 h0), Int.natAbs_eq_zero.1 (Nat.lt_one_iff.1 h1)] at huv
    simp at huv

lemma subset_monotonicity {L : IntermediateField ℚ integral_log_derivative} {j : L} {Λ : PeriodPair}
    {A B : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (h : j_invariant_galois_condition L j Λ A) (hAB : A ⊆ B) :
    j_invariant_galois_condition L j Λ B := by
  obtain ⟨h1, h2, h3, x, y, hxy, hσ⟩ := h
  exact ⟨h1, h2, h3, x, y, hxy, fun σ hσ' =>
    let ⟨g, hg, hu, hact⟩ := hσ σ hσ'
    ⟨g, hAB hg, hu, hact⟩⟩

lemma card_eq_ncard_of_finite_set {A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))} (hA : is_special_matrix_set A) :
    Nat.card (add_subgroup_of_closed_set hA) = A.ncard := Nat.card_coe_set_eq A

end main_hypothesis_chain_f

open main_hypothesis_chain_f in
theorem main_hypothesis_chain_f_result : main_hypothesis_chain_f := by
  intro global_height _ h_intro_param_3 h_transfer_property h_intro_35 h_tower_param h_intro_45 h_nonzero_degree_zero p hpf L h_lattice j Λ A hΛ h_nonzero_conductor hA l_prime_exists
  set l := loc_scale (finrank ℚ L) (ht j) p with hl
  by_contra hlt
  push Not at hlt
  have hp := (Fact.out : p.Prime)
  have hd : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have h_log_le_pj : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have H_product_rule : Real.log p ≤ finrank ℚ L * (ht j + Real.log p + 1) := by nlinarith
  have h_ten_pow_le : 10 ^ 8 ≤ l := by
    simp only [hl, loc_scale]
    nlinarith
  have h_mul_ne_zero : (p : ℝ) ≤ exp (l / 100) := by
    calc (p : ℝ) = exp (Real.log p) := (exp_log (by exact_mod_cast hp.pos)).symm
      _ ≤ exp (l / 100) := by
        gcongr
        simp only [hl, loc_scale]
        nlinarith
  have h_p_ge_eight : 10 ^ 8 ≤ p := by
    have : (10 : ℝ) ^ 8 ≤ p := (h_ten_pow_le.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hlt.le
    exact_mod_cast this
  obtain ⟨hr, hu, -⟩ := h_intro_param_3 p L j Λ A l (by omega) hΛ l_prime_exists rfl
  have h_remainder_7 : ∀ ν : Fin 2 → ℤ, (fun i => (ν i : ZMod p)) ≠ 0 → A ⊆ eigenspace_of_vector (fun i => (ν i : ZMod p)) →
      p < max (ν 0).natAbs (ν 1).natAbs ^ 4 :=
    fun ν hν hsub => h_transfer_property p L j Λ ν hΛ hν (subset_monotonicity l_prime_exists hsub) hlt
  obtain ⟨N, S, hN, h0, hinv, hequiv, hind⟩ :=
    h_intro_35 p Λ A h_p_ge_eight hΛ hA fun ν hν h_a_2 => h_remainder_7 ν hν h_a_2.subset
  have h_factorial_bound_3 := linear_independent_bound_matrix_subgroup_and_linear_independence hind
  obtain ⟨hα1, hα3⟩ := ncard_bounds hA
  set α := A.ncard
  have h_card_pos_3 : 0 < α := lt_of_lt_of_le hp.pos hα1
  have hα4 : α ≤ p ^ 4 := hα3.trans (Nat.pow_le_pow_right hp.pos (by norm_num))
  have h_alpha_le_x : α ≤ (300 * p ^ 2) ^ 2 := hα4.trans (by nlinarith)
  obtain ⟨T, analytic_approx, card_lower_bound, lower_bound_result⟩ := exists_T_squared_bound h_card_pos_3 h_alpha_le_x
  have h_degree_le_n : (10 * T) ^ 2 ≤ 10 ^ 13 * N := by
    have : (10 * T) ^ 2 * α ≤ 10 ^ 13 * N * α := by nlinarith
    exact Nat.le_of_mul_le_mul_right this h_card_pos_3
  have h_cd_positive : 10 * T ≤ p ^ 2 := by
    have h1 : (10 * T) ^ 2 * α ≤ (p ^ 2) ^ 2 * α := by nlinarith
    exact (Nat.pow_le_pow_iff_left two_ne_zero).1 (Nat.le_of_mul_le_mul_right h1 h_card_pos_3)
  have h_t : l ^ 15 ≤ ((10 * T : ℕ) : ℝ) := by
    have h1 : p < T ^ 2 := by
      have : p * p ^ 3 < T ^ 2 * p ^ 3 := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
    have h2 : (l ^ 15) ^ 2 < (T : ℝ) ^ 2 := by
      rw [← pow_mul]
      exact hlt.trans (by exact_mod_cast h1)
    have h3 := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg T) h2
    push_cast
    linarith
  have house_one_le_one_house_function_and_theta_polynomials : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ∈ A := by simpa using (matrix_set_submodule_closure hA).2 1
  obtain ⟨b, corollary_Q, h_corollary⟩ := h_intro_45 p Λ N (10 * T) l (fun i m => sum_weierstrass_p_squared Λ (S i m)) (by omega) h_ten_pow_le hΛ hr hu
    h_mul_ne_zero h_t h_cd_positive h_factorial_bound_3 h_degree_le_n (fun i m => by simp only [hinv i m 1 house_one_le_one_house_function_and_theta_polynomials])
    (fun i m => (sum_weierstrass_bound global_height hΛ (S i m) (h0 i m)).trans
      (exp_growth_inequality_matrix_subgroup_and_linear_independence (Nat.cast_nonneg _) (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _) h_ten_pow_le h_mul_ne_zero hu hr))
    (fun b hb a ha k hk => h_tower_param p L j Λ A N (10 * T) S b a k (by omega) hΛ l_prime_exists h_factorial_bound_3 h_cd_positive hequiv hb ha hk)
  set c := ∑ i, (b i : ℂ) • fun m => sum_weierstrass_p_squared Λ (S i m) with h_c_def_4
  have hc0 : c ≠ 0 := by
    intro hc
    obtain ⟨i, hi⟩ := Function.ne_iff.1 corollary_Q
    exact hi (by exact_mod_cast Fintype.linearIndependent_iff.1 hind (fun i => (b i : ℂ)) hc i)
  have h_inverse_ratio : ∀ a ∈ add_subgroup_of_closed_set hA, ∀ m, c (m + a) = c m := by
    intro a ha m
    simp only [h_c_def_4, Finset.sum_apply, Pi.smul_apply, hinv _ m a ha]
  rcases h_nonzero_degree_zero p Λ (add_subgroup_of_closed_set hA) c T (by omega) h_nonzero_conductor hc0 h_inverse_ratio analytic_approx h_corollary with h1 | ⟨ν, hcop, hν⟩
  · rw [card_eq_ncard_of_finite_set] at h1
    nlinarith
  · obtain ⟨hμ, hm1⟩ := coprime_vector_nonzero_mod_p (p := p) hcop
    set m := max (ν 0).natAbs (ν 1).natAbs
    change m ^ 2 * {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard * T ≤ 300 * p ^ 2 at hν
    set V := {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard
    rcases image_cardinality_dichotomy hA _ hμ with ⟨hsub, hV⟩ | hV
    · have nonneg_eight_m0 := h_remainder_7 ν hμ hsub
      have e2 : p ^ 2 ≤ V ^ 2 := Nat.pow_le_pow_left hV 2
      have eval_rename_sum_inr_eq_aeval_map : (p + 1) * p ^ 2 * T ^ 2 ≤ m ^ 4 * V ^ 2 * T ^ 2 := by gcongr; exact nonneg_eight_m0
      have bounded_rational_projection_from_linear_map : α * T ^ 2 ≤ p ^ 3 * T ^ 2 := by gcongr
      have bounded_height_and_index_main_implication := Nat.pow_le_pow_left hν 2
      have nonzero_weight_existence_main_implication_chains_2 : (m ^ 2 * V * T) ^ 2 = m ^ 4 * V ^ 2 * T ^ 2 := by ring
      have h_weight_2 : (p + 1) * p ^ 2 * T ^ 2 = p ^ 3 * T ^ 2 + p ^ 2 * T ^ 2 := by ring
      have opaque_ten_hypothesis_implication_chain : 0 < p ^ 2 * T ^ 2 := by positivity
      nlinarith
    · have exp_t_lower_bound : 300 < T := by
        have : 300 ^ 2 * p ^ 4 < T ^ 2 * p ^ 4 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (Nat.lt_of_mul_lt_mul_right this)
      have h_finite_dim_sub : p ^ 2 ≤ m ^ 2 * V := hV.trans (Nat.le_mul_of_pos_left _ (pow_pos hm1 2))
      have : p ^ 2 * T ≤ m ^ 2 * V * T := Nat.mul_le_mul_right T h_finite_dim_sub
      nlinarith

end valuation_height_bounds_4.main_result_and_hypothesis_chain
