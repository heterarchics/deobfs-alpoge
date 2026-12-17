import Proofs.hypothesis_chain_props

noncomputable section

open Set bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem cone_nonempty_finite_dimensional {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (auxiliary_polynomial_system_height_bound_transcendence k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem integral_element_in_valuation_subring_lift_preservation_main_theorems (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def combined_field_element {d n : ℕ} {y : Fin d → K} (A : extended_polynomial_valuation_conditions k y n) (t : K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Unit → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.atom_2 b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.atom_2 b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => t

private theorem subalgebra_membership_from_coefficients {d n : ℕ} {y : Fin d → K} (A : extended_polynomial_valuation_conditions k y n) (t : K) (R : Subalgebra k K)
    (h : ∀ i, combined_field_element A t i ∈ R) : A.tendsto_cubic_bound R ∧ t ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    h (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))⟩

private theorem inequality_chain_with_powers {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {Y Y' V W L f s c : Γ} {e e' q : ℕ}
    (hY : 1 ≤ Y) (hq : e' ≤ q) (group_convolution_form : Y ^ (e * q) * f ≤ L ^ (e * q) * W ^ e) (hdom : s * W ≤ Y' ^ e')
    (hY' : Y' ≤ Y) (hV : V ≤ Y) : V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ (c * L) ^ (e * q) := by
  have log_height_nonneg_4 : Y ^ (e * e') ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hY))
  have hsplit : Y ^ (e * q) = Y ^ (e * (q - e')) * Y ^ (e * e') := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hq]
  have h1 : Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') ≤ L ^ (e * q) * Y ^ (e * e') := by
    calc Y ^ (e * (q - e')) * (f * s ^ e) * Y ^ (e * e') = Y ^ (e * q) * f * s ^ e := by
          rw [hsplit]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ L ^ (e * q) * W ^ e * s ^ e := mul_le_mul_left group_convolution_form _
      _ = L ^ (e * q) * (s * W) ^ e := by rw [mul_pow, mul_assoc, mul_comm (W ^ e)]
      _ ≤ L ^ (e * q) * (Y ^ e') ^ e := mul_le_mul_right (pow_le_pow_left' (hdom.trans (pow_le_pow_left' hY' _)) _) _
      _ = L ^ (e * q) * Y ^ (e * e') := by rw [← pow_mul, mul_comm e' e]
  have h2 : Y ^ (e * (q - e')) * (f * s ^ e) ≤ L ^ (e * q) := by
    simpa only [mul_inv_cancel_right₀ log_height_nonneg_4] using mul_le_mul_left h1 (Y ^ (e * e'))⁻¹
  calc V ^ (e * (q - e')) * (f * s ^ e * c ^ (e * q)) ≤ Y ^ (e * (q - e')) * (f * s ^ e) * c ^ (e * q) := by
        rw [← mul_assoc]; exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hV _) _) _
    _ ≤ L ^ (e * q) * c ^ (e * q) := mul_le_mul_left h2 _
    _ = (c * L) ^ (e * q) := by rw [mul_pow, mul_comm]

private theorem epsilon_inequality_nat_bound (ε : ℝ) (hε : 0 < ε) (e e' : ℕ) :
    (1 - ε) * ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1) : ℕ) : ℝ) ≤ ((e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e')) : ℕ) := by
  have hle : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
  have hceil : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * ⌈ε⁻¹⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
  push_cast [Nat.cast_sub hle]
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have coroot_commutes_with_other_e : (0 : ℝ) ≤ e' := Nat.cast_nonneg e'
  nlinarith [mul_nonneg he coroot_commutes_with_other_e, mul_nonneg (mul_nonneg he coroot_commutes_with_other_e) (sub_nonneg.2 hceil), mul_nonneg he hε.le]

theorem ultimate_conclusion_via_wronskian_bound : thirteen_hypotheses_implies_valuation_wronskian_bound := by
  intro h_theta_transform atlas_chart h_intro_109 h_growth_conditions h_main_11 h_intro_var_3 obtained_witness h_intro_37 term_popwqw height_with_unity_prepended h_roth_theorem hPos k K _ _ _ _ n d D y hinj hy0 hy1 hfin ε hε
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((h_theta_transform k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, 1, 1, one_pos, by push_cast; linarith, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0,
      fun a => ?_⟩⟩
    have hy : y a ∈ O := integral_element_in_valuation_subring_lift_preservation_main_theorems O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [log_sum_over_places, Matrix.det_isEmpty] using O.valuation_le_one ⟨y a, hy⟩
  | succ n =>
    have pred_trace : has_transcendence_basis k K (n + 1) := ⟨_, hb⟩
    have height_bounds_all : Nonempty (auxiliary_polynomial_system_height_bound_transcendence k K) := cone_nonempty_finite_dimensional y
    obtain ⟨A⟩ := atlas_chart k K (n + 1) d y height_bounds_all pred_trace hinj hy0 hy1
    obtain ⟨A_j_is_valid_bound, bound_le_t⟩ := ((h_theta_transform k K (n + 1)).2 A.D).1 (d + 2) y halg
    have det_ratio_eq : derivative_product A.D (y ∘ A_j_is_valid_bound) ≠ 0 := (((h_theta_transform k K (n + 1)).2 A.D).2.1 pred_trace _).1 bound_le_t
    obtain ⟨c, hc⟩ := h_intro_109 k K (n + 1) (d + 2) y A hinj
    obtain ⟨R, U, hU, hu⟩ := h_intro_var_3 k K _ (n + 1) A.next_w A.D (combined_field_element A (derivative_product A.D (y ∘ A_j_is_valid_bound))⁻¹) height_bounds_all A.basis A.dual
    obtain ⟨h_witt, ht⟩ := subalgebra_membership_from_coefficients A _ R hu
    have h_trans_basis := term_popwqw k K (n + 1) d c y A R U hinj hy0 hy1 hc h_witt hU
    obtain ⟨N, tower_function_growth_tower_construction, T, hcov, hdisc⟩ := h_intro_37 k K (n + 1) d c y A R U hinj hy0 hy1 hc h_witt hU
    have h_implies_valuation_2 := h_roth_theorem (n + 1) d N c (complex_points_of_subalgebra R) U (complex_points_of_subalgebra.evaluate_tag y) (A.masked_perturbed_ratio_flat_main_constructions U c) T _ _ hU.prime_homogeneous_ideal_from_evaluation h_trans_basis.1
      (h_trans_basis.2 N tower_function_growth_tower_construction T hcov hdisc)
    have hindep := (obtained_witness k K (n + 1) R U A.next_w (y ∘ A_j_is_valid_bound) A.D hU (fun i => (h_witt.2.1 _).1) det_ratio_eq ht).1
    obtain ⟨s, e', hs, hdom⟩ := h_growth_conditions k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    have zero_character_bounded_denominator : 0 < e' * (⌈ε⁻¹⌉₊ + 1) + 1 := Nat.succ_pos _
    have h_approx_4 : e' ≤ e' * (⌈ε⁻¹⌉₊ + 1) + 1 := by nlinarith
    have h_witness_54 := hPos n d (complex_points_of_subalgebra R) U (complex_points_of_subalgebra.evaluate_tag y) (A.masked_perturbed_ratio_flat_main_constructions U c) A_j_is_valid_bound hU.prime_homogeneous_ideal_from_evaluation hU.preconnected_zero_locus_dichotomy.isOpen h_trans_basis.1 hindep
      h_implies_valuation_2 ((e' * (⌈ε⁻¹⌉₊ + 1) + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    obtain ⟨e, f, he, hf, group_convolution_form⟩ := height_with_unity_prepended k K (n + 1) d c y A R U hinj hy0 hy1 hc h_witt hU _ zero_character_bounded_denominator h_witness_54
    obtain ⟨cc, hcc, hlv⟩ := ((h_theta_transform k K (n + 1)).2 A.D).2.2 D
    refine ⟨e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1), e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1 - e'),
      f * s ^ e * cc ^ (e * (e' * (⌈ε⁻¹⌉₊ + 1) + 1)), Nat.mul_pos he zero_character_bounded_denominator, epsilon_inequality_nat_bound ε hε e e',
      mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs)) (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨index_three, corollary_Q⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := h_main_11 k K (n + 1) d y (A.ring index_three : Set K) (A.z index_three) (A.a index_three) A.D O hy0 (A.local_deriv_bound index_three).2
      (fun x hx => corollary_Q x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    obtain ⟨h_max_exists_2, -, hamax⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (y a)) Finset.univ_nonempty
    obtain ⟨i, hi⟩ := group_convolution_form O index_three corollary_Q h_max_exists_2
    obtain ⟨a', ha'⟩ := hdom i O hO
    have hY : 1 ≤ O.valuation (y h_max_exists_2) := by simpa [hy1] using hamax 1 (Finset.mem_univ _)
    rw [hlv u, map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, map_mul]
    simp only [map_mul, map_pow] at hi ha'
    exact inequality_chain_with_powers hY h_approx_4 (by rw [hu2]; exact hi) ha' (hamax a' (Finset.mem_univ _)) (hamax a (Finset.mem_univ _))

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
